/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A bytecode interpreter for λRC IR.

A declaration becomes bytecode at its first call, in two steps.
1. `bc_lowering::lower_fn` translates the IR body into a vector of `bc_instr`, each one an op (a
   handler of `bytecode/handlers.cpp`) with its operands. Every IR variable has a slot in the frame
   of the function, and join points become labels.
2. `bc_lowering::encode` writes the bytecode: per instruction the address of the handler of its
   op, then its operands, branch targets and callees.

Bytecode functions take a pointer `fp` to their frame on a separate value stack. A bytecode function
calls another one directly: the caller writes the arguments right after its own frame, which
becomes the frame of the callee. Calls of native functions pass unboxed arguments in registers.
Everything else goes through C++ helpers that reuse the tree interpreter: partial applications,
nullary constants and calls that cannot pass their arguments in registers. Declarations that the
lowering does not support stay with the tree interpreter. `LEAN_BYTECODE=0` turns the bytecode
interpreter off.

This file is part of `ir_interpreter.cpp`.
*/

extern "C" [[noreturn]] void bc_stack_overflow() { throw stack_space_exception("interpreter"); }

#define BC_OP_NAME(n) #n,
#define BC_OP_NAME_EXT(f) BC_OP_NAME(ext_##f)
static char const * const bc_op_names[] = { BC_OPS(BC_OP_NAME) BC_EXT_FNS(BC_OP_NAME_EXT) };

/* bytecode runs in the Lean loop `Lean.IR.BytecodeLoop.run`, or in the C++ handlers if `LEAN_BYTECODE_L1=0` */
static bool const g_bc_l1 = [] { char const * e = getenv("LEAN_BYTECODE_L1"); return !e || strcmp(e, "0") != 0; }();
extern "C" size_t lean_bc_l1_enter(size_t fp, size_t ip, size_t kp);
static constexpr unsigned BC_OP_FIRST_EXT = BC_OP_ncall12_u8 + 1;
/* the `ext_f` ops that the Lean loop runs itself, see `Lean.IR.BytecodeLoop.Prim` */
#define BC_L1_PRIMS(X) \
    X(lean_nat_add) X(lean_nat_sub) X(lean_nat_dec_eq) X(lean_nat_dec_lt) X(lean_nat_dec_le) X(lean_uint32_add) \
    X(lean_uint32_sub) X(lean_uint32_dec_eq) X(lean_uint32_dec_lt) X(lean_uint32_to_nat) X(lean_uint64_dec_eq) \
    X(lean_uint64_dec_lt) X(lean_unbox_uint64) X(lean_box_uint64) X(lean_array_get_size) X(lean_array_get_borrowed) \
    X(lean_array_fget_borrowed) X(lean_string_length) X(lean_nat_mul) X(lean_nat_mod) X(lean_int_dec_eq) \
    X(lean_uint32_mul) X(lean_uint32_shift_right) X(lean_uint32_dec_le) X(lean_uint64_add) \
    X(lean_uint64_mul) X(lean_uint64_xor) X(lean_uint64_shift_right) X(lean_uint64_to_usize) \
    X(lean_usize_add) X(lean_usize_sub) X(lean_usize_land) X(lean_usize_dec_lt) X(lean_usize_of_nat) \
    X(lean_array_uget_borrowed) X(lean_array_uset) X(lean_array_set) X(lean_array_swap)

/* the op field of an instruction: the address of the handler of `op`, see `BC_OPW`. For the Lean loop,
   the index of the constructor of `Lean.IR.BytecodeLoop.Op`, then `op`. */
static unsigned bc_op_ctor(unsigned op) {
    static unsigned const * const ctor = [] {
        unsigned * t = new unsigned[BC_OP_COUNT];
        for (unsigned i = 0; i < BC_OP_COUNT; i++) t[i] = i < BC_OP_FIRST_EXT ? i : BC_OP_FIRST_EXT;
        unsigned j = BC_OP_FIRST_EXT + 1;
#define BC_L1_PRIM(f) t[BC_OP_ext_##f] = j++;
        BC_L1_PRIMS(BC_L1_PRIM)
        return t;
    }();
    return ctor[op];
}
/* see `Lean.IR.BytecodeLower.extOp` */
static uint32_t bc_ext_op_info(unsigned op) {
    uint32_t m = bc_op_masks[op];
    return bc_op_ctor(op) | op << 8 | (m >> BC_OPND_E & 1) << 30 | (m >> BC_OPND_A & 1) << 31;
}
static void bc_write_op(uint32_t * p, unsigned op) {
    if (g_bc_l1) {
        p[0] = bc_op_ctor(op); p[1] = op;
        return;
    }
    uint64_t h = reinterpret_cast<uint64_t>(bc_handlers[op]);
    memcpy(p, &h, 8);
}

static constexpr unsigned BC_NUM_OPERANDS = BC_OPND_X15 + 1;
static constexpr uint32_t BC_CALLEE_SLOT = 0x80000000u; // operand flag: offset after the frame
static constexpr unsigned BC_MAX_NCALL_ARGS = 12;
static constexpr unsigned BC_MAX_CALL_ARGS = 8; // `pcallN`

struct bc_fn;
struct bc_site;
typedef buffer<uint32_t> bc_slots; // slot operands of one instruction

struct bc_instr {
    uint16_t m_op;
    int32_t  m_label = -1;      // `TARGET`
    uint32_t m_ops[BC_NUM_OPERANDS] = {}; // `A` .. `X15`
    u64      m_k = 0;           // `K`
    void *   m_f = nullptr;     // `F`
    bc_fn *  m_callee = nullptr; // `FN`
};

/* ---------------------------------------------------------------------------------------------
   Value stacks: a thread's stack is a `BC_STACK_SIZE` reservation aligned to its size. Its first
   word holds the first free slot. */
LEAN_THREAD_PTR(u64, g_bc_stack);

static u64 * bc_stack() {
    if (u64 * s = g_bc_stack) return s;
    void * p = mmap(nullptr, 2 * BC_STACK_SIZE, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) throw exception("cannot allocate the bytecode value stack");
    uintptr_t lo = reinterpret_cast<uintptr_t>(p);
    uintptr_t base = (lo + BC_STACK_SIZE - 1) & ~uintptr_t(BC_STACK_SIZE - 1);
    // keep only the aligned reservation: address space can be limited (`ulimit -v`)
    if (base > lo) munmap(p, base - lo);
    if (lo + 2 * BC_STACK_SIZE > base + BC_STACK_SIZE)
        munmap(reinterpret_cast<void *>(base + BC_STACK_SIZE), lo + BC_STACK_SIZE - base);
    // the last MiB stays inaccessible as a guard against overflow
    if (mprotect(reinterpret_cast<void *>(base), BC_STACK_SIZE - (1u << 20), PROT_READ | PROT_WRITE) != 0)
        throw exception("cannot allocate the bytecode value stack");
    u64 * s = reinterpret_cast<u64 *>(base);
    s[0] = reinterpret_cast<u64>(s + 8);
    s[2] = 0;
    pthread_attr_t attr;
    if (pthread_getattr_np(pthread_self(), &attr) == 0) {
        void * lo; size_t size;
        if (pthread_attr_getstack(&attr, &lo, &size) == 0)
            s[2] = reinterpret_cast<u64>(lo) + LEAN_STACK_BUFFER_SPACE;
        pthread_attr_destroy(&attr);
    }
    g_bc_stack = s;
    return s;
}

struct bc_fn {
    unsigned m_index;
    decl     m_decl;
    name     m_name;
    bc_rt *  m_rt;
    bool     m_supported = true;
    bool     m_linked = false;  // has bytecode; else `m_rt->code` is the `link` placeholder
    unsigned m_num_params = 0;
    uint32_t m_frame_bytes = 0;
    std::vector<uint32_t> m_bc;       // bytecode
    std::vector<u64> m_consts;        // constant pool of the bytecode (`K`, `F`)
    /* The context of the interpreter that lowered this function, see `same_context`. Only the thread
       of that interpreter copies it, so it keeps the reference counts of its objects. */
    elab_environment m_env;
    options m_opts;
    bc_fn(unsigned idx, decl const & d, elab_environment const & env, options const & opts):
        m_index(idx), m_decl(d), m_name(decl_fun_id(d)), m_rt(&bc_rt_table[idx]), m_env(env), m_opts(opts) {}
};

/* bytecode functions by index: the first fixed argument of a bytecode closure is the boxed index */
static constexpr size_t BC_MAX_FNS = 1u << 22;
static bc_fn ** g_bc_fn_table = nullptr;
static size_t g_bc_num_fns = 0;
static inline u64 bc_run(bc_fn * f, u64 * fp) {
    bc_rt const * rt = f->m_rt;
    uint32_t const * c = BC_RT_CODE(rt);
    if (g_bc_l1) return lean_bc_l1_enter(reinterpret_cast<size_t>(fp), reinterpret_cast<size_t>(c), reinterpret_cast<size_t>(BC_RT_CONSTS(rt)));
    return bc_interp_enter(fp, c, BC_RT_CONSTS(rt), fp);
}

static object * bc_call_closure_core(bc_fn * f, object * const * args, size_t n);
struct bc_helpers {
    static u64 call_decl(interpreter & i, bc_fn * f, value const * vals);
    static bool same_context(interpreter & i, bc_fn * f);
    static u64 call(u64 site, u64 * fp);
    static u64 interp(u64 site, u64 * fp);
    static u64 load(u64 site, u64 * fp);
    static u64 pap(u64 site, u64 * fp);
    static void sync_consts(interpreter & i, u64 * hdr);
    static object * call_closure(bc_fn * f, elab_environment const & env, options const & opts, object * const * args, size_t n);
    static void set_closure_ctx(interpreter & i, object * cls);
};
/* makes the bytecode of `f` the code that callers enter, see `bc_rt` */
static void bc_publish_bc(bc_fn * f) {
    __atomic_store_n(&f->m_rt->consts, f->m_consts.data(), __ATOMIC_RELEASE);
    __atomic_store_n(&f->m_rt->code, f->m_bc.data(), __ATOMIC_RELEASE);
    f->m_linked = true;
}

/* Entry into bytecode from C++. The value stack header holds the first free slot (word 0), the
   constant table of the current interpreter (words 1 and 3, see `ldconst`) and the native stack limit
   (word 2), and the environment and options of the current interpreter (words 4 and 5). All words but
   word 2 return to their old values on every exit. */
struct bc_entry_scope {
    u64 * m_s; u64 m_free, m_consts, m_num_consts, m_env, m_opts;
    bc_entry_scope(): m_s(bc_stack()), m_free(m_s[0]), m_consts(m_s[1]), m_num_consts(m_s[3]), m_env(m_s[4]), m_opts(m_s[5]) {
        if (g_interpreter) bc_helpers::sync_consts(*g_interpreter, m_s);
        else m_s[3] = m_s[4] = m_s[5] = 0;
    }
    ~bc_entry_scope() { m_s[0] = m_free; m_s[1] = m_consts; m_s[3] = m_num_consts; m_s[4] = m_env; m_s[5] = m_opts; }
    u64 * fp() const { return reinterpret_cast<u64 *>(m_free); }
};
/* A closure of a bytecode function has the fixed arguments `[index, env, opts, args...]`: the index of the
   function, and the environment and options of the interpreter that made the closure. */
static constexpr unsigned BC_CLOSURE_FIXED = 3;
static object * bc_call_closure(object * info, object * env, object * opts, object * const * args, size_t n) {
    return bc_helpers::call_closure(g_bc_fn_table[lean_unbox(info)], elab_environment(env), options(opts), args, n);
}
static object * bc_call_closure_core(bc_fn * f, object * const * args, size_t n) {
    bc_entry_scope scope;
    u64 * fp = scope.fp();
    for (size_t i = 0; i < n; i++) fp[i] = reinterpret_cast<u64>(args[i]);
    return reinterpret_cast<object *>(bc_run(f, fp));
}
static object * bc_cstub_4(object * info, object * env, object * opts, object * a0) { object * as[] = {a0}; return bc_call_closure(info, env, opts, as, 1); }
static object * bc_cstub_5(object * info, object * env, object * opts, object * a0, object * a1) { object * as[] = {a0, a1}; return bc_call_closure(info, env, opts, as, 2); }
static object * bc_cstub_6(object * info, object * env, object * opts, object * a0, object * a1, object * a2) { object * as[] = {a0, a1, a2}; return bc_call_closure(info, env, opts, as, 3); }
static object * bc_cstub_7(object * info, object * env, object * opts, object * a0, object * a1, object * a2, object * a3) { object * as[] = {a0, a1, a2, a3}; return bc_call_closure(info, env, opts, as, 4); }
static object * bc_cstub_8(object * info, object * env, object * opts, object * a0, object * a1, object * a2, object * a3, object * a4) { object * as[] = {a0, a1, a2, a3, a4}; return bc_call_closure(info, env, opts, as, 5); }
static object * bc_cstub_9(object * info, object * env, object * opts, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5) { object * as[] = {a0, a1, a2, a3, a4, a5}; return bc_call_closure(info, env, opts, as, 6); }
static object * bc_cstub_10(object * info, object * env, object * opts, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6) { object * as[] = {a0, a1, a2, a3, a4, a5, a6}; return bc_call_closure(info, env, opts, as, 7); }
static object * bc_cstub_11(object * info, object * env, object * opts, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7}; return bc_call_closure(info, env, opts, as, 8); }
static object * bc_cstub_12(object * info, object * env, object * opts, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7, object * a8) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7, a8}; return bc_call_closure(info, env, opts, as, 9); }
static object * bc_cstub_13(object * info, object * env, object * opts, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7, object * a8, object * a9) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9}; return bc_call_closure(info, env, opts, as, 10); }
static object * bc_cstub_14(object * info, object * env, object * opts, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7, object * a8, object * a9, object * a10) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10}; return bc_call_closure(info, env, opts, as, 11); }
static object * bc_cstub_15(object * info, object * env, object * opts, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7, object * a8, object * a9, object * a10, object * a11) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11}; return bc_call_closure(info, env, opts, as, 12); }
static object * bc_cstub_16(object * info, object * env, object * opts, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7, object * a8, object * a9, object * a10, object * a11, object * a12) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12}; return bc_call_closure(info, env, opts, as, 13); }
static object * bc_cstub_m(object ** args) {
    bc_fn * f = g_bc_fn_table[lean_unbox(args[0])];
    return bc_call_closure(args[0], args[1], args[2], args + BC_CLOSURE_FIXED, f->m_num_params);
}

/* the C function of a closure of a bytecode function by arity (the index included), see `BC_APPLY_FAST` */
extern "C" void * const bc_cstub_table[] = {nullptr, nullptr, nullptr, nullptr, reinterpret_cast<void *>(bc_cstub_4), reinterpret_cast<void *>(bc_cstub_5), reinterpret_cast<void *>(bc_cstub_6), reinterpret_cast<void *>(bc_cstub_7), reinterpret_cast<void *>(bc_cstub_8), reinterpret_cast<void *>(bc_cstub_9), reinterpret_cast<void *>(bc_cstub_10), reinterpret_cast<void *>(bc_cstub_11), reinterpret_cast<void *>(bc_cstub_12), reinterpret_cast<void *>(bc_cstub_13), reinterpret_cast<void *>(bc_cstub_14), reinterpret_cast<void *>(bc_cstub_15), reinterpret_cast<void *>(bc_cstub_16)};
static void * bc_cstub(unsigned arity) {
    return arity <= LEAN_CLOSURE_MAX_ARGS ? bc_cstub_table[arity] : reinterpret_cast<void *>(bc_cstub_m);
}

/* the number of constant sites, see `ldconst` */
static std::atomic<size_t> g_bc_num_consts{0};

/* call-site records of helper calls; they live as long as the code */
struct bc_site {
    name m_fn;
    object_ref m_mod;
    type m_type = type::Object;
    std::vector<uint32_t> m_args; // slot byte offsets, `UINT32_MAX` for irrelevant arguments
    bc_fn * m_callee = nullptr;
    uint32_t m_const_idx = 0; // index of a constant site in the constant tables
};

/* what calls of a native function compile to, see `bc_lowering::native_target`; `m_decl` keeps the
   key of the cache entry alive */
struct bc_native_target {
    decl m_decl;
    bool m_cname = false; // an `extern` with a C name
    int m_ext_op = -1;
    void * m_addr = nullptr;
};

struct bc_unsupported {};
class bc_lowering;

value bc_invoke(bc_fn * f, value const * args, size_t n) {
    bc_entry_scope scope;
    u64 * fp = scope.fp();
    for (size_t i = 0; i < n; i++) fp[i] = args[i].m_num;
    return value(bc_run(f, fp));
}

/* ---------------------------------------------------------------------------------------------
   Global state */
struct bc_state {
    std::recursive_mutex m_mutex;
    std::unordered_map<lean_object *, bc_fn *> m_fns; // keyed by `decl`
    std::unordered_map<lean_object *, bc_native_target> m_native_targets; // keyed by `decl`
    std::unordered_map<std::string, uint16_t> m_ops;
    std::deque<bc_site> m_sites;
    bc_lowering * m_lowering = nullptr; // runs `lean_bc_lower`
    bool m_replay = false;
    size_t m_next_site = 0; // the site that `new_site` returns if `m_replay` is set
    // buffers of `bc_lowering` that keep their capacity across functions
    std::vector<bc_instr> m_code_buf;
    std::vector<int32_t> m_label_buf;
    bc_state() {
        for (unsigned i = 0; i < BC_OP_COUNT; i++) m_ops[bc_op_names[i]] = i;
        g_bc_fn_table = new bc_fn *[BC_MAX_FNS];
        bc_rt_table = static_cast<bc_rt *>(calloc(BC_MAX_FNS, sizeof(bc_rt)));
    }
    int op(std::string const & n) {
        auto it = m_ops.find(n);
        return it == m_ops.end() ? -1 : it->second;
    }
};
static bc_state * g_bc = nullptr;

bool bc_enabled() {
    // initialization of a local static is thread-safe; `g_bc` is set before any thread sees `true`
    static bool const enabled = [] {
        char const * e = getenv("LEAN_BYTECODE");
        bool on = !e || strcmp(e, "0") != 0;
        if (on) g_bc = new bc_state();
        return on;
    }();
    return enabled;
}

static bool type_is_int_class(type t) {
    return t != type::Float && t != type::Float32 && t != type::Struct && t != type::Union;
}

/* the code of the bytecode function `f` with the declaration `d`, see `Lean.IR.BytecodeLower.lower` */
extern "C" object * lean_bc_lower(uint32_t f, obj_arg d);

[[noreturn]] static void bc_check_fail(char const * what) { fprintf(stderr, "bytecode check failed: %s\n", what); abort(); }

/* ---------------------------------------------------------------------------------------------
   Lowering of IR to bytecode */
class bc_lowering {
    interpreter & m_interp;
    bc_state & m_st;
    // the function being lowered
    bc_fn * m_fn = nullptr;
    unsigned m_num_vars = 0, m_cur_temps = 0, m_max_temps = 0;
    int32_t m_entry_label = -1;
    std::vector<std::pair<int32_t, fn_body const *>> m_jps; // by join point index: its label and its `jdecl`

    [[noreturn]] void unsupported(char const *) { throw bc_unsupported(); }

    uint32_t slot(var_id const & v) {
        size_t i = v.get_small_value();
        if (i == 0 || i > m_num_vars) unsupported("variable index out of range");
        return (i - 1) * 8;
    }
    uint32_t temp() {
        uint32_t t = (m_num_vars + m_cur_temps++) * 8;
        m_max_temps = std::max(m_max_temps, m_cur_temps);
        return t;
    }
    std::vector<bc_instr> m_code;    // the instructions of `m_fn`
    std::vector<int32_t> m_label_pos; // the instruction index of each label
    int32_t new_label() { m_label_pos.push_back(-1); return m_label_pos.size() - 1; }
    void place(int32_t l) { m_label_pos[l] = m_code.size(); }

    bc_instr & emit(bc_op op, std::initializer_list<uint32_t> ops = {}) { return emit_op(op, ops); }
    bc_instr & emit_op(int o, std::initializer_list<uint32_t> ops) {
        bc_instr & i = m_code.emplace_back();
        i.m_op = o;
        unsigned k = 0;
        for (uint32_t v : ops) i.m_ops[k++] = v;
        return i;
    }
    /* the op `<first>n` of the consecutive ops `<first>1`, `<first>2`, .. */
    bc_instr & emit_n(bc_op first, size_t n, std::initializer_list<uint32_t> ops = {}) {
        lean_assert(1 <= n && n <= 8);
        return emit_op(first + n - 1, ops);
    }
    void emit_jmp(int32_t l) { emit(BC_OP_jmp).m_label = l; }

    /* the slot of `a`; an irrelevant argument becomes a temporary holding `box(0)` */
    uint32_t arg_slot(arg const & a) {
        if (arg_is_irrelevant(a)) {
            uint32_t t = temp();
            emit(BC_OP_movi, {t, 1});
            return t;
        }
        return slot(arg_var_id(a));
    }
    /* the parallel move `dsts[i] := srcs[i]` followed by `op` (`jmp_movN`, `tailcall_movN`) */
    bc_instr * emit_move_op(bc_op op, bc_slots const & dsts, array_ref<arg> const & args) {
        if (args.size() > 8) return nullptr;
        std::vector<std::pair<uint32_t, uint32_t>> mv;
        for (size_t i = 0; i < args.size(); i++) {
            uint32_t src = arg_slot(args[i]);
            if (src != dsts[i]) mv.push_back({dsts[i], src});
        }
        if (mv.empty()) return nullptr;
        bc_instr & in = emit_n(op, mv.size());
        for (size_t i = 0; i < mv.size(); i++) {
            in.m_ops[BC_OPND_X0 + i] = mv[i].first;
            in.m_ops[BC_OPND_X0 + 8 + i] = mv[i].second;
        }
        return &in;
    }

    void emit_const(uint32_t dst, u64 k) {
        if (k <= 0x7fffffffu) emit(BC_OP_movi, {dst, static_cast<uint32_t>(k)});
        else emit(BC_OP_movk, {dst}).m_k = k;
    }
    void emit_const_obj(uint32_t dst, object * o) {
        if (is_scalar(o)) return emit_const(dst, reinterpret_cast<u64>(o));
        bc_instr & i = emit(BC_OP_movk, {dst});
        i.m_k = reinterpret_cast<u64>(o);
    }

    /* `dsts[i] := args[i]` for all `i` at once */
    void parallel_move(bc_slots const & dsts, array_ref<arg> const & args) {
        bool conflict = false;
        for (size_t i = 0; i < args.size() && !conflict; i++)
            if (!arg_is_irrelevant(args[i])) {
                uint32_t s = slot(arg_var_id(args[i]));
                if (s != dsts[i] && std::find(dsts.begin(), dsts.end(), s) != dsts.end()) conflict = true;
            }
        if (!conflict) {
            for (size_t i = 0; i < args.size(); i++) {
                if (arg_is_irrelevant(args[i])) emit(BC_OP_movi, {dsts[i], 1});
                else if (slot(arg_var_id(args[i])) != dsts[i]) emit(BC_OP_mov, {dsts[i], slot(arg_var_id(args[i]))});
            }
            return;
        }
        uint32_t max_dst = 0;
        for (uint32_t d : dsts) max_dst = std::max(max_dst, d);
        bc_slots tmps;
        for (size_t i = 0; i < args.size(); i++) {
            uint32_t t = temp();
            while (t <= max_dst) t = temp();
            tmps.push_back(t);
            if (arg_is_irrelevant(args[i])) emit(BC_OP_movi, {tmps[i], 1});
            else emit(BC_OP_mov, {tmps[i], slot(arg_var_id(args[i]))});
        }
        for (size_t i = 0; i < args.size(); i++) emit(BC_OP_mov, {dsts[i], tmps[i]});
    }

    bc_site & new_site(name const & fn, b_obj_arg mod) {
        if (m_st.m_replay) {
            if (m_st.m_next_site >= m_st.m_sites.size() || m_st.m_sites[m_st.m_next_site].m_fn != fn) bc_check_fail("site");
            return m_st.m_sites[m_st.m_next_site++];
        }
        m_st.m_sites.emplace_back();
        bc_site & s = m_st.m_sites.back();
        s.m_fn = fn;
        s.m_mod = object_ref(mod, true);
        return s;
    }
    bc_instr & emit_helper(uint32_t dst, u64 (*h)(u64, u64 *), bc_site & s, bc_op op = BC_OP_helper) {
        bc_instr & i = emit(op, {dst});
        i.m_f = reinterpret_cast<void *>(h);
        i.m_k = reinterpret_cast<u64>(&s);
        return i;
    }

public:
    bc_fn * get_fn(decl const & d) {
        auto it = m_st.m_fns.find(d.raw());
        if (it != m_st.m_fns.end()) return it->second;
        if (g_bc_num_fns >= BC_MAX_FNS) throw exception("too many bytecode functions");
        bc_fn * f = new bc_fn(g_bc_num_fns, d, m_interp.m_env, m_interp.m_opts);
        g_bc_fn_table[g_bc_num_fns++] = f;
        f->m_num_params = decl_params(d).size(); // `bc_cstub_m` reads it before the first call
        m_st.m_fns[d.raw()] = f;
        // linked on its first call, see `link`
        bc_write_op(f->m_rt->link, BC_OP_link);
        __atomic_store_n(&f->m_rt->code, f->m_rt->link, __ATOMIC_RELEASE);
        return f;
    }

private:
    /* the C name of a standard `extern` entry for the C backend */
    optional<std::string> extern_c_name(decl const & d) {
        object * ext = cnstr_get(d.raw(), 3);
        object * entries = ext;
        if (!is_scalar(ext) && cnstr_tag(ext) == 0) entries = cnstr_get(ext, 0);
        for (object * l = entries; !is_scalar(l); l = cnstr_get(l, 1)) {
            object * e = cnstr_get(l, 0);
            if (is_scalar(e)) continue; // `opaque`
            name backend(cnstr_get(e, 0), true);
            if (backend != name("c") && backend != name("all")) continue;
            if (cnstr_tag(e) == 2) return optional<std::string>(string_to_std(cnstr_get(e, 1)));
            return optional<std::string>();
        }
        return optional<std::string>();
    }

    static unsigned ncall_variant(type t) {
        switch (t) {
        case type::UInt8: return BC_OP_ncall0_u8 - BC_OP_ncall0_u64;
        case type::UInt16: return BC_OP_ncall0_u16 - BC_OP_ncall0_u64;
        case type::UInt32: return BC_OP_ncall0_u32 - BC_OP_ncall0_u64;
        default: return 0;
        }
    }

    /* `dst := f(args)` for a native function `f` with integer-class parameters */
    bool try_ncall(uint32_t dst, void * f, type ret, bc_slots const & args) {
        if (args.size() > BC_MAX_NCALL_ARGS) return false;
        static_assert(BC_OP_ncall1_u64 - BC_OP_ncall0_u64 == 4 && BC_OP_ncall12_u8 - BC_OP_ncall0_u64 == 4 * BC_MAX_NCALL_ARGS + 3,
                      "`ncall<n>_<t>` ops are ordered by `n`, then by `t`");
        bc_instr & i = emit_op(BC_OP_ncall0_u64 + 4 * args.size() + ncall_variant(ret), {dst});
        for (size_t k = 0; k < args.size(); k++) i.m_ops[BC_OPND_X0 + k] = args[k];
        i.m_f = f;
        return true;
    }

    void emit_slow_call(uint32_t dst, name const & fn, b_obj_arg mod, array_ref<arg> const & args) {
        bc_site & s = new_site(fn, mod);
        for (arg const & a : args)
            s.m_args.push_back(arg_is_irrelevant(a) ? UINT32_MAX : slot(arg_var_id(a)));
        emit_helper(dst, bc_helpers::call, s);
    }

    /* the op of an `extern` function, and the address of its C function or of the unboxed version
       of a compiled function */
    bc_native_target const & native_target(interpreter::symbol_cache_entry const & sym, name const & fn) {
        auto it = m_st.m_native_targets.find(sym.m_decl.raw());
        if (it != m_st.m_native_targets.end()) return it->second;
        bc_native_target t;
        t.m_decl = sym.m_decl;
        if (decl_tag(sym.m_decl) == decl_kind::Extern) {
            if (optional<std::string> cname = extern_c_name(sym.m_decl)) {
                t.m_cname = true;
                t.m_ext_op = m_st.op("ext_" + *cname);
                if (t.m_ext_op < 0) t.m_addr = lookup_symbol_in_cur_exe(cname->c_str());
            }
        } else if (sym.m_native.m_addr) {
            std::string sym_name = get_symbol_stem(m_interp.m_env, sym.m_mod, fn).data();
            if (optional<name> n = get_export_name_for(m_interp.m_env, sym.m_mod, fn)) sym_name = n->get_string().data();
            t.m_addr = lookup_symbol_in_cur_exe(sym_name.c_str());
        }
        return m_st.m_native_targets.emplace(sym.m_decl.raw(), std::move(t)).first->second;
    }

    void lower_call(uint32_t dst, name const & fn, b_obj_arg mod, array_ref<arg> const & args) {
        auto const & sym = m_interp.lookup_symbol(fn, mod);
        decl const & d = sym.m_decl;
        array_ref<param> const & ps = decl_params(d);
        if (ps.size() != args.size()) unsupported("arity mismatch");
        if (decl_tag(d) == decl_kind::Extern) {
            bc_native_target const & t = native_target(sym, fn);
            if (t.m_cname) {
                bc_slots xs;
                bool int_class = type_is_int_class(decl_type(d));
                size_t nx = 0;
                for (size_t i = 0; i < ps.size(); i++) {
                    type t = param_type(ps[i]);
                    if (t == type::Irrelevant || t == type::Void) continue;
                    if (!type_is_int_class(t)) int_class = false;
                    nx++;
                }
                int o = t.m_ext_op;
                if (o >= 0 || (int_class && t.m_addr && nx <= BC_MAX_NCALL_ARGS))
                    for (size_t i = 0; i < ps.size(); i++) {
                        type t = param_type(ps[i]);
                        if (t != type::Irrelevant && t != type::Void) xs.push_back(arg_slot(args[i]));
                    }
                if (o >= 0) {
                    bc_instr & i = emit_op(o, {dst});
                    for (size_t k = 0; k < xs.size(); k++) i.m_ops[BC_OPND_X0 + k] = xs[k];
                    return;
                }
                if (int_class && t.m_addr && nx <= BC_MAX_NCALL_ARGS && try_ncall(dst, t.m_addr, decl_type(d), xs)) return;
            }
            if (sym.m_native.m_prim != prim_kind::none) unsupported("primitive without op");
            emit_slow_call(dst, fn, mod, args);
            return;
        }
        if (sym.m_native.m_addr) {
            // a compiled function: call its unboxed version
            bool int_class = type_is_int_class(decl_type(d));
            for (size_t i = 0; i < ps.size(); i++)
                if (!type_is_int_class(param_type(ps[i]))) int_class = false;
            if (int_class) {
                size_t nx = 0;
                for (size_t i = 0; i < ps.size(); i++) if (param_type(ps[i]) != type::Void) nx++;
                void * p = native_target(sym, fn).m_addr;
                if (p && nx <= BC_MAX_NCALL_ARGS) {
                    bc_slots xs;
                    for (size_t i = 0; i < ps.size(); i++)
                        if (param_type(ps[i]) != type::Void) xs.push_back(arg_slot(args[i]));
                    if (try_ncall(dst, p, decl_type(d), xs)) return;
                }
            }
            emit_slow_call(dst, fn, mod, args);
            return;
        }
        // an interpreted function: lower it as well
        bc_fn * g = get_fn(d);
        if (args.size() >= 1 && args.size() <= BC_MAX_CALL_ARGS) {
            bc_slots xs;
            for (arg const & a : args) xs.push_back(arg_slot(a));
            bc_instr & i = emit_n(BC_OP_pcall1, args.size(), {dst, BC_CALLEE_SLOT});
            for (size_t k = 0; k < xs.size(); k++) i.m_ops[BC_OPND_X0 + k] = xs[k];
            i.m_callee = g;
            return;
        }
        for (size_t i = 0; i < args.size(); i++) {
            uint32_t to = BC_CALLEE_SLOT | (i * 8);
            if (arg_is_irrelevant(args[i])) emit(BC_OP_movi, {to, 1});
            else emit(BC_OP_mov, {to, slot(arg_var_id(args[i]))});
        }
        bc_instr & i = emit(BC_OP_call, {dst, BC_CALLEE_SLOT});
        i.m_callee = g;
    }

    /* a closure of a native function or a bytecode function, allocated inline */
    bool lower_pap(uint32_t dst, name const & fn, b_obj_arg mod, array_ref<arg> const & args) {
        auto const & sym = m_interp.lookup_symbol(fn, mod);
        decl const & d = sym.m_decl;
        unsigned arity = decl_params(d).size();
        size_t extra = 0;
        if (sym.m_native.m_addr) {
            bc_instr & ac = emit(BC_OP_alloc_closure, {dst, arity, static_cast<uint32_t>(args.size())});
            ac.m_k = reinterpret_cast<u64>(sym.m_native.m_addr);
        } else {
            if (!closure_ok(d)) return false;
            bc_fn * g = get_fn(d);
            unsigned fixed = BC_CLOSURE_FIXED;
            bc_instr & ac = emit(BC_OP_alloc_closure, {dst, arity + fixed, static_cast<uint32_t>(args.size() + fixed)});
            ac.m_k = reinterpret_cast<u64>(bc_cstub(arity + fixed));
            uint32_t t = temp();
            bc_instr & bx = emit(BC_OP_movk, {t});
            bx.m_k = reinterpret_cast<u64>(box(g->m_index));
            emit(BC_OP_store64, {dst, closure_field(0), t});
            emit(BC_OP_set_ctx, {dst});
            extra = fixed;
        }
        for (size_t k = 0; k < args.size(); k++)
            emit(BC_OP_store64, {dst, closure_field(k + extra), arg_slot(args[k])});
        return true;
    }
public:
    /* whether a closure of `d` can enter the bytecode of `d`, see `bc_cstub` */
    static bool closure_ok(decl const & d) {
        if (decl_tag(d) != decl_kind::Fun) return false;
        for (param const & p : decl_params(d))
            if (type_is_scalar(param_type(p))) return false;
        return true;
    }
private:
    static uint32_t closure_field(size_t i) { return offsetof(lean_closure_object, m_objs) + 8 * i; }

    void lower_load(uint32_t dst, type ty, name const & fn, b_obj_arg mod) {
        bc_site & s = new_site(fn, mod);
        s.m_type = ty;
        if (!m_st.m_replay) s.m_const_idx = g_bc_num_consts++;
        emit_helper(dst, bc_helpers::load, s, BC_OP_ldconst).m_ops[1] = s.m_const_idx;
    }

    void emit_ctor_fields(uint32_t dst, array_ref<arg> const & args) {
        for (size_t i = 0; i < args.size(); i++)
            emit(BC_OP_store64, {dst, static_cast<uint32_t>(8 + 8 * i), arg_slot(args[i])});
    }
    void emit_alloc_ctor(uint32_t dst, ctor_info const & c) {
        size_t tag = ctor_info_tag(c).get_small_value();
        size_t size = ctor_info_size(c).get_small_value();
        size_t usize = ctor_info_usize(c).get_small_value();
        size_t ssize = ctor_info_ssize(c).get_small_value();
        emit(BC_OP_alloc_ctor, {dst, static_cast<uint32_t>(tag), static_cast<uint32_t>(size), static_cast<uint32_t>(usize * 8 + ssize)});
    }

    bc_op load_op(type t) {
        switch (t) {
        case type::Float: case type::UInt64: case type::USize: return BC_OP_load64;
        case type::Float32: case type::UInt32: return BC_OP_load32;
        case type::UInt16: return BC_OP_load16;
        case type::UInt8: return BC_OP_load8;
        default: unsupported("sproj type");
        }
    }
    bc_op store_op(type t) {
        switch (t) {
        case type::Float: case type::UInt64: case type::USize: return BC_OP_store64;
        case type::Float32: case type::UInt32: return BC_OP_store32;
        case type::UInt16: return BC_OP_store16;
        case type::UInt8: return BC_OP_store8;
        default: unsupported("sset type");
        }
    }

    void lower_expr(uint32_t dst, type ty, expr const & e) {
        if (ty == type::Struct || ty == type::Union) unsupported("struct/union value");
        switch (expr_tag(e)) {
        case expr_kind::Ctor: {
            ctor_info const & c = expr_ctor_info(e);
            if (ctor_info_size(c).get_small_value() == 0 && ctor_info_usize(c).get_small_value() == 0 &&
                ctor_info_ssize(c).get_small_value() == 0) {
                emit_const(dst, reinterpret_cast<u64>(box(ctor_info_tag(c).get_small_value())));
            } else if (size_t n = expr_ctor_args(e).size(); n >= 1 && n <= 8 && n == ctor_info_size(c).get_small_value()) {
                bc_slots xs;
                for (arg const & a : expr_ctor_args(e)) xs.push_back(arg_slot(a));
                uint32_t ssz = ctor_info_usize(c).get_small_value() * 8 + ctor_info_ssize(c).get_small_value();
                bc_instr & in = emit_n(BC_OP_ctor1, n, {dst, static_cast<uint32_t>(ctor_info_tag(c).get_small_value()), ssz});
                for (size_t k = 0; k < n; k++) in.m_ops[BC_OPND_X0 + k] = xs[k];
            } else {
                emit_alloc_ctor(dst, c);
                emit_ctor_fields(dst, expr_ctor_args(e));
            }
            return;
        }
        case expr_kind::Reset:
            emit(BC_OP_reset, {dst, slot(expr_reset_obj(e)), static_cast<uint32_t>(expr_reset_num_objs(e).get_small_value())});
            return;
        case expr_kind::Reuse: {
            uint32_t x = slot(expr_reuse_obj(e));
            ctor_info const & c = expr_reuse_ctor(e);
            if (size_t n = expr_reuse_args(e).size(); n >= 1 && n <= 8 && n == ctor_info_size(c).get_small_value()) {
                bc_slots xs;
                for (arg const & a : expr_reuse_args(e)) xs.push_back(arg_slot(a));
                uint32_t ssz = ctor_info_usize(c).get_small_value() * 8 + ctor_info_ssize(c).get_small_value();
                uint32_t tc = ctor_info_tag(c).get_small_value() | (expr_reuse_update_header(e) ? 0x100 : 0);
                bc_instr & in = emit_n(BC_OP_reuse1, n, {dst, x, tc, ssz});
                for (size_t k = 0; k < n; k++) in.m_ops[BC_OPND_X0 + k] = xs[k];
                return;
            }
            int32_t l_alloc = new_label(), l_done = new_label();
            emit(BC_OP_br_scalar, {x}).m_label = l_alloc;
            if (expr_reuse_update_header(e)) emit(BC_OP_set_tag, {x, static_cast<uint32_t>(ctor_info_tag(c).get_small_value())});
            emit(BC_OP_mov, {dst, x});
            emit_jmp(l_done);
            place(l_alloc);
            emit_alloc_ctor(dst, c);
            place(l_done);
            emit_ctor_fields(dst, expr_reuse_args(e));
            return;
        }
        case expr_kind::Proj: {
            uint32_t x = slot(expr_proj_obj(e)), off = 8 + 8 * expr_proj_idx(e).get_small_value();
            emit(BC_OP_load64, {dst, x, off});
            return;
        }
        case expr_kind::UProj:
            emit(BC_OP_load64, {dst, slot(expr_uproj_obj(e)), static_cast<uint32_t>(8 + 8 * expr_uproj_idx(e).get_small_value())});
            return;
        case expr_kind::SProj: {
            size_t off = 8 + 8 * expr_sproj_idx(e).get_small_value() + expr_sproj_offset(e).get_small_value();
            emit(load_op(ty), {dst, slot(expr_sproj_obj(e)), static_cast<uint32_t>(off)});
            return;
        }
        case expr_kind::FAp:
            if (expr_fap_args(e).size()) lower_call(dst, expr_fap_fun(e), expr_app_mod(e), expr_fap_args(e));
            else lower_load(dst, ty, expr_fap_fun(e), expr_app_mod(e));
            return;
        case expr_kind::PAp: {
            if (lower_pap(dst, expr_pap_fun(e), expr_app_mod(e), expr_pap_args(e))) return;
            bc_site & s = new_site(expr_pap_fun(e), expr_app_mod(e));
            for (arg const & a : expr_pap_args(e))
                s.m_args.push_back(arg_is_irrelevant(a) ? UINT32_MAX : slot(arg_var_id(a)));
            emit_helper(dst, bc_helpers::pap, s);
            return;
        }
        case expr_kind::Ap: {
            array_ref<arg> const & args = expr_ap_args(e);
            uint32_t f = slot(expr_ap_fun(e));
            size_t n = args.size();
            if (n <= 4) {
                if (n == 0) unsupported("application without arguments");
                uint32_t xs[4];
                for (size_t k = 0; k < n; k++) xs[k] = arg_slot(args[k]);
                bc_instr & i = emit_n(BC_OP_papply_1, n, {dst, f});
                for (size_t k = 0; k < n; k++) i.m_ops[BC_OPND_X0 + k] = xs[k];
            } else {
                bc_slots ts;
                for (size_t k = 0; k < n; k++) ts.push_back(temp());
                for (size_t k = 0; k < n; k++) {
                    if (arg_is_irrelevant(args[k])) emit(BC_OP_movi, {ts[k], 1});
                    else emit(BC_OP_mov, {ts[k], slot(arg_var_id(args[k]))});
                }
                emit(BC_OP_apply_n, {dst, f, static_cast<uint32_t>(n), ts[0]});
            }
            return;
        }
        case expr_kind::Box: {
            uint32_t x = slot(expr_box_obj(e));
            switch (expr_box_type(e)) {
            case type::UInt8: case type::UInt16: case type::UInt32: emit(BC_OP_box, {dst, x}); return;
            case type::UInt64: emit(BC_OP_ext_lean_box_uint64, {dst, 0, 0, 0, 0, x}); return;
            case type::USize: emit(BC_OP_ext_lean_box_usize, {dst, 0, 0, 0, 0, x}); return;
            case type::Float: emit(BC_OP_box_float, {dst, x}); return;
            case type::Float32: emit(BC_OP_box_float32, {dst, x}); return;
            case type::Struct: case type::Union: unsupported("box struct");
            default: if (dst != x) emit(BC_OP_mov, {dst, x}); return;
            }
        }
        case expr_kind::Unbox: {
            uint32_t x = slot(expr_unbox_obj(e));
            switch (ty) {
            case type::UInt8: case type::UInt16: case type::UInt32: emit(BC_OP_unbox, {dst, x}); return;
            case type::UInt64: emit(BC_OP_ext_lean_unbox_uint64, {dst, 0, 0, 0, 0, x}); return;
            case type::USize: emit(BC_OP_ext_lean_unbox_usize, {dst, 0, 0, 0, 0, x}); return;
            case type::Float: emit(BC_OP_unbox_float, {dst, x}); return;
            case type::Float32: emit(BC_OP_unbox_float32, {dst, x}); return;
            default: unsupported("unbox type");
            }
        }
        case expr_kind::Lit: {
            lit_val const & l = expr_lit_val(e);
            switch (lit_val_tag(l)) {
            case lit_val_kind::Num: {
                nat const & n = lit_val_num(l);
                switch (ty) {
                case type::Float: { double d = lean_float_of_nat(n.raw()); u64 k; memcpy(&k, &d, 8); emit_const(dst, k); return; }
                case type::Float32: { float f = lean_float32_of_nat(n.raw()); uint32_t k; memcpy(&k, &f, 4); emit_const(dst, k); return; }
                case type::UInt8: case type::UInt16: case type::UInt32: case type::USize:
                    emit_const(dst, lean_usize_of_nat(n.raw())); return;
                case type::UInt64: emit_const(dst, lean_uint64_of_nat(n.raw())); return;
                case type::Object: case type::Tagged: case type::TObject:
                    emit_const_obj(dst, n.raw());
                    if (!is_scalar(n.raw())) emit(BC_OP_inc_ref, {dst});
                    return;
                default: unsupported("literal type");
                }
            }
            case lit_val_kind::Str:
                emit_const_obj(dst, lit_val_str(l).raw());
                emit(BC_OP_inc_ref, {dst});
                return;
            case lit_val_kind::ByteArray:
                emit_const_obj(dst, lit_val_byte_array(l).raw());
                emit(BC_OP_inc_ref, {dst});
                return;
            }
            unsupported("literal");
        }
        case expr_kind::IsShared: emit(BC_OP_is_shared, {dst, slot(expr_is_shared_obj(e))}); return;
        case expr_kind::IsTaggedPtr: emit(BC_OP_is_tagged_ptr, {dst, slot(expr_is_tagged_ptr_obj(e))}); return;
        }
        unsupported("expression");
    }

    /* the bytecode function of a tail call target, if it is interpreted */
    bc_fn * tail_callee(name const & fn, b_obj_arg mod, size_t nargs) {
        auto const & sym = m_interp.lookup_symbol(fn, mod);
        if (decl_tag(sym.m_decl) == decl_kind::Extern || sym.m_native.m_addr) return nullptr;
        if (decl_params(sym.m_decl).size() != nargs) return nullptr;
        return get_fn(sym.m_decl);
    }

    void lower_body(fn_body const & b0) {
        std::reference_wrapper<fn_body const> b(b0);
        while (true) {
            m_cur_temps = 0;
            switch (fn_body_tag(b)) {
            case fn_body_kind::VDecl: {
                expr const & e = fn_body_vdecl_expr(b);
                fn_body const & cont = fn_body_vdecl_cont(b);
                if (expr_tag(e) == expr_kind::FAp && expr_fap_args(e).size() &&
                    fn_body_tag(cont) == fn_body_kind::Ret && !arg_is_irrelevant(fn_body_ret_arg(cont)) &&
                    arg_var_id(fn_body_ret_arg(cont)) == fn_body_vdecl_var(b)) {
                    array_ref<arg> const & args = expr_fap_args(e);
                    bc_slots dsts;
                    for (size_t i = 0; i < args.size(); i++) dsts.push_back(i * 8);
                    if (expr_fap_fun(e) == m_fn->m_name) {
                        if (bc_instr * in = emit_move_op(BC_OP_jmp_mov1, dsts, args)) { in->m_label = m_entry_label; return; }
                        parallel_move(dsts, args);
                        emit_jmp(m_entry_label);
                        return;
                    }
                    if (bc_fn * g = tail_callee(expr_fap_fun(e), expr_app_mod(e), args.size())) {
                        if (bc_instr * in = emit_move_op(BC_OP_tailcall_mov1, dsts, args)) { in->m_callee = g; return; }
                        parallel_move(dsts, args);
                        emit(BC_OP_tailcall).m_callee = g;
                        return;
                    }
                }
                if (expr_tag(e) == expr_kind::Proj && fn_body_tag(cont) == fn_body_kind::Inc &&
                    fn_body_inc_var(cont) == fn_body_vdecl_var(b) && fn_body_inc_val(cont).get_small_value() == 1) {
                    emit(BC_OP_proj_inc, {slot(fn_body_vdecl_var(b)), slot(expr_proj_obj(e)), static_cast<uint32_t>(8 + 8 * expr_proj_idx(e).get_small_value())});
                    b = fn_body_inc_cont(cont);
                    break;
                }
                lower_expr(slot(fn_body_vdecl_var(b)), fn_body_vdecl_type(b), e);
                b = cont;
                break;
            }
            case fn_body_kind::JDecl: {
                int32_t l = new_label();
                size_t j = fn_body_jdecl_id(b).get_small_value();
                if (j >= m_jps.size()) m_jps.resize(j + 1, {-1, nullptr});
                m_jps[j] = {l, &b.get()};
                lower_body(fn_body_jdecl_cont(b));
                place(l);
                b = fn_body_jdecl_body(b);
                break;
            }
            case fn_body_kind::Set:
                emit(BC_OP_store64, {slot(fn_body_set_var(b)), static_cast<uint32_t>(8 + 8 * fn_body_set_idx(b).get_small_value()),
                                 arg_slot(fn_body_set_arg(b))});
                b = fn_body_set_cont(b);
                break;
            case fn_body_kind::SetTag:
                emit(BC_OP_set_tag, {slot(fn_body_set_tag_var(b)), static_cast<uint32_t>(fn_body_set_tag_cidx(b).get_small_value())});
                b = fn_body_set_tag_cont(b);
                break;
            case fn_body_kind::USet:
                emit(BC_OP_store64, {slot(fn_body_uset_target(b)), static_cast<uint32_t>(8 + 8 * fn_body_uset_idx(b).get_small_value()),
                                 slot(fn_body_uset_source(b))});
                b = fn_body_uset_cont(b);
                break;
            case fn_body_kind::SSet: {
                size_t off = 8 + 8 * fn_body_sset_idx(b).get_small_value() + fn_body_sset_offset(b).get_small_value();
                emit(store_op(fn_body_sset_type(b)), {slot(fn_body_sset_target(b)), static_cast<uint32_t>(off), slot(fn_body_sset_source(b))});
                b = fn_body_sset_cont(b);
                break;
            }
            case fn_body_kind::Inc: {
                // `inc x n c persistent`: field 2 is `c`, the scalar check
                uint32_t x = slot(fn_body_inc_var(b));
                size_t n = fn_body_inc_val(b).get_small_value();
                bool checked = get_bool_field(b.get().raw(), 3);
                if (n == 1) emit(checked ? BC_OP_inc : BC_OP_inc_ref, {x});
                else if (n > 1) emit(checked ? BC_OP_inc_n : BC_OP_inc_ref_n, {x, static_cast<uint32_t>(n)});
                b = fn_body_inc_cont(b);
                break;
            }
            case fn_body_kind::Dec: {
                uint32_t x = slot(fn_body_dec_var(b));
                size_t n = fn_body_dec_val(b).get_small_value();
                bool checked = get_bool_field(b.get().raw(), 3);
                for (size_t i = 0; i < n; i++) emit(checked ? BC_OP_dec : BC_OP_dec_ref, {x});
                b = fn_body_dec_cont(b);
                break;
            }
            case fn_body_kind::Del:
                emit(BC_OP_del, {slot(fn_body_del_var(b))});
                b = fn_body_del_cont(b);
                break;
            case fn_body_kind::Case: {
                array_ref<alt_core> const & alts = fn_body_case_alts(b);
                uint32_t x = slot(fn_body_case_var(b));
                bool scalar = type_is_scalar(fn_body_case_var_type(b));
                if (alts.size() == 0) { emit(BC_OP_unreachable); return; }
                // test all alternatives but the last one, which is the fallthrough
                size_t last = alts.size() - 1;
                for (size_t i = 0; i < alts.size(); i++)
                    if (alt_core_tag(alts[i]) == alt_core_kind::Default) { last = i; break; }
                std::vector<int32_t> labels;
                for (size_t i = 0; i < last; i++) {
                    labels.push_back(new_label());
                    uint32_t tag = ctor_info_tag(alt_core_ctor_info(alts[i])).get_small_value();
                    emit(scalar ? BC_OP_br_eq : BC_OP_br_tag_eq, {x, tag}).m_label = labels[i];
                }
                fn_body const & last_body = alt_core_tag(alts[last]) == alt_core_kind::Default
                    ? alt_core_default_cont(alts[last]) : alt_core_ctor_cont(alts[last]);
                lower_body(last_body);
                for (size_t i = 0; i < last; i++) {
                    place(labels[i]);
                    lower_body(alt_core_ctor_cont(alts[i]));
                }
                return;
            }
            case fn_body_kind::Ret: {
                arg const & a = fn_body_ret_arg(b);
                if (arg_is_irrelevant(a)) emit(BC_OP_reti, {1});
                else emit(BC_OP_ret, {slot(arg_var_id(a))});
                return;
            }
            case fn_body_kind::Jmp: {
                size_t j = fn_body_jmp_jp(b).get_small_value();
                if (j >= m_jps.size() || !m_jps[j].second) unsupported("unknown join point");
                bc_slots dsts;
                for (param const & p : fn_body_jdecl_params(*m_jps[j].second)) dsts.push_back(slot(param_var(p)));
                if (bc_instr * in = emit_move_op(BC_OP_jmp_mov1, dsts, fn_body_jmp_args(b))) { in->m_label = m_jps[j].first; return; }
                parallel_move(dsts, fn_body_jmp_args(b));
                emit_jmp(m_jps[j].first);
                return;
            }
            case fn_body_kind::Unreachable:
                emit(BC_OP_unreachable);
                return;
            }
        }
    }

    void lower_fn(bc_fn * f) {
        m_fn = f;
        m_jps.clear();
        m_max_temps = m_cur_temps = 0;
        decl const & d = f->m_decl;
        array_ref<param> const & ps = decl_params(d);
        f->m_num_params = ps.size();
        try {
            if (decl_tag(d) != decl_kind::Fun) unsupported("not a function");
            for (size_t i = 0; i < ps.size(); i++) {
                if (param_var(ps[i]).get_small_value() != i + 1) unsupported("parameter numbering");
                (void)param_type(ps[i]);
            }
            m_num_vars = decl_max_var(d).get_small_value();
            // the stacks are checked in `bc_interp_enter` and `pcallN`
            m_entry_label = new_label();
            place(m_entry_label);
            lower_body(decl_fun_body(d));
            // the frame ends with the return record of `pcallN`
            f->m_frame_bytes = (m_num_vars + m_max_temps) * 8 + BC_RECORD;
            if (f->m_frame_bytes > BC_MAX_FRAME) unsupported("frame size");
        } catch (bc_unsupported &) {
            to_interp_thunk(f);
        } catch (exception &) {
            to_interp_thunk(f);
        }
    }

    /* the code of a function that the lowering does not support: it calls the tree interpreter */
    void to_interp_thunk(bc_fn * f) {
        f->m_supported = false;
        m_code.clear();
        m_label_pos.clear();
        m_num_vars = std::max<unsigned>(f->m_num_params, 1);
        bc_site & s = new_site(f->m_name, box(0));
        s.m_callee = f;
        emit_helper(0, bc_helpers::interp, s);
        emit(BC_OP_ret, {0});
        f->m_frame_bytes = m_num_vars * 8;
    }

    /* -----------------------------------------------------------------------------------------
       Encoding */
    uint32_t resolve(bc_fn * f, uint32_t v) {
        return (v & BC_CALLEE_SLOT) ? f->m_frame_bytes + (v & ~BC_CALLEE_SLOT) : v;
    }

    static uint32_t operand_mask(uint16_t op) { return bc_op_masks[op]; }

    /* the bytecode of `f`: per instruction the op, then one word per operand of the op */
    void encode(bc_fn * f) {
        size_t n = m_code.size();
        std::vector<int32_t> word_of(n + 1, -1);
        std::vector<bool> fall(n, false);
        // a jump to the next instruction disappears
        for (size_t i = n; i-- > 0;) {
            bc_instr const & in = m_code[i];
            if (in.m_op != BC_OP_jmp) continue;
            size_t to = m_label_pos[in.m_label];
            bool ft = to > i;
            for (size_t k = i + 1; ft && k < to; k++) ft = fall[k];
            fall[i] = ft;
        }
        size_t w = 0;
        for (size_t i = 0; i < n; i++) {
            word_of[i] = w;
            if (!fall[i]) w += BC_OPW + __builtin_popcount(operand_mask(m_code[i].m_op));
        }
        word_of[n] = w;
        f->m_bc.resize(w);
        uint32_t * out = f->m_bc.data();
        for (size_t i = 0; i < n; i++) {
            if (fall[i]) continue;
            bc_instr & in = m_code[i];
            in.m_ops[BC_OPND_E] = f->m_frame_bytes;
            uint32_t mask = operand_mask(in.m_op);
            bc_write_op(out, in.m_op);
            out += BC_OPW;
            for (uint32_t m = mask; m; m &= m - 1) {
                unsigned h = __builtin_ctz(m);
                uint32_t v;
                if (h < BC_NUM_OPERANDS) v = resolve(f, in.m_ops[h]);
                else if (h == BC_OPND_K) { v = f->m_consts.size(); f->m_consts.push_back(in.m_k); }
                else if (h == BC_OPND_F) { v = f->m_consts.size(); f->m_consts.push_back(reinterpret_cast<u64>(in.m_f)); }
                else if (h == BC_OPND_FN) v = in.m_callee->m_index;
                else if (h == BC_OPND_TARGET) v = static_cast<uint32_t>(word_of[m_label_pos[in.m_label]] - word_of[i]);
                else lean_unreachable();
                *out++ = v;
            }
        }
        bc_publish_bc(f);
    }

    void lower_lean(bc_fn * f) {
        flet<bc_lowering *> set(m_st.m_lowering, this);
        object_ref c(lean_bc_lower(f->m_index, f->m_decl.to_obj_arg()));
        object * ws = cnstr_get(c.raw(), 0), * ks = cnstr_get(c.raw(), 1);
        f->m_bc.resize(lean_array_size(ws));
        for (size_t i = 0; i < f->m_bc.size(); i++) f->m_bc[i] = lean_unbox_uint32(lean_array_get_core(ws, i));
        f->m_consts.resize(lean_array_size(ks));
        for (size_t i = 0; i < f->m_consts.size(); i++) f->m_consts[i] = lean_unbox_uint64(lean_array_get_core(ks, i));
        f->m_frame_bytes = cnstr_get_uint32(c.raw(), 2 * sizeof(void *));
        f->m_supported = cnstr_get_uint8(c.raw(), 2 * sizeof(void *) + 4);
    }

    /* lowers `f` again with `lean_bc_lower` and compares the results */
    void check_lean(bc_fn * f, size_t first_site) {
        static std::atomic<size_t> num{0}, unsup{0};
        std::vector<uint32_t> bc; std::vector<u64> ks;
        bc.swap(f->m_bc); ks.swap(f->m_consts);
        uint32_t fb = f->m_frame_bytes; bool sup = f->m_supported;
        m_st.m_replay = true; m_st.m_next_site = first_site;
        // the sites of an abandoned lowering stay behind
        lower_lean(f);
        m_st.m_replay = false;
        if (bc != f->m_bc || ks != f->m_consts || fb != f->m_frame_bytes || sup != f->m_supported) {
            std::cerr << "MISMATCH " << f->m_name << " cpp " << bc.size() << " words " << ks.size() << " consts frame " << fb << " " << sup
                      << " lean " << f->m_bc.size() << " " << f->m_consts.size() << " " << f->m_frame_bytes << " " << f->m_supported << "\n";
            for (size_t i = 0; i < std::max(bc.size(), f->m_bc.size()); i++)
                std::cerr << i << ": " << (i < bc.size() ? (int64_t)bc[i] : -1) << " " << (i < f->m_bc.size() ? (int64_t)f->m_bc[i] : -1)
                          << (i < bc.size() && i < f->m_bc.size() && bc[i] == f->m_bc[i] ? "" : " <<<") << "\n";
            bc_check_fail("bytecode");
        }
        num++; if (!sup) unsup++;
        static bool const reg = [] { atexit([] { if (char const * p = getenv("LEAN_BC_LOWER_STAT")) if (FILE * o = fopen(p, "a")) { fprintf(o, "%zu %zu\n", num.load(), unsup.load()); fclose(o); } }); return true; }();
        (void)reg;
        bc.swap(f->m_bc); ks.swap(f->m_consts); // published
        bc_publish_bc(f);
    }

public:
    bc_lowering(interpreter & i, bc_state & st): m_interp(i), m_st(st) {}

    /* `Lean.IR.BytecodeLower.Symbol`, or `none` */
    object * symbol(name const & fn, b_obj_arg mod) {
        try {
            auto const & sym = m_interp.lookup_symbol(fn, mod);
            bool is_extern = decl_tag(sym.m_decl) == decl_kind::Extern;
            void * addr = nullptr; uint32_t ext = 0;
            if (is_extern || sym.m_native.m_addr) {
                bc_native_target const & t = native_target(sym, fn);
                addr = t.m_addr;
                if (t.m_ext_op >= 0) ext = bc_ext_op_info(t.m_ext_op);
            }
            object * r = lean_alloc_ctor(0, 1, 2 * sizeof(size_t) + 5);
            cnstr_set(r, 0, sym.m_decl.to_obj_arg());
            lean_ctor_set_usize(r, 1, reinterpret_cast<size_t>(sym.m_native.m_addr));
            lean_ctor_set_usize(r, 2, reinterpret_cast<size_t>(addr));
            lean_ctor_set_uint32(r, 3 * sizeof(void *), ext);
            lean_ctor_set_uint8(r, 3 * sizeof(void *) + 4, sym.m_native.m_prim != prim_kind::none);
            object * o = lean_alloc_ctor(1, 1, 0); cnstr_set(o, 0, r); return o;
        } catch (exception &) {
            return box(0);
        }
    }
    uint32_t fn_index(decl const & d) { return g_bc_num_fns >= BC_MAX_FNS ? UINT32_MAX : get_fn(d)->m_index; }
    bc_site & site(name const & fn, b_obj_arg mod) { return new_site(fn, mod); }
    bool replay() const { return m_st.m_replay; }

    /* the bytecode of `f` */
    void link(bc_fn * f) {
        if (f->m_linked) return;
        // heartbeats count the allocations of the program, and the allocations of lowering depend on when it runs
        scope_restore_num_heartbeats keep;
        static int const mode = [] { char const * e = getenv("LEAN_BC_LOWER"); return e ? atoi(e) : 1; }(); // 0: C++, 1: Lean, 2: both
        if (mode == 1) { lower_lean(f); bc_publish_bc(f); return; }
        m_code.swap(m_st.m_code_buf);
        m_label_pos.swap(m_st.m_label_buf);
        size_t first_site = m_st.m_sites.size();
        lower_fn(f);
        encode(f);
        if (mode == 2) check_lean(f, first_site);
        m_code.clear();
        m_label_pos.clear();
        m_code.swap(m_st.m_code_buf);
        m_label_pos.swap(m_st.m_label_buf);
    }
};

/* The functions that `Lean.IR.BytecodeLower` calls. They run in `bc_lowering::lower_lean`. */
extern "C" object * lean_bc_symbol(b_obj_arg fn, b_obj_arg mod) { return g_bc->m_lowering->symbol(TO_REF(name, fn), mod); }
extern "C" uint32_t lean_bc_fn_index(b_obj_arg d) { return g_bc->m_lowering->fn_index(TO_REF(decl, d)); }
extern "C" uint64_t lean_bc_site(b_obj_arg fn, b_obj_arg mod, b_obj_arg args) {
    bc_site & s = g_bc->m_lowering->site(TO_REF(name, fn), mod);
    if (!g_bc->m_replay) for (size_t i = 0; i < lean_array_size(args); i++) s.m_args.push_back(lean_unbox_uint32(lean_array_get_core(args, i)));
    else {
        if (s.m_args.size() != lean_array_size(args)) bc_check_fail("site arguments");
        for (size_t i = 0; i < lean_array_size(args); i++) if (s.m_args[i] != lean_unbox_uint32(lean_array_get_core(args, i))) bc_check_fail("site argument");
    }
    return reinterpret_cast<uint64_t>(&s);
}
extern "C" uint64_t lean_bc_const_site(b_obj_arg fn, b_obj_arg mod, b_obj_arg ty) {
    bc_site & s = g_bc->m_lowering->site(TO_REF(name, fn), mod);
    if (g_bc->m_replay) { if (s.m_type != to_type(ty)) bc_check_fail("site type"); }
    else { s.m_type = to_type(ty); s.m_const_idx = g_bc_num_consts++; }
    return reinterpret_cast<uint64_t>(&s);
}
extern "C" uint32_t lean_bc_const_index(uint64_t site) { return reinterpret_cast<bc_site *>(site)->m_const_idx; }
extern "C" uint64_t lean_bc_interp_site(uint32_t idx) {
    bc_fn * f = g_bc_fn_table[idx];
    if (g_bc->m_replay) g_bc->m_next_site = g_bc->m_sites.size() - 1; // skips the sites of the abandoned lowering
    bc_site & s = g_bc->m_lowering->site(f->m_name, box(0));
    s.m_callee = f;
    return reinterpret_cast<uint64_t>(&s);
}
extern "C" uint32_t lean_bc_ext_op(b_obj_arg f) {
    std::string n = std::string("ext_") + string_cstr(f);
    for (unsigned i = BC_OP_FIRST_EXT; i < BC_OP_COUNT; i++) if (n == bc_op_names[i]) return bc_ext_op_info(i);
    return 0;
}
extern "C" uint64_t lean_bc_cstub_addr(uint32_t arity) { return reinterpret_cast<uint64_t>(bc_cstub(arity)); }
extern "C" uint64_t lean_bc_helper_addr(uint8_t h) {
    u64 (*const fs[])(u64, u64 *) = { bc_helpers::call, bc_helpers::load, bc_helpers::pap, bc_helpers::interp };
    return reinterpret_cast<uint64_t>(fs[h]);
}

/* the bytecode function of `d`, linked; `nullptr` if `d` stays with the tree interpreter */
bc_fn * bc_get(interpreter & interp, decl const & d) {
    if (!g_bc_stack) {
        try { bc_stack(); } catch (exception &) { return nullptr; } // the tree interpreter needs no value stack
    }
    std::lock_guard<std::recursive_mutex> lock(g_bc->m_mutex);
    bc_lowering c(interp, *g_bc);
    bc_fn * f = c.get_fn(d);
    c.link(f);
    return f->m_supported ? f : nullptr;
}

object * bc_mk_closure(interpreter & interp, decl const & d, unsigned n, object ** args) {
    if (!bc_lowering::closure_ok(d)) return nullptr;
    bc_fn * f;
    {
        std::lock_guard<std::recursive_mutex> lock(g_bc->m_mutex);
        if (g_bc_num_fns >= BC_MAX_FNS) return nullptr;
        f = bc_lowering(interp, *g_bc).get_fn(d);
    }
    if (f->m_linked && !f->m_supported) return nullptr;
    unsigned fixed = BC_CLOSURE_FIXED;
    unsigned arity = decl_params(d).size() + fixed;
    object * cls = alloc_closure(bc_cstub(arity), arity, n + fixed);
    closure_set(cls, 0, box(f->m_index));
    bc_helpers::set_closure_ctx(interp, cls);
    for (unsigned i = 0; i < n; i++) closure_set(cls, i + fixed, args[i]);
    return cls;
}

/* the first call of the function of `rt` on the frame `fp`, see the `link` op: it links the function
   and enters its code, or runs the call in the tree interpreter if the current interpreter has another
   context than the one that created the function */
extern "C" u64 bc_link_call(bc_rt * rt, u64 * fp) {
    bc_fn * f = g_bc_fn_table[rt - bc_rt_table];
    interpreter * cur = g_interpreter;
    if (cur && bc_helpers::same_context(*cur, f)) {
        {
            std::lock_guard<std::recursive_mutex> lock(g_bc->m_mutex);
            bc_lowering c(*cur, *g_bc);
            c.link(f);
        }
        return bc_run(f, fp);
    }
    size_t n = f->m_num_params;
    value * vals = static_cast<value *>(LEAN_ALLOCA(n * sizeof(value) + 1));
    for (size_t i = 0; i < n; i++) vals[i] = value(fp[i]);
    bc_stack()[0] = reinterpret_cast<u64>(fp); // the arguments are copied, so nested frames can start at `fp`
    // bytecode runs in the context of an interpreter, see `bc_call_closure`
    lean_assert(cur);
    return bc_helpers::call_decl(*cur, f, vals);
}

/* ---------------------------------------------------------------------------------------------
   Helpers */
static inline bc_site & to_site(u64 s) { return *reinterpret_cast<bc_site *>(s); }
static inline value site_arg(bc_site const & s, u64 * fp, size_t i) {
    return s.m_args[i] == UINT32_MAX ? value(box(0)) : value(*reinterpret_cast<u64 *>(reinterpret_cast<char *>(fp) + s.m_args[i]));
}

u64 bc_helpers::call(u64 site, u64 * fp) {
    bc_site & s = to_site(site);
    size_t n = s.m_args.size();
    value * vals = static_cast<value *>(LEAN_ALLOCA(n * sizeof(value)));
    for (size_t i = 0; i < n; i++) vals[i] = site_arg(s, fp, i);
    return g_interpreter->call_values(s.m_fn, s.m_mod.raw(), vals, n).m_num;
}

u64 bc_helpers::call_decl(interpreter & i, bc_fn * f, value const * vals) {
    return i.call_decl_values(f->m_decl, vals, f->m_num_params).m_num;
}

u64 bc_helpers::interp(u64 site, u64 * fp) {
    bc_site & s = to_site(site);
    bc_fn * f = s.m_callee;
    value * vals = static_cast<value *>(LEAN_ALLOCA(f->m_num_params * sizeof(value) + 1));
    for (size_t i = 0; i < f->m_num_params; i++) vals[i] = value(fp[i]);
    return g_interpreter->call_decl_values(f->m_decl, vals, f->m_num_params).m_num;
}

void bc_helpers::sync_consts(interpreter & i, u64 * hdr) {
    hdr[4] = reinterpret_cast<u64>(i.m_env.raw());
    hdr[5] = reinterpret_cast<u64>(i.m_opts.raw());
    size_t n = g_bc_num_consts.load(std::memory_order_relaxed);
    if (i.m_bc_num_consts < n) {
        size_t m = std::max<size_t>(64, i.m_bc_num_consts);
        while (m < n) m *= 2;
        std::unique_ptr<uint64[]> t(new uint64[2 * m]());
        if (i.m_bc_consts) memcpy(t.get(), i.m_bc_consts, 2 * i.m_bc_num_consts * sizeof(uint64));
        i.m_bc_consts = t.get();
        i.m_bc_num_consts = m;
        i.m_bc_const_tables.push_back(std::move(t));
    }
    hdr[1] = reinterpret_cast<u64>(i.m_bc_consts);
    hdr[3] = i.m_bc_num_consts;
}

u64 bc_helpers::load(u64 site, u64 *) {
    bc_site & s = to_site(site);
    interpreter & i = *g_interpreter;
    value v = i.load(s.m_fn, s.m_mod.raw(), s.m_type);
    u64 * hdr = bc_stack();
    sync_consts(i, hdr);
    i.m_bc_consts[2 * s.m_const_idx] = 1;
    i.m_bc_consts[2 * s.m_const_idx + 1] = v.m_num;
    return v.m_num;
}

u64 bc_helpers::pap(u64 site, u64 * fp) {
    bc_site & s = to_site(site);
    size_t n = s.m_args.size();
    object ** args = static_cast<object **>(LEAN_ALLOCA(n * sizeof(object *) + 1));
    for (size_t i = 0; i < n; i++) args[i] = site_arg(s, fp, i).m_obj;
    return reinterpret_cast<u64>(g_interpreter->mk_pap(s.m_fn, s.m_mod.raw(), n, args));
}

object * bc_helpers::call_closure(bc_fn * f, elab_environment const & env, options const & opts, object * const * args, size_t n) {
    interpreter * cur = g_interpreter;
    if (cur && is_eqp(cur->m_env, env) && is_eqp(cur->m_opts, opts)) return bc_call_closure_core(f, args, n);
    return interpreter::with_interpreter<object *>(env, opts, f->m_name, [&](interpreter &) {
        return bc_call_closure_core(f, args, n);
    });
}

void bc_helpers::set_closure_ctx(interpreter & i, object * cls) {
    closure_set(cls, 1, i.m_env.to_obj_arg());
    closure_set(cls, 2, i.m_opts.to_obj_arg());
}

bool bc_helpers::same_context(interpreter & i, bc_fn * f) {
    return is_eqp(i.m_env, f->m_env) && is_eqp(i.m_opts, f->m_opts);
}
