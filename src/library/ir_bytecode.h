/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A bytecode interpreter for λRC IR.

A declaration becomes bytecode at its first call: `Lean.IR.BytecodeLower.lower` translates its IR
body, and the loop `Lean.IR.BytecodeLoop.run` runs the bytecode. This file holds the parts that these
two Lean modules call: the table of bytecode functions and their linking, the value stacks, the
closures of bytecode functions, and the call sites of the helpers.

Bytecode functions take a pointer `fp` to their frame on a separate value stack. A bytecode function
calls another one directly: the caller writes the arguments right after its own frame, which
becomes the frame of the callee. Calls of native functions pass unboxed arguments in registers.
C++ helpers evaluate constants and calls that cannot pass their arguments in registers.

This file is part of `ir_interpreter.cpp`.
*/

extern "C" [[noreturn]] void bc_stack_overflow() { throw stack_space_exception("interpreter"); }

typedef uint64_t u64;

/* The value stack of each thread is a reservation of `bc_stack_mask + 1` bytes aligned to its size; its
   last `BC_STACK_GUARD` bytes are inaccessible. Bytecode throws a stack space exception when a frame
   would start in the last `BC_STACK_HEADROOM` bytes, or when the native stack pointer is below the
   limit in word 2 of the header. */
static constexpr u64 BC_STACK_MIN_SIZE = 64ull << 20;
static constexpr u64 BC_STACK_MAX_SIZE = 64ull << 30;
static constexpr u64 BC_STACK_HEADROOM = 16ull << 20;
static constexpr u64 BC_STACK_GUARD = 1ull << 20;
/* The size of all value stacks minus 1. The size is the largest power of two that is at most the thread
   stack size at the creation of the first value stack, within the bounds above. */
extern "C" { u64 bc_stack_mask; }
static void bc_init_stack_size() {
    static bool const init = [] {
        u64 max = std::min<u64>(lthread::get_thread_stack_size(), BC_STACK_MAX_SIZE), size = BC_STACK_MIN_SIZE;
        while (2 * size <= max) size *= 2;
        bc_stack_mask = size - 1;
        return true;
    }();
    (void) init;
}
#ifdef LEAN_WINDOWS
static constexpr u64 BC_STACK_CHUNK = 1ull << 16;
#endif
/* The return record of a bytecode call, in the last `BC_RECORD` bytes of the caller's frame, right
   below the callee's frame: the caller's `fp` and `kp`, the address of the next instruction and the
   address of the result slot. */
static constexpr u64 BC_RECORD = 32;

/* The runtime record of a bytecode function: its bytecode and constant pool. Until its first call,
   `code` is `link`, the bytecode of one `link` instruction. `consts` is written before `code`, so a
   reader that loads `code` first with acquire order sees the matching `consts`. */
struct bc_rt { const uint32_t * code; const u64 * consts; uint32_t link; };
#define BC_RT_CODE(rt) __atomic_load_n(&(rt)->code, __ATOMIC_ACQUIRE)
#define BC_RT_CONSTS(rt) __atomic_load_n(&(rt)->consts, __ATOMIC_ACQUIRE)
extern "C" { bc_rt * bc_rt_table; }

/* checks that `Lean.IR.BytecodeLoop` has the same constants */
extern "C" uint8_t lean_bc_layout_matches(u64 stack_headroom, u64 stack_guard, u64 record,
                                          u64 rt_size, u64 rt_consts, u64 rt_link);
/* the op number of `link` */
extern "C" uint32_t lean_bc_link_op(lean_object *);
/* a call from C, see `Lean.IR.BytecodeLoop.Raw.enterFromC` */
extern "C" size_t lean_bc_enter(size_t fp, size_t ip, size_t kp);

static inline u64 * bc_header(u64 * fp) { return reinterpret_cast<u64 *>(reinterpret_cast<uintptr_t>(fp) & ~bc_stack_mask); }

/* ---------------------------------------------------------------------------------------------
   Value stacks: the first word of a stack holds its first free slot. */
LEAN_THREAD_PTR(u64, g_bc_stack);

#ifdef LEAN_WINDOWS
/* Windows charges a process for its committed memory, so the first access to a chunk of a value stack
   commits the chunk. */
static LONG WINAPI bc_commit_chunk(EXCEPTION_POINTERS * info) {
    EXCEPTION_RECORD * r = info->ExceptionRecord;
    if (r->ExceptionCode != EXCEPTION_ACCESS_VIOLATION || !g_bc_stack) return EXCEPTION_CONTINUE_SEARCH;
    u64 addr = r->ExceptionInformation[1];
    if (addr - reinterpret_cast<u64>(g_bc_stack) > bc_stack_mask - BC_STACK_GUARD ||
        !VirtualAlloc(reinterpret_cast<void *>(addr & ~(BC_STACK_CHUNK - 1)), BC_STACK_CHUNK, MEM_COMMIT, PAGE_READWRITE))
        return EXCEPTION_CONTINUE_SEARCH;
    return EXCEPTION_CONTINUE_EXECUTION;
}
[[noreturn]] static void bc_throw_stack_error(char const * step) {
    DWORD error = GetLastError();
    throw exception(sstream() << "cannot " << step << " the value stack of the interpreter, Windows error " << error);
}
static void * bc_reserve_stack() {
    u64 const size = bc_stack_mask + 1;
    static void * const handler = AddVectoredExceptionHandler(1, bc_commit_chunk);
    if (!handler) bc_throw_stack_error("handle page faults of");
    void * p = VirtualAlloc(nullptr, 2 * size, MEM_RESERVE, PAGE_NOACCESS);
    if (!p) bc_throw_stack_error("reserve");
    // the reservation stays larger than the stack: Windows can only release it as a whole
    void * s = reinterpret_cast<void *>((reinterpret_cast<u64>(p) + size - 1) & ~(size - 1));
    if (!VirtualAlloc(s, BC_STACK_CHUNK, MEM_COMMIT, PAGE_READWRITE)) bc_throw_stack_error("commit");
    return s;
}
static void bc_release_stack(void * s) {
    MEMORY_BASIC_INFORMATION info;
    if (VirtualQuery(s, &info, sizeof(info))) VirtualFree(info.AllocationBase, 0, MEM_RELEASE);
}
#else
static void * bc_reserve_stack() {
    u64 const size = bc_stack_mask + 1;
    void * p = mmap(nullptr, 2 * size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) return nullptr;
    char * lo = static_cast<char *>(p);
    char * base = reinterpret_cast<char *>((reinterpret_cast<u64>(p) + size - 1) & ~(size - 1));
    // keep only the aligned reservation: address space can be limited (`ulimit -v`)
    if (base > lo) munmap(lo, base - lo);
    if (lo + size > base) munmap(base + size, lo + size - base);
    if (mprotect(base, size - BC_STACK_GUARD, PROT_READ | PROT_WRITE) != 0) {
        munmap(base, size);
        return nullptr;
    }
    return base;
}
static void bc_release_stack(void * s) { munmap(s, bc_stack_mask + 1); }
#endif

static u64 * bc_stack() {
    if (u64 * s = g_bc_stack) return s;
    bc_init_stack_size();
    u64 * s = static_cast<u64 *>(bc_reserve_stack());
    if (!s) throw exception("cannot allocate the value stack of the interpreter");
#if defined(__has_feature)
#if __has_feature(address_sanitizer)
    __lsan_register_root_region(s, bc_stack_mask + 1 - BC_STACK_GUARD);
#endif
#endif
    s[0] = reinterpret_cast<u64>(s + 8);
    s[2] = get_stack_threshold();
    g_bc_stack = s;
    register_thread_finalizer([](void * s) {
#if defined(__has_feature)
#if __has_feature(address_sanitizer)
        __lsan_unregister_root_region(s, bc_stack_mask + 1 - BC_STACK_GUARD);
#endif
#endif
        g_bc_stack = nullptr;
        bc_release_stack(s);
    }, s);
    return s;
}

struct bc_fn {
    unsigned m_index;
    decl     m_decl;
    bc_rt *  m_rt;
    bool     m_linked = false;  // has bytecode; else `m_rt->code` is the `link` placeholder
    unsigned m_num_params = 0;
    std::vector<uint32_t> m_bc;       // bytecode
    std::vector<u64> m_consts;        // constant pool of the bytecode (`K`, `F`)
    bc_fn(unsigned idx, decl const & d): m_index(idx), m_decl(d), m_rt(&bc_rt_table[idx]) {}
};

/* bytecode functions by index: the first fixed argument of a bytecode closure is the boxed index */
static constexpr size_t BC_MAX_FNS = 1u << 22;
static bc_fn ** g_bc_fn_table = nullptr;
static size_t g_bc_num_fns = 0;
static inline u64 bc_run(bc_fn * f, u64 * fp) {
    bc_rt const * rt = f->m_rt;
    uint32_t const * c = BC_RT_CODE(rt);
    return lean_bc_enter(reinterpret_cast<size_t>(fp), reinterpret_cast<size_t>(c), reinterpret_cast<size_t>(BC_RT_CONSTS(rt)));
}

static object * bc_call_closure_core(bc_fn * f, object * const * args, size_t n);
struct bc_helpers {
    static u64 call(u64 site, u64 * fp);
    static u64 load(u64 site, u64 * fp);
    static void sync_consts(interpreter & i, u64 * hdr);
    static u64 eval_load(b_obj_arg fn, b_obj_arg mod, b_obj_arg ty) { return g_interpreter->load(TO_REF(name, fn), mod, to_type(ty)).m_num; }
    static u64 eval_call(b_obj_arg fn, b_obj_arg mod, u64 args, size_t n) { return g_interpreter->call_values(TO_REF(name, fn), mod, reinterpret_cast<value const *>(args), n).m_num; }
    static u64 eval_pap(b_obj_arg fn, b_obj_arg mod, u64 args, size_t n) { return reinterpret_cast<u64>(g_interpreter->mk_pap(TO_REF(name, fn), mod, n, reinterpret_cast<object **>(args))); }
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

/* the C function of a closure of a bytecode function by arity (the index included), see `Lean.IR.BytecodeLoop.Raw.papplyRt` */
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
    uint32_t m_const_idx = 0; // index of a constant site in the constant tables
};

/* the cached `Lean.IR.BytecodeLower.Symbol` of a declaration; it keeps the key of the cache entry alive */
struct bc_symbol {
    void * m_boxed_addr;
    object_ref m_symbol;
};

class bc_lowering;

/* ---------------------------------------------------------------------------------------------
   Global state */
struct bc_state {
    std::recursive_mutex m_mutex;
    std::unordered_map<lean_object *, bc_fn *> m_fns; // keyed by `decl`
    std::unordered_map<lean_object *, bc_symbol> m_symbols; // keyed by `decl`
    /* the output of `lean_bc_lower`: the first `m_num_words` elements of `m_words`, and `m_consts` */
    std::vector<uint32_t> m_words;
    size_t m_num_words;
    std::vector<u64> m_consts;
    std::deque<bc_site> m_sites;
    /* the keys of `m_fns` and `m_symbols` that can lie in a region that is freed, see `forget_region` */
    std::set<lean_object *> m_freeable;
    bc_lowering * m_lowering = nullptr; // runs `lean_bc_lower`
    uint32_t m_link_op;
    bc_state() {
        if (sizeof(void *) != 8) throw exception("the interpreter needs a 64-bit platform");
        static_assert(offsetof(bc_rt, code) == 0, "`bc_rt` layout");
        if (!lean_bc_layout_matches(BC_STACK_HEADROOM, BC_STACK_GUARD, BC_RECORD, sizeof(bc_rt),
                                    offsetof(bc_rt, consts), offsetof(bc_rt, link)))
            lean_internal_panic("the constants of `Lean.IR.BytecodeLoop` differ from `ir_bytecode.h`");
        m_link_op = lean_bc_link_op(box(0));
        g_bc_fn_table = new bc_fn *[BC_MAX_FNS];
        bc_rt_table = static_cast<bc_rt *>(calloc(BC_MAX_FNS, sizeof(bc_rt)));
    }
};
static bc_state * g_bc = nullptr; // set by the first call of `bc_init`
static void bc_init() {
    static bool const init = [] { __atomic_store_n(&g_bc, new bc_state(), __ATOMIC_RELEASE); return true; }();
    (void) init;
}

/* see `Lean.IR.BytecodeLower` */
extern "C" uint8_t lean_bc_lower(obj_arg d);
extern "C" object * lean_bc_mk_symbol(obj_arg d, size_t boxed_addr, size_t addr);
extern "C" object * lean_bc_extern_c_name(obj_arg d);
extern "C" uint8_t lean_bc_can_eval(b_obj_arg b);
extern "C" uint64_t lean_bc_eval_const(uint64_t fp, uint64_t top, b_obj_arg b);

/* ---------------------------------------------------------------------------------------------
   Lowering of IR to bytecode */
class bc_lowering {
    interpreter & m_interp;
    bc_state & m_st;

    /* the address of the C function of an `extern` declaration or of the unboxed version of a compiled
       function */
    void * native_addr(interpreter::symbol_cache_entry const & sym, name const & fn) {
        if (decl_tag(sym.m_decl) == decl_kind::Extern) {
            object_ref cname(lean_bc_extern_c_name(sym.m_decl.to_obj_arg()));
            return is_scalar(cname.raw()) ? nullptr : lookup_symbol_in_cur_exe(string_cstr(cnstr_get(cname.raw(), 0)));
        }
        // a function without a boxed version has only one address
        if (!sym.m_native.m_boxed) return sym.m_native.m_addr;
        std::string sym_name = get_symbol_stem(m_interp.m_env, sym.m_mod, fn).data();
        if (optional<name> n = get_export_name_for(m_interp.m_env, sym.m_mod, fn)) sym_name = n->get_string().data();
        return lookup_symbol_in_cur_exe(sym_name.c_str());
    }

    void add_key(decl const & d) {
        if (!m_interp.m_caches->m_can_retain) m_st.m_freeable.insert(d.raw());
    }

public:
    bc_lowering(interpreter & i, bc_state & st): m_interp(i), m_st(st) {}

    bc_fn * get_fn(decl const & d) {
        auto it = m_st.m_fns.find(d.raw());
        if (it != m_st.m_fns.end()) return it->second;
        if (g_bc_num_fns >= BC_MAX_FNS) throw exception("too many bytecode functions");
        bc_fn * f = new bc_fn(g_bc_num_fns, d);
        g_bc_fn_table[g_bc_num_fns++] = f;
        f->m_num_params = decl_params(d).size(); // `bc_cstub_m` reads it before the first call
        m_st.m_fns[d.raw()] = f;
        add_key(d);
        // linked on its first call, see `link`
        f->m_rt->link = m_st.m_link_op;
        __atomic_store_n(&f->m_rt->code, &f->m_rt->link, __ATOMIC_RELEASE);
        return f;
    }

    /* `Lean.IR.BytecodeLower.Symbol`, or `none` */
    object * symbol(name const & fn, b_obj_arg mod) {
        try {
            auto const & sym = m_interp.lookup_symbol(fn, mod);
            void * boxed = sym.m_native.m_addr;
            auto it = m_st.m_symbols.find(sym.m_decl.raw());
            if (it == m_st.m_symbols.end() || it->second.m_boxed_addr != boxed) {
                object_ref s(lean_bc_mk_symbol(sym.m_decl.to_obj_arg(), reinterpret_cast<size_t>(boxed), reinterpret_cast<size_t>(native_addr(sym, fn))));
                it = m_st.m_symbols.insert_or_assign(sym.m_decl.raw(), bc_symbol{boxed, s}).first;
                add_key(sym.m_decl);
            }
            return it->second.m_symbol.to_obj_arg();
        } catch (exception &) {
            return box(0);
        }
    }
    uint32_t fn_index(decl const & d) { return get_fn(d)->m_index; }
    /* a call-site record of a helper call */
    bc_site & site(name const & fn, b_obj_arg mod) {
        m_st.m_sites.emplace_back();
        bc_site & s = m_st.m_sites.back();
        s.m_fn = fn;
        s.m_mod = object_ref(mod, true);
        return s;
    }

    /* the bytecode of `f` */
    void link(bc_fn * f) {
        if (f->m_linked) return;
        // heartbeats count the allocations of the program, and the allocations of lowering depend on when it runs
        scope_restore_num_heartbeats keep;
        flet<bc_lowering *> set(m_st.m_lowering, this);
        m_st.m_num_words = 0;
        m_st.m_consts.clear();
        if (!lean_bc_lower(f->m_decl.to_obj_arg())) {
            decl_fun_body(f->m_decl); // throws if there is no body
            throw exception(sstream() << "(interpreter) cannot run '" << decl_fun_id(f->m_decl) << "', its IR is not supported or it has too many variables");
        }
        f->m_bc.assign(m_st.m_words.begin(), m_st.m_words.begin() + m_st.m_num_words);
        f->m_consts = m_st.m_consts;
        bc_publish_bc(f);
    }
};

/* The functions that `Lean.IR.BytecodeLower` calls. They run in `bc_lowering::link`. */
__attribute__((noinline)) static void bc_grow_words() { g_bc->m_words.resize(2 * g_bc->m_words.size() + 1024); }
extern "C" object * lean_bc_word(uint32_t w) {
    if (LEAN_UNLIKELY(g_bc->m_num_words == g_bc->m_words.size())) bc_grow_words();
    g_bc->m_words[g_bc->m_num_words++] = w;
    return box(0);
}
extern "C" object * lean_bc_const(uint64_t v) {
    lean_bc_word(g_bc->m_consts.size());
    g_bc->m_consts.push_back(v);
    return box(0);
}
extern "C" uint32_t lean_bc_num_words() { return g_bc->m_num_words; }
extern "C" uint32_t lean_bc_word_at(uint32_t i) { return g_bc->m_words[i]; }
extern "C" object * lean_bc_patch(uint32_t i, uint32_t w) { g_bc->m_words[i] = w; return box(0); }
extern "C" object * lean_bc_shrink(uint32_t n) { g_bc->m_num_words = n; return box(0); }
extern "C" object * lean_bc_symbol(b_obj_arg fn, b_obj_arg mod) { return g_bc->m_lowering->symbol(TO_REF(name, fn), mod); }
extern "C" uint32_t lean_bc_fn_index(b_obj_arg d) { return g_bc->m_lowering->fn_index(TO_REF(decl, d)); }
extern "C" uint64_t lean_bc_site(b_obj_arg fn, b_obj_arg mod, b_obj_arg args) {
    bc_site & s = g_bc->m_lowering->site(TO_REF(name, fn), mod);
    for (size_t i = 0; i < lean_array_size(args); i++) s.m_args.push_back(lean_unbox_uint32(lean_array_get_core(args, i)));
    return reinterpret_cast<uint64_t>(&s);
}
extern "C" uint64_t lean_bc_const_site(b_obj_arg fn, b_obj_arg mod, b_obj_arg ty) {
    bc_site & s = g_bc->m_lowering->site(TO_REF(name, fn), mod);
    s.m_type = to_type(ty);
    s.m_const_idx = g_bc_num_consts++;
    return reinterpret_cast<uint64_t>(&s);
}
extern "C" uint32_t lean_bc_const_index(uint64_t site) { return reinterpret_cast<bc_site *>(site)->m_const_idx; }
extern "C" uint64_t lean_bc_cstub_addr(uint32_t arity) { return reinterpret_cast<uint64_t>(bc_cstub(arity)); }
extern "C" uint64_t lean_bc_helper_addr(uint8_t h) {
    u64 (*const fs[])(u64, u64 *) = { bc_helpers::call, bc_helpers::load };
    return reinterpret_cast<uint64_t>(fs[h]);
}

value bc_call(interpreter & interp, decl const & d, value const * args) {
    bc_init();
    bc_fn * f;
    {
        std::lock_guard<std::recursive_mutex> lock(g_bc->m_mutex);
        bc_lowering c(interp, *g_bc);
        f = c.get_fn(d);
        c.link(f);
    }
    bc_entry_scope scope;
    u64 * fp = scope.fp();
    for (size_t i = 0; i < f->m_num_params; i++) fp[i] = args[i].m_num;
    return value(bc_run(f, fp));
}

void forget_region(char const * begin, char const * end) {
    bc_state * st = __atomic_load_n(&g_bc, __ATOMIC_ACQUIRE);
    if (!st) return;
    std::lock_guard<std::recursive_mutex> lock(st->m_mutex);
    auto lo = st->m_freeable.lower_bound(reinterpret_cast<lean_object *>(const_cast<char *>(begin)));
    auto hi = st->m_freeable.lower_bound(reinterpret_cast<lean_object *>(const_cast<char *>(end)));
    for (auto it = lo; it != hi; ++it) {
        auto f = st->m_fns.find(*it);
        if (f != st->m_fns.end()) {
            g_bc_fn_table[f->second->m_index] = nullptr;
            delete f->second;
            st->m_fns.erase(f);
        }
        st->m_symbols.erase(*it);
    }
    st->m_freeable.erase(lo, hi);
}

/* see `Lean.IR.BytecodeConst` */
bool bc_eval_const(decl const & d, value & r) {
    object * b = decl_fun_body(d).raw();
    if (!lean_bc_can_eval(b)) return false;
    u64 * s = bc_stack();
    u64 fp = s[0], top = fp + 8 * decl_max_var(d).get_small_value();
    if ((top & bc_stack_mask) > bc_stack_mask - BC_STACK_HEADROOM) bc_stack_overflow();
    flet<u64> frame(s[0], top); // calls overwrite their arguments at `top` only after they have read them
    r = value(lean_bc_eval_const(fp, top, b));
    return true;
}
extern "C" uint64_t lean_bc_eval_load(uint64_t, b_obj_arg fn, b_obj_arg mod, b_obj_arg ty) { return bc_helpers::eval_load(fn, mod, ty); }
extern "C" uint64_t lean_bc_eval_call(b_obj_arg fn, b_obj_arg mod, uint64_t args, uint64_t n) { return bc_helpers::eval_call(fn, mod, args, n); }
extern "C" uint64_t lean_bc_eval_pap(b_obj_arg fn, b_obj_arg mod, uint64_t args, uint64_t n) { return bc_helpers::eval_pap(fn, mod, args, n); }

object * bc_mk_closure(interpreter & interp, decl const & d, unsigned n, object ** args) {
    bc_init();
    bc_fn * f;
    {
        std::lock_guard<std::recursive_mutex> lock(g_bc->m_mutex);
        f = bc_lowering(interp, *g_bc).get_fn(d);
    }
    unsigned fixed = BC_CLOSURE_FIXED;
    unsigned arity = decl_params(d).size() + fixed;
    object * cls = alloc_closure(bc_cstub(arity), arity, n + fixed);
    closure_set(cls, 0, box(f->m_index));
    bc_helpers::set_closure_ctx(interp, cls);
    for (unsigned i = 0; i < n; i++) closure_set(cls, i + fixed, args[i]);
    return cls;
}

/* the first call of the function of `rt` on the frame `fp`, see the `link` op: it links the function
   and enters its code */
extern "C" u64 bc_link_call(bc_rt * rt, u64 * fp) {
    bc_fn * f = g_bc_fn_table[rt - bc_rt_table];
    {
        std::lock_guard<std::recursive_mutex> lock(g_bc->m_mutex);
        bc_lowering c(*g_interpreter, *g_bc);
        c.link(f);
    }
    return bc_run(f, fp);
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

object * bc_helpers::call_closure(bc_fn * f, elab_environment const & env, options const & opts, object * const * args, size_t n) {
    interpreter * cur = g_interpreter;
    if (cur && is_eqp(cur->m_env, env) && is_eqp(cur->m_opts, opts)) return bc_call_closure_core(f, args, n);
    return interpreter::with_interpreter<object *>(env, opts, decl_fun_id(f->m_decl), [&](interpreter &) {
        return bc_call_closure_core(f, args, n);
    });
}

void bc_helpers::set_closure_ctx(interpreter & i, object * cls) {
    closure_set(cls, 1, i.m_env.to_obj_arg());
    closure_set(cls, 2, i.m_opts.to_obj_arg());
}
