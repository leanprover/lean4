/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A bytecode interpreter for λRC IR.

A declaration becomes bytecode at its first call: `Lean.IR.BytecodeLower.lower` translates its IR
body, and the loop `Lean.IR.BytecodeLoop.run` runs the bytecode. This file holds the parts that these
two Lean modules call: the table of bytecode functions and their linking, the value stacks, the
closures of bytecode functions, the call sites of the helpers, and the ops `ext` and `papply_m`.

Bytecode functions take a pointer `fp` to their frame on a separate value stack. A bytecode function
calls another one directly: the caller writes the arguments right after its own frame, which
becomes the frame of the callee. Calls of native functions pass unboxed arguments in registers.
Everything else goes through C++ helpers that reuse the tree interpreter: partial applications,
nullary constants and calls that cannot pass their arguments in registers. The bytecode of a
declaration that the lowering does not support calls the tree interpreter. `LEAN_BYTECODE=0` turns
the bytecode interpreter off.

This file is part of `ir_interpreter.cpp`.
*/

extern "C" [[noreturn]] void bc_stack_overflow() { throw stack_space_exception("interpreter"); }

typedef uint64_t u64;

/* The value stack of each thread is a reservation of `BC_STACK_SIZE` bytes aligned to its size; its
   last `BC_STACK_GUARD` bytes are inaccessible. Bytecode throws a stack space exception when a frame
   would start beyond `BC_STACK_LIMIT`, or when the native stack pointer is below the limit in word 2
   of the header. */
static constexpr u64 BC_STACK_SIZE = 64ull << 20;
static constexpr u64 BC_STACK_LIMIT = BC_STACK_SIZE - (2ull << 20);
static constexpr u64 BC_STACK_GUARD = 1ull << 20;
/* The return record of a bytecode call, in the last `BC_RECORD` bytes of the caller's frame, right
   below the callee's frame: the caller's `fp` and `kp`, the address of the next instruction and the
   address of the result slot. */
static constexpr u64 BC_RECORD = 32;
/* the words of the op field of an instruction */
static constexpr unsigned BC_OPW = 2;

/* The runtime record of a bytecode function: its bytecode and constant pool. Until its first call,
   `code` is `link`, the bytecode of one `link` instruction. `consts` is written before `code`, so a
   reader that loads `code` first with acquire order sees the matching `consts`. */
struct bc_rt { const uint32_t * code; const u64 * consts; uint32_t link[BC_OPW]; };
#define BC_RT_CODE(rt) __atomic_load_n(&(rt)->code, __ATOMIC_ACQUIRE)
#define BC_RT_CONSTS(rt) __atomic_load_n(&(rt)->consts, __ATOMIC_ACQUIRE)
extern "C" { bc_rt * bc_rt_table; }

/* checks that `Lean.IR.BytecodeLoop` has the same constants */
extern "C" uint8_t lean_bc_layout_matches(u64 stack_size, u64 stack_limit, u64 stack_guard, u64 record, u64 op_words,
                                          u64 rt_size, u64 rt_consts, u64 rt_link);
/* the op number of `link` */
extern "C" uint32_t lean_bc_link_op(lean_object *);
/* runs bytecode from `ip` on until a `ret` from the frame `base` */
extern "C" size_t lean_bc_run(size_t fp, size_t ip, size_t kp, size_t base);

static inline u64 * bc_header(u64 * fp) { return reinterpret_cast<u64 *>(reinterpret_cast<uintptr_t>(fp) & ~(BC_STACK_SIZE - 1)); }
static inline u64 & bc_slot(u64 * fp, uint32_t off) { return *reinterpret_cast<u64 *>(reinterpret_cast<char *>(fp) + off); }

/* a call from C: checks both stacks, then runs the bytecode */
extern "C" size_t lean_bc_enter(size_t fp, size_t ip, size_t kp) {
    u64 const * hdr = bc_header(reinterpret_cast<u64 *>(fp));
    if (__builtin_expect((fp & (BC_STACK_SIZE - 1)) > BC_STACK_LIMIT || reinterpret_cast<uintptr_t>(__builtin_frame_address(0)) < hdr[2], 0))
        bc_stack_overflow();
    return lean_bc_run(fp, ip, kp, fp);
}

/* ---------------------------------------------------------------------------------------------
   The op `ext`: `fp[A] = f(fp[X0], ..)`, or `f(fp[X0], ..)` if `f` returns nothing, for the function
   `f` of `BC_EXT_FNS` whose index is word 1 of the op field. The operand `A` exists if `f` returns a
   value, and the end `E` of the frame follows if `f` can run Lean code (`BC_EXT_SYNC`). */
#define BC_EXT_SYNC(X) \
    X(lean_to_closure) X(lean_to_thunk) X(lean_to_task) X(lean_closure_fun) X(lean_closure_arity) \
    X(lean_closure_num_fixed) X(lean_closure_arg_cptr) X(lean_alloc_closure) X(lean_closure_get) \
    X(lean_closure_set) X(lean_closure_byte_size) X(lean_closure_data_byte_size) X(lean_mk_thunk) \
    X(lean_thunk_pure) X(lean_thunk_get) X(lean_thunk_get_own) X(lean_task_prio_of_nat) \
    X(lean_task_spawn) X(lean_task_bind) X(lean_task_map) X(lean_task_get_own) X(lean_io_mk_world) \
    X(lean_io_result_get_value) X(lean_io_result_get_error) X(lean_io_result_take_value) \
    X(lean_io_result_mk_ok) X(lean_io_result_mk_error)
template <auto F> constexpr bool bc_ext_sync = false;
#define BC_EXT_SYNC_SET(f) template <> constexpr bool bc_ext_sync<&f> = true;
BC_EXT_SYNC(BC_EXT_SYNC_SET)

#define BC_EXT_ENUM(f) BC_EXT_##f,
enum bc_ext_fn { BC_EXT_FNS(BC_EXT_ENUM) BC_EXT_COUNT };

template <class T> struct bc_fn_type;
template <class R, class... As> struct bc_fn_type<R (*)(As...)> {
    using ret = R;
    template <size_t I> using arg = std::tuple_element_t<I, std::tuple<As...>>;
    static constexpr unsigned arity = sizeof...(As);
};
template <class P> static inline __attribute__((always_inline)) P bc_from_u64(u64 v) {
    if constexpr (std::is_same_v<P, double>) { double d; memcpy(&d, &v, 8); return d; }
    else if constexpr (std::is_same_v<P, float>) { float f; uint32_t w = static_cast<uint32_t>(v); memcpy(&f, &w, 4); return f; }
    else if constexpr (std::is_pointer_v<P>) return reinterpret_cast<P>(static_cast<uintptr_t>(v));
    else return static_cast<P>(v);
}
template <class R> static inline __attribute__((always_inline)) u64 bc_to_u64(R r) {
    if constexpr (std::is_same_v<R, double>) { u64 v; memcpy(&v, &r, 8); return v; }
    else if constexpr (std::is_same_v<R, float>) { uint32_t w; memcpy(&w, &r, 4); return w; }
    else if constexpr (std::is_pointer_v<R>) return static_cast<u64>(reinterpret_cast<uintptr_t>(r));
    else if constexpr (std::is_same_v<R, bool>) return static_cast<u64>(r);
    else return static_cast<u64>(static_cast<std::make_unsigned_t<R>>(r));
}
/* see `Lean.IR.BytecodeLower.extOp` */
template <auto F> constexpr uint32_t bc_ext_info(unsigned i) {
    return i | 1u << 29 | uint32_t(bc_ext_sync<F>) << 30 | uint32_t(!std::is_void_v<typename bc_fn_type<decltype(F)>::ret>) << 31;
}
#define BC_EXT_INFO(f) bc_ext_info<&f>(BC_EXT_##f),
static constexpr uint32_t bc_ext_infos[] = { BC_EXT_FNS(BC_EXT_INFO) };
#define BC_EXT_NAME(f) #f,
static char const * const bc_ext_names[] = { BC_EXT_FNS(BC_EXT_NAME) };
/* the index of the function `f` of `BC_EXT_FNS`, or `-1` */
static int bc_ext_index(std::string const & f) {
    static std::unordered_map<std::string, unsigned> const * const idx = [] {
        auto * m = new std::unordered_map<std::string, unsigned>();
        for (unsigned i = 0; i < BC_EXT_COUNT; i++) (*m)[bc_ext_names[i]] = i;
        return m;
    }();
    auto it = idx->find(f);
    return it == idx->end() ? -1 : it->second;
}

/* runs the op `ext` of `F` at `ip` and returns the next instruction */
template <auto F> static inline __attribute__((always_inline)) uint32_t const * bc_ext_run(u64 * fp, uint32_t const * ip) {
    using T = bc_fn_type<decltype(F)>;
    using R = typename T::ret;
    constexpr unsigned res = !std::is_void_v<R>, sync = bc_ext_sync<F>;
    uint32_t const * o = ip + BC_OPW;
    if constexpr (sync) bc_header(fp)[0] = reinterpret_cast<u64>(reinterpret_cast<char *>(fp) + o[res]);
    auto call = [&]<size_t... I>(std::index_sequence<I...>) __attribute__((always_inline)) {
        return F(bc_from_u64<typename T::template arg<I>>(bc_slot(fp, o[res + sync + I]))...);
    };
    constexpr auto args = std::make_index_sequence<T::arity>();
    if constexpr (std::is_void_v<R>) call(args);
    else bc_slot(fp, o[0]) = bc_to_u64<R>(call(args));
    return o + res + sync + T::arity;
}
extern "C" size_t lean_bc_ext(size_t fp, size_t ip) {
    u64 * f = reinterpret_cast<u64 *>(fp);
    uint32_t const * i = reinterpret_cast<uint32_t const *>(ip);
    switch (i[1]) {
#define BC_EXT_CASE(fn) case BC_EXT_##fn: return reinterpret_cast<size_t>(bc_ext_run<&fn>(f, i));
    BC_EXT_FNS(BC_EXT_CASE)
    default: lean_internal_panic_unreachable();
    }
}

/* ---------------------------------------------------------------------------------------------
   The op `papply_m A B E X0 ..`: the application of the closure `f = fp[B]` to the `m` arguments
   `fp[Xi]`. It enters the bytecode of the function of `f` like `pcallN` if `f` is a closure of a
   bytecode function for the environment and options of the current interpreter (words 4 and 5 of
   the value stack header). The fixed arguments of `f` are `[index, env, opts, args...]`, see
   `bc_call_closure`. The closure is consumed as by `lean_apply_m`. */
extern "C" void * const bc_cstub_table[];
template <unsigned m> static inline __attribute__((always_inline)) bc_rt * bc_papply_rt(u64 * fp, uint32_t const * ip) {
    uint32_t const * o = ip + BC_OPW;
    lean_object * f = reinterpret_cast<lean_object *>(bc_slot(fp, o[1]));
    if (lean_is_scalar(f)) return nullptr;
    unsigned ar = lean_closure_arity(f), nf = lean_closure_num_fixed(f);
    if (ar != nf + m || ar > 16 || lean_closure_fun(f) != bc_cstub_table[ar]) return nullptr;
    lean_object ** fx = lean_closure_arg_cptr(f);
    u64 const * hdr = bc_header(fp);
    if (reinterpret_cast<u64>(fx[1]) != hdr[4] || reinterpret_cast<u64>(fx[2]) != hdr[5]) return nullptr;
    return &bc_rt_table[lean_unbox(fx[0])];
}
/* writes the callee frame and the return record of `papply_m` at `ip`, then returns the `bc_rt` */
template <unsigned m> static inline __attribute__((always_inline)) bc_rt * bc_papply_enter(u64 * fp, uint32_t const * ip, u64 const * kp) {
    bc_rt * rt = bc_papply_rt<m>(fp, ip);
    uint32_t const * o = ip + BC_OPW;
    lean_object * f = reinterpret_cast<lean_object *>(bc_slot(fp, o[1]));
    unsigned nf = lean_closure_num_fixed(f);
    lean_object ** fx = lean_closure_arg_cptr(f);
    u64 * cfp = &bc_slot(fp, o[2]);
    if (__builtin_expect((reinterpret_cast<uintptr_t>(cfp) & (BC_STACK_SIZE - 1)) > BC_STACK_LIMIT, 0)) bc_stack_overflow();
    u64 as[m];
    for (unsigned i = 0; i < m; i++) as[i] = bc_slot(fp, o[3 + i]);
    for (unsigned i = 3; i < nf; i++) cfp[i - 3] = reinterpret_cast<u64>(fx[i]);
    for (unsigned i = 0; i < m; i++) cfp[nf - 3 + i] = as[i];
    if (lean_is_exclusive(f)) { lean_dec(fx[1]); lean_dec(fx[2]); lean_free_object(f); }
    else { for (unsigned i = 3; i < nf; i++) lean_inc(fx[i]); lean_dec_ref(f); }
    u64 * r = cfp - BC_RECORD / 8;
    r[0] = reinterpret_cast<u64>(fp); r[1] = reinterpret_cast<u64>(kp);
    r[2] = reinterpret_cast<u64>(o + 3 + m); r[3] = reinterpret_cast<u64>(&bc_slot(fp, o[0]));
    return rt;
}
#define BC_PAPPLY(F) switch (m) { case 1: F(1); case 2: F(2); case 3: F(3); default: F(4); }
/* the `bc_rt` of the closure of `papply_m` at `ip` if the op can enter its bytecode, else `0` */
extern "C" size_t lean_bc_papply_rt(size_t fp, size_t ip, size_t m) {
#define BC_PAPPLY_RT(n) return reinterpret_cast<size_t>(bc_papply_rt<n>(reinterpret_cast<u64 *>(fp), reinterpret_cast<uint32_t const *>(ip)))
    BC_PAPPLY(BC_PAPPLY_RT)
}
extern "C" size_t lean_bc_papply_enter(size_t fp, size_t ip, size_t kp, size_t m) {
#define BC_PAPPLY_ENTER(n) return reinterpret_cast<size_t>(bc_papply_enter<n>(reinterpret_cast<u64 *>(fp), \
    reinterpret_cast<uint32_t const *>(ip), reinterpret_cast<u64 const *>(kp)))
    BC_PAPPLY(BC_PAPPLY_ENTER)
}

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
    return lean_bc_enter(reinterpret_cast<size_t>(fp), reinterpret_cast<size_t>(c), reinterpret_cast<size_t>(BC_RT_CONSTS(rt)));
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

/* the C function of a closure of a bytecode function by arity (the index included), see `bc_papply_rt` */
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

/* the native code of a declaration, see `bc_lowering::native_target`; `m_decl` keeps the key of the
   cache entry alive */
struct bc_native_target {
    decl m_decl;
    int m_ext = -1; // the index in `BC_EXT_FNS`
    void * m_addr = nullptr;
};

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
    std::deque<bc_site> m_sites;
    bc_lowering * m_lowering = nullptr; // runs `lean_bc_lower`
    uint32_t m_link_op;
    bc_state() {
        static_assert(sizeof(bc_rt) == 24 && offsetof(bc_rt, code) == 0, "`bc_rt` layout");
        if (!lean_bc_layout_matches(BC_STACK_SIZE, BC_STACK_LIMIT, BC_STACK_GUARD, BC_RECORD, BC_OPW, sizeof(bc_rt),
                                    offsetof(bc_rt, consts), offsetof(bc_rt, link)))
            lean_internal_panic("the constants of `Lean.IR.BytecodeLoop` differ from `ir_bytecode.h`");
        m_link_op = lean_bc_link_op(box(0));
        g_bc_fn_table = new bc_fn *[BC_MAX_FNS];
        bc_rt_table = static_cast<bc_rt *>(calloc(BC_MAX_FNS, sizeof(bc_rt)));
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

/* the code of the bytecode function `f` with the declaration `d`, see `Lean.IR.BytecodeLower.lower` */
extern "C" object * lean_bc_lower(uint32_t f, obj_arg d);

/* ---------------------------------------------------------------------------------------------
   Lowering of IR to bytecode */
class bc_lowering {
    interpreter & m_interp;
    bc_state & m_st;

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

    /* the function of `BC_EXT_FNS` of an `extern` declaration, or the address of its C function or of
       the unboxed version of a compiled function */
    bc_native_target const & native_target(interpreter::symbol_cache_entry const & sym, name const & fn) {
        auto it = m_st.m_native_targets.find(sym.m_decl.raw());
        if (it != m_st.m_native_targets.end()) return it->second;
        bc_native_target t;
        t.m_decl = sym.m_decl;
        if (decl_tag(sym.m_decl) == decl_kind::Extern) {
            if (optional<std::string> cname = extern_c_name(sym.m_decl)) {
                t.m_ext = bc_ext_index(*cname);
                if (t.m_ext < 0) t.m_addr = lookup_symbol_in_cur_exe(cname->c_str());
            }
        } else if (sym.m_native.m_addr) {
            std::string sym_name = get_symbol_stem(m_interp.m_env, sym.m_mod, fn).data();
            if (optional<name> n = get_export_name_for(m_interp.m_env, sym.m_mod, fn)) sym_name = n->get_string().data();
            t.m_addr = lookup_symbol_in_cur_exe(sym_name.c_str());
        }
        return m_st.m_native_targets.emplace(sym.m_decl.raw(), std::move(t)).first->second;
    }

public:
    bc_lowering(interpreter & i, bc_state & st): m_interp(i), m_st(st) {}

    bc_fn * get_fn(decl const & d) {
        auto it = m_st.m_fns.find(d.raw());
        if (it != m_st.m_fns.end()) return it->second;
        if (g_bc_num_fns >= BC_MAX_FNS) throw exception("too many bytecode functions");
        bc_fn * f = new bc_fn(g_bc_num_fns, d, m_interp.m_env, m_interp.m_opts);
        g_bc_fn_table[g_bc_num_fns++] = f;
        f->m_num_params = decl_params(d).size(); // `bc_cstub_m` reads it before the first call
        m_st.m_fns[d.raw()] = f;
        // linked on its first call, see `link`
        for (unsigned i = 0; i < BC_OPW; i++) f->m_rt->link[i] = m_st.m_link_op;
        __atomic_store_n(&f->m_rt->code, f->m_rt->link, __ATOMIC_RELEASE);
        return f;
    }

    /* whether a closure of `d` can enter the bytecode of `d`, see `bc_cstub` */
    static bool closure_ok(decl const & d) {
        if (decl_tag(d) != decl_kind::Fun) return false;
        for (param const & p : decl_params(d))
            if (type_is_scalar(param_type(p))) return false;
        return true;
    }

    /* `Lean.IR.BytecodeLower.Symbol`, or `none` */
    object * symbol(name const & fn, b_obj_arg mod) {
        try {
            auto const & sym = m_interp.lookup_symbol(fn, mod);
            bool is_extern = decl_tag(sym.m_decl) == decl_kind::Extern;
            void * addr = nullptr; uint32_t ext = 0;
            if (is_extern || sym.m_native.m_addr) {
                bc_native_target const & t = native_target(sym, fn);
                addr = t.m_addr;
                if (t.m_ext >= 0) ext = bc_ext_infos[t.m_ext];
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
        object_ref c(lean_bc_lower(f->m_index, f->m_decl.to_obj_arg()));
        object * ws = cnstr_get(c.raw(), 0), * ks = cnstr_get(c.raw(), 1);
        f->m_bc.resize(lean_array_size(ws));
        for (size_t i = 0; i < f->m_bc.size(); i++) f->m_bc[i] = lean_unbox_uint32(lean_array_get_core(ws, i));
        f->m_consts.resize(lean_array_size(ks));
        for (size_t i = 0; i < f->m_consts.size(); i++) f->m_consts[i] = lean_unbox_uint64(lean_array_get_core(ks, i));
        f->m_supported = cnstr_get_uint8(c.raw(), 2 * sizeof(void *));
        bc_publish_bc(f);
    }
};

/* The functions that `Lean.IR.BytecodeLower` calls. They run in `bc_lowering::link`. */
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
extern "C" uint64_t lean_bc_interp_site(uint32_t idx) {
    bc_fn * f = g_bc_fn_table[idx];
    bc_site & s = g_bc->m_lowering->site(f->m_name, box(0));
    s.m_callee = f;
    return reinterpret_cast<uint64_t>(&s);
}
extern "C" uint32_t lean_bc_ext_op(b_obj_arg f) {
    int i = bc_ext_index(string_cstr(f));
    return i < 0 ? 0 : bc_ext_infos[i];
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
