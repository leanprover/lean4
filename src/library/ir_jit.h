/*
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A copy-and-patch JIT for λRC IR (x86-64 Linux).

The JIT compiles a declaration in two steps.
1. `jit_compiler::lower` translates the IR body into bytecode: a vector of `jit_instr`, each one
   an opcode (a stencil of `jit/stencils.c`) with its operands. Every IR variable has a slot in
   the frame of the function, and join points become labels.
2. `jit_compiler::emit` concatenates the machine code of the stencils and patches their holes
   with the operands, the branch targets and the addresses of callees.

JIT functions take a pointer `fp` to their frame on a separate value stack and return their
result in a register. A JIT function calls another one directly: the caller writes the arguments
right after its own frame, which becomes the frame of the callee. Calls of native functions
pass unboxed arguments in registers. Everything else goes through C++ helpers that reuse the
interpreter: partial applications, nullary constants and calls the JIT cannot pass in registers.
Declarations that the JIT cannot lower stay with the interpreter.

This file is part of `ir_interpreter.cpp`.
*/


extern "C" { void __udivti3(); void __umodti3(); void __register_frame(void *); }
// LLVM libunwind: `__register_frame` takes one FDE there, this function takes a whole `.eh_frame`
extern "C" void __unw_add_dynamic_eh_frame_section(uintptr_t) __attribute__((weak));
extern "C" {
typedef __attribute__((preserve_none)) uint64_t (*jit_interp_entry_t)(uint64_t *, const uint32_t *, uint64_t, const uint64_t *, uint64_t *, uint64_t);
__attribute__((preserve_none)) uint64_t jit_interp_enter(uint64_t * fp, const uint32_t * ip, uint64_t mask, const uint64_t * kp, uint64_t * base, uint64_t acc);
extern jit_rt * jit_rt_table;
extern uint64_t jit_tier_threshold;
static uint32_t g_jit_link_threshold = 3; // `LEAN_JIT_LINK_THRESHOLD`, see the `link` op and `jit_mode`
void jit_tier_up(jit_rt * rt);
extern const jit_interp_entry_t jit_handlers[];
__attribute__((preserve_none)) uint64_t jit_counting(uint64_t * fp, const uint32_t * ip, uint64_t mask, const uint64_t * kp, uint64_t * base, uint64_t acc);
[[noreturn]] void jit_stack_overflow() { throw stack_space_exception("interpreter"); }
}

struct jit_reloc { uint32_t m_offset; uint8_t m_type; uint8_t m_kind; uint16_t m_index; int64_t m_addend; };
struct jit_stencil { char const * m_name; uint8_t const * m_code; uint32_t m_size; jit_reloc const * m_relocs; uint32_t m_num_relocs; uint32_t m_holes;
                     uint8_t const * m_cfi; uint32_t m_cfi_len; uint32_t m_cfi_advance; };
struct jit_blob { uint8_t const * m_data; uint32_t m_size; uint32_t m_align; };
#include "library/jit/stencils.inc"

#include "library/jit/fused_ops.h"
/* the superinstructions of `fused_ops.h`; superinstruction `i` has the handler `JIT_OP_COUNT + i` */
struct jit_fused_op { uint16_t m_ops[3]; };
#define JIT_FUSED_ENTRY2(a, b) {{JIT_OP_##a, JIT_OP_##b, 0xffff}},
#define JIT_FUSED_ENTRY3(a, b, c) {{JIT_OP_##a, JIT_OP_##b, JIT_OP_##c}},
static const jit_fused_op g_jit_fused[] = { JIT_FUSED2(JIT_FUSED_ENTRY2) JIT_FUSED3(JIT_FUSED_ENTRY3) {{0, 0, 0}} };
static constexpr unsigned JIT_NUM_FUSED = sizeof(g_jit_fused) / sizeof(g_jit_fused[0]) - 1;

/* the op field of an instruction: the address of handler `op` (an op or a superinstruction), see `JIT_OPW` */
static void jit_write_op(uint32_t * p, unsigned op) {
    uint64_t h = reinterpret_cast<uint64_t>(jit_handlers[op]);
    memcpy(p, &h, 8);
}
/* the op of the instruction at `p`, or the first op of its superinstruction */
static uint16_t jit_read_op(uint32_t const * p) {
    static std::unordered_map<uint64_t, uint16_t> const ops = [] {
        std::unordered_map<uint64_t, uint16_t> m;
        for (unsigned i = 0; i < JIT_OP_COUNT + JIT_NUM_FUSED; i++)
            m.emplace(reinterpret_cast<uint64_t>(jit_handlers[i]), i < JIT_OP_COUNT ? i : g_jit_fused[i - JIT_OP_COUNT].m_ops[0]);
        return m;
    }();
    uint64_t h;
    memcpy(&h, p, 8);
    return ops.at(h);
}

#define JIT_EXTERN_ADDR(n) reinterpret_cast<void *>(&n),
static void * const g_jit_extern_addrs[] = { JIT_EXTERNS(JIT_EXTERN_ADDR) };

typedef uint64_t u64;
typedef __attribute__((preserve_none)) u64 (*jit_entry)(u64 * fp);

static constexpr unsigned JIT_NUM_OPERANDS = JIT_HOLE_X15 + 1;
static constexpr uint32_t JIT_CALLEE_SLOT = 0x80000000u; // operand flag: offset after the frame
static constexpr unsigned JIT_MAX_NCALL_ARGS = 12;
static constexpr unsigned JIT_MAX_CALL_ARGS = 8; // `callN`, `pcallN`, `pcallselfN`

struct jit_fn;
struct jit_site;

struct jit_instr {
    uint16_t m_op;
    int32_t  m_label = -1;      // `_JIT_TARGET`
    uint32_t m_ops[JIT_NUM_OPERANDS] = {}; // `_JIT_A` .. `_JIT_X15`
    u64      m_k = 0;           // `_JIT_K`
    void *   m_f = nullptr;     // `_JIT_F`
    jit_fn * m_callee = nullptr; // `_JIT_FN`
    char const * m_src = nullptr; // the IR construct, for `LEAN_JIT_OPCOUNT`
    std::vector<int32_t> m_xlabels; // labels whose word offsets are the operands `X0`, `X1`, ..
};

/* ---------------------------------------------------------------------------------------------
   Value stacks: a thread's stack is a `JIT_STACK_SIZE` reservation aligned to its size. Its first
   word holds the first free slot. */
LEAN_THREAD_PTR(u64, g_jit_stack);

static u64 * jit_stack() {
    if (u64 * s = g_jit_stack) return s;
    void * p = mmap(nullptr, 2 * JIT_STACK_SIZE, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) throw exception("JIT: cannot allocate value stack");
    uintptr_t lo = reinterpret_cast<uintptr_t>(p);
    uintptr_t base = (lo + JIT_STACK_SIZE - 1) & ~uintptr_t(JIT_STACK_SIZE - 1);
    // keep only the aligned reservation: address space can be limited (`ulimit -v`)
    if (base > lo) munmap(p, base - lo);
    if (lo + 2 * JIT_STACK_SIZE > base + JIT_STACK_SIZE)
        munmap(reinterpret_cast<void *>(base + JIT_STACK_SIZE), lo + JIT_STACK_SIZE - base);
    // the last MiB stays inaccessible as a guard against overflow
    if (mprotect(reinterpret_cast<void *>(base), JIT_STACK_SIZE - (1u << 20), PROT_READ | PROT_WRITE) != 0)
        throw exception("JIT: cannot allocate value stack");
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
    g_jit_stack = s;
    return s;
}

struct jit_fn {
    unsigned m_index;
    decl     m_decl;
    name     m_name;
    jit_rt * m_rt;
    bool     m_supported = true;
    bool     m_linked = false;  // has bytecode; else `m_rt->code` is the `link` placeholder
    uint32_t m_link_calls = 0;  // calls before linking
    unsigned m_num_params = 0;
    uint32_t m_frame_bytes = 0;
    u64      m_calls = 0;  // entries, counted under `LEAN_JIT_STATS`
    std::vector<jit_instr> m_code;    // lowered instructions, before encoding
    std::vector<int32_t> m_label_pos; // instruction index of each label
    std::vector<uint32_t> m_bc;       // bytecode
    std::vector<u64> m_consts;        // constant pool of the bytecode (`K`, `F`)
    std::vector<u64> m_entry_k;       // `{slot, value}` pairs that `enter_kN` writes on entry
    std::vector<char const *> m_bc_src; // `LEAN_JIT_OPCOUNT`: the IR construct of each instruction word
    std::vector<uint16_t> m_bc_op;      // `LEAN_JIT_OPCOUNT`: the op of each instruction word
    std::vector<u64> m_bc_counts;       // `LEAN_JIT_OPCOUNT`: executions of each instruction word
    // the context of the interpreter that compiled this function, for closures entered without one
    elab_environment m_env;
    options m_opts;
    jit_fn(unsigned idx, decl const & d, elab_environment const & env, options const & opts):
        m_index(idx), m_decl(d), m_name(decl_fun_id(d)), m_rt(&jit_rt_table[idx]), m_env(env), m_opts(opts) {
        // JIT closures run on any thread and copy `m_env` and `m_opts` there, so their reference
        // counts must be atomic; this also covers the IR reachable from the environment
        lean_mark_mt(m_env.raw());
        lean_mark_mt(m_opts.raw());
        m_rt->env = reinterpret_cast<u64>(m_env.raw());
        m_rt->opts = reinterpret_cast<u64>(m_opts.raw());
    }
};

/* JIT functions by index: the first fixed argument of a JIT closure is the boxed index */
static constexpr size_t JIT_MAX_FNS = 1u << 22;
static jit_fn ** g_jit_fn_table = nullptr;
static size_t g_jit_num_fns = 0;
/* `LEAN_JIT=tier` (the default) runs bytecode and compiles a function to machine code after
   `LEAN_JIT_THRESHOLD` (default 1000) entries and loop iterations. `LEAN_JIT=1` compiles every
   function to machine code, `interp` runs all bytecode, and `0` turns the JIT off. The JIT lowers
   a function at its `LEAN_JIT_LINK_THRESHOLD`-th call; the tree interpreter runs the calls before
   it. The default threshold is 1 in `interp` and 3 in `tier`. */
enum class jit_mode { eager, interp, tier };
static jit_mode g_jit_mode = jit_mode::tier;

static inline u64 jit_run(jit_fn * f, u64 * fp) {
    jit_rt const * rt = f->m_rt;
    if (u64 e = __atomic_load_n(&rt->native, __ATOMIC_ACQUIRE)) return reinterpret_cast<jit_entry>(e)(fp);
    uint32_t const * c = JIT_RT_CODE(rt);
    return jit_interp_enter(fp, c, 0, JIT_RT_CONSTS(rt), fp, 0);
}

static object * jit_call_closure_core(jit_fn * f, object * const * args, size_t n);
struct jit_helpers {
    static u64 call_decl(interpreter & i, jit_fn * f, value const * vals);
    static bool same_context(interpreter & i, jit_fn * f);
    static u64 call(u64 site, u64 * fp);
    static u64 interp(u64 site, u64 * fp);
    static u64 load(u64 site, u64 * fp);
    static u64 pap(u64 site, u64 * fp);
    static void sync_consts(interpreter & i, u64 * hdr);
    [[noreturn]] static void stack_overflow() { throw stack_space_exception("interpreter"); }
};
/* makes the bytecode of `f` the code that callers enter, see `jit_rt` */
static void jit_publish_bc(jit_fn * f) {
    __atomic_store_n(&f->m_rt->consts, f->m_consts.data(), __ATOMIC_RELEASE);
    __atomic_store_n(&f->m_rt->code, f->m_bc.data(), __ATOMIC_RELEASE);
    f->m_linked = true;
}

/* Entry into JIT code from C++. The value stack header holds the first free slot (word 0), the
   constant table of the current interpreter (words 1 and 3, see `ldconst`) and the native stack limit
   (word 2), and the environment and options of the current interpreter (words 4 and 5). All words but
   word 2 return to their old values on every exit. */
struct jit_entry_scope {
    u64 * m_s; u64 m_free, m_consts, m_num_consts, m_env, m_opts;
    jit_entry_scope(): m_s(jit_stack()), m_free(m_s[0]), m_consts(m_s[1]), m_num_consts(m_s[3]), m_env(m_s[4]), m_opts(m_s[5]) {
        if (g_interpreter) jit_helpers::sync_consts(*g_interpreter, m_s);
        else m_s[3] = m_s[4] = m_s[5] = 0;
    }
    ~jit_entry_scope() { m_s[0] = m_free; m_s[1] = m_consts; m_s[3] = m_num_consts; m_s[4] = m_env; m_s[5] = m_opts; }
    u64 * fp() const { return reinterpret_cast<u64 *>(m_free); }
};
static object * jit_call_closure_ctx(jit_fn * f, object * const * args, size_t n);
static object * jit_call_closure(object * info, object * const * args, size_t n) {
    jit_fn * f = g_jit_fn_table[lean_unbox(info)];
    interpreter * cur = g_interpreter;
    if (!cur || !jit_helpers::same_context(*cur, f)) return jit_call_closure_ctx(f, args, n);
    return jit_call_closure_core(f, args, n);
}
static object * jit_call_closure_core(jit_fn * f, object * const * args, size_t n) {
    jit_entry_scope scope;
    u64 * fp = scope.fp();
    for (size_t i = 0; i < n; i++) fp[i] = reinterpret_cast<u64>(args[i]);
    return reinterpret_cast<object *>(jit_run(f, fp));
}
static object * jit_cstub_1(object * info, object * a0) { object * as[] = {a0}; return jit_call_closure(info, as, 1); }
static object * jit_cstub_2(object * info, object * a0, object * a1) { object * as[] = {a0, a1}; return jit_call_closure(info, as, 2); }
static object * jit_cstub_3(object * info, object * a0, object * a1, object * a2) { object * as[] = {a0, a1, a2}; return jit_call_closure(info, as, 3); }
static object * jit_cstub_4(object * info, object * a0, object * a1, object * a2, object * a3) { object * as[] = {a0, a1, a2, a3}; return jit_call_closure(info, as, 4); }
static object * jit_cstub_5(object * info, object * a0, object * a1, object * a2, object * a3, object * a4) { object * as[] = {a0, a1, a2, a3, a4}; return jit_call_closure(info, as, 5); }
static object * jit_cstub_6(object * info, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5) { object * as[] = {a0, a1, a2, a3, a4, a5}; return jit_call_closure(info, as, 6); }
static object * jit_cstub_7(object * info, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6) { object * as[] = {a0, a1, a2, a3, a4, a5, a6}; return jit_call_closure(info, as, 7); }
static object * jit_cstub_8(object * info, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7}; return jit_call_closure(info, as, 8); }
static object * jit_cstub_9(object * info, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7, object * a8) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7, a8}; return jit_call_closure(info, as, 9); }
static object * jit_cstub_10(object * info, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7, object * a8, object * a9) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9}; return jit_call_closure(info, as, 10); }
static object * jit_cstub_11(object * info, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7, object * a8, object * a9, object * a10) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10}; return jit_call_closure(info, as, 11); }
static object * jit_cstub_12(object * info, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7, object * a8, object * a9, object * a10, object * a11) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11}; return jit_call_closure(info, as, 12); }
static object * jit_cstub_13(object * info, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7, object * a8, object * a9, object * a10, object * a11, object * a12) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12}; return jit_call_closure(info, as, 13); }
static object * jit_cstub_14(object * info, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7, object * a8, object * a9, object * a10, object * a11, object * a12, object * a13) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13}; return jit_call_closure(info, as, 14); }
static object * jit_cstub_15(object * info, object * a0, object * a1, object * a2, object * a3, object * a4, object * a5, object * a6, object * a7, object * a8, object * a9, object * a10, object * a11, object * a12, object * a13, object * a14) { object * as[] = {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14}; return jit_call_closure(info, as, 15); }
static object * jit_cstub_m(object ** args) {
    // `args[0]` is the index; the arity is that of the JIT function
    jit_fn * f = g_jit_fn_table[lean_unbox(args[0])];
    return jit_call_closure(args[0], args + 1, f->m_num_params);
}
/* the C function of a closure of a JIT function by arity (the index included), see `JIT_APPLY_FAST` */
extern "C" void * const jit_cstub_table[] = {nullptr, nullptr, reinterpret_cast<void *>(jit_cstub_1), reinterpret_cast<void *>(jit_cstub_2), reinterpret_cast<void *>(jit_cstub_3), reinterpret_cast<void *>(jit_cstub_4), reinterpret_cast<void *>(jit_cstub_5), reinterpret_cast<void *>(jit_cstub_6), reinterpret_cast<void *>(jit_cstub_7), reinterpret_cast<void *>(jit_cstub_8), reinterpret_cast<void *>(jit_cstub_9), reinterpret_cast<void *>(jit_cstub_10), reinterpret_cast<void *>(jit_cstub_11), reinterpret_cast<void *>(jit_cstub_12), reinterpret_cast<void *>(jit_cstub_13), reinterpret_cast<void *>(jit_cstub_14), reinterpret_cast<void *>(jit_cstub_15)};
static void * jit_cstub(unsigned arity) {
    return arity <= LEAN_CLOSURE_MAX_ARGS ? jit_cstub_table[arity] : reinterpret_cast<void *>(jit_cstub_m);
}

/* call-site records of helper calls; they live as long as the code */
static std::atomic<size_t> g_jit_num_consts{0};

struct jit_site {
    name m_fn;
    object_ref m_mod;
    type m_type = type::Object;
    std::vector<uint32_t> m_args; // slot byte offsets, `UINT32_MAX` for irrelevant arguments
    jit_fn * m_callee = nullptr;
    uint32_t m_const_idx = 0; // index of a constant site in the constant tables
};

static std::string jit_name_str(name const & n) { sstream ss; ss << n; return ss.str(); }

/* what calls of a native function compile to, see `jit_compiler::native_target`; `m_decl` keeps the
   key of the cache entry alive */
struct jit_native_target {
    decl m_decl;
    int m_ext_op = -1;
    void * m_addr = nullptr;
};

struct jit_unsupported {
    std::string m_msg;
};

struct jit_stats {
    size_t m_fns = 0, m_unsupported = 0, m_instrs = 0, m_code_bytes = 0, m_bc_bytes = 0, m_tiered = 0, m_stubs = 0;
    double m_lower_secs = 0, m_emit_secs = 0;
};

/* ---------------------------------------------------------------------------------------------
   Code memory: one RWX reservation; code grows from the start, data (constant pool words, stencil
   blobs, trampolines' targets) from the middle. All of it is within rel32 reach. */
struct jit_memory {
    static constexpr size_t SIZE = 1ull << 30;
    uint8_t * m_base = nullptr;
    size_t m_code_used = 0, m_data_used = 0;
    std::unordered_map<void *, uint8_t *> m_trampolines;
    std::vector<uint8_t *> m_blob_addrs;

    void init() {
        // place the code near the runtime so that calls into it fit into rel32
        uintptr_t near = reinterpret_cast<uintptr_t>(&lean_inc_heartbeat);
        for (uintptr_t delta : {1ull << 30, 2ull << 30, 3ull << 30}) {
            void * hint = reinterpret_cast<void *>((near - delta) & ~uintptr_t(0xffff));
            void * p = mmap(hint, SIZE, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
            if (p == MAP_FAILED) continue;
            if (p == hint) { m_base = static_cast<uint8_t *>(p); break; }
            munmap(p, SIZE);
        }
        if (!m_base) {
            void * p = mmap(nullptr, SIZE, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
            if (p == MAP_FAILED) throw exception("JIT: cannot allocate code memory");
            m_base = static_cast<uint8_t *>(p);
        }
        m_blob_addrs.assign(jit_num_blobs, nullptr);
    }
    uint8_t * code_alloc(size_t n, size_t align = 16) {
        m_code_used = (m_code_used + align - 1) & ~(align - 1);
        if (m_code_used + n > SIZE / 2) throw exception("JIT: out of code memory");
        uint8_t * r = m_base + m_code_used;
        m_code_used += n;
        return r;
    }
    uint8_t * data_alloc(size_t n, size_t align = 8) {
        m_data_used = (m_data_used + align - 1) & ~(align - 1);
        if (m_data_used + n > SIZE / 2) throw exception("JIT: out of data memory");
        uint8_t * r = m_base + SIZE / 2 + m_data_used;
        m_data_used += n;
        return r;
    }
    uint8_t * blob(unsigned i) {
        if (!m_blob_addrs[i]) {
            m_blob_addrs[i] = data_alloc(jit_blobs[i].m_size, jit_blobs[i].m_align);
            memcpy(m_blob_addrs[i], jit_blobs[i].m_data, jit_blobs[i].m_size);
        }
        return m_blob_addrs[i];
    }
    /* `jmp *0(%rip); .quad target` */
    uint8_t * trampoline(void * target) {
        auto it = m_trampolines.find(target);
        if (it != m_trampolines.end()) return it->second;
        uint8_t * t = code_alloc(14, 8);
        static uint8_t const insn[6] = {0xff, 0x25, 0, 0, 0, 0};
        memcpy(t, insn, 6);
        memcpy(t + 6, &target, 8);
        m_trampolines[target] = t;
        return t;
    }
};

value jit_invoke(jit_fn * f, value const * args, size_t n) {
    jit_entry_scope scope;
    u64 * fp = scope.fp();
    for (size_t i = 0; i < n; i++) fp[i] = args[i].m_num;
    return value(jit_run(f, fp));
}

/* ---------------------------------------------------------------------------------------------
   Global JIT state */
struct jit_state {
    std::recursive_mutex m_mutex;
    jit_memory m_mem;
    std::unordered_map<lean_object *, jit_fn *> m_fns; // keyed by `decl`
    std::unordered_map<lean_object *, jit_native_target> m_native_targets; // keyed by `decl`
    std::unordered_map<std::string, uint16_t> m_ops;
    std::deque<jit_site> m_sites;
    jit_stats m_stats;
    // buffers that keep their capacity across functions; a function holds them from `lower_fn` to `encode`
    std::vector<jit_instr> m_code_buf;
    std::vector<int32_t> m_label_buf, m_word_buf;
    std::vector<bool> m_fall_buf;
    std::vector<unsigned> m_hop_buf;
    bool m_dump = false, m_stats_on = false, m_eager_link = false, m_opcount = false, m_coarse = true;
    std::unordered_set<std::string> m_src_names;
    std::map<uintptr_t, jit_fn *> m_bc_fns; // `LEAN_JIT_OPCOUNT`: functions by bytecode address
    // `LEAN_JIT_OPCOUNT`: pairs and triples of ops that run in sequence (each instruction right after the previous one)
    std::unordered_map<u64, u64> m_pair_counts, m_triple_counts;
    std::mutex m_count_mutex;
    // the superinstructions in use, keyed by `a | b << 16 | c << 32` (`c = 0xffff` for pairs)
    std::unordered_map<u64, uint16_t> m_fuse;
    static u64 fuse_key(u64 a, u64 b, u64 c) { return a | b << 16 | c << 32; }
    FILE * m_perf_map = nullptr;
    long m_limit = -1;
    jit_state() {
        for (unsigned i = 0; i < JIT_OP_COUNT; i++) m_ops[jit_stencils[i].m_name] = i;
        g_jit_fn_table = new jit_fn *[JIT_MAX_FNS];
        jit_rt_table = static_cast<jit_rt *>(calloc(JIT_MAX_FNS, sizeof(jit_rt)));
        char const * mode = getenv("LEAN_JIT");
        if (!mode) mode = "";
        m_eager_link = getenv("LEAN_JIT_EAGER_LINK") != nullptr;
        if (strcmp(mode, "interp") == 0) {
            g_jit_mode = jit_mode::interp;
            g_jit_link_threshold = 1;
        } else if (strcmp(mode, "1") == 0 || strcmp(mode, "eager") == 0) g_jit_mode = jit_mode::eager;
        else {
            g_jit_mode = jit_mode::tier;
            char const * t = getenv("LEAN_JIT_THRESHOLD");
            jit_tier_threshold = t ? strtoull(t, nullptr, 10) : 1000;
        }
        if (char const * t = getenv("LEAN_JIT_LINK_THRESHOLD")) g_jit_link_threshold = std::max(1l, atol(t));
        m_mem.init();
        m_dump = getenv("LEAN_JIT_DUMP") != nullptr;
        m_stats_on = getenv("LEAN_JIT_STATS") != nullptr;
        if (char const * l = getenv("LEAN_JIT_LIMIT")) m_limit = atol(l);
        m_coarse = getenv("LEAN_JIT_FINE") == nullptr;
        {
            // `LEAN_JIT_FUSE=n,m`: the first `n` pairs and `m` triples of `fused_ops.h`
            unsigned n2 = ~0u, n3 = ~0u;
            if (char const * e = getenv("LEAN_JIT_FUSE")) { n2 = atoi(e); char const * c = strchr(e, ','); n3 = c ? atoi(c + 1) : 0; }
            unsigned k2 = 0, k3 = 0;
            for (unsigned i = 0; i < JIT_NUM_FUSED; i++) {
                uint16_t const * o = g_jit_fused[i].m_ops;
                if (o[2] == 0xffff ? k2++ < n2 : k3++ < n3) m_fuse[fuse_key(o[0], o[1], o[2])] = JIT_OP_COUNT + i;
            }
        }
        if (getenv("LEAN_JIT_OPCOUNT")) {
            m_opcount = true;
            static jit_state * self = this;
            atexit([] { self->print_opcounts(); });
        }
        if (getenv("LEAN_JIT_PERFMAP")) {
            std::string path = "/tmp/perf-" + std::to_string(getpid()) + ".map";
            m_perf_map = fopen(path.c_str(), "w");
        }
        if (m_stats_on) {
            static jit_state * self = this;
            atexit([] { self->print_stats(); });
        }
    }
    void print_stats() {
            size_t ran = 0, ran_bc = 0, once = 0, le100 = 0, gt10k = 0;
            for (size_t i = 0; i < g_jit_num_fns; i++) {
                u64 c = g_jit_fn_table[i]->m_calls;
                if (!c) continue;
                ran++; ran_bc += g_jit_fn_table[i]->m_bc.size() * 4;
                if (c == 1) once++; else if (c <= 100) le100++; else if (c > 10000) gt10k++;
            }
            fprintf(stderr, "[jit] tiered up %zu functions, %zu bytecode entry stubs\n", m_stats.m_tiered, m_stats.m_stubs);
            fprintf(stderr, "[jit] calls: once %zu, 2..100 %zu, 101..10000 %zu, >10000 %zu\n", once, le100, ran - once - le100 - gt10k, gt10k);
            fprintf(stderr, "[jit] %zu functions (%zu left to the interpreter), %zu instructions, %zu bytecode bytes, %zu code bytes, lower %.3f ms, emit %.3f ms, ran %zu functions (%zu bytecode bytes)\n",
                    m_stats.m_fns, m_stats.m_unsupported, m_stats.m_instrs, m_stats.m_bc_bytes, m_stats.m_code_bytes,
                    m_stats.m_lower_secs * 1e3, m_stats.m_emit_secs * 1e3, ran, ran_bc);
    }
    void print_opcounts() {
        std::map<std::string, u64> by_op, by_src, by_pair;
        u64 total = 0;
        for (size_t i = 0; i < g_jit_num_fns; i++) {
            jit_fn * f = g_jit_fn_table[i];
            for (size_t w = 0; w < f->m_bc_counts.size(); w++) {
                u64 c = f->m_bc_counts[w];
                if (!c) continue;
                total += c;
                std::string op = jit_stencils[f->m_bc_op[w]].m_name;
                std::string src = f->m_bc_src[w] ? f->m_bc_src[w] : "?";
                by_op[op] += c; by_src[src] += c; by_pair[op + "  <-  " + src] += c;
            }
        }
        auto top = [&](char const * title, std::map<std::string, u64> const & m, size_t k) {
            std::vector<std::pair<u64, std::string>> v;
            for (auto const & [n, c] : m) v.push_back({c, n});
            std::sort(v.rbegin(), v.rend());
            fprintf(stderr, "[opcount] %s\n", title);
            for (size_t i = 0; i < v.size() && i < k; i++)
                fprintf(stderr, "[opcount] %12llu %5.1f%%  %s\n", (unsigned long long)v[i].first, 100.0 * v[i].first / std::max<u64>(total, 1), v[i].second.c_str());
        };
        fprintf(stderr, "[opcount] total dispatches %llu\n", (unsigned long long)total);
        top("by op", by_op, 40);
        top("by IR construct", by_src, 40);
        top("by op and IR construct", by_pair, 50);
        std::map<std::string, u64> pairs;
        for (auto const & [k, c] : m_pair_counts)
            pairs[std::string(jit_stencils[k & 0xffff].m_name) + " ; " + jit_stencils[k >> 16].m_name] = c;
        top("by op pair in sequence", pairs, 60);
        std::map<std::string, u64> triples;
        for (auto const & [k, c] : m_triple_counts)
            triples[std::string(jit_stencils[k & 0xffff].m_name) + " ; " + jit_stencils[(k >> 16) & 0xffff].m_name + " ; " + jit_stencils[k >> 32].m_name] = c;
        top("by op triple in sequence", triples, 40);
        // `LEAN_JIT_OPCOUNT=<file>`: all counts, appended to the file
        char const * out = getenv("LEAN_JIT_OPCOUNT");
        if (strcmp(out, "1") != 0) {
            if (FILE * o = fopen(out, "a")) {
                fprintf(o, "total %llu\n", (unsigned long long)total);
                for (auto const & [n, c] : by_op) fprintf(o, "op %s %llu\n", n.c_str(), (unsigned long long)c);
                for (auto const & [k, c] : m_pair_counts)
                    fprintf(o, "pair %s %s %llu\n", jit_stencils[k & 0xffff].m_name, jit_stencils[k >> 16].m_name, (unsigned long long)c);
                for (auto const & [k, c] : m_triple_counts)
                    fprintf(o, "triple %s %s %s %llu\n", jit_stencils[k & 0xffff].m_name, jit_stencils[(k >> 16) & 0xffff].m_name,
                            jit_stencils[k >> 32].m_name, (unsigned long long)c);
                fclose(o);
            }
        }
    }
    jit_fn * bc_fn_at(uintptr_t a) {
        auto it = m_bc_fns.upper_bound(a);
        if (it == m_bc_fns.begin()) return nullptr;
        --it;
        jit_fn * f = it->second;
        if (a >= reinterpret_cast<uintptr_t>(f->m_bc.data() + f->m_bc.size())) return nullptr;
        return f;
    }
    int op(std::string const & n) {
        auto it = m_ops.find(n);
        return it == m_ops.end() ? -1 : it->second;
    }
};
static jit_state * g_jit = nullptr;

bool jit_enabled() {
    // initialization of a local static is thread-safe; `g_jit` is set before any thread sees `true`
    static bool const enabled = [] {
        char const * e = getenv("LEAN_JIT");
        bool on = !e || strcmp(e, "0") != 0;
        if (on) g_jit = new jit_state();
        return on;
    }();
    return enabled;
}

static bool type_is_int_class(type t) {
    return t != type::Float && t != type::Float32 && t != type::Struct && t != type::Union;
}

/* ---------------------------------------------------------------------------------------------
   Helpers called from JIT code */

/* ---------------------------------------------------------------------------------------------
   Lowering of IR to bytecode */
class jit_compiler {
    interpreter & m_interp;
    jit_state & m_st;
    std::vector<jit_fn *> m_batch;
    // the function being lowered
    jit_fn * m_fn = nullptr;
    unsigned m_num_vars = 0, m_cur_temps = 0, m_max_temps = 0;
    uint32_t m_box0_slot = 0; // a slot holding `box(0)`, for irrelevant arguments
    bool m_box0_used = false;
    char const * m_src = nullptr;
    void set_src(std::string const & s) { m_src = m_st.m_src_names.insert(s).first->c_str(); }
    int32_t m_entry_label = -1;
    int32_t m_head_label = -1; // before the constant writes of `enter_kN`/`ldkN`, see `pcallselfN`
    size_t m_lowered = 0;
    std::unordered_map<size_t, std::pair<int32_t, array_ref<param>>> m_jps;

    [[noreturn]] void unsupported(std::string const & msg) { throw jit_unsupported{msg}; }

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
    int32_t new_label() { m_fn->m_label_pos.push_back(-1); return m_fn->m_label_pos.size() - 1; }
    void place(int32_t l) { m_fn->m_label_pos[l] = m_fn->m_code.size(); }

    jit_instr & emit(jit_op op, std::initializer_list<uint32_t> ops = {}) { return emit_op(op, ops); }
    jit_instr & emit(std::string const & op, std::initializer_list<uint32_t> ops = {}) {
        int o = m_st.op(op);
        if (o < 0) unsupported("missing stencil " + op);
        return emit_op(o, ops);
    }
    jit_instr & emit_op(int o, std::initializer_list<uint32_t> ops) {
        jit_instr i;
        i.m_op = o;
        i.m_src = m_src;
        unsigned k = 0;
        for (uint32_t v : ops) i.m_ops[k++] = v;
        m_fn->m_code.push_back(i);
        return m_fn->m_code.back();
    }
    void emit_jmp(int32_t l) { emit(JIT_OP_jmp).m_label = l; }

    /* the slot of `a`; an irrelevant argument becomes a temporary holding `box(0)` */
    uint32_t arg_slot(arg const & a) {
        if (arg_is_irrelevant(a)) {
            if (m_box0_used || (m_st.m_coarse && add_entry_const(m_box0_slot, 1))) {
                m_box0_used = true;
                return m_box0_slot;
            }
            uint32_t t = temp();
            emit(JIT_OP_movi, {t, 1});
            return t;
        }
        return slot(arg_var_id(a));
    }
    /* the variable in slot `dst` is the constant `k`: `enter_kN` writes the first `JIT_MAX_ENTRY_K`
       of them on entry. Every variable has one definition, so the slot keeps the value. */
    static constexpr size_t JIT_MAX_ENTRY_K = 8;
    std::unordered_set<uint32_t> m_hoist; // slots of the constants that `enter_kN` writes
    /* the constants of `b` by the number of `case`s and join points around their definition */
    bool m_scan_loop = false; // the function has a self tail call, see `scan_consts`
    void scan_consts(fn_body const & b0, unsigned depth, std::vector<std::vector<uint32_t>> & by_depth) {
        std::reference_wrapper<fn_body const> b(b0);
        while (true) {
            switch (fn_body_tag(b)) {
            case fn_body_kind::VDecl: {
                expr const & e = fn_body_vdecl_expr(b);
                bool k = false;
                if (expr_tag(e) == expr_kind::Lit && lit_val_tag(expr_lit_val(e)) == lit_val_kind::Num) {
                    type t = fn_body_vdecl_type(b);
                    k = (t != type::Object && t != type::Tagged && t != type::TObject) || is_scalar(lit_val_num(expr_lit_val(e)).raw());
                } else if (expr_tag(e) == expr_kind::Ctor) {
                    ctor_info const & c = expr_ctor_info(e);
                    k = ctor_info_size(c).get_small_value() == 0 && ctor_info_usize(c).get_small_value() == 0 && ctor_info_ssize(c).get_small_value() == 0;
                }
                if (k) {
                    if (by_depth.size() <= depth) by_depth.resize(depth + 1);
                    by_depth[depth].push_back(slot(fn_body_vdecl_var(b)));
                }
                if (expr_tag(e) == expr_kind::FAp && expr_fap_fun(e) == m_fn->m_name) m_scan_loop = true;
                b = fn_body_vdecl_cont(b);
                break;
            }
            case fn_body_kind::JDecl:
                scan_consts(fn_body_jdecl_body(b), depth + 1, by_depth);
                b = fn_body_jdecl_cont(b);
                break;
            case fn_body_kind::Set: b = fn_body_set_cont(b); break;
            case fn_body_kind::SetTag: b = fn_body_set_tag_cont(b); break;
            case fn_body_kind::USet: b = fn_body_uset_cont(b); break;
            case fn_body_kind::SSet: b = fn_body_sset_cont(b); break;
            case fn_body_kind::Inc: b = fn_body_inc_cont(b); break;
            case fn_body_kind::Dec: b = fn_body_dec_cont(b); break;
            case fn_body_kind::Del: b = fn_body_del_cont(b); break;
            case fn_body_kind::Case:
                for (alt_core const & a : fn_body_case_alts(b))
                    scan_consts(alt_core_tag(a) == alt_core_kind::Default ? alt_core_default_cont(a) : alt_core_ctor_cont(a), depth + 1, by_depth);
                return;
            default: return;
            }
        }
    }
    /* hoists constants by increasing depth, up to `JIT_MAX_ENTRY_K` constants, and up to depth 2
       unless the function is a loop */
    void choose_hoisted(fn_body const & b) {
        m_hoist.clear();
        m_scan_loop = false;
        std::vector<std::vector<uint32_t>> by_depth;
        scan_consts(b, 0, by_depth);
        size_t n = 0;
        for (size_t d = 0; d < by_depth.size() && (d <= 2 || m_scan_loop); d++)
            for (uint32_t s : by_depth[d]) if (n < JIT_MAX_ENTRY_K - 1) { m_hoist.insert(s); n++; }
    }
    bool add_entry_const(uint32_t dst, u64 k) {
        if (k > 0x7fffffffu || m_fn->m_entry_k.size() >= 2 * JIT_MAX_ENTRY_K) return false;
        m_fn->m_entry_k.push_back(dst);
        m_fn->m_entry_k.push_back(k);
        return true;
    }

    /* the parallel move `dsts[i] := srcs[i]` followed by `op` (`jmp_movN`, `tailcall_movN`) */
    jit_instr * emit_move_op(char const * op, std::vector<uint32_t> const & dsts, array_ref<arg> const & args) {
        if (!m_st.m_coarse || args.size() > 8) return nullptr;
        std::vector<std::pair<uint32_t, uint32_t>> mv;
        for (size_t i = 0; i < args.size(); i++) {
            uint32_t src = arg_slot(args[i]);
            if (src != dsts[i]) mv.push_back({dsts[i], src});
        }
        if (mv.empty()) return nullptr;
        std::vector<jit_instr> & code = m_fn->m_code;
        if (strcmp(op, "jmp_mov") == 0 && mv.size() <= 4 && !code.empty() && code.back().m_op == JIT_OP_store64 && at_fallthrough()) {
            jit_instr & in = code.back();
            in.m_op = m_st.op("st_jmp_mov" + std::to_string(mv.size()));
            for (size_t i = 0; i < mv.size(); i++) {
                in.m_ops[JIT_HOLE_X0 + i] = mv[i].first;
                in.m_ops[JIT_HOLE_X0 + 8 + i] = mv[i].second;
            }
            return &in;
        }
        jit_instr & in = emit(std::string(op) + std::to_string(mv.size()));
        for (size_t i = 0; i < mv.size(); i++) {
            in.m_ops[JIT_HOLE_X0 + i] = mv[i].first;
            in.m_ops[JIT_HOLE_X0 + 8 + i] = mv[i].second;
        }
        return &in;
    }

    void emit_const(uint32_t dst, u64 k) {
        if (m_st.m_coarse && m_hoist.count(dst) && add_entry_const(dst, k)) return;
        if (k <= 0x7fffffffu) emit(JIT_OP_movi, {dst, static_cast<uint32_t>(k)});
        else emit(JIT_OP_movk, {dst}).m_k = k;
    }
    void emit_const_obj(uint32_t dst, object * o) {
        if (is_scalar(o)) return emit_const(dst, reinterpret_cast<u64>(o));
        jit_instr & i = emit(JIT_OP_movk, {dst});
        i.m_k = reinterpret_cast<u64>(o);
    }

    /* `dsts[i] := args[i]` for all `i` at once */
    void parallel_move(std::vector<uint32_t> const & dsts, array_ref<arg> const & args) {
        bool conflict = false;
        for (size_t i = 0; i < args.size() && !conflict; i++)
            if (!arg_is_irrelevant(args[i])) {
                uint32_t s = slot(arg_var_id(args[i]));
                if (s != dsts[i] && std::find(dsts.begin(), dsts.end(), s) != dsts.end()) conflict = true;
            }
        if (!conflict) {
            for (size_t i = 0; i < args.size(); i++) {
                if (arg_is_irrelevant(args[i])) emit(JIT_OP_movi, {dsts[i], 1});
                else if (slot(arg_var_id(args[i])) != dsts[i]) emit(JIT_OP_mov, {dsts[i], slot(arg_var_id(args[i]))});
            }
            return;
        }
        uint32_t max_dst = 0;
        for (uint32_t d : dsts) max_dst = std::max(max_dst, d);
        std::vector<uint32_t> tmps;
        for (size_t i = 0; i < args.size(); i++) {
            uint32_t t = temp();
            while (t <= max_dst) t = temp();
            tmps.push_back(t);
            if (arg_is_irrelevant(args[i])) emit(JIT_OP_movi, {tmps[i], 1});
            else emit(JIT_OP_mov, {tmps[i], slot(arg_var_id(args[i]))});
        }
        for (size_t i = 0; i < args.size(); i++) emit(JIT_OP_mov, {dsts[i], tmps[i]});
    }

    jit_site & new_site(name const & fn, b_obj_arg mod) {
        m_st.m_sites.emplace_back();
        jit_site & s = m_st.m_sites.back();
        s.m_fn = fn;
        s.m_mod = object_ref(mod, true);
        return s;
    }
    jit_instr & emit_helper(uint32_t dst, u64 (*h)(u64, u64 *), jit_site & s, jit_op op = JIT_OP_helper) {
        jit_instr & i = emit(op, {dst});
        i.m_f = reinterpret_cast<void *>(h);
        i.m_k = reinterpret_cast<u64>(&s);
        return i;
    }

public:
    jit_fn * get_fn(decl const & d) {
        auto it = m_st.m_fns.find(d.raw());
        if (it != m_st.m_fns.end()) return it->second;
        if (g_jit_num_fns >= JIT_MAX_FNS) throw exception("JIT: too many functions");
        jit_fn * f = new jit_fn(g_jit_num_fns, d, m_interp.m_env, m_interp.m_opts);
        g_jit_fn_table[g_jit_num_fns++] = f;
        f->m_num_params = decl_params(d).size(); // `jit_cstub_m` reads it before the first call
        m_st.m_fns[d.raw()] = f;
        if (g_jit_mode == jit_mode::eager || m_st.m_eager_link) {
            m_batch.push_back(f);
        } else {
            // linked on its first call, see `link`
            jit_write_op(f->m_rt->link, JIT_OP_link);
            __atomic_store_n(&f->m_rt->code, f->m_rt->link, __ATOMIC_RELEASE);
        }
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
        case type::UInt8: return JIT_OP_ncall0_u8 - JIT_OP_ncall0_u64;
        case type::UInt16: return JIT_OP_ncall0_u16 - JIT_OP_ncall0_u64;
        case type::UInt32: return JIT_OP_ncall0_u32 - JIT_OP_ncall0_u64;
        default: return 0;
        }
    }

    /* `dst := f(args)` for a native function `f` with integer-class parameters */
    bool try_ncall(uint32_t dst, void * f, type ret, std::vector<uint32_t> const & args) {
        if (args.size() > JIT_MAX_NCALL_ARGS) return false;
        static_assert(JIT_OP_ncall1_u64 - JIT_OP_ncall0_u64 == 4 && JIT_OP_ncall12_u8 - JIT_OP_ncall0_u64 == 4 * JIT_MAX_NCALL_ARGS + 3,
                      "`ncall<n>_<t>` ops are ordered by `n`, then by `t`");
        jit_instr & i = emit_op(JIT_OP_ncall0_u64 + 4 * args.size() + ncall_variant(ret), {dst});
        for (size_t k = 0; k < args.size(); k++) i.m_ops[JIT_HOLE_X0 + k] = args[k];
        i.m_f = f;
        return true;
    }

    void emit_slow_call(uint32_t dst, name const & fn, b_obj_arg mod, array_ref<arg> const & args) {
        jit_site & s = new_site(fn, mod);
        for (arg const & a : args)
            s.m_args.push_back(arg_is_irrelevant(a) ? UINT32_MAX : slot(arg_var_id(a)));
        emit_helper(dst, jit_helpers::call, s);
    }

    /* the stencil of an `extern` function, and the address of its C function or of the unboxed version
       of a compiled function */
    jit_native_target const & native_target(interpreter::symbol_cache_entry const & sym, name const & fn) {
        auto it = m_st.m_native_targets.find(sym.m_decl.raw());
        if (it != m_st.m_native_targets.end()) return it->second;
        jit_native_target t;
        t.m_decl = sym.m_decl;
        if (decl_tag(sym.m_decl) == decl_kind::Extern) {
            if (optional<std::string> cname = extern_c_name(sym.m_decl)) {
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

    void lower_call(uint32_t dst, type ty, name const & fn, b_obj_arg mod, array_ref<arg> const & args) {
        auto const & sym = m_interp.lookup_symbol(fn, mod);
        decl const & d = sym.m_decl;
        array_ref<param> const & ps = decl_params(d);
        if (ps.size() != args.size()) unsupported("arity mismatch");
        if (decl_tag(d) == decl_kind::Extern) {
            if (optional<std::string> cname = extern_c_name(d)) {
                std::vector<uint32_t> xs;
                bool int_class = type_is_int_class(decl_type(d));
                for (size_t i = 0; i < ps.size(); i++) {
                    type t = param_type(ps[i]);
                    if (t == type::Irrelevant || t == type::Void) continue;
                    if (!type_is_int_class(t)) int_class = false;
                    xs.push_back(arg_slot(args[i]));
                }
                jit_native_target const & t = native_target(sym, fn);
                int o = t.m_ext_op;
                if (o >= 0) {
                    jit_instr & i = emit_op(o, {dst});
                    for (size_t k = 0; k < xs.size(); k++) i.m_ops[JIT_HOLE_X0 + k] = xs[k];
                    return;
                }
                if (int_class && t.m_addr && try_ncall(dst, t.m_addr, decl_type(d), xs)) return;
            }
            if (sym.m_native.m_prim != prim_kind::none) unsupported("primitive without stencil");
            emit_slow_call(dst, fn, mod, args);
            return;
        }
        if (sym.m_native.m_addr) {
            // a compiled function: call its unboxed version
            bool int_class = type_is_int_class(decl_type(d));
            for (size_t i = 0; i < ps.size(); i++)
                if (!type_is_int_class(param_type(ps[i]))) int_class = false;
            if (int_class) {
                if (void * p = native_target(sym, fn).m_addr) {
                    std::vector<uint32_t> xs;
                    for (size_t i = 0; i < ps.size(); i++)
                        if (param_type(ps[i]) != type::Void) xs.push_back(arg_slot(args[i]));
                    if (try_ncall(dst, p, decl_type(d), xs)) return;
                }
            }
            emit_slow_call(dst, fn, mod, args);
            return;
        }
        // an interpreted function: compile it as well
        jit_fn * g = get_fn(d);
        if (args.size() >= 1 && args.size() <= JIT_MAX_CALL_ARGS) {
            std::vector<uint32_t> xs;
            for (arg const & a : args) xs.push_back(arg_slot(a));
            bool self = g_jit_mode == jit_mode::interp && g == m_fn;
            char const * op = self ? "pcallself" : g_jit_mode == jit_mode::interp ? "pcall" : "call";
            jit_instr & i = emit(op + std::to_string(args.size()), {dst, JIT_CALLEE_SLOT});
            for (size_t k = 0; k < xs.size(); k++) i.m_ops[JIT_HOLE_X0 + k] = xs[k];
            if (self) i.m_label = m_head_label;
            else i.m_callee = g;
            return;
        }
        for (size_t i = 0; i < args.size(); i++) {
            uint32_t to = JIT_CALLEE_SLOT | (i * 8);
            if (arg_is_irrelevant(args[i])) emit(JIT_OP_movi, {to, 1});
            else emit(JIT_OP_mov, {to, slot(arg_var_id(args[i]))});
        }
        jit_instr & i = emit(JIT_OP_call, {dst, JIT_CALLEE_SLOT});
        i.m_callee = g;
        (void)ty;
    }

    /* a closure of a native function or a JIT function, allocated inline */
    bool lower_pap(uint32_t dst, name const & fn, b_obj_arg mod, array_ref<arg> const & args) {
        auto const & sym = m_interp.lookup_symbol(fn, mod);
        decl const & d = sym.m_decl;
        unsigned arity = decl_params(d).size();
        size_t extra = 0;
        if (sym.m_native.m_addr) {
            jit_instr & ac = emit(JIT_OP_alloc_closure, {dst, arity, static_cast<uint32_t>(args.size())});
            ac.m_k = reinterpret_cast<u64>(sym.m_native.m_addr);
        } else {
            if (!closure_ok(d)) return false;
            jit_fn * g = get_fn(d);
            jit_instr & ac = emit(JIT_OP_alloc_closure, {dst, arity + 1, static_cast<uint32_t>(args.size() + 1)});
            ac.m_k = reinterpret_cast<u64>(jit_cstub(arity + 1));
            uint32_t t = temp();
            jit_instr & bx = emit(JIT_OP_movk, {t});
            bx.m_k = reinterpret_cast<u64>(box(g->m_index));
            emit(JIT_OP_store64, {dst, closure_field(0), t});
            extra = 1;
        }
        for (size_t k = 0; k < args.size(); k++)
            emit(JIT_OP_store64, {dst, closure_field(k + extra), arg_slot(args[k])});
        return true;
    }
public:
    /* whether a closure of `d` can enter `d` through the JIT, see `jit_cstub` */
    static bool closure_ok(decl const & d) {
        if (decl_tag(d) != decl_kind::Fun) return false;
        for (param const & p : decl_params(d))
            if (type_is_scalar(param_type(p))) return false;
        return true;
    }
private:
    static uint32_t closure_field(size_t i) { return offsetof(lean_closure_object, m_objs) + 8 * i; }

    void lower_load(uint32_t dst, type ty, name const & fn, b_obj_arg mod) {
        jit_site & s = new_site(fn, mod);
        s.m_type = ty;
        s.m_const_idx = g_jit_num_consts++;
        emit_helper(dst, jit_helpers::load, s, JIT_OP_ldconst).m_ops[1] = s.m_const_idx;
    }

    void emit_ctor_fields(uint32_t dst, array_ref<arg> const & args) {
        for (size_t i = 0; i < args.size(); i++)
            emit(JIT_OP_store64, {dst, static_cast<uint32_t>(8 + 8 * i), arg_slot(args[i])});
    }
    void emit_alloc_ctor(uint32_t dst, ctor_info const & c) {
        size_t tag = ctor_info_tag(c).get_small_value();
        size_t size = ctor_info_size(c).get_small_value();
        size_t usize = ctor_info_usize(c).get_small_value();
        size_t ssize = ctor_info_ssize(c).get_small_value();
        emit(JIT_OP_alloc_ctor, {dst, static_cast<uint32_t>(tag), static_cast<uint32_t>(size), static_cast<uint32_t>(usize * 8 + ssize)});
    }

    jit_op load_op(type t) {
        switch (t) {
        case type::Float: case type::UInt64: case type::USize: return JIT_OP_load64;
        case type::Float32: case type::UInt32: return JIT_OP_load32;
        case type::UInt16: return JIT_OP_load16;
        case type::UInt8: return JIT_OP_load8;
        default: unsupported("sproj type");
        }
    }
    jit_op store_op(type t) {
        switch (t) {
        case type::Float: case type::UInt64: case type::USize: return JIT_OP_store64;
        case type::Float32: case type::UInt32: return JIT_OP_store32;
        case type::UInt16: return JIT_OP_store16;
        case type::UInt8: return JIT_OP_store8;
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
            } else if (size_t n = expr_ctor_args(e).size(); m_st.m_coarse && n >= 1 && n <= 8 && n == ctor_info_size(c).get_small_value()) {
                std::vector<uint32_t> xs;
                for (arg const & a : expr_ctor_args(e)) xs.push_back(arg_slot(a));
                uint32_t ssz = ctor_info_usize(c).get_small_value() * 8 + ctor_info_ssize(c).get_small_value();
                jit_instr & in = emit("ctor" + std::to_string(n), {dst, static_cast<uint32_t>(ctor_info_tag(c).get_small_value()), ssz});
                for (size_t k = 0; k < n; k++) in.m_ops[JIT_HOLE_X0 + k] = xs[k];
            } else {
                emit_alloc_ctor(dst, c);
                emit_ctor_fields(dst, expr_ctor_args(e));
            }
            return;
        }
        case expr_kind::Reset:
            emit(JIT_OP_reset, {dst, slot(expr_reset_obj(e)), static_cast<uint32_t>(expr_reset_num_objs(e).get_small_value())});
            return;
        case expr_kind::Reuse: {
            uint32_t x = slot(expr_reuse_obj(e));
            ctor_info const & c = expr_reuse_ctor(e);
            if (size_t n = expr_reuse_args(e).size(); m_st.m_coarse && n >= 1 && n <= 8 && n == ctor_info_size(c).get_small_value()) {
                std::vector<uint32_t> xs;
                for (arg const & a : expr_reuse_args(e)) xs.push_back(arg_slot(a));
                uint32_t ssz = ctor_info_usize(c).get_small_value() * 8 + ctor_info_ssize(c).get_small_value();
                uint32_t tc = ctor_info_tag(c).get_small_value() | (expr_reuse_update_header(e) ? 0x100 : 0);
                jit_instr & in = emit("reuse" + std::to_string(n), {dst, x, tc, ssz});
                for (size_t k = 0; k < n; k++) in.m_ops[JIT_HOLE_X0 + k] = xs[k];
                return;
            }
            int32_t l_alloc = new_label(), l_done = new_label();
            emit(JIT_OP_br_scalar, {x}).m_label = l_alloc;
            if (expr_reuse_update_header(e)) emit(JIT_OP_set_tag, {x, static_cast<uint32_t>(ctor_info_tag(c).get_small_value())});
            emit(JIT_OP_mov, {dst, x});
            emit_jmp(l_done);
            place(l_alloc);
            emit_alloc_ctor(dst, c);
            place(l_done);
            emit_ctor_fields(dst, expr_reuse_args(e));
            return;
        }
        case expr_kind::Proj: {
            uint32_t x = slot(expr_proj_obj(e)), off = 8 + 8 * expr_proj_idx(e).get_small_value();
            if (m_st.m_coarse && fuse_load(dst, x, off)) return;
            emit(JIT_OP_load64, {dst, x, off});
            return;
        }
        case expr_kind::UProj:
            emit(JIT_OP_load64, {dst, slot(expr_uproj_obj(e)), static_cast<uint32_t>(8 + 8 * expr_uproj_idx(e).get_small_value())});
            return;
        case expr_kind::SProj: {
            size_t off = 8 + 8 * expr_sproj_idx(e).get_small_value() + expr_sproj_offset(e).get_small_value();
            emit(load_op(ty), {dst, slot(expr_sproj_obj(e)), static_cast<uint32_t>(off)});
            return;
        }
        case expr_kind::FAp:
            if (expr_fap_args(e).size()) lower_call(dst, ty, expr_fap_fun(e), expr_app_mod(e), expr_fap_args(e));
            else lower_load(dst, ty, expr_fap_fun(e), expr_app_mod(e));
            return;
        case expr_kind::PAp: {
            if (lower_pap(dst, expr_pap_fun(e), expr_app_mod(e), expr_pap_args(e))) return;
            jit_site & s = new_site(expr_pap_fun(e), expr_app_mod(e));
            for (arg const & a : expr_pap_args(e))
                s.m_args.push_back(arg_is_irrelevant(a) ? UINT32_MAX : slot(arg_var_id(a)));
            emit_helper(dst, jit_helpers::pap, s);
            return;
        }
        case expr_kind::Ap: {
            array_ref<arg> const & args = expr_ap_args(e);
            uint32_t f = slot(expr_ap_fun(e));
            size_t n = args.size();
            if (n <= 4) {
                static int const apply_ops[2][4] = {{JIT_OP_apply_1, JIT_OP_apply_2, JIT_OP_apply_3, JIT_OP_apply_4},
                                                    {JIT_OP_papply_1, JIT_OP_papply_2, JIT_OP_papply_3, JIT_OP_papply_4}};
                if (n == 0) unsupported("application without arguments");
                uint32_t xs[4];
                for (size_t k = 0; k < n; k++) xs[k] = arg_slot(args[k]);
                jit_instr & i = emit_op(apply_ops[g_jit_mode == jit_mode::interp][n - 1], {dst, f});
                for (size_t k = 0; k < n; k++) i.m_ops[JIT_HOLE_X0 + k] = xs[k];
            } else {
                std::vector<uint32_t> ts;
                for (size_t k = 0; k < n; k++) ts.push_back(temp());
                for (size_t k = 0; k < n; k++) {
                    if (arg_is_irrelevant(args[k])) emit(JIT_OP_movi, {ts[k], 1});
                    else emit(JIT_OP_mov, {ts[k], slot(arg_var_id(args[k]))});
                }
                emit(JIT_OP_apply_n, {dst, f, static_cast<uint32_t>(n), ts[0]});
            }
            return;
        }
        case expr_kind::Box: {
            uint32_t x = slot(expr_box_obj(e));
            switch (expr_box_type(e)) {
            case type::UInt8: case type::UInt16: case type::UInt32: emit(JIT_OP_box, {dst, x}); return;
            case type::UInt64: emit(JIT_OP_ext_lean_box_uint64, {dst, 0, 0, 0, 0, x}); return;
            case type::USize: emit(JIT_OP_ext_lean_box_usize, {dst, 0, 0, 0, 0, x}); return;
            case type::Float: emit(JIT_OP_box_float, {dst, x}); return;
            case type::Float32: emit(JIT_OP_box_float32, {dst, x}); return;
            case type::Struct: case type::Union: unsupported("box struct");
            default: if (dst != x) emit(JIT_OP_mov, {dst, x}); return;
            }
        }
        case expr_kind::Unbox: {
            uint32_t x = slot(expr_unbox_obj(e));
            switch (ty) {
            case type::UInt8: case type::UInt16: case type::UInt32: emit(JIT_OP_unbox, {dst, x}); return;
            case type::UInt64: emit(JIT_OP_ext_lean_unbox_uint64, {dst, 0, 0, 0, 0, x}); return;
            case type::USize: emit(JIT_OP_ext_lean_unbox_usize, {dst, 0, 0, 0, 0, x}); return;
            case type::Float: emit(JIT_OP_unbox_float, {dst, x}); return;
            case type::Float32: emit(JIT_OP_unbox_float32, {dst, x}); return;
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
                    if (!is_scalar(n.raw())) emit(JIT_OP_inc_ref, {dst});
                    return;
                default: unsupported("literal type");
                }
            }
            case lit_val_kind::Str:
                emit_const_obj(dst, lit_val_str(l).raw());
                emit(JIT_OP_inc_ref, {dst});
                return;
            case lit_val_kind::ByteArray:
                emit_const_obj(dst, lit_val_byte_array(l).raw());
                emit(JIT_OP_inc_ref, {dst});
                return;
            }
            unsupported("literal");
        }
        case expr_kind::IsShared: emit(JIT_OP_is_shared, {dst, slot(expr_is_shared_obj(e))}); return;
        case expr_kind::IsTaggedPtr: emit(JIT_OP_is_tagged_ptr, {dst, slot(expr_is_tagged_ptr_obj(e))}); return;
        }
        unsupported("expression");
    }

    /* `case` on the tag of an object as one `case_tagN` (bytecode only) */
    bool try_case_tag(uint32_t x, bool scalar, array_ref<alt_core> const & alts, size_t last) {
        if (scalar || !m_st.m_coarse || g_jit_mode != jit_mode::interp || last < 2) return false;
        unsigned n = 0;
        for (size_t i = 0; i < last; i++) n = std::max<unsigned>(n, ctor_info_tag(alt_core_ctor_info(alts[i])).get_small_value() + 1);
        if (n > 8) return false;
        n = std::max(n, 3u);
        int32_t l_next = new_label();
        std::vector<int32_t> xl(n, l_next);
        std::vector<int32_t> labels;
        for (size_t i = 0; i < last; i++) {
            labels.push_back(new_label());
            xl[ctor_info_tag(alt_core_ctor_info(alts[i])).get_small_value()] = labels[i];
        }
        jit_instr & in = emit("case_tag" + std::to_string(n), {x});
        in.m_xlabels = xl;
        place(l_next);
        fn_body const & last_body = alt_core_tag(alts[last]) == alt_core_kind::Default
            ? alt_core_default_cont(alts[last]) : alt_core_ctor_cont(alts[last]);
        lower_body(last_body);
        for (size_t i = 0; i < last; i++) {
            place(labels[i]);
            lower_body(alt_core_ctor_cont(alts[i]));
        }
        return true;
    }

    /* no jump lands at the next instruction */
    bool at_fallthrough() {
        for (int32_t p : m_fn->m_label_pos) if (p == static_cast<int32_t>(m_fn->m_code.size())) return false;
        return true;
    }
    /* merges `fp[dst] = *(fp[x] + off)` into a previous load from `fp[x]` */
    bool fuse_load(uint32_t dst, uint32_t x, uint32_t off) {
        std::vector<jit_instr> & code = m_fn->m_code;
        if (code.empty() || code.back().m_op != JIT_OP_load64 || code.back().m_ops[JIT_HOLE_B] != x ||
            code.back().m_ops[JIT_HOLE_A] == x || !at_fallthrough()) return false;
        jit_instr & in = code.back();
        in.m_op = JIT_OP_load64x2;
        in.m_ops[JIT_HOLE_X0] = dst;
        in.m_ops[JIT_HOLE_X1] = off;
        return true;
    }
    /* turns the previous instruction, a test with result `x`, into a test that also jumps to `l` if
       `x == tag` */
    bool fuse_test(uint32_t x, uint32_t tag, int32_t l) {
        std::vector<jit_instr> & code = m_fn->m_code;
        if (code.empty() || code.back().m_ops[0] != x || !at_fallthrough()) return false;
        jit_instr & in = code.back();
        std::string n = jit_stencils[in.m_op].m_name;
        int o;
        if (in.m_op == JIT_OP_is_shared || in.m_op == JIT_OP_is_tagged_ptr) {
            o = m_st.op(n + "_br");
            in.m_ops[JIT_HOLE_X0] = in.m_ops[JIT_HOLE_B];
        } else if (n.compare(0, 4, "ext_") == 0) {
            o = m_st.op("extbr_" + n.substr(4));
        } else {
            return false;
        }
        if (o < 0) return false;
        in.m_op = o;
        in.m_ops[JIT_HOLE_B] = tag;
        in.m_label = l;
        return true;
    }

    /* the JIT function of a tail call target, if it is interpreted */
    jit_fn * tail_callee(name const & fn, b_obj_arg mod, size_t nargs) {
        auto const & sym = m_interp.lookup_symbol(fn, mod);
        if (decl_tag(sym.m_decl) == decl_kind::Extern || sym.m_native.m_addr) return nullptr;
        if (decl_params(sym.m_decl).size() != nargs) return nullptr;
        return get_fn(sym.m_decl);
    }

    std::string src_tag(fn_body const & b) {
        switch (fn_body_tag(b)) {
        case fn_body_kind::VDecl: {
            expr const & e = fn_body_vdecl_expr(b);
            switch (expr_tag(e)) {
            case expr_kind::Ctor: return "ctor";
            case expr_kind::Reset: return "reset";
            case expr_kind::Reuse: return "reuse";
            case expr_kind::Proj: return "proj";
            case expr_kind::UProj: return "uproj";
            case expr_kind::SProj: return "sproj";
            case expr_kind::FAp: {
                if (!expr_fap_args(e).size()) return "const";
                auto const & sym = m_interp.lookup_symbol(expr_fap_fun(e), expr_app_mod(e));
                if (decl_tag(sym.m_decl) == decl_kind::Extern) return "fap extern " + jit_name_str(expr_fap_fun(e));
                if (sym.m_native.m_addr) return "fap native";
                return "fap interp";
            }
            case expr_kind::PAp: return "pap";
            case expr_kind::Ap: return "ap";
            case expr_kind::Box: return "box";
            case expr_kind::Unbox: return "unbox";
            case expr_kind::Lit: return "lit";
            case expr_kind::IsShared: return "isShared";
            case expr_kind::IsTaggedPtr: return "isTaggedPtr";
            }
            return "vdecl?";
        }
        case fn_body_kind::JDecl: return "jdecl";
        case fn_body_kind::Set: return "set";
        case fn_body_kind::SetTag: return "setTag";
        case fn_body_kind::USet: return "uset";
        case fn_body_kind::SSet: return "sset";
        case fn_body_kind::Inc: return "inc";
        case fn_body_kind::Dec: return "dec";
        case fn_body_kind::Del: return "del";
        case fn_body_kind::Case: return "case";
        case fn_body_kind::Ret: return "ret";
        case fn_body_kind::Jmp: return "jmp";
        case fn_body_kind::Unreachable: return "unreachable";
        }
        return "?";
    }

    void lower_body(fn_body const & b0) {
        std::reference_wrapper<fn_body const> b(b0);
        while (true) {
            m_cur_temps = 0;
            if (m_st.m_opcount) set_src(src_tag(b));
            switch (fn_body_tag(b)) {
            case fn_body_kind::VDecl: {
                expr const & e = fn_body_vdecl_expr(b);
                fn_body const & cont = fn_body_vdecl_cont(b);
                if (expr_tag(e) == expr_kind::FAp && expr_fap_args(e).size() &&
                    fn_body_tag(cont) == fn_body_kind::Ret && !arg_is_irrelevant(fn_body_ret_arg(cont)) &&
                    arg_var_id(fn_body_ret_arg(cont)) == fn_body_vdecl_var(b)) {
                    array_ref<arg> const & args = expr_fap_args(e);
                    std::vector<uint32_t> dsts;
                    for (size_t i = 0; i < args.size(); i++) dsts.push_back(i * 8);
                    if (expr_fap_fun(e) == m_fn->m_name) {
                        if (jit_instr * in = emit_move_op("jmp_mov", dsts, args)) { in->m_label = m_entry_label; return; }
                        parallel_move(dsts, args);
                        emit_jmp(m_entry_label);
                        return;
                    }
                    if (jit_fn * g = tail_callee(expr_fap_fun(e), expr_app_mod(e), args.size())) {
                        if (jit_instr * in = emit_move_op("tailcall_mov", dsts, args)) { in->m_callee = g; return; }
                        parallel_move(dsts, args);
                        emit(JIT_OP_tailcall).m_callee = g;
                        return;
                    }
                }
                if (m_st.m_coarse && expr_tag(e) == expr_kind::Proj && fn_body_tag(cont) == fn_body_kind::Inc &&
                    fn_body_inc_var(cont) == fn_body_vdecl_var(b) && fn_body_inc_val(cont).get_small_value() == 1) {
                    emit(JIT_OP_proj_inc, {slot(fn_body_vdecl_var(b)), slot(expr_proj_obj(e)), static_cast<uint32_t>(8 + 8 * expr_proj_idx(e).get_small_value())});
                    b = fn_body_inc_cont(cont);
                    break;
                }
                size_t before = m_fn->m_code.size();
                lower_expr(slot(fn_body_vdecl_var(b)), fn_body_vdecl_type(b), e);
                if (m_st.m_coarse && m_fn->m_code.size() > before && m_fn->m_code.back().m_op == JIT_OP_ldconst && fn_body_tag(cont) == fn_body_kind::Inc &&
                    fn_body_inc_var(cont) == fn_body_vdecl_var(b) && fn_body_inc_val(cont).get_small_value() == 1) {
                    m_fn->m_code.back().m_op = JIT_OP_ldconst_inc;
                    b = fn_body_inc_cont(cont);
                    break;
                }
                b = cont;
                break;
            }
            case fn_body_kind::JDecl: {
                int32_t l = new_label();
                m_jps.insert({fn_body_jdecl_id(b).get_small_value(), {l, fn_body_jdecl_params(b)}});
                lower_body(fn_body_jdecl_cont(b));
                place(l);
                b = fn_body_jdecl_body(b);
                break;
            }
            case fn_body_kind::Set:
                emit(JIT_OP_store64, {slot(fn_body_set_var(b)), static_cast<uint32_t>(8 + 8 * fn_body_set_idx(b).get_small_value()),
                                 arg_slot(fn_body_set_arg(b))});
                b = fn_body_set_cont(b);
                break;
            case fn_body_kind::SetTag:
                emit(JIT_OP_set_tag, {slot(fn_body_set_tag_var(b)), static_cast<uint32_t>(fn_body_set_tag_cidx(b).get_small_value())});
                b = fn_body_set_tag_cont(b);
                break;
            case fn_body_kind::USet:
                emit(JIT_OP_store64, {slot(fn_body_uset_target(b)), static_cast<uint32_t>(8 + 8 * fn_body_uset_idx(b).get_small_value()),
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
                if (n == 1) emit(checked ? JIT_OP_inc : JIT_OP_inc_ref, {x});
                else if (n > 1) emit(checked ? JIT_OP_inc_n : JIT_OP_inc_ref_n, {x, static_cast<uint32_t>(n)});
                b = fn_body_inc_cont(b);
                break;
            }
            case fn_body_kind::Dec: {
                uint32_t x = slot(fn_body_dec_var(b));
                size_t n = fn_body_dec_val(b).get_small_value();
                bool checked = get_bool_field(b.get().raw(), 3);
                for (size_t i = 0; i < n; i++) {
                    std::vector<jit_instr> & code = m_fn->m_code;
                    if (m_st.m_coarse && !code.empty() && (code.back().m_op == JIT_OP_dec || code.back().m_op == JIT_OP_dec_ref) && at_fallthrough()) {
                        code.back().m_op = JIT_OP_dec2;
                        code.back().m_ops[JIT_HOLE_B] = x;
                        continue;
                    }
                    emit(checked ? JIT_OP_dec : JIT_OP_dec_ref, {x});
                }
                b = fn_body_dec_cont(b);
                break;
            }
            case fn_body_kind::Del:
                emit(JIT_OP_del, {slot(fn_body_del_var(b))});
                b = fn_body_del_cont(b);
                break;
            case fn_body_kind::Case: {
                array_ref<alt_core> const & alts = fn_body_case_alts(b);
                uint32_t x = slot(fn_body_case_var(b));
                bool scalar = type_is_scalar(fn_body_case_var_type(b));
                if (alts.size() == 0) { emit(JIT_OP_unreachable); return; }
                // test all alternatives but the last one, which is the fallthrough
                size_t last = alts.size() - 1;
                for (size_t i = 0; i < alts.size(); i++)
                    if (alt_core_tag(alts[i]) == alt_core_kind::Default) { last = i; break; }
                std::vector<int32_t> labels;
                if (try_case_tag(x, scalar, alts, last)) return;
                for (size_t i = 0; i < last; i++) {
                    labels.push_back(new_label());
                    uint32_t tag = ctor_info_tag(alt_core_ctor_info(alts[i])).get_small_value();
                    if (i == 0 && scalar && m_st.m_coarse && fuse_test(x, tag, labels[i])) continue;
                    emit(scalar ? JIT_OP_br_eq : JIT_OP_br_tag_eq, {x, tag}).m_label = labels[i];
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
                std::vector<jit_instr> & code = m_fn->m_code;
                if (arg_is_irrelevant(a)) emit(JIT_OP_reti, {1});
                else if (m_st.m_coarse && !code.empty() && (code.back().m_op == JIT_OP_inc || code.back().m_op == JIT_OP_inc_ref) &&
                         code.back().m_ops[0] == slot(arg_var_id(a)) && at_fallthrough())
                    code.back().m_op = JIT_OP_inc_ret;
                else emit(JIT_OP_ret, {slot(arg_var_id(a))});
                return;
            }
            case fn_body_kind::Jmp: {
                auto it = m_jps.find(fn_body_jmp_jp(b).get_small_value());
                if (it == m_jps.end()) unsupported("unknown join point");
                std::vector<uint32_t> dsts;
                for (param const & p : it->second.second) dsts.push_back(slot(param_var(p)));
                if (jit_instr * in = emit_move_op("jmp_mov", dsts, fn_body_jmp_args(b))) { in->m_label = it->second.first; return; }
                parallel_move(dsts, fn_body_jmp_args(b));
                emit_jmp(it->second.first);
                return;
            }
            case fn_body_kind::Unreachable:
                emit(JIT_OP_unreachable);
                return;
            }
        }
    }

    void lower_fn(jit_fn * f) {
        m_fn = f;
        f->m_code.swap(m_st.m_code_buf); f->m_code.clear();
        f->m_label_pos.swap(m_st.m_label_buf); f->m_label_pos.clear();
        m_jps.clear();
        m_max_temps = m_cur_temps = 0;
        decl const & d = f->m_decl;
        array_ref<param> const & ps = decl_params(d);
        f->m_num_params = ps.size();
        try {
            if (decl_tag(d) != decl_kind::Fun) unsupported("not a function");
            if (m_st.m_limit >= 0 && static_cast<long>(m_st.m_stats.m_fns + m_lowered++) >= m_st.m_limit) unsupported("LEAN_JIT_LIMIT");
            for (size_t i = 0; i < ps.size(); i++) {
                if (param_var(ps[i]).get_small_value() != i + 1) unsupported("parameter numbering");
                (void)param_type(ps[i]);
            }
            m_num_vars = decl_max_var(d).get_small_value() + 1;
            m_box0_slot = (m_num_vars - 1) * 8;
            m_box0_used = false;
            f->m_entry_k.clear();
            if (m_st.m_coarse) choose_hoisted(decl_fun_body(d));
            if (m_st.m_opcount) set_src("entry");
            if (m_st.m_stats_on) emit(JIT_OP_count).m_k = reinterpret_cast<u64>(&f->m_calls);
            m_head_label = new_label();
            place(m_head_label);
            size_t enter_idx = m_fn->m_code.size();
            // bytecode checks the stacks in `jit_interp_enter` and `pcallN`
            bool interp = g_jit_mode == jit_mode::interp;
            jit_instr & en = emit(JIT_OP_enter, {});
            en.m_f = reinterpret_cast<void *>(&jit_helpers::stack_overflow);
            m_entry_label = new_label();
            place(m_entry_label);
            if (g_jit_mode == jit_mode::tier) emit(JIT_OP_tier).m_k = reinterpret_cast<u64>(f->m_rt);
            lower_body(decl_fun_body(d));
            size_t nk = f->m_entry_k.size() / 2;
            if (nk) {
                jit_instr & en2 = m_fn->m_code[enter_idx];
                en2.m_op = m_st.op((interp ? "ldk" : "enter_k") + std::to_string(nk));
                for (size_t i = 0; i < nk; i++) {
                    en2.m_ops[JIT_HOLE_X0 + i] = f->m_entry_k[2 * i];
                    en2.m_ops[JIT_HOLE_X0 + 8 + i] = f->m_entry_k[2 * i + 1];
                }
            } else if (interp) {
                m_fn->m_code.erase(m_fn->m_code.begin() + enter_idx);
                for (int32_t & p : m_fn->m_label_pos) if (p > static_cast<int32_t>(enter_idx)) p--;
            }
            f->m_frame_bytes = (m_num_vars + m_max_temps) * 8;
            // the return record of `pcallN`
            if (g_jit_mode == jit_mode::interp) f->m_frame_bytes += JIT_RECORD;
            if (f->m_frame_bytes > JIT_MAX_FRAME) unsupported("frame size");
        } catch (jit_unsupported & ex) {
            to_interp_thunk(f, ex.m_msg);
        } catch (exception & ex) {
            to_interp_thunk(f, ex.what());
        }
    }

    /* the code of a function that the JIT cannot lower: it calls the interpreter */
    void to_interp_thunk(jit_fn * f, std::string const & why) {
        if (m_st.m_dump) fprintf(stderr, "[jit] %s: left to the interpreter (%s)\n", jit_name_str(f->m_name).c_str(), why.c_str());
        m_st.m_stats.m_unsupported++;
        f->m_supported = false;
        f->m_code.clear();
        f->m_label_pos.clear();
        m_num_vars = std::max<unsigned>(f->m_num_params, 1);
        jit_site & s = new_site(f->m_name, box(0));
        s.m_callee = f;
        emit_helper(0, jit_helpers::interp, s);
        emit(JIT_OP_ret, {0});
        f->m_frame_bytes = m_num_vars * 8;
    }

    /* -----------------------------------------------------------------------------------------
       Copy and patch */
    uint32_t resolve(jit_fn * f, uint32_t v) {
        return (v & JIT_CALLEE_SLOT) ? f->m_frame_bytes + (v & ~JIT_CALLEE_SLOT) : v;
    }

    void patch(uint8_t * p, uint8_t type, u64 s, int64_t addend, bool code_target) {
        int64_t v;
        switch (type) {
        case 1: { u64 w = s + addend; memcpy(p, &w, 8); return; }
        case 2: case 4: {
            v = static_cast<int64_t>(s) + addend - reinterpret_cast<int64_t>(p);
            if (v != static_cast<int32_t>(v)) {
                if (!code_target) throw exception("JIT: data out of rel32 range");
                s = reinterpret_cast<u64>(m_st.m_mem.trampoline(reinterpret_cast<void *>(s)));
                v = static_cast<int64_t>(s) + addend - reinterpret_cast<int64_t>(p);
                if (v != static_cast<int32_t>(v)) throw exception("JIT: trampoline out of rel32 range");
            }
            int32_t w = v;
            memcpy(p, &w, 4);
            return;
        }
        case 10: {
            v = s + addend;
            if (v < 0 || v > static_cast<int64_t>(UINT32_MAX)) throw exception("JIT: operand out of u32 range");
            uint32_t w = v;
            memcpy(p, &w, 4);
            return;
        }
        case 11: {
            v = s + addend;
            if (v != static_cast<int32_t>(v)) throw exception("JIT: operand out of i32 range");
            int32_t w = v;
            memcpy(p, &w, 4);
            return;
        }
        }
        throw exception("JIT: unknown relocation");
    }

    static uint32_t operand_mask(uint16_t op) { return jit_stencils[op].m_holes & ~(1u << JIT_HOLE_CONTINUE); }

    /* In `LEAN_JIT=interp`, an instruction that reads the slot operand `A` of the instruction right
       before it reads it from `acc` (the `_r` ops), unless a branch can reach it */
    void use_acc(jit_fn * f) {
        static bool const * const a_imm = [] {
            static bool t[JIT_OP_COUNT] = {};
#define JIT_A_IMM_SET(n) t[JIT_OP_##n] = true;
            JIT_A_IMM(JIT_A_IMM_SET)
#undef JIT_A_IMM_SET
            return t;
        }();
        std::vector<jit_instr> & code = f->m_code;
        std::vector<bool> & target = m_st.m_fall_buf;
        target.assign(code.size() + 1, false);
        for (int32_t p : f->m_label_pos) if (p >= 0) target[p] = true;
        for (size_t i = 1; i < code.size(); i++) {
            jit_instr const & p = code[i - 1];
            jit_instr & in = code[i];
            if (target[i] || !(operand_mask(p.m_op) & 1) || a_imm[p.m_op]) continue;
            uint32_t r = p.m_ops[JIT_HOLE_A];
            uint16_t op = in.m_op;
            int to = -1;
            switch (op) {
            case JIT_OP_br_eq: to = JIT_OP_br_eq_r; break;
            case JIT_OP_br_ne: to = JIT_OP_br_ne_r; break;
            case JIT_OP_br_tag_eq: to = JIT_OP_br_tag_eq_r; break;
            case JIT_OP_br_tag_ne: to = JIT_OP_br_tag_ne_r; break;
            case JIT_OP_br_scalar: to = JIT_OP_br_scalar_r; break;
            case JIT_OP_inc: to = JIT_OP_inc_r; break;
            case JIT_OP_inc_ref: to = JIT_OP_inc_ref_r; break;
            case JIT_OP_dec: to = JIT_OP_dec_r; break;
            case JIT_OP_dec_ref: to = JIT_OP_dec_ref_r; break;
            case JIT_OP_ret: to = JIT_OP_ret_r; break;
            case JIT_OP_store64: to = JIT_OP_store64_r; break;
            case JIT_OP_store8: to = JIT_OP_store8_r; break;
            default: break;
            }
            if (to >= 0) { if (in.m_ops[JIT_HOLE_A] == r) in.m_op = to; continue; }
            switch (op) {
            case JIT_OP_is_shared: to = JIT_OP_is_shared_r; break;
            case JIT_OP_is_tagged_ptr: to = JIT_OP_is_tagged_ptr_r; break;
            case JIT_OP_unbox: to = JIT_OP_unbox_r; break;
            case JIT_OP_load64: to = JIT_OP_load64_r; break;
            case JIT_OP_load8: to = JIT_OP_load8_r; break;
            default: break;
            }
            if (to >= 0) { if (in.m_ops[JIT_HOLE_B] == r) in.m_op = to; continue; }
            char const * name = jit_stencils[op].m_name;
            // the coarse ops, see `case_tagN_r` in `stencils.c`
            int hole = -1;
            switch (op) {
            case JIT_OP_case_tag3: case JIT_OP_case_tag4: case JIT_OP_case_tag5: case JIT_OP_case_tag6:
            case JIT_OP_case_tag7: case JIT_OP_case_tag8: case JIT_OP_dec2: case JIT_OP_inc_ret: hole = JIT_HOLE_A; break;
            case JIT_OP_load64x2: case JIT_OP_proj_inc: hole = JIT_HOLE_B; break;
            case JIT_OP_is_shared_br: case JIT_OP_is_tagged_ptr_br: hole = JIT_HOLE_X0; break;
            default: break;
            }
            if (hole >= 0) {
                if (in.m_ops[hole] == r) in.m_op = m_st.op(std::string(name) + "_r");
                continue;
            }
            if (strncmp(name, "jmp_mov", 7) == 0 || strncmp(name, "tailcall_mov", 12) == 0) {
                // a parallel move loads all sources first, so the pair with the source in `acc` can go first
                unsigned n = name[strlen(name) - 1] - '0';
                for (unsigned k = 0; k < n; k++) {
                    if (in.m_ops[JIT_HOLE_X0 + 8 + k] != r) continue;
                    std::swap(in.m_ops[JIT_HOLE_X0], in.m_ops[JIT_HOLE_X0 + k]);
                    std::swap(in.m_ops[JIT_HOLE_X0 + 8], in.m_ops[JIT_HOLE_X0 + 8 + k]);
                    in.m_op = m_st.op(std::string(name) + "_r");
                    break;
                }
                continue;
            }
            // `ext_f_r0`, `ext_f_r1`, `extbr_f_r0`, `extbr_f_r1`: generated for some `f`
            if (strncmp(name, "ext_", 4) != 0 && strncmp(name, "extbr_", 6) != 0) continue;
            for (unsigned k = 0; k < 2; k++) {
                if (!(operand_mask(op) & (1u << (JIT_HOLE_X0 + k))) || in.m_ops[JIT_HOLE_X0 + k] != r) continue;
                int o = m_st.op(std::string(name) + "_r" + std::to_string(k));
                if (o >= 0) { in.m_op = o; break; }
            }
        }
    }

    /* the bytecode of `f`: per instruction the op, then one word per hole of the op */
    void encode(jit_fn * f) {
        if (g_jit_mode == jit_mode::interp) use_acc(f);
        size_t n = f->m_code.size();
        std::vector<int32_t> & word_of = m_st.m_word_buf;
        std::vector<bool> & fall = m_st.m_fall_buf;
        word_of.assign(n + 1, -1);
        fall.assign(n, false);
        // a jump to the next instruction disappears
        for (size_t i = n; i-- > 0;) {
            jit_instr const & in = f->m_code[i];
            if (in.m_op != JIT_OP_jmp) continue;
            size_t to = f->m_label_pos[in.m_label];
            bool ft = to > i;
            for (size_t k = i + 1; ft && k < to; k++) ft = fall[k];
            fall[i] = ft;
        }
        size_t w = 0, nk = 0;
        constexpr uint32_t pool_holes = (1u << JIT_HOLE_K) | (1u << JIT_HOLE_F);
        for (size_t i = 0; i < n; i++) {
            word_of[i] = w;
            if (fall[i]) continue;
            uint32_t mask = operand_mask(f->m_code[i].m_op);
            w += JIT_OPW + __builtin_popcount(mask);
            nk += __builtin_popcount(mask & pool_holes);
        }
        word_of[n] = w;
        f->m_bc.reserve(w);
        // the handler of each instruction: `a__b__c` or `a__b` for an instruction `a` whose next instructions
        // in the bytecode are `b` and `c`, see `fused_ops.h`
        std::vector<unsigned> & hop = m_st.m_hop_buf;
        hop.assign(n, 0);
        size_t nx = n, nx2 = n; // the next and second next instruction in the bytecode
        for (size_t i = n; i-- > 0;) {
            if (fall[i]) continue;
            uint16_t a = f->m_code[i].m_op;
            hop[i] = a;
            if (!m_st.m_fuse.empty() && nx < n) {
                uint16_t b = f->m_code[nx].m_op;
                auto it = nx2 < n ? m_st.m_fuse.find(jit_state::fuse_key(a, b, f->m_code[nx2].m_op)) : m_st.m_fuse.end();
                if (it == m_st.m_fuse.end()) it = m_st.m_fuse.find(jit_state::fuse_key(a, b, 0xffff));
                if (it != m_st.m_fuse.end()) hop[i] = it->second;
            }
            nx2 = nx; nx = i;
        }
        f->m_consts.reserve(nk);
        for (size_t i = 0; i < n; i++) {
            if (fall[i]) continue;
            jit_instr & in = f->m_code[i];
            in.m_ops[JIT_HOLE_E] = f->m_frame_bytes;
            uint32_t mask = operand_mask(in.m_op);
            if (m_st.m_opcount) {
                f->m_bc_src.resize(f->m_bc.size() + 1); f->m_bc_src.back() = in.m_src;
                f->m_bc_op.resize(f->m_bc.size() + 1); f->m_bc_op.back() = in.m_op;
            }
            f->m_bc.resize(f->m_bc.size() + JIT_OPW);
            uint32_t * opw = f->m_bc.data() + f->m_bc.size() - JIT_OPW;
            if (m_st.m_opcount) { u64 h = reinterpret_cast<u64>(&jit_counting); memcpy(opw, &h, 8); }
            else jit_write_op(opw, hop[i]);
            for (uint32_t m = mask; m; m &= m - 1) {
                unsigned h = __builtin_ctz(m);
                uint32_t v;
                if (h >= JIT_HOLE_X0 && h - JIT_HOLE_X0 < in.m_xlabels.size())
                    v = static_cast<uint32_t>(word_of[f->m_label_pos[in.m_xlabels[h - JIT_HOLE_X0]]] - word_of[i]);
                else if (h < JIT_NUM_OPERANDS) v = resolve(f, in.m_ops[h]);
                else if (h == JIT_HOLE_K) { v = f->m_consts.size(); f->m_consts.push_back(in.m_k); }
                else if (h == JIT_HOLE_F) { v = f->m_consts.size(); f->m_consts.push_back(reinterpret_cast<u64>(in.m_f)); }
                else if (h == JIT_HOLE_FN) v = in.m_callee->m_index;
                else if (h == JIT_HOLE_TARGET) v = static_cast<uint32_t>(word_of[f->m_label_pos[in.m_label]] - word_of[i]);
                else throw exception("JIT: unknown hole");
                f->m_bc.push_back(v);
            }
        }
        f->m_code.clear(); f->m_code.swap(m_st.m_code_buf);
        f->m_label_pos.clear(); f->m_label_pos.swap(m_st.m_label_buf);
        if (m_st.m_opcount) {
            f->m_bc_src.resize(f->m_bc.size());
            f->m_bc_op.resize(f->m_bc.size());
            f->m_bc_counts.assign(f->m_bc.size(), 0);
            m_st.m_bc_fns[reinterpret_cast<uintptr_t>(f->m_bc.data())] = f;
        }
        jit_publish_bc(f);
        m_st.m_stats.m_bc_bytes += f->m_bc.size() * 4 + f->m_consts.size() * 8;
    }

    /* Unwind info. At every stencil boundary the stack is as at function entry, so the CFI program of a
       function is the concatenation of the programs of its stencils, each preceded by an advance to the
       stencil and by a reset of the CFA and of the registers stencils save. */
    static void cfi_advance(std::vector<uint8_t> & p, size_t d) {
        if (d == 0) return;
        if (d < 64) { p.push_back(0x40 | d); return; }
        if (d < 256) { p.push_back(0x02); p.push_back(d); return; }
        if (d < 65536) { p.push_back(0x03); p.push_back(d & 0xff); p.push_back(d >> 8); return; }
        p.push_back(0x04); for (int i = 0; i < 4; i++) p.push_back((d >> (8 * i)) & 0xff);
    }
    static void put32(std::vector<uint8_t> & b, size_t at, uint32_t v) { memcpy(b.data() + at, &v, 4); }

    struct unwind_fn { uint8_t * m_base; size_t m_size; std::vector<std::pair<size_t, uint16_t>> m_stencils; };

    /* `.eh_frame` contents: one CIE, one FDE per function, a zero terminator */
    void register_unwind_info(std::vector<unwind_fn> const & fns) {
        std::vector<uint8_t> eh(jit_cie, jit_cie + sizeof(jit_cie));
        std::vector<size_t> pc_fields;
        for (unwind_fn const & u : fns) {
            std::vector<uint8_t> prog;
            size_t cur = 0;
            bool dirty = false;
            for (auto const & [at, op] : u.m_stencils) {
                jit_stencil const & st = jit_stencils[op];
                if (dirty) {
                    cfi_advance(prog, at - cur); cur = at;
                    prog.push_back(0x0c); prog.push_back(7); prog.push_back(8); // def_cfa rsp+8
                    for (uint8_t r : jit_cfi_saved_regs) prog.push_back(0xc0 | r); // restore
                    dirty = false;
                }
                if (st.m_cfi_len == 0) continue;
                cfi_advance(prog, at - cur);
                prog.insert(prog.end(), st.m_cfi, st.m_cfi + st.m_cfi_len);
                cur = at + st.m_cfi_advance;
                dirty = true;
            }
            size_t fde = eh.size();
            size_t len = 4 + 4 + 4 + 1 + prog.size();
            size_t padded = (len + 4 + 7) / 8 * 8 - 4;
            eh.resize(fde + 4 + padded, 0); // DW_CFA_nop padding
            put32(eh, fde, padded);
            put32(eh, fde + 4, fde + 4);    // offset back to the CIE at 0
            pc_fields.push_back(fde + 8);
            put32(eh, fde + 12, u.m_size);
            eh[fde + 16] = 0;               // augmentation data length
            memcpy(eh.data() + fde + 17, prog.data(), prog.size());
        }
        eh.resize(eh.size() + 4, 0);
        uint8_t * mem = m_st.m_mem.data_alloc(eh.size());
        memcpy(mem, eh.data(), eh.size());
        for (size_t j = 0; j < fns.size(); j++) {
            int64_t d = fns[j].m_base - (mem + pc_fields[j]);
            if (d != static_cast<int32_t>(d)) throw exception("JIT: unwind info out of range");
            int32_t d32 = d;
            memcpy(mem + pc_fields[j], &d32, 4);
        }
        if (__unw_add_dynamic_eh_frame_section) __unw_add_dynamic_eh_frame_section(reinterpret_cast<uintptr_t>(mem));
        else __register_frame(mem);
    }

    /* copies stencil `st` to `at` and patches its relocations; `hole(h, code_target)` gives the value
       of hole `h` other than `K` (whose value is `k`) */
    template<class H> void patch_stencil(uint8_t * at, jit_stencil const & st, u64 const * k, H && hole) {
        memcpy(at, st.m_code, st.m_size);
        uint8_t * kslot = nullptr;
        for (uint32_t r = 0; r < st.m_num_relocs; r++) {
            jit_reloc const & rl = st.m_relocs[r];
            uint8_t * p = at + rl.m_offset;
            u64 s = 0;
            bool code_target = false;
            if (rl.m_kind == 0) {
                if (rl.m_index == JIT_HOLE_K) {
                    if (!kslot) { kslot = m_st.m_mem.data_alloc(8); memcpy(kslot, k, 8); }
                    s = reinterpret_cast<u64>(kslot);
                } else if (rl.m_index == JIT_HOLE_CONTINUE) {
                    s = reinterpret_cast<u64>(at + st.m_size); code_target = true;
                } else {
                    s = hole(rl.m_index, code_target);
                }
            } else if (rl.m_kind == 1) {
                s = reinterpret_cast<u64>(g_jit_extern_addrs[rl.m_index]); code_target = true;
            } else {
                s = reinterpret_cast<u64>(m_st.m_mem.blob(rl.m_index));
            }
            patch(p, rl.m_type, s, rl.m_addend, code_target);
        }
    }

    /* the machine entry of `g` for a call from machine code: its code, or a stub that runs its bytecode */
    u64 machine_entry(jit_fn * g) {
        if (u64 e = g->m_rt->native) return e;
        if (u64 e = g->m_rt->stub) return e;
        jit_stencil const & st = jit_stencils[(JIT_OP_bc_entry)];
        uint8_t * at = m_st.m_mem.code_alloc(st.m_size);
        u64 rt = reinterpret_cast<u64>(g->m_rt);
        patch_stencil(at, st, &rt, [&](unsigned, bool &) -> u64 { throw exception("JIT: unexpected hole in bc_entry"); });
        register_unwind_info({unwind_fn{at, st.m_size, {{0, static_cast<uint16_t>((JIT_OP_bc_entry))}}}});
        m_st.m_stats.m_stubs++;
        g->m_rt->stub = reinterpret_cast<u64>(at);
        return g->m_rt->stub;
    }

    /* copy and patch the bytecode of every function of the batch; the machine entry of a function is
       published only after all its code is patched */
    void emit_all() {
        // layout: the machine address of each bytecode word that starts an instruction
        std::vector<std::vector<uint8_t *>> addrs(m_batch.size());
        std::unordered_map<unsigned, size_t> in_batch;
        for (size_t j = 0; j < m_batch.size(); j++) {
            jit_fn * f = m_batch[j];
            in_batch[f->m_index] = j;
            size_t total = 0;
            std::vector<size_t> offs(f->m_bc.size() + 1, 0);
            for (size_t w = 0; w < f->m_bc.size(); w += JIT_OPW + __builtin_popcount(operand_mask(jit_read_op(&f->m_bc[w])))) {
                offs[w] = total;
                total += jit_stencils[jit_read_op(&f->m_bc[w])].m_size;
                m_st.m_stats.m_instrs++;
            }
            offs[f->m_bc.size()] = total;
            uint8_t * base = m_st.m_mem.code_alloc(total);
            addrs[j].resize(f->m_bc.size() + 1);
            for (size_t w = 0; w <= f->m_bc.size(); w++) addrs[j][w] = base + offs[w];
            m_st.m_stats.m_code_bytes += total;
        }
        std::vector<unwind_fn> unwind(m_batch.size());
        std::vector<uint8_t *> osr(m_batch.size(), nullptr);
        int tier_op = (JIT_OP_tier);
        for (size_t j = 0; j < m_batch.size(); j++) {
            jit_fn * f = m_batch[j];
            uint32_t const * bc = f->m_bc.data();
            size_t n = f->m_bc.size();
            unwind[j].m_base = addrs[j][0];
            unwind[j].m_size = addrs[j][n] - addrs[j][0];
            for (size_t w = 0; w < n; ) {
                uint16_t op = jit_read_op(bc + w);
                uint32_t mask = operand_mask(op);
                uint32_t vals[32];
                size_t k = w + JIT_OPW;
                for (unsigned h = 0; h < 32; h++)
                    if (mask & (1u << h)) vals[h] = bc[k++];
                jit_stencil const & st = jit_stencils[op];
                uint8_t * at = addrs[j][w];
                if (op == tier_op && !osr[j]) osr[j] = at;
                unwind[j].m_stencils.push_back({static_cast<size_t>(at - addrs[j][0]), op});
                u64 const * kv = (mask & (1u << JIT_HOLE_K)) ? &f->m_consts[vals[JIT_HOLE_K]] : nullptr;
                patch_stencil(at, st, kv, [&](unsigned h, bool & code_target) -> u64 {
                    if (h < JIT_NUM_OPERANDS) return vals[h];
                    code_target = true;
                    if (h == JIT_HOLE_F) return f->m_consts[vals[h]];
                    if (h == JIT_HOLE_TARGET) return reinterpret_cast<u64>(addrs[j][w + static_cast<int32_t>(vals[h])]);
                    if (h == JIT_HOLE_FN) {
                        auto it = in_batch.find(vals[h]);
                        if (it != in_batch.end()) return reinterpret_cast<u64>(addrs[it->second][0]);
                        return machine_entry(g_jit_fn_table[vals[h]]);
                    }
                    throw exception("JIT: unknown hole");
                });
                if (m_st.m_dump && getenv("LEAN_JIT_DUMP")[0] == '2') {
                    fprintf(stderr, "  %4zu %-24s", w, st.m_name);
                    for (unsigned h = 0; h < 32; h++)
                        if ((mask & (1u << h)) && h != JIT_HOLE_E) fprintf(stderr, " %u:%d", h, static_cast<int>(vals[h]));
                    fprintf(stderr, "\n");
                }
                w = k;
            }
            if (m_st.m_perf_map) {
                fprintf(m_st.m_perf_map, "%lx %lx jit:%s\n", reinterpret_cast<unsigned long>(addrs[j][0]),
                        static_cast<unsigned long>(addrs[j].back() - addrs[j][0]), jit_name_str(f->m_name).c_str());
                fflush(m_st.m_perf_map);
            }
            if (m_st.m_dump)
                fprintf(stderr, "[jit] %s: %zu bytecode words, %zu bytes, frame %u bytes at %p\n", jit_name_str(f->m_name).c_str(),
                        n, static_cast<size_t>(addrs[j].back() - addrs[j][0]), f->m_frame_bytes, static_cast<void *>(addrs[j][0]));
        }
        register_unwind_info(unwind);
        for (size_t j = 0; j < m_batch.size(); j++) {
            jit_rt * rt = m_batch[j]->m_rt;
            __atomic_store_n(&rt->osr, reinterpret_cast<u64>(osr[j]), __ATOMIC_RELEASE);
            __atomic_store_n(&rt->native, reinterpret_cast<u64>(addrs[j][0]), __ATOMIC_RELEASE);
        }
    }

public:
    /* machine code for `f`, which runs as bytecode */
    void tier_up(jit_fn * f) {
        scope_restore_num_heartbeats keep;
        auto t0 = std::chrono::steady_clock::now();
        m_batch = {f};
        emit_all();
        m_st.m_stats.m_tiered++;
        m_st.m_stats.m_emit_secs += std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    }

    jit_compiler(interpreter & i, jit_state & st): m_interp(i), m_st(st) {}

    /* bytecode for `f` and, in eager mode, for everything it calls */
    void link(jit_fn * f) {
        if (f->m_linked) return;
        // heartbeats count the allocations of the program, and the JIT's own allocations depend on when it compiles
        scope_restore_num_heartbeats keep;
        if (g_jit_mode == jit_mode::eager || m_st.m_eager_link) {
            if (std::find(m_batch.begin(), m_batch.end(), f) == m_batch.end()) m_batch.push_back(f);
            return run();
        }
        m_st.m_stats.m_fns++;
        if (!m_st.m_stats_on && !m_st.m_dump) return materialize(f);
        auto t0 = std::chrono::steady_clock::now();
        materialize(f);
        if (m_st.m_dump) fprintf(stderr, "[jit] link %s\n", jit_name_str(f->m_name).c_str());
        m_st.m_stats.m_lower_secs += std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    }

    void run() {
        scope_restore_num_heartbeats keep;
        auto t0 = std::chrono::steady_clock::now();
        for (size_t j = 0; j < m_batch.size(); j++) materialize(m_batch[j]);
        auto t1 = std::chrono::steady_clock::now();
        if (g_jit_mode == jit_mode::eager) emit_all();
        auto t2 = std::chrono::steady_clock::now();
        m_st.m_stats.m_fns += m_batch.size();
        m_st.m_stats.m_lower_secs += std::chrono::duration<double>(t1 - t0).count();
        m_st.m_stats.m_emit_secs += std::chrono::duration<double>(t2 - t1).count();
    }

    void materialize(jit_fn * f) {
        if (f->m_linked) return;
        lower_fn(f);
        encode(f);
    }
};

unsigned jit_link_threshold() { return g_jit_link_threshold; }

/* `LEAN_JIT_OPCOUNT`: counts the instruction at `ip` and returns the handler of its op */
extern "C" jit_interp_entry_t jit_count_op(uint32_t const * ip) {
    static thread_local jit_fn * last = nullptr;
    static thread_local uint32_t prev = ~0u, prev2 = ~0u;
    static thread_local uint32_t const * prev_next = nullptr;
    uintptr_t a = reinterpret_cast<uintptr_t>(ip);
    jit_fn * f = last;
    if (!f || a < reinterpret_cast<uintptr_t>(f->m_bc.data()) || a >= reinterpret_cast<uintptr_t>(f->m_bc.data() + f->m_bc.size())) {
        std::lock_guard<std::recursive_mutex> lock(g_jit->m_mutex);
        f = g_jit->bc_fn_at(a);
        if (!f) lean_internal_panic("LEAN_JIT_OPCOUNT: unknown instruction");
        last = f;
    }
    size_t w = ip - f->m_bc.data();
    uint32_t op = f->m_bc_op[w];
    {
        std::lock_guard<std::mutex> lock(g_jit->m_count_mutex);
        f->m_bc_counts[w]++;
        if (ip == prev_next) {
            g_jit->m_pair_counts[prev | static_cast<u64>(op) << 16]++;
            if (prev2 != ~0u) g_jit->m_triple_counts[prev2 | static_cast<u64>(prev) << 16 | static_cast<u64>(op) << 32]++;
            prev2 = prev;
        } else {
            prev2 = ~0u;
        }
    }
    prev = op;
    prev_next = ip + JIT_OPW + __builtin_popcount(jit_stencils[op].m_holes & ~(1u << JIT_HOLE_CONTINUE));
    return jit_handlers[op];
}

/* The JIT function of `d`, compiled with everything it calls; `nullptr` if the JIT leaves `d` to
   the interpreter. */
jit_fn * jit_get(interpreter & interp, decl const & d, bool loop) {
    if (!g_jit_stack) {
        try { jit_stack(); } catch (exception &) { return nullptr; } // the tree interpreter needs no value stack
    }
    std::lock_guard<std::recursive_mutex> lock(g_jit->m_mutex);
    auto it = g_jit->m_fns.find(d.raw());
    jit_fn * f;
    if (it != g_jit->m_fns.end()) {
        f = it->second;
    } else {
        jit_compiler c(interp, *g_jit);
        f = c.get_fn(d);
    }
    if (!f->m_linked) {
        if (g_jit_mode != jit_mode::eager && !g_jit->m_eager_link && !loop && ++f->m_link_calls < g_jit_link_threshold) return nullptr;
        jit_compiler c(interp, *g_jit);
        c.link(f);
    }
    return f->m_supported ? f : nullptr;
}

object * jit_mk_closure(interpreter & interp, decl const & d, unsigned n, object ** args) {
    if (!jit_compiler::closure_ok(d)) return nullptr;
    jit_fn * f;
    {
        std::lock_guard<std::recursive_mutex> lock(g_jit->m_mutex);
        auto it = g_jit->m_fns.find(d.raw());
        if (it != g_jit->m_fns.end()) {
            f = it->second;
        } else {
            if (g_jit_num_fns >= JIT_MAX_FNS) return nullptr;
            jit_compiler c(interp, *g_jit);
            f = c.get_fn(d);
            // without lazy linking, `get_fn` leaves `f` without code until `link`
            if (g_jit_mode == jit_mode::eager || g_jit->m_eager_link) c.link(f);
        }
    }
    if ((f->m_linked && !f->m_supported) || !jit_helpers::same_context(interp, f)) return nullptr;
    unsigned arity = decl_params(d).size() + 1;
    object * cls = alloc_closure(jit_cstub(arity), arity, n + 1);
    closure_set(cls, 0, box(f->m_index));
    for (unsigned i = 0; i < n; i++) closure_set(cls, i + 1, args[i]);
    return cls;
}

/* the call of the function of `rt` on the frame `fp`, see the `link` op: the call that reaches the link
   threshold links the function and enters its code, the calls before it run in the tree interpreter */
extern "C" u64 jit_link_call(jit_rt * rt, u64 * fp) {
    jit_fn * f = g_jit_fn_table[rt - jit_rt_table];
    interpreter * cur = g_interpreter;
    if (f->m_link_calls + 1 >= g_jit_link_threshold && cur && jit_helpers::same_context(*cur, f)) {
        // the call that links `f`: lower it and enter its code on the frame of the call
        {
            std::lock_guard<std::recursive_mutex> lock(g_jit->m_mutex);
            jit_compiler c(*cur, *g_jit);
            c.link(f);
        }
        return jit_run(f, fp);
    }
    size_t n = f->m_num_params;
    value * vals = static_cast<value *>(LEAN_ALLOCA(n * sizeof(value) + 1));
    for (size_t i = 0; i < n; i++) vals[i] = value(fp[i]);
    jit_stack()[0] = reinterpret_cast<u64>(fp); // the arguments are copied, so nested frames can start at `fp`
    if (cur && jit_helpers::same_context(*cur, f)) return jit_helpers::call_decl(*cur, f, vals);
    return interpreter::with_interpreter<u64>(f->m_env, f->m_opts, f->m_name, [&](interpreter & i) {
        return jit_helpers::call_decl(i, f, vals);
    });
}

/* compiles the function of `rt` at its tiering threshold, see the `tier` op */
extern "C" void jit_tier_up(jit_rt * rt) {
    std::lock_guard<std::recursive_mutex> lock(g_jit->m_mutex);
    if (rt->native) return;
    jit_compiler c(*g_interpreter, *g_jit);
    c.tier_up(g_jit_fn_table[rt - jit_rt_table]);
}

/* ---------------------------------------------------------------------------------------------
   Helpers */
static inline jit_site & to_site(u64 s) { return *reinterpret_cast<jit_site *>(s); }
static inline value site_arg(jit_site const & s, u64 * fp, size_t i) {
    return s.m_args[i] == UINT32_MAX ? value(box(0)) : value(*reinterpret_cast<u64 *>(reinterpret_cast<char *>(fp) + s.m_args[i]));
}

u64 jit_helpers::call(u64 site, u64 * fp) {
    jit_site & s = to_site(site);
    size_t n = s.m_args.size();
    value * vals = static_cast<value *>(LEAN_ALLOCA(n * sizeof(value)));
    for (size_t i = 0; i < n; i++) vals[i] = site_arg(s, fp, i);
    return g_interpreter->call_values(s.m_fn, s.m_mod.raw(), vals, n).m_num;
}

u64 jit_helpers::call_decl(interpreter & i, jit_fn * f, value const * vals) {
    return i.call_decl_values(f->m_decl, vals, f->m_num_params).m_num;
}

u64 jit_helpers::interp(u64 site, u64 * fp) {
    jit_site & s = to_site(site);
    jit_fn * f = s.m_callee;
    value * vals = static_cast<value *>(LEAN_ALLOCA(f->m_num_params * sizeof(value) + 1));
    for (size_t i = 0; i < f->m_num_params; i++) vals[i] = value(fp[i]);
    return g_interpreter->call_decl_values(f->m_decl, vals, f->m_num_params).m_num;
}

void jit_helpers::sync_consts(interpreter & i, u64 * hdr) {
    hdr[4] = reinterpret_cast<u64>(i.m_env.raw());
    hdr[5] = reinterpret_cast<u64>(i.m_opts.raw());
    size_t n = g_jit_num_consts.load(std::memory_order_relaxed);
    if (i.m_jit_num_consts < n) {
        size_t m = std::max<size_t>(64, i.m_jit_num_consts);
        while (m < n) m *= 2;
        std::unique_ptr<uint64[]> t(new uint64[2 * m]());
        if (i.m_jit_consts) memcpy(t.get(), i.m_jit_consts, 2 * i.m_jit_num_consts * sizeof(uint64));
        i.m_jit_consts = t.get();
        i.m_jit_num_consts = m;
        i.m_jit_const_tables.push_back(std::move(t));
    }
    hdr[1] = reinterpret_cast<u64>(i.m_jit_consts);
    hdr[3] = i.m_jit_num_consts;
}

u64 jit_helpers::load(u64 site, u64 *) {
    jit_site & s = to_site(site);
    interpreter & i = *g_interpreter;
    value v = i.load(s.m_fn, s.m_mod.raw(), s.m_type);
    u64 * hdr = jit_stack();
    sync_consts(i, hdr);
    i.m_jit_consts[2 * s.m_const_idx] = 1;
    i.m_jit_consts[2 * s.m_const_idx + 1] = v.m_num;
    return v.m_num;
}

u64 jit_helpers::pap(u64 site, u64 * fp) {
    jit_site & s = to_site(site);
    size_t n = s.m_args.size();
    object ** args = static_cast<object **>(LEAN_ALLOCA(n * sizeof(object *) + 1));
    for (size_t i = 0; i < n; i++) args[i] = site_arg(s, fp, i).m_obj;
    return reinterpret_cast<u64>(g_interpreter->mk_pap(s.m_fn, s.m_mod.raw(), n, args));
}

static object * jit_call_closure_ctx(jit_fn * f, object * const * args, size_t n) {
    return interpreter::with_interpreter<object *>(f->m_env, f->m_opts, f->m_name, [&](interpreter &) {
        return jit_call_closure_core(f, args, n);
    });
}

bool jit_helpers::same_context(interpreter & i, jit_fn * f) {
    return is_eqp(i.m_env, f->m_env) && is_eqp(i.m_opts, f->m_opts);
}
