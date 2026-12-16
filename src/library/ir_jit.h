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

#if !defined(__x86_64__) || !defined(__linux__) || !defined(__clang__)
#error "the copy-and-patch JIT supports x86-64 Linux with clang only"
#endif

extern "C" { void __udivti3(); void __umodti3(); void __register_frame(void *); }
extern "C" {
typedef __attribute__((preserve_none)) uint64_t (*jit_interp_entry_t)(uint64_t *, const uint32_t *, uint32_t, const uint64_t *);
__attribute__((preserve_none)) uint64_t jit_interp_enter(uint64_t * fp, const uint32_t * ip, uint32_t mask, const uint64_t * kp);
extern jit_rt * jit_rt_table;
extern uint64_t jit_tier_threshold;
static uint32_t g_jit_link_threshold = 3; // `LEAN_JIT_LINK_THRESHOLD`, see the `link` op
void jit_tier_up(jit_rt * rt);
}

struct jit_reloc { uint32_t m_offset; uint8_t m_type; uint8_t m_kind; uint16_t m_index; int64_t m_addend; };
struct jit_stencil { char const * m_name; uint8_t const * m_code; uint32_t m_size; jit_reloc const * m_relocs; uint32_t m_num_relocs; uint32_t m_holes;
                     uint8_t const * m_cfi; uint32_t m_cfi_len; uint32_t m_cfi_advance; };
struct jit_blob { uint8_t const * m_data; uint32_t m_size; uint32_t m_align; };
#include "library/jit/stencils.inc"

#define JIT_EXTERN_ADDR(n) reinterpret_cast<void *>(&n),
static void * const g_jit_extern_addrs[] = { JIT_EXTERNS(JIT_EXTERN_ADDR) };

typedef uint64_t u64;
typedef __attribute__((preserve_none)) u64 (*jit_entry)(u64 * fp);

static constexpr unsigned JIT_NUM_OPERANDS = JIT_HOLE_X15 + 1;
static constexpr uint32_t JIT_CALLEE_SLOT = 0x80000000u; // operand flag: offset after the frame
static constexpr unsigned JIT_MAX_NCALL_ARGS = 12;

struct jit_fn;
struct jit_site;

struct jit_instr {
    uint16_t m_op;
    int32_t  m_label = -1;      // `_JIT_TARGET`
    uint32_t m_ops[JIT_NUM_OPERANDS] = {}; // `_JIT_A` .. `_JIT_X15`
    u64      m_k = 0;           // `_JIT_K`
    void *   m_f = nullptr;     // `_JIT_F`
    jit_fn * m_callee = nullptr; // `_JIT_FN`
    int32_t  m_sym = -1;        // ahead-of-time code: the symbol of `K`, `F` or `FN`, see `aot_ctx`
};

/* ---------------------------------------------------------------------------------------------
   Value stacks: a thread's stack is a `JIT_STACK_SIZE` reservation aligned to its size. Its first
   word holds the first free slot. */
extern "C" uint64_t * lean_aot_stack_init();
extern "C" void lean_aot_stack_overflow();
static inline u64 * jit_stack() { return lean_aot_stack_init(); }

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
    // the context of the interpreter that compiled this function, for closures entered without one
    elab_environment m_env;
    options m_opts;
    jit_fn(unsigned idx, decl const & d, elab_environment const & env, options const & opts):
        m_index(idx), m_decl(d), m_name(decl_fun_id(d)), m_rt(&jit_rt_table[idx]), m_env(env), m_opts(opts) {
        // JIT closures run on any thread and copy `m_env` and `m_opts` there, so their reference
        // counts must be atomic; this also covers the IR reachable from the environment
        lean_mark_mt(m_env.raw());
        lean_mark_mt(m_opts.raw());
    }
    jit_fn(decl const & d, elab_environment const & env): m_index(0), m_decl(d), m_name(decl_fun_id(d)), m_rt(nullptr), m_env(env), m_opts(options()) {}
};

/* JIT functions by index: the first fixed argument of a JIT closure is the boxed index */
static constexpr size_t JIT_MAX_FNS = 1u << 22;
static jit_fn ** g_jit_fn_table = nullptr;
static size_t g_jit_num_fns = 0;
/* `LEAN_JIT=1` compiles every function to machine code, `interp` runs all bytecode, `tier` runs
   bytecode and compiles a function after `LEAN_JIT_THRESHOLD` (default 1000) entries and loop
   iterations. In `interp` and `tier`, the tree interpreter runs the first `LEAN_JIT_LINK_THRESHOLD`
   (default 3) calls of a function before the JIT lowers it. */
enum class jit_mode { eager, interp, tier };
static jit_mode g_jit_mode = jit_mode::eager;

static inline u64 jit_run(jit_fn * f, u64 * fp) {
    jit_rt const * rt = f->m_rt;
    if (u64 e = __atomic_load_n(&rt->native, __ATOMIC_ACQUIRE)) return reinterpret_cast<jit_entry>(e)(fp);
    uint32_t const * c = JIT_RT_CODE(rt);
    return jit_interp_enter(fp, c, 0, JIT_RT_CONSTS(rt));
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
   (word 2). Words 0, 1 and 3 return to their old values on every exit. */
struct jit_entry_scope {
    u64 * m_s; u64 m_free, m_consts, m_num_consts;
    jit_entry_scope(): m_s(jit_stack()), m_free(m_s[0]), m_consts(m_s[1]), m_num_consts(m_s[3]) {
        if (g_interpreter) jit_helpers::sync_consts(*g_interpreter, m_s);
        else m_s[3] = 0;
    }
    ~jit_entry_scope() { m_s[0] = m_free; m_s[1] = m_consts; m_s[3] = m_num_consts; }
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
static void * jit_cstub(unsigned arity) {
    static void * const stubs[] = {nullptr, nullptr, reinterpret_cast<void *>(jit_cstub_1), reinterpret_cast<void *>(jit_cstub_2), reinterpret_cast<void *>(jit_cstub_3), reinterpret_cast<void *>(jit_cstub_4), reinterpret_cast<void *>(jit_cstub_5), reinterpret_cast<void *>(jit_cstub_6), reinterpret_cast<void *>(jit_cstub_7), reinterpret_cast<void *>(jit_cstub_8), reinterpret_cast<void *>(jit_cstub_9), reinterpret_cast<void *>(jit_cstub_10), reinterpret_cast<void *>(jit_cstub_11), reinterpret_cast<void *>(jit_cstub_12), reinterpret_cast<void *>(jit_cstub_13), reinterpret_cast<void *>(jit_cstub_14), reinterpret_cast<void *>(jit_cstub_15)};
    return arity <= LEAN_CLOSURE_MAX_ARGS ? stubs[arity] : reinterpret_cast<void *>(jit_cstub_m);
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
    std::unordered_map<std::string, uint16_t> m_ops;
    std::deque<jit_site> m_sites;
    jit_stats m_stats;
    // buffers that keep their capacity across functions; a function holds them from `lower_fn` to `encode`
    std::vector<jit_instr> m_code_buf;
    std::vector<int32_t> m_label_buf, m_word_buf;
    std::vector<bool> m_fall_buf;
    bool m_dump = false, m_stats_on = false, m_eager_link = false;
    FILE * m_perf_map = nullptr;
    long m_limit = -1;
    explicit jit_state(bool aot = false) {
        for (unsigned i = 0; i < JIT_OP_COUNT; i++) m_ops[jit_stencils[i].m_name] = i;
        if (aot) return;
        g_jit_fn_table = new jit_fn *[JIT_MAX_FNS];
        jit_rt_table = static_cast<jit_rt *>(calloc(JIT_MAX_FNS, sizeof(jit_rt)));
        char const * mode = getenv("LEAN_JIT");
        if (!mode) mode = "";
        m_eager_link = getenv("LEAN_JIT_EAGER_LINK") != nullptr;
        if (strcmp(mode, "interp") == 0) g_jit_mode = jit_mode::interp;
        else if (strcmp(mode, "tier") == 0) {
            g_jit_mode = jit_mode::tier;
            char const * t = getenv("LEAN_JIT_THRESHOLD");
            jit_tier_threshold = t ? strtoull(t, nullptr, 10) : 1000;
        }
        if (char const * t = getenv("LEAN_JIT_LINK_THRESHOLD")) g_jit_link_threshold = std::max(1l, atol(t));
        m_mem.init();
        m_dump = getenv("LEAN_JIT_DUMP") != nullptr;
        m_stats_on = getenv("LEAN_JIT_STATS") != nullptr;
        if (char const * l = getenv("LEAN_JIT_LIMIT")) m_limit = atol(l);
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
        bool on = e && *e && strcmp(e, "0") != 0;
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
   Ahead-of-time compilation (`LEAN_AOT=1`, or `2` to call the machine code of other modules
   directly). The C backend asks `lean_ir_aot_compile` for the functions of a module. For each one
   with an entry `lj_f` (see `aot_ctx::has_entry`), the C file defines the C entry `f` as a wrapper
   that calls `lj_f` on the value stack, and contains the machine code of `lj_f` as top-level
   assembly: the copied stencils, with relocations against the symbols of callees, globals and
   constants. A function whose body the JIT cannot lower gets an `lj_f` that calls the C body. */
extern "C" object * lean_ir_aot_callee_info(object * env, object * n);

static bool aot_sig_ok(decl const & d) {
    array_ref<param> const & ps = decl_params(d);
    if (ps.size() == 0 || ps.size() > JIT_MAX_NCALL_ARGS || !type_is_int_class(decl_type(d))) return false;
    for (param const & p : ps)
        if (!type_is_int_class(param_type(p))) return false;
    return true;
}

struct aot_callee {
    unsigned m_kind = 2; // 0 function or global, 1 standard extern, 2 other extern, 3 ground value, 4 closed term
    std::string m_cname, m_extern;
    optional<decl> m_decl;
};

struct aot_ctx {
    elab_environment m_env;
    bool m_cross;
    name_hash_map<bool> m_local;
    name_hash_map<aot_callee> m_callees;
    std::vector<std::string> m_syms;
    std::unordered_map<std::string, int32_t> m_sym_idx;
    std::string m_data;  // assembly of literal objects
    unsigned m_next = 0; // counter for local labels
    aot_ctx(elab_environment const & env, bool cross): m_env(env), m_cross(cross) {}

    /* C names listed in the file `LEAN_AOT_SKIP`, one per line: these keep their C definition */
    static std::unordered_set<std::string> const & skipped() {
        static std::unordered_set<std::string> * s = [] {
            auto * r = new std::unordered_set<std::string>();
            if (char const * f = getenv("LEAN_AOT_SKIP")) {
                std::ifstream in(f);
                for (std::string l; std::getline(in, l);) if (!l.empty()) r->insert(l);
            }
            return r;
        }();
        return *s;
    }

    int32_t sym(std::string const & s) {
        auto it = m_sym_idx.find(s);
        if (it != m_sym_idx.end()) return it->second;
        m_syms.push_back(s);
        return m_sym_idx[s] = m_syms.size() - 1;
    }
    std::string label(char const * kind) { return std::string(".Laot_") + kind + std::to_string(m_next++); }

    aot_callee const & callee(name const & n) {
        auto it = m_callees.find(n);
        if (it != m_callees.end()) return it->second;
        aot_callee c;
        object * r = lean_ir_aot_callee_info(m_env.to_obj_arg(), n.to_obj_arg());
        c.m_kind = unbox(cnstr_get(r, 0));
        object * p = cnstr_get(r, 1);
        c.m_cname = string_cstr(cnstr_get(p, 0));
        c.m_extern = string_cstr(cnstr_get(p, 1));
        dec(r);
        option_ref<object_ref> d = find_ir_decl(m_env, box(0), n);
        if (d) c.m_decl = cnstr_get_ref_t<decl>(d.get().value(), 0);
        return m_callees[n] = c;
    }
    /* whether `n` has an entry `lj_<C name>`: a function of this module (of any module with `m_cross`)
       whose signature the stub of `lj_` can pass to the C entry */
    bool has_entry(name const & n, aot_callee const & c) {
        return c.m_kind == 0 && c.m_decl && aot_sig_ok(*c.m_decl) && c.m_cname != "_lean_main" &&
            !skipped().count(c.m_cname) && (m_cross || m_local.find(n) != m_local.end());
    }
};

/* ---------------------------------------------------------------------------------------------
   Lowering of IR to bytecode */
class jit_compiler {
    interpreter * m_interp;
    struct aot_ctx * m_aot = nullptr;
    jit_state & m_st;
    std::vector<jit_fn *> m_batch;
    // the function being lowered
    jit_fn * m_fn = nullptr;
    unsigned m_num_vars = 0, m_cur_temps = 0, m_max_temps = 0;
    int32_t m_entry_label = -1;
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
        unsigned k = 0;
        for (uint32_t v : ops) i.m_ops[k++] = v;
        m_fn->m_code.push_back(i);
        return m_fn->m_code.back();
    }
    void emit_jmp(int32_t l) { emit(JIT_OP_jmp).m_label = l; }

    /* the slot of `a`; an irrelevant argument becomes a temporary holding `box(0)` */
    uint32_t arg_slot(arg const & a) {
        if (arg_is_irrelevant(a)) {
            uint32_t t = temp();
            emit(JIT_OP_movi, {t, 1});
            return t;
        }
        return slot(arg_var_id(a));
    }

    void emit_const(uint32_t dst, u64 k) {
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
        std::unordered_set<uint32_t> dst_set(dsts.begin(), dsts.end());
        bool conflict = false;
        for (size_t i = 0; i < args.size(); i++)
            if (!arg_is_irrelevant(args[i])) {
                uint32_t s = slot(arg_var_id(args[i]));
                if (s != dsts[i] && dst_set.count(s)) conflict = true;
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
        if (m_aot) unsupported("helper call");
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
        jit_fn * f = new jit_fn(g_jit_num_fns, d, m_interp->m_env, m_interp->m_opts);
        g_jit_fn_table[g_jit_num_fns++] = f;
        f->m_num_params = decl_params(d).size(); // `jit_cstub_m` reads it before the first call
        m_st.m_fns[d.raw()] = f;
        if (g_jit_mode == jit_mode::eager || m_st.m_eager_link) {
            m_batch.push_back(f);
        } else {
            // linked on its first call, see `link`
            f->m_rt->link[0] = JIT_OP_link;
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

    char const * ncall_suffix(type t) {
        switch (t) {
        case type::UInt8: return "u8";
        case type::UInt16: return "u16";
        case type::UInt32: return "u32";
        default: return "u64";
        }
    }

    /* `dst := f(args)` for a native function `f` with integer-class parameters */
    bool try_ncall(uint32_t dst, void * f, type ret, std::vector<uint32_t> const & args) {
        if (args.size() > JIT_MAX_NCALL_ARGS) return false;
        std::string op = "ncall" + std::to_string(args.size()) + "_" + ncall_suffix(ret);
        jit_instr & i = emit(op, {dst});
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

    bool try_ncall_sym(uint32_t dst, std::string const & f, type ret, std::vector<uint32_t> const & args) {
        if (!try_ncall(dst, nullptr, ret, args)) return false;
        m_fn->m_code.back().m_sym = m_aot->sym(f);
        return true;
    }

    void aot_lower_call(uint32_t dst, name const & fn, array_ref<arg> const & args) {
        aot_callee const & c = m_aot->callee(fn);
        if (!c.m_decl) unsupported("no IR for callee");
        decl const & d = *c.m_decl;
        array_ref<param> const & ps = decl_params(d);
        if (ps.size() != args.size()) unsupported("arity mismatch");
        bool int_class = type_is_int_class(decl_type(d));
        std::vector<uint32_t> xs;
        if (c.m_kind == 1) {
            for (size_t i = 0; i < ps.size(); i++) {
                type t = param_type(ps[i]);
                if (t == type::Irrelevant || t == type::Void) continue;
                if (!type_is_int_class(t)) int_class = false;
                xs.push_back(arg_slot(args[i]));
            }
            int o = m_st.op("ext_" + c.m_extern);
            if (o >= 0) {
                // the callee may be compiled Lean code, which starts its frame at the recorded end
                if (calls_out(o)) emit(JIT_OP_sync);
                jit_instr & i = emit_op(o, {dst});
                for (size_t k = 0; k < xs.size(); k++) i.m_ops[JIT_HOLE_X0 + k] = xs[k];
                return;
            }
            if (int_class && try_ncall_sym(dst, c.m_extern, decl_type(d), xs)) return;
            unsupported("extern " + c.m_extern);
        }
        if (c.m_kind != 0) unsupported("callee kind");
        if (m_aot->has_entry(fn, c)) {
            for (size_t i = 0; i < args.size(); i++) {
                uint32_t to = JIT_CALLEE_SLOT | (i * 8);
                if (arg_is_irrelevant(args[i])) emit(JIT_OP_movi, {to, 1});
                else emit(JIT_OP_mov, {to, slot(arg_var_id(args[i]))});
            }
            emit(JIT_OP_call, {dst, JIT_CALLEE_SLOT}).m_sym = m_aot->sym("lj_" + c.m_cname);
            return;
        }
        for (size_t i = 0; i < ps.size(); i++) {
            if (!type_is_int_class(param_type(ps[i]))) int_class = false;
            if (param_type(ps[i]) != type::Void) xs.push_back(arg_slot(args[i]));
        }
        if (int_class && try_ncall_sym(dst, c.m_cname, decl_type(d), xs)) return;
        unsupported("call of " + c.m_cname);
    }

    static bool calls_out(int op) {
        jit_stencil const & st = jit_stencils[op];
        for (uint32_t r = 0; r < st.m_num_relocs; r++)
            if (st.m_relocs[r].m_kind == 1) return true;
        return false;
    }

    static jit_op ldabs_op(type t) {
        switch (t) {
        case type::UInt8: return JIT_OP_ldabs8;
        case type::UInt16: return JIT_OP_ldabs16;
        case type::UInt32: case type::Float32: return JIT_OP_ldabs32;
        default: return JIT_OP_ldabs64;
        }
    }
    static char const * once_cold(type t) {
        switch (t) {
        case type::UInt8: return "lean_uint8_once_cold";
        case type::UInt16: return "lean_uint16_once_cold";
        case type::UInt32: return "lean_uint32_once_cold";
        case type::UInt64: return "lean_uint64_once_cold";
        case type::USize: return "lean_usize_once_cold";
        case type::Float: case type::Float32: return nullptr;
        default: return "lean_obj_once_cold";
        }
    }

    /* a nullary constant: a global of the C backend, read through its once cell if it is a closed term */
    void aot_lower_load(uint32_t dst, type ty, name const & fn) {
        aot_callee const & c = m_aot->callee(fn);
        switch (c.m_kind) {
        case 1:
            if (!type_is_int_class(ty) || !try_ncall_sym(dst, c.m_extern, ty, {})) unsupported("nullary extern");
            return;
        case 0: emit(ldabs_op(ty), {dst}).m_sym = m_aot->sym(c.m_cname); return;
        case 3: emit(JIT_OP_ldabs64, {dst}).m_sym = m_aot->sym(c.m_cname); return;
        case 4: {
            char const * cold = once_cold(ty);
            if (!cold) unsupported("float closed term");
            uint32_t t = temp();
            emit(JIT_OP_ldabs32, {t}).m_sym = m_aot->sym(c.m_cname + "_once");
            int32_t l_fast = new_label(), l_done = new_label();
            emit(JIT_OP_br_eq, {t, 1}).m_label = l_fast;
            uint32_t a = temp(), b = temp(), i = temp();
            emit(JIT_OP_movk, {a}).m_sym = m_aot->sym(c.m_cname);
            emit(JIT_OP_movk, {b}).m_sym = m_aot->sym(c.m_cname + "_once");
            emit(JIT_OP_movk, {i}).m_sym = m_aot->sym("_init_" + c.m_cname);
            try_ncall_sym(dst, cold, ty, {a, b, i});
            emit_jmp(l_done);
            place(l_fast);
            emit(ldabs_op(ty), {dst}).m_sym = m_aot->sym(c.m_cname);
            place(l_done);
            return;
        }
        default: unsupported("nullary callee kind");
        }
    }

    /* a string literal: a persistent object in the data section */
    void aot_lower_str(uint32_t dst, object * o) {
        std::string l = m_aot->label("s");
        size_t sz = lean_string_size(o), len = lean_string_len(o);
        char const * p = lean_string_cstr(o);
        std::string & d = m_aot->m_data;
        d += "\t.p2align 3\n" + l + ":\n\t.long 0\n\t.short 0\n\t.byte 0, " + std::to_string(LeanString) + "\n";
        d += "\t.quad " + std::to_string(sz) + ", " + std::to_string(sz) + ", " + std::to_string(len) + "\n";
        for (size_t i = 0; i < sz; i++) {
            d += (i % 32 == 0) ? (i ? "\n\t.byte " : "\t.byte ") : ", ";
            d += std::to_string(static_cast<unsigned>(static_cast<uint8_t>(p[i])));
        }
        d += "\n";
        emit(JIT_OP_movk, {dst}).m_sym = m_aot->sym(l);
    }

    void lower_call(uint32_t dst, type ty, name const & fn, b_obj_arg mod, array_ref<arg> const & args) {
        if (m_aot) return aot_lower_call(dst, fn, args);
        auto const & sym = m_interp->lookup_symbol(fn, mod);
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
                int o = m_st.op("ext_" + *cname);
                if (o >= 0) {
                    jit_instr & i = emit_op(o, {dst});
                    for (size_t k = 0; k < xs.size(); k++) i.m_ops[JIT_HOLE_X0 + k] = xs[k];
                    return;
                }
                if (int_class) {
                    void * p = lookup_symbol_in_cur_exe(cname->c_str());
                    if (p && try_ncall(dst, p, decl_type(d), xs)) return;
                }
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
                string_ref mangled = get_symbol_stem(m_interp->m_env, sym.m_mod, fn);
                std::string sym_name = mangled.data();
                if (optional<name> n = get_export_name_for(m_interp->m_env, sym.m_mod, fn)) sym_name = n->get_string().data();
                if (void * p = lookup_symbol_in_cur_exe(sym_name.c_str())) {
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
        if (m_aot) {
            aot_callee const & c = m_aot->callee(fn);
            if (!c.m_decl || c.m_kind > 1) unsupported("partial application");
            unsigned arity = decl_params(*c.m_decl).size();
            emit(JIT_OP_alloc_closure, {dst, arity, static_cast<uint32_t>(args.size())}).m_sym = m_aot->sym(c.m_cname);
            for (size_t k = 0; k < args.size(); k++)
                emit(JIT_OP_store64, {dst, closure_field(k), arg_slot(args[k])});
            return true;
        }
        auto const & sym = m_interp->lookup_symbol(fn, mod);
        decl const & d = sym.m_decl;
        unsigned arity = decl_params(d).size();
        size_t extra = 0;
        if (sym.m_native.m_addr) {
            jit_instr & ac = emit(JIT_OP_alloc_closure, {dst, arity, static_cast<uint32_t>(args.size())});
            ac.m_k = reinterpret_cast<u64>(sym.m_native.m_addr);
        } else {
            if (decl_tag(d) != decl_kind::Fun) return false;
            for (param const & p : decl_params(d))
                if (type_is_scalar(param_type(p))) return false;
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
    static uint32_t closure_field(size_t i) { return offsetof(lean_closure_object, m_objs) + 8 * i; }

    void lower_load(uint32_t dst, type ty, name const & fn, b_obj_arg mod) {
        if (m_aot) return aot_lower_load(dst, ty, fn);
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
        case expr_kind::Proj:
            emit(JIT_OP_load64, {dst, slot(expr_proj_obj(e)), static_cast<uint32_t>(8 + 8 * expr_proj_idx(e).get_small_value())});
            return;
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
                std::string op = "apply_" + std::to_string(n);
                std::vector<uint32_t> xs;
                for (arg const & a : args) xs.push_back(arg_slot(a));
                jit_instr & i = emit(op, {dst, f});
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
                    if (m_aot && !is_scalar(n.raw())) unsupported("big literal");
                    emit_const_obj(dst, n.raw());
                    if (!is_scalar(n.raw())) emit(JIT_OP_inc_ref, {dst});
                    return;
                default: unsupported("literal type");
                }
            }
            case lit_val_kind::Str:
                if (m_aot) return aot_lower_str(dst, lit_val_str(l).raw());
                emit_const_obj(dst, lit_val_str(l).raw());
                emit(JIT_OP_inc_ref, {dst});
                return;
            case lit_val_kind::ByteArray:
                if (m_aot) unsupported("byte array literal");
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

    /* the JIT function of a tail call target, if it is interpreted */
    jit_fn * tail_callee(name const & fn, b_obj_arg mod, size_t nargs) {
        auto const & sym = m_interp->lookup_symbol(fn, mod);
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
                    std::vector<uint32_t> dsts;
                    for (size_t i = 0; i < args.size(); i++) dsts.push_back(i * 8);
                    if (expr_fap_fun(e) == m_fn->m_name) {
                        parallel_move(dsts, args);
                        emit_jmp(m_entry_label);
                        return;
                    }
                    if (m_aot) {
                        aot_callee const & c = m_aot->callee(expr_fap_fun(e));
                        if (m_aot->has_entry(expr_fap_fun(e), c) && decl_params(*c.m_decl).size() == args.size()) {
                            parallel_move(dsts, args);
                            emit(JIT_OP_tailcall).m_sym = m_aot->sym("lj_" + c.m_cname);
                            return;
                        }
                    } else if (jit_fn * g = tail_callee(expr_fap_fun(e), expr_app_mod(e), args.size())) {
                        parallel_move(dsts, args);
                        emit(JIT_OP_tailcall).m_callee = g;
                        return;
                    }
                }
                lower_expr(slot(fn_body_vdecl_var(b)), fn_body_vdecl_type(b), e);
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
                for (size_t i = 0; i < n; i++) emit(checked ? JIT_OP_dec : JIT_OP_dec_ref, {x});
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
                for (size_t i = 0; i < last; i++) {
                    labels.push_back(new_label());
                    uint32_t tag = ctor_info_tag(alt_core_ctor_info(alts[i])).get_small_value();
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
                if (arg_is_irrelevant(a)) emit(JIT_OP_reti, {1});
                else emit(JIT_OP_ret, {slot(arg_var_id(a))});
                return;
            }
            case fn_body_kind::Jmp: {
                auto it = m_jps.find(fn_body_jmp_jp(b).get_small_value());
                if (it == m_jps.end()) unsupported("unknown join point");
                std::vector<uint32_t> dsts;
                for (param const & p : it->second.second) dsts.push_back(slot(param_var(p)));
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
            m_num_vars = decl_max_var(d).get_small_value();
            if (m_st.m_stats_on) emit(JIT_OP_count).m_k = reinterpret_cast<u64>(&f->m_calls);
            jit_instr & en = emit(JIT_OP_enter, {});
            en.m_f = reinterpret_cast<void *>(&jit_helpers::stack_overflow);
            if (m_aot) en.m_sym = m_aot->sym("lean_aot_stack_overflow");
            m_entry_label = new_label();
            place(m_entry_label);
            if (!m_aot && g_jit_mode == jit_mode::tier) emit(JIT_OP_tier).m_k = reinterpret_cast<u64>(f->m_rt);
            lower_body(decl_fun_body(d));
            f->m_frame_bytes = (m_num_vars + m_max_temps) * 8;
        } catch (jit_unsupported & ex) {
            to_interp_thunk(f, ex.m_msg);
        } catch (exception & ex) {
            to_interp_thunk(f, ex.what());
        }
    }

    /* the code of a function that the JIT cannot lower: it calls the interpreter */
    void to_interp_thunk(jit_fn * f, std::string const & why) {
        if (m_aot) {
            if (m_st.m_dump) fprintf(stderr, "[aot] %s: C body (%s)\n", jit_name_str(f->m_name).c_str(), why.c_str());
            f->m_supported = false;
            return;
        }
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

    /* the bytecode of `f`: per instruction the op, then one word per hole of the op */
    void encode(jit_fn * f) {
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
        size_t w = 0;
        for (size_t i = 0; i < n; i++) {
            word_of[i] = w;
            if (!fall[i]) w += 1 + __builtin_popcount(operand_mask(f->m_code[i].m_op));
        }
        word_of[n] = w;
        f->m_bc.reserve(w);
        for (size_t i = 0; i < n; i++) {
            if (fall[i]) continue;
            jit_instr & in = f->m_code[i];
            in.m_ops[JIT_HOLE_E] = f->m_frame_bytes;
            uint32_t mask = operand_mask(in.m_op);
            f->m_bc.push_back(in.m_op);
            for (uint32_t m = mask; m; m &= m - 1) {
                unsigned h = __builtin_ctz(m);
                uint32_t v;
                if (h < JIT_NUM_OPERANDS) v = resolve(f, in.m_ops[h]);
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
        __register_frame(mem);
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
            for (size_t w = 0; w < f->m_bc.size(); w += 1 + __builtin_popcount(operand_mask(f->m_bc[w]))) {
                offs[w] = total;
                total += jit_stencils[f->m_bc[w]].m_size;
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
                uint16_t op = bc[w];
                uint32_t mask = operand_mask(op);
                uint32_t vals[32];
                size_t k = w + 1;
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

    jit_compiler(interpreter & i, jit_state & st): m_interp(&i), m_st(st) {}
    jit_compiler(aot_ctx & a, jit_state & st): m_interp(nullptr), m_aot(&a), m_st(st) {}

    /* bytecode for `f` and, in eager mode, for everything it calls */
    void link(jit_fn * f) {
        if (f->m_linked) return;
        // heartbeats count the allocations of the program, and the JIT's own allocations depend on when it compiles
        scope_restore_num_heartbeats keep;
        if (g_jit_mode == jit_mode::eager || m_st.m_eager_link) {
            if (std::find(m_batch.begin(), m_batch.end(), f) == m_batch.end()) m_batch.push_back(f);
            return run();
        }
        auto t0 = std::chrono::steady_clock::now();
        materialize(f);
        if (m_st.m_dump) fprintf(stderr, "[jit] link %s\n", jit_name_str(f->m_name).c_str());
        m_st.m_stats.m_fns++;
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

    /* -----------------------------------------------------------------------------------------
       Ahead-of-time code: assembly text */
    struct aot_out {
        std::string m_text;
        std::unordered_map<std::string, std::string> m_pool; // `K` pool entries by value
        std::string m_pool_text;
        std::vector<bool> m_blobs = std::vector<bool>(jit_num_blobs, false);
    };

    /* the stub `lj_f` of a function `f` whose body stays C: it calls the C entry `cname` */
    void aot_stub(jit_fn * f, std::string const & cname) {
        f->m_code.clear(); f->m_label_pos.clear();
        decl const & d = f->m_decl;
        array_ref<param> const & ps = decl_params(d);
        m_num_vars = std::max<size_t>(ps.size(), 1);
        m_max_temps = m_cur_temps = 0;
        f->m_supported = true;
        emit(JIT_OP_enter, {}).m_sym = m_aot->sym("lean_aot_stack_overflow");
        std::vector<uint32_t> xs;
        for (size_t i = 0; i < ps.size(); i++)
            if (param_type(ps[i]) != type::Void) xs.push_back(i * 8);
        try_ncall_sym(0, cname, decl_type(d), xs);
        emit(JIT_OP_ret, {0});
        f->m_frame_bytes = m_num_vars * 8;
    }

    /* lowers `f` for ahead-of-time code; false if the body stays C */
    bool aot_lower(jit_fn * f) {
        m_fn = f;
        lower_fn(f);
        return f->m_supported;
    }

    static std::string hex(u64 v) { char b[24]; snprintf(b, sizeof(b), "0x%llx", static_cast<unsigned long long>(v)); return b; }

    std::string aot_pool(aot_out & o, jit_instr const & in) {
        std::string v = in.m_sym >= 0 ? m_aot->m_syms[in.m_sym] : hex(in.m_k);
        auto it = o.m_pool.find(v);
        if (it != o.m_pool.end()) return it->second;
        std::string l = m_aot->label("k");
        o.m_pool_text += l + ":\n\t.quad " + v + "\n";
        return o.m_pool[v] = l;
    }

    static void aot_bytes(std::string & t, uint8_t const * b, size_t n) {
        for (size_t i = 0; i < n; i++) {
            t += (i % 32 == 0) ? (i ? "\n\t.byte " : "\t.byte ") : ",";
            t += std::to_string(b[i]);
        }
        if (n) t += "\n";
    }

    /* appends the machine code of `f` as the function `fname` to `o`; throws `jit_unsupported` */
    void aot_emit(jit_fn * f, std::string const & fname, aot_out & o) {
        size_t n = f->m_code.size();
        std::vector<bool> fall(n, false), target(n + 1, false);
        for (size_t i = n; i-- > 0;) {
            jit_instr const & in = f->m_code[i];
            if (in.m_op != JIT_OP_jmp) continue;
            size_t to = f->m_label_pos[in.m_label];
            bool ft = to > i;
            for (size_t k = i + 1; ft && k < to; k++) ft = fall[k];
            fall[i] = ft;
        }
        for (size_t i = 0; i < n; i++)
            if (f->m_code[i].m_label >= 0 && !fall[i]) target[f->m_label_pos[f->m_code[i].m_label]] = true;
        std::string pre = m_aot->label("f") + "_";
        auto lab = [&](size_t i) { return pre + std::to_string(i); };
        std::string & t = o.m_text;
        t += "\t.text\n\t.p2align 4\n\t.globl " + fname + "\n\t.type " + fname + ",@function\n" + fname + ":\n\t.cfi_startproc\n";
        bool dirty = false;
        for (size_t i = 0; i < n; i++) {
            if (target[i]) t += lab(i) + ":\n";
            if (fall[i]) continue;
            jit_instr & in = f->m_code[i];
            in.m_ops[JIT_HOLE_E] = f->m_frame_bytes;
            jit_stencil const & st = jit_stencils[in.m_op];
            std::vector<uint8_t> code(st.m_code, st.m_code + st.m_size);
            // per byte offset: CFI directives before it, a relocation field starting at it
            std::map<size_t, std::string> cfi, field;
            std::map<size_t, size_t> field_size;
            if (dirty) { cfi[0] += "\t.cfi_escape 0x0c,7,8\n"; for (uint8_t r : jit_cfi_saved_regs) cfi[0] += "\t.cfi_escape " + hex(0xc0 | r) + "\n"; dirty = false; }
            if (st.m_cfi_len) {
                size_t pos = 0, k = 0;
                uint8_t const * p = st.m_cfi;
                while (k < st.m_cfi_len) {
                    uint8_t op = p[k];
                    size_t start = k++;
                    auto uleb = [&]() { while (p[k++] & 0x80) {} };
                    if ((op & 0xc0) == 0x40) { pos += op & 0x3f; continue; }
                    if (op == 0x02) { pos += p[k]; k += 1; continue; }
                    if (op == 0x03) { uint16_t d; memcpy(&d, p + k, 2); pos += d; k += 2; continue; }
                    if (op == 0x04) { uint32_t d; memcpy(&d, p + k, 4); pos += d; k += 4; continue; }
                    if ((op & 0xc0) == 0x80) uleb();
                    else if ((op & 0xc0) == 0xc0 || op == 0x00 || op == 0x0a || op == 0x0b) {}
                    else if (op == 0x0e || op == 0x0d || op == 0x08 || op == 0x07) uleb();
                    else if (op == 0x0c) { uleb(); uleb(); }
                    else unsupported("CFI opcode");
                    std::string e = "\t.cfi_escape ";
                    for (size_t j = start; j < k; j++) e += (j > start ? "," : "") + hex(p[j]);
                    cfi[pos] += e + "\n";
                }
                dirty = true;
            }
            std::string cont;
            for (uint32_t r = 0; r < st.m_num_relocs; r++) {
                jit_reloc const & rl = st.m_relocs[r];
                bool pc = rl.m_type == 2 || rl.m_type == 4;
                std::string a = rl.m_addend ? (rl.m_addend > 0 ? "+" : "") + std::to_string(rl.m_addend) : "";
                std::string target_sym;
                if (rl.m_kind == 0 && rl.m_index < JIT_NUM_OPERANDS) {
                    int64_t v = static_cast<int64_t>(resolve(f, in.m_ops[rl.m_index])) + rl.m_addend;
                    if (rl.m_type == 10) {
                        if (v < 0 || v > static_cast<int64_t>(UINT32_MAX)) throw exception("AOT: operand out of u32 range");
                        uint32_t w = v; memcpy(code.data() + rl.m_offset, &w, 4);
                    } else if (rl.m_type == 11) {
                        if (v != static_cast<int32_t>(v)) throw exception("AOT: operand out of i32 range");
                        int32_t w = v; memcpy(code.data() + rl.m_offset, &w, 4);
                    } else if (rl.m_type == 1) {
                        memcpy(code.data() + rl.m_offset, &v, 8);
                    } else unsupported("pc-relative operand");
                    continue;
                }
                if (rl.m_kind == 0 && rl.m_index == JIT_HOLE_K) target_sym = aot_pool(o, in);
                else if (rl.m_kind == 0 && (rl.m_index == JIT_HOLE_F || rl.m_index == JIT_HOLE_FN)) {
                    if (in.m_sym < 0) unsupported("code address without symbol");
                    target_sym = m_aot->m_syms[in.m_sym] + "@PLT";
                } else if (rl.m_kind == 0 && rl.m_index == JIT_HOLE_CONTINUE) {
                    if (cont.empty()) cont = m_aot->label("c");
                    target_sym = cont;
                } else if (rl.m_kind == 0 && rl.m_index == JIT_HOLE_TARGET) {
                    target_sym = lab(f->m_label_pos[in.m_label]);
                } else if (rl.m_kind == 1) {
                    target_sym = std::string(jit_extern_names[rl.m_index]) + "@PLT";
                } else if (rl.m_kind == 2) {
                    o.m_blobs[rl.m_index] = true;
                    target_sym = ".Laot_blob" + std::to_string(rl.m_index);
                } else unsupported("unknown hole");
                if (!pc) unsupported("absolute relocation");
                field[rl.m_offset] = "\t.long " + target_sym + a + "-.\n";
                field_size[rl.m_offset] = 4;
            }
            size_t run = 0;
            for (size_t b = 0; b <= code.size();) {
                auto c = cfi.find(b);
                auto fl = field.find(b);
                if (c != cfi.end() || fl != field.end() || b == code.size()) {
                    aot_bytes(t, code.data() + run, b - run);
                    if (c != cfi.end()) { t += c->second; cfi.erase(c); }
                    if (fl != field.end()) { t += fl->second; b += field_size[b]; run = b; continue; }
                    if (b == code.size()) break;
                    run = b;
                }
                b++;
            }
            for (auto const & [pos, e] : cfi) t += e; // directives past the end of the code
            if (!cont.empty()) t += cont + ":\n";
        }
        if (target[n]) t += lab(n) + ":\n";
        t += "\t.cfi_endproc\n\t.size " + fname + ", .-" + fname + "\n";
    }
};

/* The JIT function of `d`, compiled with everything it calls; `nullptr` if the JIT leaves `d` to
   the interpreter. */
jit_fn * jit_get(interpreter & interp, decl const & d) {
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
        if (g_jit_mode != jit_mode::eager && !g_jit->m_eager_link && ++f->m_link_calls < g_jit_link_threshold) return nullptr;
        jit_compiler c(interp, *g_jit);
        c.link(f);
    }
    return f->m_supported ? f : nullptr;
}

/* the call of the function of `rt` on the frame `fp`, through the tree interpreter, see the `link` op */
extern "C" u64 jit_link_call(jit_rt * rt, u64 * fp) {
    jit_fn * f = g_jit_fn_table[rt - jit_rt_table];
    size_t n = f->m_num_params;
    value * vals = static_cast<value *>(LEAN_ALLOCA(n * sizeof(value) + 1));
    for (size_t i = 0; i < n; i++) vals[i] = value(fp[i]);
    jit_stack()[0] = reinterpret_cast<u64>(fp); // the arguments are copied, so nested frames can start at `fp`
    interpreter * cur = g_interpreter;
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

/* `(fns, text)`: the functions of `names` that get an entry `lj_f`, and the C text to append to the
   C file of the module: top-level assembly with their machine code. Empty unless `LEAN_AOT` is set. */
extern "C" LEAN_EXPORT object * lean_ir_aot_compile(b_obj_arg env_obj, b_obj_arg names) {
    char const * mode = getenv("LEAN_AOT");
    object * fns = lean_mk_empty_array();
    std::string text;
    if (mode && *mode && strcmp(mode, "0") != 0) {
        elab_environment env(env_obj, true);
        aot_ctx ctx(env, strcmp(mode, "2") == 0);
        size_t n = lean_array_size(names);
        for (size_t i = 0; i < n; i++) ctx.m_local[name(lean_array_get_core(names, i), true)] = true;
        static jit_state * st = new jit_state(true);
        st->m_dump = getenv("LEAN_AOT_DUMP") != nullptr;
        jit_compiler c(ctx, *st);
        jit_compiler::aot_out out;
        size_t num_c = 0, num_aot = 0;
        for (size_t i = 0; i < n; i++) {
            name fn(lean_array_get_core(names, i), true);
            aot_callee const & cal = ctx.callee(fn);
            if (!ctx.has_entry(fn, cal) || decl_tag(*cal.m_decl) != decl_kind::Fun) continue;
            jit_fn f(*cal.m_decl, env);
            std::string lj = "lj_" + cal.m_cname;
            size_t mark = out.m_text.size();
            bool body = false;
            try {
                if (c.aot_lower(&f)) { c.aot_emit(&f, lj, out); body = true; }
            } catch (jit_unsupported & ex) {
                if (st->m_dump) fprintf(stderr, "[aot] %s: C body (%s)\n", jit_name_str(fn).c_str(), ex.m_msg.c_str());
            } catch (exception & ex) {
                if (st->m_dump) fprintf(stderr, "[aot] %s: C body (%s)\n", jit_name_str(fn).c_str(), ex.what());
            }
            if (!body) {
                out.m_text.resize(mark);
                c.aot_stub(&f, cal.m_cname);
                c.aot_emit(&f, lj, out);
                num_c++;
            } else {
                fns = lean_array_push(fns, fn.to_obj_arg());
                num_aot++;
            }
        }
        if (getenv("LEAN_AOT_STATS"))
            fprintf(stderr, "[aot] %zu functions as machine code, %zu stubs\n", num_aot, num_c);
        std::string data;
        if (!out.m_pool_text.empty()) data += "\t.section .data.rel.ro,\"aw\",@progbits\n\t.p2align 3\n" + out.m_pool_text;
        if (!ctx.m_data.empty()) data += "\t.data\n" + ctx.m_data;
        for (unsigned b = 0; b < jit_num_blobs; b++) {
            if (!out.m_blobs[b]) continue;
            data += "\t.section .rodata\n\t.p2align " + std::to_string(__builtin_ctz(jit_blobs[b].m_align)) + "\n.Laot_blob" + std::to_string(b) + ":\n";
            jit_compiler::aot_bytes(data, jit_blobs[b].m_data, jit_blobs[b].m_size);
        }
        std::string all = out.m_text + data + "\t.text\n";
        // a C string literal per line
        text = "__asm__(\n";
        size_t start = 0;
        while (start < all.size()) {
            size_t e = all.find('\n', start);
            text += "\"";
            for (size_t k = start; k < e; k++) {
                char ch = all[k];
                if (ch == '"' || ch == '\\') text += '\\';
                if (ch == '\t') { text += "\\t"; continue; }
                text += ch;
            }
            text += "\\n\"\n";
            start = e + 1;
        }
        text += ");\n";
    }
    object * r = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(r, 0, fns);
    lean_ctor_set(r, 1, lean_mk_string(text.c_str()));
    return r;
}
