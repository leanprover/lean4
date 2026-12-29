/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A bytecode interpreter for λRC IR.

A function becomes bytecode at its first call: `Lean.Compiler.Bytecode.Lower.lower` translates its IR body,
and the loop `Lean.Compiler.Bytecode.Loop.run` runs the bytecode. `Lean.IR.EvalConst` evaluates
most constants without bytecode. This file holds the table of bytecode functions and their linking, the value
stacks, the closures of bytecode functions, and the call sites that C++ evaluates.

Bytecode functions take a pointer `fp` to their frame on a separate value stack. A bytecode function
calls another one directly: the caller writes the arguments right after its own frame, where the frame
of the callee starts. Bytecode calls native functions with at most 12 arguments itself. C++ loads
constants, makes the calls with more arguments or an unknown callee, and creates the closures of unknown
functions.

This file is part of `ir_interpreter.cpp`.
*/

extern "C" [[noreturn]] void bc_stack_overflow() { throw stack_space_exception("interpreter"); }
extern "C" [[noreturn]] void bc_unreachable() { throw exception("unreachable code"); }
extern "C" void bc_check_memory() { check_memory("interpreter"); }

typedef uint64_t u64;

/* The value stack of each thread is a reservation of `bc_stack_mask + 1` bytes aligned to its size; its
   last `BC_STACK_GUARD` bytes are inaccessible. Bytecode throws a stack space exception when a frame
   would start in the last `BC_STACK_HEADROOM` bytes. */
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
/* The runtime record of a bytecode function: its bytecode and constant pool. Until its first call,
   `code` is `link`, the bytecode of one instruction with the op `link`, whose number is 0. `consts` is
   written before `code`, so a reader that loads `code` first with acquire order sees the matching
   `consts`. `decl` is the `Decl` of the function, or null in an unused record. It is written after `code`. */
struct bc_rt { const uint32_t * code; const u64 * consts; uint32_t link; lean_object * decl; };
/* The records of the bytecode functions by index. A declaration has two neighboring records, the one with the
   even index for `interpreter.prefer_native = false`. */
static constexpr size_t BC_MAX_FNS = 1u << 21;
extern "C" { bc_rt * bc_rt_table; }

/* checks that `Lean.Compiler.Bytecode.Loop` has the same constants */
extern "C" uint8_t lean_bc_layout_matches(u64 stack_headroom, u64 stack_guard, u64 rt_size, u64 rt_consts, u64 rt_link, u64 rt_decl, u64 closure_fixed);
/* see `Lean.Compiler.Bytecode.Loop.enterFromC` */
extern "C" u64 lean_bc_enter(u64 * fp, bc_rt * rt);

/* ---------------------------------------------------------------------------------------------
   Value stacks. A stack starts with a header of 8 words:
   0: the first free slot
   1: the constant table of the thread. The entry `{id, value}` of a constant site holds the value of the
      constant for the interpreter whose caches have the number `id`.
   2: the length of the constant table
   3, 4, 5: the environment, the options and the `m_id` of the caches of the current interpreter
   6, 7: unused */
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
    if (!VirtualAlloc(s, BC_STACK_CHUNK, MEM_COMMIT, PAGE_READWRITE)) {
        DWORD error = GetLastError();
        VirtualFree(p, 0, MEM_RELEASE);
        SetLastError(error);
        bc_throw_stack_error("commit");
    }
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
    g_bc_stack = s;
    register_thread_finalizer([](void * s) {
#if defined(__has_feature)
#if __has_feature(address_sanitizer)
        __lsan_unregister_root_region(s, bc_stack_mask + 1 - BC_STACK_GUARD);
#endif
#endif
        g_bc_stack = nullptr;
        free(reinterpret_cast<void *>(static_cast<u64 *>(s)[1]));
        bc_release_stack(s);
    }, s);
    return s;
}

/* Entry into bytecode from C++: runs the function `f` on the `n` words at `args`. The words 0, 3, 4 and
   5 of the header of the value stack return to their old values on every exit. */
static u64 bc_run(interpreter & i, bc_rt * f, u64 const * args, size_t n) {
    check_stack("interpreter");
    u64 * s = bc_stack();
    flet<u64> fp(s[0], s[0]), env(s[3], reinterpret_cast<u64>(i.m_env.raw()));
    flet<u64> opts(s[4], reinterpret_cast<u64>(i.m_opts.raw())), id(s[5], i.m_caches->m_id);
    u64 * frame = reinterpret_cast<u64 *>(s[0]);
    if (n > (bc_stack_mask - BC_STACK_GUARD) / 8 - (frame - s)) bc_stack_overflow();
    for (size_t j = 0; j < n; j++) frame[j] = args[j]; // `lean_bc_eval_const` passes `args = frame`
    return lean_bc_enter(frame, f);
}
/* see `Lean.Compiler.Bytecode.Lower` */
extern "C" uint32_t lean_bc_lower(obj_arg d);
extern "C" object * lean_bc_mk_symbol(obj_arg d, size_t boxed_addr, size_t addr);
extern "C" object * lean_bc_extern_c_name(obj_arg d);
/* see `Lean.IR.EvalConst` */
extern "C" uint8_t lean_bc_can_eval(b_obj_arg d);
extern "C" u64 lean_bc_eval_const(b_obj_arg top, b_obj_arg b, u64 * fp);

/* ---------------------------------------------------------------------------------------------
   Closures */

/* A closure of a bytecode function has the fixed arguments `[index, decl, env, opts, args...]`: the index of
   the function, its declaration, and the environment and options of the interpreter that made the closure.
   A closure from a saved environment can have the index of another function or of an unused record, but the
   index always has the parity for the options. */
static constexpr unsigned BC_CLOSURE_FIXED = 4;
static bc_rt * bc_closure_fn(object * index, decl const & d);
static object * bc_call_closure(object * index, object * decl_, object * env_, object * opts_, object * const * args, size_t n) {
    decl d(decl_);
    elab_environment env(env_);
    options opts(opts_);
    return interpreter::with_interpreter<object *>(env, opts, decl_fun_id(d), [&](interpreter & i) {
        return reinterpret_cast<object *>(bc_run(i, bc_closure_fn(index, d), reinterpret_cast<u64 const *>(args), n));
    });
}
template<size_t> using bc_arg = object *;
template<size_t... I> static object * bc_cstub_n(object * index, object * decl, object * env, object * opts, bc_arg<I>... as) {
    object * args[] = {as...};
    return bc_call_closure(index, decl, env, opts, args, sizeof...(I));
}
static object * bc_cstub_m(object ** args) {
    size_t n = decl_params(TO_REF(decl, args[1])).size();
    return bc_call_closure(args[0], args[1], args[2], args[3], args + BC_CLOSURE_FIXED, n);
}
template<size_t... I> static void * bc_mk_cstub(std::index_sequence<I...>) { return reinterpret_cast<void *>(bc_cstub_n<I...>); }
#define BC_CSTUB(n) bc_mk_cstub(std::make_index_sequence<n>())
/* the C function of a closure of a bytecode function by arity, which includes `BC_CLOSURE_FIXED` */
extern "C" void * const bc_cstub_table[LEAN_CLOSURE_MAX_ARGS + 1] = {
    nullptr, nullptr, nullptr, nullptr, nullptr, BC_CSTUB(1), BC_CSTUB(2), BC_CSTUB(3), BC_CSTUB(4), BC_CSTUB(5),
    BC_CSTUB(6), BC_CSTUB(7), BC_CSTUB(8), BC_CSTUB(9), BC_CSTUB(10), BC_CSTUB(11), BC_CSTUB(12)};
static void * bc_cstub(unsigned arity) {
    return arity <= LEAN_CLOSURE_MAX_ARGS ? bc_cstub_table[arity] : reinterpret_cast<void *>(bc_cstub_m);
}

/* ---------------------------------------------------------------------------------------------
   Declarations and their bytecode */

/* a call or a load of a constant that C++ evaluates */
struct bc_site {
    b_obj_arg m_fn, m_mod; // names in the IR of the declaration
    std::vector<uint32_t> m_args; // slot byte offsets
    bool m_pap = false; // whether the site applies `m_fn` partially
    type m_type = type::Object;
    uint32_t m_const_idx = UINT32_MAX; // index of a constant site in the constant tables
};

/* the bytecode of a declaration */
struct bc_fn {
    std::vector<uint32_t> m_bc;
    std::vector<u64> m_consts; // constant pool
    std::forward_list<bc_site> m_sites; // the sites in `m_consts`
    std::vector<uint32_t> m_callees; // the functions that `m_bc` calls or applies partially
};

/* what the interpreter knows about a declaration */
struct bc_decl {
    decl m_decl;
    object_ref m_symbol; // `Option Lean.Compiler.Bytecode.Lower.Symbol`
    void * m_boxed_addr = nullptr; // the address in `m_symbol`
    bc_rt * m_rts = nullptr; // the two records, or null before the first use of the function
    bc_fn m_fns[2]; // by the value of `interpreter.prefer_native`, which selects the callees
    explicit bc_decl(decl const & d): m_decl(d), m_symbol(box(0)) {}
};

/* The state of all interpreters, guarded by `m_mutex` except for `m_num_const_sites`. The memory of the bytecode of a declaration is
   freed when neither an environment nor live bytecode refers to the declaration, see `sweep`, or when
   the declaration lies in a region that is freed, see `forget_region`. */
struct bc_state {
    std::mutex m_mutex;
    std::map<lean_object *, bc_decl> m_decls; // keyed by `m_decl`
    size_t m_num_counted = 0; // the number of declarations with a reference count
    size_t m_sweep_size = 4096; // the size of `m_decls` that triggers the next sweep
    size_t m_num_fns = 0; // the used part of `bc_rt_table`
    std::vector<bc_rt *> m_free_fns; // the unused pairs of records in this part
    std::atomic<size_t> m_num_const_sites{0};
    std::vector<uint32_t> m_free_const_sites;
    /* the output of `lean_bc_lower` for `m_cur` */
    bc_fn * m_cur = nullptr;
    std::vector<uint32_t> m_words;
    std::vector<u64> m_consts;

    bc_state() {
        static_assert(sizeof(void *) == 8, "the interpreter needs a 64-bit platform");
        if (!lean_bc_layout_matches(BC_STACK_HEADROOM, BC_STACK_GUARD, sizeof(bc_rt), offsetof(bc_rt, consts), offsetof(bc_rt, link),
                offsetof(bc_rt, decl), BC_CLOSURE_FIXED))
            lean_internal_panic("the constants of `Lean.Compiler.Bytecode.Loop` differ from `ir_bytecode.h`");
        bc_rt_table = static_cast<bc_rt *>(calloc(BC_MAX_FNS, sizeof(bc_rt)));
        if (!bc_rt_table) lean_internal_panic_out_of_memory();
    }

    void free_sites(bc_fn & d) {
        for (bc_site & s : d.m_sites) if (s.m_const_idx != UINT32_MAX) m_free_const_sites.push_back(s.m_const_idx);
        d.m_sites.clear();
    }

    std::map<lean_object *, bc_decl>::iterator erase(std::map<lean_object *, bc_decl>::iterator it) {
        m_num_counted -= !lean_is_persistent(it->first);
        for (bc_fn & e : it->second.m_fns) free_sites(e);
        if (bc_rt * f = it->second.m_rts) {
            for (int i : {0, 1}) __atomic_store_n(&f[i].decl, nullptr, __ATOMIC_RELAXED);
            m_free_fns.push_back(f);
        }
        return m_decls.erase(it);
    }

    /* whether only `m_decls` refers to the declaration `k` */
    static bool has_only_table_ref(lean_object * k, bc_decl const & d) {
        return std::abs(__atomic_load_n(&k->m_rc, __ATOMIC_ACQUIRE)) == (is_scalar(d.m_symbol.raw()) ? 1 : 2);
    }

    /* Erases the declarations that only `m_decls` refers to and that no other declaration calls. A closure, a cache and a running function
       keep their environment alive, which refers to its declarations. */
    void sweep() {
        std::vector<bc_decl *> live;
        std::unordered_set<bc_decl *> seen;
        auto visit = [&](bc_decl & d) { if (seen.insert(&d).second) live.push_back(&d); };
        for (auto & [k, d] : m_decls) if (!has_only_table_ref(k, d)) visit(d);
        while (!live.empty()) {
            bc_decl * d = live.back(); live.pop_back();
            for (bc_fn & e : d->m_fns)
                for (uint32_t f : e.m_callees) if (lean_object * k = bc_rt_table[f].decl) visit(m_decls.at(k));
        }
        for (auto it = m_decls.begin(); it != m_decls.end();) it = seen.count(&it->second) ? std::next(it) : erase(it);
        m_sweep_size = std::max<size_t>(4096, 2 * m_decls.size());
    }

    bc_decl & get(decl const & d) {
        auto it = m_decls.find(d.raw());
        if (it != m_decls.end()) return it->second;
        if (m_decls.size() >= m_sweep_size) sweep();
        lean_mark_mt(d.raw()); // `sweep` can run on another thread
        bc_decl & e = m_decls.emplace(d.raw(), d).first->second;
        m_num_counted += !lean_is_persistent(d.raw());
        return e;
    }

    bc_rt * get_fn(decl const & d) {
        bc_decl & e = get(d);
        if (!e.m_rts) {
            if (m_free_fns.empty() && m_num_fns == BC_MAX_FNS) sweep();
            if (m_free_fns.empty()) {
                if (m_num_fns == BC_MAX_FNS) throw exception("too many bytecode functions");
                m_free_fns.push_back(&bc_rt_table[m_num_fns]);
                m_num_fns += 2;
            }
            e.m_rts = m_free_fns.back();
            m_free_fns.pop_back();
            for (bc_rt * f : {e.m_rts, e.m_rts + 1}) {
                __atomic_store_n(&f->code, &f->link, __ATOMIC_RELEASE);
                __atomic_store_n(&f->decl, d.raw(), __ATOMIC_RELEASE);
            }
        }
        return e.m_rts + g_interpreter->m_prefer_native;
    }

    /* creates the bytecode of `f` if it does not exist */
    void link(bc_rt * f) {
        if (f->code != &f->link) return;
        // heartbeats count the allocations of the program, and the allocations of lowering depend on when it runs
        scope_restore_num_heartbeats keep;
        bc_decl & d = m_decls.at(f->decl);
        bc_fn & e = d.m_fns[f - d.m_rts];
        free_sites(e);
        e.m_callees.clear();
        flet<bc_fn *> cur(m_cur, &e);
        m_words.clear();
        m_consts.assign(1, 0);
        m_consts[0] = lean_bc_lower(d.m_decl.to_obj_arg());
        if (m_consts[0] == 0) {
            decl_fun_body(d.m_decl); // throws if there is no body
            throw exception(sstream() << "(interpreter) cannot run '" << decl_fun_id(d.m_decl) << "', its IR is not supported or it has too many variables");
        }
        e.m_bc = m_words;
        e.m_consts = m_consts;
        __atomic_store_n(&f->consts, e.m_consts.data(), __ATOMIC_RELEASE);
        __atomic_store_n(&f->code, e.m_bc.data(), __ATOMIC_RELEASE);
    }

    bc_site & add_site(b_obj_arg fn, b_obj_arg mod) {
        bc_site & s = m_cur->m_sites.emplace_front();
        s.m_fn = fn;
        s.m_mod = mod;
        return s;
    }
};
static bc_state * g_bc = nullptr; // set by the first call of `bc_init`
static bc_state & bc_init() {
    static bool const init = [] { __atomic_store_n(&g_bc, new bc_state(), __ATOMIC_RELEASE); return true; }();
    (void) init;
    return *g_bc;
}
static bc_rt * bc_get_fn(decl const & d) {
    bc_state & st = bc_init();
    std::lock_guard<std::mutex> lock(st.m_mutex);
    return st.get_fn(d);
}
static bc_rt * bc_closure_fn(object * index, decl const & d) {
    bc_init();
    bc_rt * f = &bc_rt_table[lean_unbox(index)];
    return __atomic_load_n(&f->decl, __ATOMIC_ACQUIRE) == d.raw() ? f : bc_get_fn(d);
}

/* the address of the C function of an `extern` declaration or of the unboxed version of a compiled
   function */
static void * bc_native_addr(interpreter::symbol_cache_entry const & sym, name const & fn) {
    object_ref cname(lean_bc_extern_c_name(sym.m_decl.to_obj_arg()));
    if (!is_scalar(cname.raw())) return lookup_symbol_in_cur_exe(string_cstr(cnstr_get(cname.raw(), 0)));
    // a function without a boxed version has only one address
    if (!sym.m_native.m_boxed) return sym.m_native.m_addr;
    elab_environment const & env = g_interpreter->m_env;
    std::string sym_name = get_symbol_stem(env, sym.m_mod, fn).data();
    if (optional<name> n = get_export_name_for(env, sym.m_mod, fn)) sym_name = n->get_string().data();
    return lookup_symbol_in_cur_exe(sym_name.c_str());
}

/* The functions that `Lean.Compiler.Bytecode.Lower` calls. They run in `bc_state::link`. */
extern "C" object * lean_bc_word(uint32_t w) { g_bc->m_words.push_back(w); return box(0); }
extern "C" object * lean_bc_const(uint64_t v) {
    lean_bc_word(g_bc->m_consts.size());
    g_bc->m_consts.push_back(v);
    return box(0);
}
extern "C" uint32_t lean_bc_num_words() { return g_bc->m_words.size(); }
extern "C" uint32_t lean_bc_word_at(uint32_t i) { return g_bc->m_words[i]; }
extern "C" object * lean_bc_patch(uint32_t i, uint32_t w) { g_bc->m_words[i] = w; return box(0); }
extern "C" object * lean_bc_shrink(uint32_t n) { g_bc->m_words.resize(n); return box(0); }
extern "C" uint8_t lean_bc_has_memory_limit() { return has_max_memory(); }
/* see `Lean.Compiler.Bytecode.Lower.getSymbol` */
extern "C" object * lean_bc_symbol(b_obj_arg fn_, b_obj_arg mod) {
    try {
        name const & fn = TO_REF(name, fn_);
        auto const & sym = g_interpreter->lookup_symbol(fn, mod);
        bc_decl & d = g_bc->get(sym.m_decl);
        void * boxed = sym.m_native.m_addr;
        if (is_scalar(d.m_symbol.raw()) || d.m_boxed_addr != boxed) {
            size_t addr = reinterpret_cast<size_t>(bc_native_addr(sym, fn));
            d.m_symbol = object_ref(lean_bc_mk_symbol(sym.m_decl.to_obj_arg(), reinterpret_cast<size_t>(boxed), addr));
            d.m_boxed_addr = boxed;
        }
        return d.m_symbol.to_obj_arg();
    } catch (exception &) {
        return box(0);
    }
}
extern "C" uint32_t lean_bc_fn_index(b_obj_arg d) {
    uint32_t i = g_bc->get_fn(TO_REF(decl, d)) - bc_rt_table;
    g_bc->m_cur->m_callees.push_back(i);
    return i;
}
extern "C" u64 lean_bc_site(b_obj_arg fn, b_obj_arg mod, b_obj_arg args, uint8_t pap) {
    bc_site & s = g_bc->add_site(fn, mod);
    s.m_pap = pap;
    for (size_t i = 0; i < lean_array_size(args); i++) s.m_args.push_back(lean_unbox_uint32(lean_array_get_core(args, i)));
    return reinterpret_cast<u64>(&s);
}
extern "C" u64 lean_bc_const_site(b_obj_arg fn, b_obj_arg mod, b_obj_arg ty) {
    bc_site & s = g_bc->add_site(fn, mod);
    s.m_type = to_type(ty);
    if (g_bc->m_free_const_sites.empty()) g_bc->m_free_const_sites.push_back(g_bc->m_num_const_sites++);
    s.m_const_idx = g_bc->m_free_const_sites.back();
    g_bc->m_free_const_sites.pop_back();
    return reinterpret_cast<u64>(&s);
}
extern "C" uint32_t lean_bc_const_index(u64 site) { return reinterpret_cast<bc_site *>(site)->m_const_idx; }
extern "C" u64 lean_bc_cstub_addr(uint32_t arity) { return reinterpret_cast<u64>(bc_cstub(arity)); }

void forget_region(char const * begin, char const * end) {
    bc_state * st = __atomic_load_n(&g_bc, __ATOMIC_ACQUIRE);
    if (!st) return;
    std::lock_guard<std::mutex> lock(st->m_mutex);
    auto it = st->m_decls.lower_bound(reinterpret_cast<lean_object *>(const_cast<char *>(begin)));
    while (it != st->m_decls.end() && reinterpret_cast<char const *>(it->first) < end) it = st->erase(it);
    if (!st->m_num_counted) return;
    // A declaration outside the region can refer to objects in it. Afterwards, `m_decls` never frees such
    // a declaration, so that it never decrements an object in the region.
    st->sweep();
    for (auto & [k, d] : st->m_decls) {
        if (bc_state::has_only_table_ref(k, d))
            lean_mark_persistent_shared(k); // other threads can use the objects that `k` refers to
    }
}

/* ---------------------------------------------------------------------------------------------
   Calls between the interpreter class and bytecode */

value bc_call(interpreter & interp, decl const & d, value const * args) {
    return value(bc_run(interp, bc_get_fn(d), reinterpret_cast<u64 const *>(args), decl_params(d).size()));
}

object * bc_mk_closure(interpreter & interp, decl const & d, unsigned n, object ** args) {
    bc_rt * f = bc_get_fn(d);
    unsigned fixed = BC_CLOSURE_FIXED;
    unsigned arity = decl_params(d).size() + fixed;
    object * cls = alloc_closure(bc_cstub(arity), arity, n + fixed);
    closure_set(cls, 0, box(f - bc_rt_table));
    closure_set(cls, 1, d.to_obj_arg());
    closure_set(cls, 2, interp.m_env.to_obj_arg());
    closure_set(cls, 3, interp.m_opts.to_obj_arg());
    for (unsigned i = 0; i < n; i++) closure_set(cls, i + fixed, args[i]);
    return cls;
}

bool bc_eval_const(decl const & d, value & r) {
    object * b = decl_fun_body(d).raw();
    if (!lean_bc_can_eval(d.raw())) return false;
    u64 * s = bc_stack();
    u64 * fp = reinterpret_cast<u64 *>(s[0]);
    unsigned num_vars = decl_max_var(d).get_small_value();
    u64 end = reinterpret_cast<u64>(fp + num_vars);
    if ((end & bc_stack_mask) > bc_stack_mask - BC_STACK_HEADROOM) bc_stack_overflow();
    // a call can overwrite its arguments, which are at `end`, only after it has read them
    flet<u64> frame(s[0], end);
    r = value(lean_bc_eval_const(box(num_vars + 1), b, fp));
    return true;
}
/* The functions that `Lean.IR.EvalConst` calls. The `n` arguments are the variables from `x` on. */
extern "C" u64 lean_bc_eval_load(b_obj_arg fn, b_obj_arg mod, b_obj_arg ty) {
    return g_interpreter->load(TO_REF(name, fn), mod, to_type(ty)).m_num;
}
extern "C" u64 lean_bc_eval_call(b_obj_arg fn, b_obj_arg mod, b_obj_arg x, b_obj_arg n, u64 * fp) {
    value const * args = reinterpret_cast<value *>(fp + unbox(x) - 1);
    return g_interpreter->call_values(TO_REF(name, fn), mod, args, unbox(n)).m_num;
}
extern "C" u64 lean_bc_eval_pap(b_obj_arg fn, b_obj_arg mod, b_obj_arg x, b_obj_arg n, u64 * fp) {
    object ** args = reinterpret_cast<object **>(fp + unbox(x) - 1);
    return reinterpret_cast<u64>(g_interpreter->mk_pap(TO_REF(name, fn), mod, unbox(n), args));
}

/* the op `link` of the function `f` with the frame `fp` */
extern "C" void bc_link(bc_rt * f, u64 * fp) {
    bc_stack()[0] = reinterpret_cast<u64>(fp + decl_params(TO_REF(decl, f->decl)).size());
    std::lock_guard<std::mutex> lock(g_bc->m_mutex);
    g_bc->link(f);
}

/* the op `site_call` */
extern "C" u64 bc_site_call(bc_site * s, u64 * fp) {
    size_t n = s->m_args.size();
    value * vals = static_cast<value *>(LEAN_ALLOCA(n * sizeof(value)));
    for (size_t i = 0; i < n; i++) vals[i] = value(fp[s->m_args[i] / 8]);
    name const & fn = TO_REF(name, s->m_fn);
    if (s->m_pap) return reinterpret_cast<u64>(g_interpreter->mk_pap(fn, s->m_mod, n, reinterpret_cast<object **>(vals)));
    return g_interpreter->call_values(fn, s->m_mod, vals, n).m_num;
}

/* the op `ldconst` for a constant that is not in the constant table of the thread */
extern "C" u64 bc_load_const(bc_site * s) {
    value v = g_interpreter->load(TO_REF(name, s->m_fn), s->m_mod, s->m_type);
    u64 * hdr = bc_stack();
    size_t i = s->m_const_idx;
    if (i >= hdr[2]) {
        size_t n = 64;
        while (n < g_bc->m_num_const_sites) n *= 2;
        u64 * t = static_cast<u64 *>(calloc(n, 2 * sizeof(u64)));
        if (!t) lean_internal_panic_out_of_memory();
        u64 * old = reinterpret_cast<u64 *>(hdr[1]);
        std::copy(old, old + 2 * hdr[2], t);
        free(old);
        hdr[1] = reinterpret_cast<u64>(t);
        hdr[2] = n;
    }
    u64 * e = reinterpret_cast<u64 *>(hdr[1]) + 2 * i;
    e[0] = hdr[5];
    e[1] = v.m_num;
    return v.m_num;
}
