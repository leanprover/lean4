/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The part of the bytecode interpreter that is written in C++. `ir_interpreter.cpp` includes this file.
The introduction in `Lean.Compiler.Bytecode` explains bytecode and defines the terms that we use here,
such as stack slot, stack frame, function table and constant pool.

The Lean part of the interpreter lowers a function and executes its bytecode. This file does the rest:
* It allocates a value stack for each thread.
* It calls bytecode functions from C++ and from native code.
* It manages the function table, which all threads share, and frees unused bytecode.
* It finds declarations by name, during lowering and during execution.
*/

extern "C" [[noreturn]] void bc_stack_overflow() { throw stack_space_exception("interpreter"); }
extern "C" [[noreturn]] void bc_unreachable() { throw exception("unreachable code"); }
extern "C" void bc_check_memory() { check_memory("interpreter"); }

typedef uint64_t u64;

/* All value stacks have the same size. It is the configured size of a thread stack, rounded down to a
   power of two and limited to the range from `BC_STACK_MIN_SIZE` to `BC_STACK_MAX_SIZE`. The last
   `BC_STACK_GUARD` bytes are inaccessible. For `BC_STACK_HEADROOM` see `Lean.IR.Stack`. */
static constexpr u64 BC_STACK_MIN_SIZE = 64ull << 20;
static constexpr u64 BC_STACK_MAX_SIZE = 64ull << 30;
static constexpr u64 BC_STACK_HEADROOM = 16ull << 20;
static constexpr u64 BC_STACK_GUARD = 1ull << 20;
/* The size of a value stack minus 1. The address of a value stack is a multiple of its size, so
   `p & ~bc_stack_mask` is the address of the value stack that contains `p`. */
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
/* An entry of the function table: the bytecode, the constant pool, the instruction `link` and the
   declaration. Until the function is lowered, `code` is `&link` and `consts` is unused. An unused entry
   has no declaration. `bc_decl` owns the declaration. */
struct bc_rt { const uint16_t * code; const u64 * consts; uint16_t link; lean_object * decl; };
/* The function table. Its address never changes, because the interpreter loop can hold a pointer to an
   entry while another thread adds functions. */
static constexpr size_t BC_MAX_FNS = 1u << 21;
extern "C" { bc_rt * bc_rt_table; }

/* `Lean.Compiler.Bytecode.Runtime.layoutMatches` */
extern "C" uint8_t lean_bc_layout_matches(u64 stack_headroom, u64 stack_guard, u64 rt_size, u64 rt_consts, u64 rt_link, u64 rt_decl, u64 closure_fixed,
    u64 constants, u64 capacity, u64 env, u64 opts, u64 cache_id);
/* `Lean.Compiler.Bytecode.Loop.enterFromC` */
extern "C" u64 lean_bc_enter(u64 * fp, bc_rt * rt);

/* The value stack of the thread. The thread allocates it at the first use and frees it when it ends, see
   `bc_stack`. */
LEAN_THREAD_PTR(u64, g_bc_stack);

/* The header of a value stack, see `Lean.Compiler.Bytecode.Runtime`. */
struct bc_header {
    u64 * top; // the stack top
    u64 * constants; // the table of evaluated constants, two words for each entry
    u64 capacity; // the number of entries
    object * env;
    object * opts;
    u64 cache_id; // `m_id` of the caches of the running interpreter
    u64 unused[2];
};

#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#define BC_LEAK_ROOTS
#endif
#endif

#ifdef LEAN_WINDOWS
/* Handles the first access to a part of the value stack: gives memory to this part. */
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

static bc_header * bc_stack() {
    if (u64 * s = g_bc_stack) return reinterpret_cast<bc_header *>(s);
    bc_init_stack_size();
    u64 * s = static_cast<u64 *>(bc_reserve_stack());
    if (!s) throw exception("cannot allocate the value stack of the interpreter");
#ifdef BC_LEAK_ROOTS
    __lsan_register_root_region(s, bc_stack_mask + 1 - BC_STACK_GUARD);
#endif
    bc_header * h = reinterpret_cast<bc_header *>(s);
    h->top = reinterpret_cast<u64 *>(h + 1);
    g_bc_stack = s;
    register_thread_finalizer([](void * s) {
        // The release of a cached value can run bytecode, which needs the value stack. The interpreters that
        // start for this must not leave caches behind.
        g_finalizing_caches = true;
        delete std::exchange(interpreter::left_caches(), nullptr);
#ifdef BC_LEAK_ROOTS
        __lsan_unregister_root_region(s, bc_stack_mask + 1 - BC_STACK_GUARD);
#endif
        g_bc_stack = nullptr;
        free(static_cast<bc_header *>(s)->constants);
        bc_release_stack(s);
    }, s);
    return h;
}

/* Calls the bytecode function `f` with `n` arguments. The new stack frame starts at the stack top. During
   the call, the header contains the environment and the options of `i`, and the number `m_id` that
   identifies the caches of `i`. Afterwards these words and the stack top get their old values back. */
static u64 bc_run(interpreter & i, bc_rt * f, u64 const * args, size_t n) {
    check_stack("interpreter");
    bc_header * h = bc_stack();
    flet<u64 *> top(h->top, h->top);
    flet<object *> env(h->env, i.m_env.raw()), opts(h->opts, i.m_opts.raw());
    flet<u64> id(h->cache_id, i.m_caches->m_id);
    u64 * frame = h->top;
    if (n > (bc_stack_mask - BC_STACK_GUARD) / 8 - (frame - reinterpret_cast<u64 *>(h))) bc_stack_overflow();
    for (size_t j = 0; j < n; j++) frame[j] = args[j];
    return lean_bc_enter(frame, f);
}
/* `lower` and `mkSymbol` in `Lean.Compiler.Bytecode.Lower` */
extern "C" object * lean_bc_lower(obj_arg d);
extern "C" object * lean_bc_mk_symbol(obj_arg d, size_t native_addr, uint8_t consumes);
extern "C" object * lean_bc_format(obj_arg env, obj_arg d, obj_arg code);
/* `canEval` and `evalBody` in `Lean.Compiler.IR.EvalConst` */
extern "C" uint32_t lean_bc_can_eval(b_obj_arg d);
extern "C" u64 lean_bc_eval_const(b_obj_arg top, b_obj_arg b, u64 * fp);

/* Closures of bytecode functions

   A closure of a bytecode function points to a *stub*, a C function that calls the interpreter. The
   closure captures what the stub needs, in front of the other arguments: the index of the function in the
   function table, the declaration, the environment and the options.

   For example, let `add` be a bytecode function with two parameters. The partial application `add x` is a
   closure of arity 6 with the stub `bc_cstub_table[6]` and the captured arguments `box(i), decl, env,
   opts, x`. When native code applies the closure to `y`, it calls the stub with all six arguments. */

/* The common part of all stubs. `args` are the arguments of the bytecode function. The entry with the
   captured index can belong to another declaration by now. In this case we look up the declaration. */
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
/* The stubs by the arity of the closure, including the four arguments for the stub. A closure with a
   larger arity than `LEAN_CLOSURE_MAX_ARGS` gets all arguments in one array and uses `bc_cstub_m`. */
extern "C" void * const bc_cstub_table[LEAN_CLOSURE_MAX_ARGS + 1] = {
    nullptr, nullptr, nullptr, nullptr, nullptr, BC_CSTUB(1), BC_CSTUB(2), BC_CSTUB(3), BC_CSTUB(4), BC_CSTUB(5),
    BC_CSTUB(6), BC_CSTUB(7), BC_CSTUB(8), BC_CSTUB(9), BC_CSTUB(10), BC_CSTUB(11), BC_CSTUB(12)};
static void * bc_cstub(unsigned arity) {
    return arity <= LEAN_CLOSURE_MAX_ARGS ? bc_cstub_table[arity] : reinterpret_cast<void *>(bc_cstub_m);
}

/* The functions of the process

   Two functions can call each other. When the first one is lowered, the second one therefore needs an
   index in the function table before it has bytecode. So a function gets its index when C++ or
   lowering first refers to it, and its bytecode at its first call.

   Every environment can declare new functions, so unused functions must be freed. A function is in use
   if an environment or a closure refers to its declaration, or if the bytecode of a function in use
   refers to its index. `m_callees` contains these indices, and `sweep` follows them. */

/* A *site* describes an application, or a use of a Lean constant, for which C++ finds the declaration by
   name during execution. The constant pool contains the address of the site. */
struct bc_site {
    b_obj_arg m_fn, m_mod; // names in the IR of the declaration
    bool m_pap = false; // whether the site applies `m_fn` partially
    type m_type = type::Object;
    uint32_t m_const_idx = UINT32_MAX; // the entry for this site in the tables of evaluated constants, if it is a use of a Lean constant
};

/* The result of lowering a function. The list `m_sites` never moves its elements, because the constant
   pool contains their addresses. */
struct bc_fn {
    object_ref m_code; // `Option Lean.Compiler.Bytecode.Lower.Bytecode`, whose byte arrays the loop reads
    std::forward_list<bc_site> m_sites; // the sites in the constant pool
    std::vector<uint32_t> m_callees; // the functions that the bytecode calls or applies partially
    bc_fn(): m_code(box(0)) {}
};

/* A declaration with its bytecode. A call in the bytecode goes to a native function or to a bytecode
   function, depending on the option `interpreter.prefer_native`. There is one version of the bytecode for
   each value of the option. It calls the declarations from the environment in which the function was
   lowered, as native code calls the functions that it was linked with. The bytecode contains addresses of names and literals in the declaration, so
   `m_decl` keeps the declaration alive. */
struct bc_decl {
    decl m_decl;
    object_ref m_symbol; // `Option Lean.Compiler.Bytecode.Lower.Symbol`
    void * m_native_addr = nullptr; // the address in `m_symbol`
    bc_rt * m_rts = nullptr; // the entries of both versions, or null if there is none yet
    bc_fn m_fns[2]; // by the value of `interpreter.prefer_native`
    explicit bc_decl(decl const & d): m_decl(d), m_symbol(box(0)) {}
};

/* All functions of the process. A thread must hold `m_mutex` to access the fields. It also holds `m_mutex`
   while it lowers a function. */
struct bc_state {
    std::mutex m_mutex;
    std::map<lean_object *, bc_decl> m_decls; // keyed by `m_decl`
    size_t m_sweep_size = 4096; // the size of `m_decls` that triggers the next sweep
    size_t m_num_fns = 0; // the used part of `bc_rt_table`
    std::vector<bc_rt *> m_free_fns; // the unused pairs of entries in this part, given by their first entries
    size_t m_num_const_sites = 0; // the number of entries that constants have got so far, including the free ones
    std::vector<uint32_t> m_free_const_sites;
    bc_fn * m_cur = nullptr; // the function being lowered

    bc_state() {
        static_assert(sizeof(void *) == 8, "the interpreter needs a 64-bit platform");
        if (!lean_bc_layout_matches(BC_STACK_HEADROOM, BC_STACK_GUARD, sizeof(bc_rt), offsetof(bc_rt, consts), offsetof(bc_rt, link),
                offsetof(bc_rt, decl), BC_CLOSURE_FIXED, offsetof(bc_header, constants), offsetof(bc_header, capacity),
                offsetof(bc_header, env), offsetof(bc_header, opts), offsetof(bc_header, cache_id)))
            lean_internal_panic("the constants of `Lean.Compiler.Bytecode.Runtime` differ from `ir_bytecode.h`");
        bc_rt_table = static_cast<bc_rt *>(calloc(BC_MAX_FNS, sizeof(bc_rt)));
        if (!bc_rt_table) lean_internal_panic_out_of_memory();
    }

    /* Forgets the sites of `d`. Other constants can then get the entries of `d` in the tables of evaluated
       constants, although these tables still contain the old values. An old value is valid only for the
       caches that own it. These caches also own an environment for which the function of `d` ran. This
       function stays in use as long as the environment exists, so the caches no longer exist now. If the
       lowering of `d` failed, no site of `d` has ever stored a value. */
    void free_sites(bc_fn & d) {
        for (bc_site & s : d.m_sites) if (s.m_const_idx != UINT32_MAX) m_free_const_sites.push_back(s.m_const_idx);
        d.m_sites.clear();
    }

    std::map<lean_object *, bc_decl>::iterator erase(std::map<lean_object *, bc_decl>::iterator it) {
        for (bc_fn & e : it->second.m_fns) free_sites(e);
        if (bc_rt * f = it->second.m_rts) {
            for (int i : {0, 1}) {
                __atomic_store_n(&f[i].decl, nullptr, __ATOMIC_RELAXED);
                __atomic_store_n(&f[i].code, &f[i].link, __ATOMIC_RELAXED);
                __atomic_store_n(&f[i].consts, nullptr, __ATOMIC_RELAXED);
            }
            m_free_fns.push_back(f);
        }
        return m_decls.erase(it);
    }

    /* Whether only `m_decls` refers to the declaration `k`. Its entry `d` owns one reference to `k` through
       `m_decl`, and a second one through `m_symbol` if there is a symbol. The result is `false` for a
       persistent declaration. */
    static bool has_only_table_ref(lean_object * k, bc_decl const & d) {
        return std::abs(__atomic_load_n(&k->m_rc, __ATOMIC_ACQUIRE)) == (is_scalar(d.m_symbol.raw()) ? 1 : 2);
    }

    /* The region in `rs` that contains the address `p`, or `rs.end()`. */
    static compacted_regions::iterator find_region(compacted_regions & rs, void const * p) {
        char const * c = static_cast<char const *>(p);
        auto it = rs.upper_bound(c);
        return it != rs.begin() && c < std::prev(it)->second ? std::prev(it) : rs.end();
    }

    /* Removes each region from `rs` that contains an object which the objects `todo` refer to. */
    static void remove_reachable(compacted_regions & rs, std::vector<lean_object *> todo) {
        std::unordered_set<lean_object *> seen;
        auto visit = [&](lean_object * o) { if (!lean_is_scalar(o) && seen.insert(o).second) todo.push_back(o); };
        while (!todo.empty()) {
            lean_object * o = todo.back(); todo.pop_back();
            auto it = find_region(rs, o);
            if (it != rs.end()) rs.erase(it);
            if (lean_is_ctor(o)) {
                for (unsigned i = 0; i < lean_ctor_num_objs(o); i++) visit(lean_ctor_get(o, i));
            } else if (lean_is_array(o)) {
                for (size_t i = 0; i < lean_array_size(o); i++) visit(lean_array_get_core(o, i));
            }
        }
    }

    /* Frees all functions that are not in use. The search starts at the declarations that something other than
       `m_decls` refers to, and follows the callees. The caller wants to free the regions `rs`, so nothing
       else refers to them, and the search does not start at a declaration in `rs`. A function in use can
       still call a declaration from an environment that no longer exists, and this declaration can lie in
       a region or refer to one. Such regions are removed from `rs`, and stay mapped until the process ends:
       the callee can return a literal of the region, so the region can be in use after all functions that
       call the callee are freed. */
    void sweep(compacted_regions & rs) {
        std::vector<bc_decl *> live;
        std::unordered_set<bc_decl *> seen;
        auto visit = [&](bc_decl & d) { if (seen.insert(&d).second) live.push_back(&d); };
        for (auto & [k, d] : m_decls) if (find_region(rs, k) == rs.end() && !has_only_table_ref(k, d)) visit(d);
        std::vector<lean_object *> callees;
        while (!live.empty()) {
            bc_decl * d = live.back(); live.pop_back();
            for (bc_fn & e : d->m_fns)
                for (uint32_t f : e.m_callees) {
                    lean_object * k = bc_rt_table[f].decl;
                    visit(m_decls.at(k));
                    if (!rs.empty()) callees.push_back(k);
                }
        }
        for (auto it = m_decls.begin(); it != m_decls.end();) it = seen.count(&it->second) ? std::next(it) : erase(it);
        remove_reachable(rs, std::move(callees));
        m_sweep_size = std::max<size_t>(4096, 2 * m_decls.size());
    }

    void sweep() { compacted_regions none; sweep(none); }

    bc_decl & get(decl const & d) {
        auto it = m_decls.find(d.raw());
        if (it != m_decls.end()) return it->second;
        if (m_decls.size() >= m_sweep_size) sweep();
        lean_mark_mt(d.raw()); // `sweep` can run on another thread
        return m_decls.emplace(d.raw(), d).first->second;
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

    /* Lowers `f`, unless another thread did so while this thread waited for `m_mutex`. Other threads read the
   entry without the lock. They read `code` first, so we write `code` last. If lowering fails, we throw an
   exception, do not change the entry, and forget the sites and callees that lowering recorded. */
    void link(bc_rt * f) {
        if (f->code != &f->link) return;
        // heartbeats count the allocations of the program, and the allocations of lowering depend on when it runs
        scope_restore_num_heartbeats keep;
        bc_decl & d = m_decls.at(f->decl);
        bc_fn & e = d.m_fns[f - d.m_rts];
        try {
            flet<bc_fn *> cur(m_cur, &e);
            e.m_code = object_ref(lean_bc_lower(d.m_decl.to_obj_arg()));
            if (is_scalar(e.m_code.raw())) {
                decl_fun_body(d.m_decl); // throws if there is no body
                throw exception(sstream() << "(interpreter) cannot run '" << decl_fun_id(d.m_decl) << "', its IR is not supported or it is too large");
            }
        } catch (...) {
            free_sites(e);
            e.m_callees.clear();
            throw;
        }
        object * bc = cnstr_get(e.m_code.raw(), 0);
        auto data = [&](unsigned i) { return static_cast<void const *>(lean_sarray_cptr(cnstr_get(bc, i))); };
        __atomic_store_n(&f->consts, static_cast<u64 const *>(data(1)), __ATOMIC_RELEASE);
        __atomic_store_n(&f->code, static_cast<uint16_t const *>(data(0)), __ATOMIC_RELEASE);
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

/* Lowering calls these functions on the thread that holds `m_mutex` in `bc_state::link`. */
extern "C" uint8_t lean_bc_has_memory_limit() { return has_max_memory(); }
/* `Lean.Compiler.Bytecode.Lower.getSymbol`. The symbol of a declaration is stored in `m_symbol`. We create a
   new one if the address of the native function has changed. */
extern "C" object * lean_bc_symbol(b_obj_arg fn_, b_obj_arg mod) {
    try {
        name const & fn = TO_REF(name, fn_);
        // this thread holds `m_mutex`, which the threads that it waits for can need
        if (lean_ir_lookup_waits(g_interpreter->m_env.raw(), mod, fn_)) return box(0);
        auto const & sym = g_interpreter->lookup_symbol(fn, mod);
        bc_decl & d = g_bc->get(sym.m_decl);
        void * addr = sym.m_native.m_addr;
        if (is_scalar(d.m_symbol.raw()) || d.m_native_addr != addr) {
            d.m_symbol = object_ref(lean_bc_mk_symbol(sym.m_decl.to_obj_arg(), reinterpret_cast<size_t>(addr), sym.m_native.m_boxed));
            d.m_native_addr = addr;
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
extern "C" u64 lean_bc_site(b_obj_arg fn, b_obj_arg mod, uint8_t pap) {
    bc_site & s = g_bc->add_site(fn, mod);
    s.m_pap = pap;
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

void forget_regions(compacted_regions & rs) {
    bc_state * st = __atomic_load_n(&g_bc, __ATOMIC_ACQUIRE);
    if (!st) return;
    std::lock_guard<std::mutex> lock(st->m_mutex);
    st->sweep(rs);
}

/* The functions that `ir_interpreter.cpp` declares and uses. */

value bc_call(interpreter & interp, decl const & d, value const * args) {
    return value(bc_run(interp, bc_get_fn(d), reinterpret_cast<u64 const *>(args), decl_params(d).size()));
}

object * bc_mk_closure(interpreter & interp, decl const & d, unsigned n, object ** args) {
    bc_rt * f = bc_get_fn(d);
    unsigned fixed = BC_CLOSURE_FIXED;
    unsigned arity = decl_params(d).size() + fixed;
    if (arity > UINT16_MAX)
        throw exception(sstream() << "(interpreter) cannot create a closure of '" << decl_fun_id(d) << "', it has too many parameters");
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
    uint32_t top = lean_bc_can_eval(d.raw());
    if (!top) return false;
    bc_header * h = bc_stack();
    u64 * fp = h->top, * end = fp + top - 1;
    if ((reinterpret_cast<u64>(end) & bc_stack_mask) > bc_stack_mask - BC_STACK_HEADROOM) bc_stack_overflow();
    flet<u64 *> frame(h->top, end);
    r = value(lean_bc_eval_const(box(top), b, fp));
    return true;
}
/* The functions that `Lean.Compiler.IR.EvalConst` calls. `fp` is the stack frame. The arguments are in
   consecutive stack slots, starting with the stack slot of the variable `x`. */
extern "C" u64 lean_bc_eval_load(b_obj_arg fn, b_obj_arg mod, b_obj_arg ty) {
    return g_interpreter->load(TO_REF(name, fn), mod, to_type(ty)).m_num;
}
extern "C" u64 lean_bc_eval_call(b_obj_arg fn, b_obj_arg mod, b_obj_arg x, b_obj_arg n, u64 * fp) {
    value * args = reinterpret_cast<value *>(fp + unbox(x) - 1);
    // a native function with many parameters can read its arguments after it has called the interpreter
    flet<u64 *> top(bc_stack()->top, reinterpret_cast<u64 *>(args) + unbox(n));
    return g_interpreter->call_values(TO_REF(name, fn), mod, args, unbox(n)).m_num;
}
extern "C" u64 lean_bc_eval_pap(b_obj_arg fn, b_obj_arg mod, b_obj_arg x, b_obj_arg n, u64 * fp) {
    object ** args = reinterpret_cast<object **>(fp + unbox(x) - 1);
    return reinterpret_cast<u64>(g_interpreter->mk_pap(TO_REF(name, fn), mod, unbox(n), args));
}

/* The instruction `link`. The stack frame `fp` contains only the arguments of `f`. Its caller has not set
   the stack top, because the size of the stack frame is unknown before lowering. We set the stack top to
   the end of the arguments. */
extern "C" void bc_link(bc_rt * f, u64 * fp) {
    bc_stack()->top = fp + decl_params(TO_REF(decl, f->decl)).size();
    std::lock_guard<std::mutex> lock(g_bc->m_mutex);
    g_bc->link(f);
}

/* The instruction `site_call`: applies the declaration that `s` names to the `n` arguments in the stack
   slots `args`. The number `n` has no small limit, so the arguments stay on the value stack, and
   `call_values` boxes them in place. */
extern "C" u64 bc_site_call(bc_site * s, u64 * args, uint32_t n) {
    name const & fn = TO_REF(name, s->m_fn);
    if (s->m_pap) return reinterpret_cast<u64>(g_interpreter->mk_pap(fn, s->m_mod, n, reinterpret_cast<object **>(args)));
    return g_interpreter->call_values(fn, s->m_mod, reinterpret_cast<value *>(args), n).m_num;
}

/* The instruction `ldconst`, if the table of evaluated constants has no valid value: computes the value
   of the Lean constant and stores it in this table. The table borrows the value. Each value is stored
   together with the number `m_id` of the caches that own it, because interpreters with other caches use
   the same table. */
extern "C" u64 bc_load_const(bc_site * s) {
    value v = g_interpreter->load(TO_REF(name, s->m_fn), s->m_mod, s->m_type);
    bc_header * h = bc_stack();
    size_t i = s->m_const_idx;
    if (i >= h->capacity) {
        size_t n = 64;
        while (n <= i) n *= 2;
        u64 * t = static_cast<u64 *>(calloc(n, 2 * sizeof(u64)));
        if (!t) lean_internal_panic_out_of_memory();
        std::copy(h->constants, h->constants + 2 * h->capacity, t);
        free(h->constants);
        h->constants = t;
        h->capacity = n;
    }
    u64 * e = h->constants + 2 * i;
    e[0] = h->cache_id;
    e[1] = v.m_num;
    return v.m_num;
}

/* `lean_bc_format` calls these functions on the thread that holds `m_mutex` in `lean_bc_format_decl`. */
extern "C" object * lean_bc_fn_name(uint32_t i) {
    return decl_fun_id(TO_REF(decl, bc_rt_table[i].decl)).to_obj_arg();
}
extern "C" object * lean_bc_site_info(u64 site) {
    bc_site * s = reinterpret_cast<bc_site *>(site);
    return mk_cnstr(0, TO_REF(name, s->m_fn), object_ref(box(s->m_pap))).steal();
}

/* formatDecl (env : @& Environment) (opts : @& Options) (d : @& Decl) : BaseIO (Except String String) */
extern "C" LEAN_EXPORT object * lean_bc_format_decl(b_obj_arg env, b_obj_arg opts, b_obj_arg d_) {
    decl const & d = TO_REF(decl, d_);
    try {
        return interpreter::with_interpreter<object *>(TO_REF(elab_environment, env), TO_REF(options, opts), decl_fun_id(d), [&](interpreter &) {
            bc_state & st = bc_init();
            std::lock_guard<std::mutex> lock(st.m_mutex);
            bc_rt * f = st.get_fn(d);
            st.link(f);
            bc_decl & e = st.m_decls.at(d.raw());
            inc(env);
            return lean_bc_format(env, d.to_obj_arg(), cnstr_get_ref(e.m_fns[f - e.m_rts].m_code, 0).to_obj_arg());
        });
    } catch (exception & ex) {
        return mk_cnstr(0, string_ref(ex.what())).steal();
    }
}
