/*
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Sebastian Ullrich

The interpreter for λRC IR.

The interpreter lowers a declaration to bytecode at its first call and runs the bytecode, see
`ir_bytecode.h`. This file resolves names to declarations and native code, caches the values of
constants, and holds the entry points of the interpreter. The IR is taken from the elab_environment.
Whenever possible, we switch to native code by checking for the mangled symbol via
dlsym/GetProcAddress, which is also how we can call external functions (which only works if the file
declaring them has already been compiled). `call_values` always calls the "boxed" versions of native
functions, which have a (relatively) homogeneous ABI that we can use without runtime code generation.

*/
#include <string>
#include <vector>
#include <memory>
#include <mutex>
#include <shared_mutex>
#include <utility>
#include <atomic>
#include <deque>
#include <set>
#include <unordered_map>
#ifdef LEAN_WINDOWS
#include <windows.h>
#include <psapi.h>
#else
#include <dlfcn.h>
#include <sys/mman.h>
#endif
#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#include <sanitizer/lsan_interface.h>
#endif
#endif
#include "library/ir_interpreter.h"
#include "runtime/flet.h"
#include "runtime/apply.h"
#include "runtime/interrupt.h"
#include "runtime/stackinfo.h"
#include "runtime/thread.h"
#include "runtime/io.h"
#include "runtime/option_ref.h"
#include "runtime/array_ref.h"
#include "kernel/trace.h"
#include "library/constants.h"
#include "library/time_task.h"
#include "library/ir_types.h"
#include "library/init_attribute.h"
#include "util/nat.h"
#include "util/option_declarations.h"
#include "util/name_hash_map.h"

#ifndef LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE
#define LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE true
#endif

namespace lean {
namespace ir {
// C++ wrappers of Lean data types

type to_type(object * obj) {
    if (!is_scalar(obj)) throw exception("unsupported IRType");
    else return static_cast<type>(unbox(obj));
}
type cnstr_get_type(object_ref const & o, unsigned i) { return to_type(cnstr_get(o.raw(), i)); }

/* Return the only Bool scalar field in an object that has `num_obj_fields` object/usize fields */
static inline bool get_bool_field(object * o, unsigned num_obj_fields) {
    return cnstr_get_uint8(o, sizeof(void*)*num_obj_fields);
}

typedef object_ref param;
bool param_borrow(param const & p) { return get_bool_field(p.raw(), 2); }
type param_type(param const & p) { return cnstr_get_type(p, 1); }

typedef object_ref decl;
enum class decl_kind { Fun, Extern };
decl_kind decl_tag(decl const & a) { return is_scalar(a.raw()) ? static_cast<decl_kind>(unbox(a.raw())) : static_cast<decl_kind>(cnstr_tag(a.raw())); }
fun_id const & decl_fun_id(decl const & b) { return cnstr_get_ref_t<fun_id>(b, 0); }
array_ref<param> const & decl_params(decl const & b) { return cnstr_get_ref_t<array_ref<param>>(b, 1); }
type decl_type(decl const & b) { return cnstr_get_type(b, 2); }
fn_body const & decl_fun_body(decl const & b) {
    if (decl_tag(b) != decl_kind::Fun) {
        throw exception(sstream() << "(interpreter) IR of declaration '" << decl_fun_id(b) << "' not available; this may point to a missing `meta` check in a metaprogram");
    }
    return cnstr_get_ref_t<fn_body>(b, 3);
}
nat const & decl_max_var(decl const & b) { lean_assert(decl_tag(b) == decl_kind::Fun); return cnstr_get_ref_t<nat>(cnstr_get_ref_t<object_ref>(b, 4), 2); }
/* `FnBody.unreachable` is the only body without fields */
bool fn_body_is_unreachable(fn_body const & b) { return is_scalar(b.raw()); }

/* isMetaRestricted : BaseIO Bool */
extern "C" uint8 lean_is_meta_restricted();
extern "C" uint8 lean_environment_imports_permanent(b_obj_arg env);

/* The module of a resolved declaration: its module index plus one, zero for the current module. */
typedef size_t decl_mod;

extern "C" object * lean_ir_find_env_decl(b_obj_arg env, b_obj_arg n);
extern "C" object * lean_ir_find_env_decl_in(b_obj_arg env, b_obj_arg mod, b_obj_arg n);
/* Finds `n`, declared in the module named `mod` if that is not anonymous. */
option_ref<object_ref> find_ir_decl(elab_environment const & env, b_obj_arg mod, name const & n) {
    if (is_scalar(mod))
        return option_ref<object_ref>(lean_ir_find_env_decl(env.raw(), n.raw()));
    return option_ref<object_ref>(lean_ir_find_env_decl_in(env.raw(), mod, n.raw()));
}

extern "C" object * lean_ir_find_env_decl_boxed_at(b_obj_arg env, b_obj_arg mod, b_obj_arg n);
option_ref<decl> find_ir_decl_boxed(elab_environment const & env, decl_mod mod, name const & n) {
    return option_ref<decl>(lean_ir_find_env_decl_boxed_at(env.raw(), box(mod), n.raw()));
}

static name * g_interpreter_prefer_native = nullptr;

// constants (lacking native declarations) initialized by `lean_run_init`
// We can assume this variable is never written to and read from in parallel; see `enableInitializersExecution`.
static name_hash_map<object *> * g_init_globals;

// reuse the compiler's name mangling to compute native symbol names
/* getSymbolStem (env : Environment) (fn : Name) :  String */
extern "C" obj_res lean_ir_get_symbol_stem_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
string_ref get_symbol_stem(elab_environment const & env, decl_mod mod, name const & fn) {
    return string_ref(lean_ir_get_symbol_stem_at(env.raw(), box(mod), fn.raw()));
}

extern "C" obj_res lean_mk_mangled_boxed_name(obj_arg str);

string_ref mk_mangled_boxed_name(string_ref const & str) {
    return string_ref(lean_mk_mangled_boxed_name(str.to_obj_arg()));
}

static bool type_is_scalar(type t) {
    return t != type::Object && t != type::Tagged && t != type::TObject && t != type::Irrelevant
            && t != type::Void;
}

extern "C" object* lean_ir_get_regular_init_fn_name_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
optional<name> get_regular_init_fn_name_for(elab_environment const & env, decl_mod mod, name const & n) {
    return to_optional<name>(lean_ir_get_regular_init_fn_name_at(env.raw(), box(mod), n.raw()));
}

extern "C" object* lean_ir_get_init_fn_name_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
bool has_init_attribute(elab_environment const & env, decl_mod mod, name const & n) {
    return static_cast<bool>(to_optional<name>(lean_ir_get_init_fn_name_at(env.raw(), box(mod), n.raw())));
}

extern "C" object* lean_ir_get_sorry_dep_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
optional<name> get_sorry_dep_at(elab_environment const & env, decl_mod mod, name const & n) {
    return to_optional<name>(lean_ir_get_sorry_dep_at(env.raw(), box(mod), n.raw()));
}

extern "C" object* lean_ir_get_export_name_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
optional<name> get_export_name_for(elab_environment const & env, decl_mod mod, name const & n) {
    return to_optional<name>(lean_ir_get_export_name_at(env.raw(), box(mod), n.raw()));
}

/** \brief Value stored in an interpreter variable slot */
union value {
    // NOTE: the IR type system guarantees that we always access the active union member
    uint64   m_num; // big enough for any unboxed integral type
    static_assert(sizeof(size_t) <= sizeof(uint64), "uint64 should be the largest unboxed type"); // NOLINT
    double   m_float;
    float    m_float32;
    object * m_obj;

    value() {}
    // too convenient to make explicit
    value(uint64 num): m_num(num) {}
    value(object * o): m_obj(o) {}

    // would overlap with `value(uint64)` as a constructor
    static value from_float(double f) {
        value v;
        v.m_float = f;
        return v;
    }

    static value from_float32(float f) {
        value v;
        v.m_float32 = f;
        return v;
    }
};

object * box_t(value v, type t) {
    switch (t) {
    case type::Float:   return box_float(v.m_float);
    case type::Float32: return box_float32(v.m_float32);
    case type::UInt8:   return box(v.m_num);
    case type::UInt16:  return box(v.m_num);
    case type::UInt32:  return box_uint32(v.m_num);
    case type::UInt64:  return box_uint64(v.m_num);
    case type::USize:   return box_size_t(v.m_num);
    case type::Object:
    case type::Tagged:
    case type::TObject:
    case type::Irrelevant:
    case type::Void:
        return v.m_obj;
    case type::Struct:
    case type::Union:
        throw exception("not implemented yet");
    }
    lean_unreachable();
}

value unbox_t(object * o, type t) {
    switch (t) {
    case type::Float:   return value::from_float(unbox_float(o));
    case type::Float32: return value::from_float32(unbox_float32(o));
    case type::UInt8:   return unbox(o);
    case type::UInt16:  return unbox(o);
    case type::UInt32:  return unbox_uint32(o);
    case type::UInt64:  return unbox_uint64(o);
    case type::USize:   return unbox_size_t(o);
    case type::Irrelevant:
    case type::Void:
    case type::Object:
    case type::Tagged:
    case type::TObject:
        break;
    case type::Struct:
    case type::Union:
        throw exception("not implemented yet");
    }
    lean_unreachable();
}

void * lookup_symbol_in_cur_exe(char const * sym) {
#ifdef LEAN_WINDOWS
    std::vector<HMODULE> hmods(128);
    DWORD bytes_needed;
    lean_always_assert(EnumProcessModules(GetCurrentProcess(), &hmods[0], hmods.size() * sizeof(HMODULE), &bytes_needed));
    unsigned num_mods = bytes_needed / sizeof(HMODULE);
    if (num_mods > hmods.size()) {
        hmods.resize(num_mods);
        lean_always_assert(EnumProcessModules(GetCurrentProcess(), &hmods[0], hmods.size() * sizeof(HMODULE), &bytes_needed));
    } else {
        hmods.resize(num_mods);
    }
    for (HMODULE hmod : hmods) {
        void * addr = reinterpret_cast<void *>(GetProcAddress(hmod, sym));
        if (addr) {
            return addr;
        }
    }
    return nullptr;
#else
    return dlsym(RTLD_DEFAULT, sym);
#endif
}

class interpreter;
LEAN_THREAD_PTR(interpreter, g_interpreter);

/* the bytecode interpreter, see `ir_bytecode.h` */
/* the value of the body of `d` applied to `args` */
value bc_call(interpreter & interp, decl const & d, value const * args);
/* the value of the body of the constant `d`, without bytecode; `false` if it needs bytecode */
bool bc_eval_const(decl const & d, value & r);
/* the closure of `d` applied to `args` */
object * bc_mk_closure(interpreter & interp, decl const & d, unsigned n, object ** args);

struct native_symbol_cache_entry {
    // symbol address; `nullptr` if function does not have native code
    void * m_addr;
    // true iff we chose the boxed version of a function where the IR uses the unboxed version
    bool m_boxed;
};

// Caches native symbol lookup successes _and_ failures; we assume no native code is loaded or
// unloaded after the interpreter is first invoked, so this can be a global cache.
name_hash_map<native_symbol_cache_entry> * g_native_symbol_cache;
// Imported modules without native code, recorded by `runInitAttrs` and reset when a dynamic library
// is loaded; guarded by the same mutex.
name_hash_map<bool> * g_non_native_modules;
std::shared_mutex * g_native_symbol_cache_mutex;

/* getModuleNameAt (env : Environment) (m : Nat) : Name */
extern "C" obj_res lean_ir_get_module_name_at(b_obj_arg env, b_obj_arg mod);

/* markNonNativeModule (mod : @& Name) : BaseIO Unit */
extern "C" LEAN_EXPORT obj_res lean_mark_non_native_module(b_obj_arg mod) {
    std::unique_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
    g_non_native_modules->insert({TO_REF(name, mod), true});
    return box(0);
}

void reset_non_native_modules() {
    std::unique_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
    g_non_native_modules->clear();
}

class interpreter {
    friend class bc_lowering;
    friend struct bc_helpers;
    elab_environment const & m_env;
    options const & m_opts;
    // if `false`, use IR code where possible
    bool m_prefer_native;
    struct constant_cache_entry {
      bool m_is_scalar;
      value m_val;
    };
    struct symbol_cache_entry {
        // looking up IR from .oleans is slow enough to warrant its own cache; but as local IR can
        // be backtracked, this cache needs to be local as well.
        decl m_decl;
        decl_mod m_mod;
        native_symbol_cache_entry m_native;
    };
    /* Direct-mapped cache in front of `m_symbol_cache`, keyed by the address of persistent names
       (e.g. those in IR loaded from .oleans). They outlive the interpreter, so an address cannot
       be reused by another name while it runs. Entries point into the node-based `m_symbol_cache`,
       which is never erased from. */
    struct symbol_ptr_cache_entry {
        lean_object * m_key = nullptr;
        symbol_cache_entry const * m_val = nullptr;
    };
    static constexpr size_t symbol_ptr_cache_size = 1024;
    /*
    A native loop can invoke the same interpreted closure many times. To avoid looking up its
    callees and evaluating its constants on every iteration, each thread can keep one set of idle
    caches. A new interpreter takes ownership of that set only if the environment object and
    `m_prefer_native` match. An active interpreter owns its caches exclusively.

    Cache entries can point into imported .olean regions. For example, `withImportModules` unmaps
    those regions when its callback returns, even if a cache still holds a reference to the
    environment. Only environments with permanent imports may leave caches in the thread-local
    slot or add names to the global native symbol cache.

    Releasing cached values can run Lean code synchronously. `leave_caches` installs the incoming
    caches before releasing the old ones. At thread exit the finalizer empties the slot and
    prevents callbacks from filling it again.
    */
    struct caches {
        object * m_env; // owned, so that no other environment can take its address
        bool m_prefer_native;
        bool m_can_retain;
        // caches values of nullary functions ("constants")
        name_hash_map<constant_cache_entry> m_constant_cache;
        // caches symbol lookup successes _and_ failures
        name_hash_map<symbol_cache_entry> m_symbol_cache;
        // allocated on the first persistent lookup
        std::unique_ptr<symbol_ptr_cache_entry[]> m_symbol_ptr_cache;
        // the values of constants loaded by bytecode, as `{loaded, value}` pairs indexed by constant
        // site; a grown table replaces `m_bc_consts`, older tables stay valid until destruction
        std::vector<std::unique_ptr<uint64[]>> m_bc_const_tables;
        uint64 * m_bc_consts = nullptr;
        size_t m_bc_num_consts = 0;
        /* Keep reusable caches reachable from a global root for leak checkers. */
        caches * m_prev = nullptr;
        caches * m_next = nullptr;
        caches(object * env, bool prefer_native);
        void unlink();
        ~caches() {
            if (m_can_retain) unlink();
            for (auto & it : m_constant_cache)
                if (!it.second.m_is_scalar)
                    dec(it.second.m_val.m_obj);
            dec(m_env);
        }
    };
    static caches * g_all_caches;
    static std::mutex & all_caches_mutex();
    static caches * take_caches(object * env, bool prefer_native);
    static void leave_caches(caches * c);
    static caches *& left_caches();
    std::unique_ptr<caches> m_caches;
    name_hash_map<constant_cache_entry> & m_constant_cache;
    name_hash_map<symbol_cache_entry> & m_symbol_cache;
    std::unique_ptr<symbol_ptr_cache_entry[]> & m_symbol_ptr_cache;
    std::vector<std::unique_ptr<uint64[]>> & m_bc_const_tables;
    uint64 *& m_bc_consts;
    size_t & m_bc_num_consts;

public:
    template<class T>
    static inline T with_interpreter(elab_environment const & env, options const & opts, name const & fn, std::function<T(interpreter &)> const & f) {
        if (g_interpreter && is_eqp(g_interpreter->m_env, env) && is_eqp(g_interpreter->m_opts, opts)) {
            return f(*g_interpreter);
        } else {
            // We changed threads or the closure was stored and called in a different context.
            time_task t("interpretation", opts, fn);
            scope_trace_env scope_trace(env, opts);
            // the caches contain data from the Environment, so we cannot reuse them when changing it
            interpreter interp(env, opts);
            flet<interpreter *> fl(g_interpreter, &interp);
            return f(interp);
        }
    }

private:
    /** \brief Return cached lookup result for given unmangled function name in the current binary. */
    /* `mod` is the name of the module declaring `fn` if known, else the anonymous name. */
    const symbol_cache_entry& lookup_symbol(name const & fn, b_obj_arg mod = box(0)) {
        lean_object * k = fn.raw();
        if (lean_is_scalar(k) || !lean_is_persistent(k))
            return lookup_symbol_core(fn, mod);
        if (!m_symbol_ptr_cache)
            m_symbol_ptr_cache = std::make_unique<symbol_ptr_cache_entry[]>(symbol_ptr_cache_size);
        symbol_ptr_cache_entry & c = m_symbol_ptr_cache[(reinterpret_cast<size_t>(k) >> 4) & (symbol_ptr_cache_size - 1)];
        if (c.m_key == k)
            return *c.m_val;
        symbol_cache_entry const & e = lookup_symbol_core(fn, mod);
        c.m_key = k;
        c.m_val = &e;
        return e;
    }

    const symbol_cache_entry& lookup_symbol_core(name const & fn, b_obj_arg mod) {
        auto e = m_symbol_cache.find(fn);
        if (e != m_symbol_cache.end()) {
            return e->second;
        }
        // Both the thread-local and global symbol caches can be warmed by other tasks.
        scope_restore_num_heartbeats restore;
        std::shared_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
        auto ne = g_native_symbol_cache->find(fn);
        if (ne != g_native_symbol_cache->end()) {
            std::pair<decl, decl_mod> d = get_decl(fn, mod);
            symbol_cache_entry e_new { d.first, d.second, ne->second };
            return m_symbol_cache.emplace(fn, std::move(e_new)).first->second;
        }
        lock.unlock();
        std::unique_lock<std::shared_mutex> unique_lock(*g_native_symbol_cache_mutex);
        ne = g_native_symbol_cache->find(fn);
        if (ne != g_native_symbol_cache->end()) {
            std::pair<decl, decl_mod> d = get_decl(fn, mod);
            symbol_cache_entry e_new { d.first, d.second, ne->second };
            return m_symbol_cache.emplace(fn, std::move(e_new)).first->second;
        }
        std::pair<decl, decl_mod> d = get_decl(fn, mod);
        symbol_cache_entry e_new { d.first, d.second, {nullptr, false} };
        bool is_extern = decl_tag(e_new.m_decl) == decl_kind::Extern;
        if ((m_prefer_native || is_extern || has_init_attribute(m_env, e_new.m_mod, fn)) &&
            (is_extern || !is_from_non_native_module(e_new.m_mod))) {
            string_ref mangled = get_symbol_stem(m_env, e_new.m_mod, fn);
            string_ref boxed_mangled = mk_mangled_boxed_name(mangled);
            // check for boxed version first
            if (void *p_boxed = lookup_symbol_in_cur_exe(boxed_mangled.data())) {
                e_new.m_native.m_addr = p_boxed;
                e_new.m_native.m_boxed = true;
            } else {
                // `@[export]` affects only the unboxed symbol name
                if (optional<name> n = get_export_name_for(m_env, e_new.m_mod, fn)) {
                    mangled = n->get_string();
                }
                if (void *p = lookup_symbol_in_cur_exe(mangled.data())) {
                    // if there is no boxed version, there are no unboxed parameters, so use default version
                    e_new.m_native.m_addr = p;
                }
            }
        }
        // The name itself may live in a compacted region of the environment.
        if (m_caches->m_can_retain)
            g_native_symbol_cache->insert({ fn, e_new.m_native });
        return m_symbol_cache.emplace(fn, std::move(e_new)).first->second;
    }

    /** \brief Whether `mod` is an imported module without native code. Requires `g_native_symbol_cache_mutex`. */
    bool is_from_non_native_module(decl_mod mod) {
        if (mod == 0 || g_non_native_modules->empty())
            return false;
        name mod_name(lean_ir_get_module_name_at(m_env.raw(), box(mod)));
        return !mod_name.is_anonymous() && g_non_native_modules->find(mod_name) != g_non_native_modules->end();
    }

    /** \brief Retrieve Lean declaration and its module from elab_environment. */
    std::pair<decl, decl_mod> get_decl(name const & fn, b_obj_arg mod = box(0)) {
        option_ref<object_ref> r = find_ir_decl(m_env, mod, fn);
        if (!r) {
            if (lean_is_meta_restricted())
                throw exception(sstream() << "(interpreter) unknown declaration '" << fn << "'; note that code generation is disabled by `meta.restrict`");
            throw exception(sstream() << "(interpreter) unknown declaration '" << fn << "'");
        }
        object_ref p = r.get().value();
        return { cnstr_get_ref_t<decl>(p, 0), unbox(cnstr_get(p.raw(), 1)) };
    }

    /** \brief Evaluate nullary function ("constant"). */
    value load(name const & fn, b_obj_arg mod, type t) {
        auto cached_entry = m_constant_cache.find(fn);
        if (cached_entry != m_constant_cache.end()) {
            auto cached = cached_entry->second;
            return cached.m_val;
        }
        auto o_entry = g_init_globals->find(fn);
        if (o_entry != g_init_globals->end()) {
            // persistent, so no `inc` needed
            auto o = o_entry->second;
            return type_is_scalar(t) ? unbox_t(o, t) : o;
        }

        const symbol_cache_entry& e = lookup_symbol(fn, mod);
        if (e.m_native.m_addr) {
            // we can assume that all native code has been initialized (see e.g. `evalConst`)

            // constants do not have boxed wrappers, but we'll survive
            switch (t) {
                case type::Float: return value::from_float(*static_cast<double *>(e.m_native.m_addr));
                case type::Float32: return value::from_float32(*static_cast<float *>(e.m_native.m_addr));
                case type::UInt8: return *static_cast<uint8 *>(e.m_native.m_addr);
                case type::UInt16: return *static_cast<uint16 *>(e.m_native.m_addr);
                case type::UInt32: return *static_cast<uint32 *>(e.m_native.m_addr);
                case type::UInt64: return *static_cast<uint64 *>(e.m_native.m_addr);
                case type::USize: return *static_cast<size_t *>(e.m_native.m_addr);
                case type::Object:
                case type::Tagged:
                case type::TObject:
                case type::Irrelevant:
                case type::Void:
                    return *static_cast<object **>(e.m_native.m_addr);
                case type::Struct:
                case type::Union:
                    throw exception("not implemented yet");
            }
        }

        /*
        Suppose tasks A and B both read the interpreted constant `def xs := List.range 10000`.
        If A runs first on a worker with an empty cache, it allocates 10000 list cells. If B
        runs first on that worker and A reuses its cache, A allocates none. Charging A for
        building the list could make it exceed `maxHeartbeats` depending on task scheduling.

        Restore the caller's heartbeat count after we initialize and cache the constant.
        Allocations made by the caller, e.g. when mapping a function over `xs`, still count.
        */
        scope_restore_num_heartbeats restore;
        // no native code, so might be part of the current module
        if (get_regular_init_fn_name_for(m_env, e.m_mod, fn)) {
            // We don't know whether `[init]` decls can be re-executed, so let's not.
            throw exception(sstream() << "cannot evaluate `[init]` declaration '" << fn << "' in the same module");
        }
        // `Unreachable` can be from `mkDummyExternDecl`, which may mean that we failed to run the
        // initializer, suggesting some incorrect `meta` phase setup. Let's make sure we give a
        // better signal than a segfault in that case.
        if (fn_body_is_unreachable(decl_fun_body(e.m_decl)))
            throw exception(sstream() << "interpreter: cannot evaluate '" << fn
                << "', its IR body is unreachable (likely a dummy extern from incorrect `meta` phase setup)");
        check_system("interpreter");
        value r;
        if (!bc_eval_const(e.m_decl, r)) r = bc_call(*this, e.m_decl, nullptr);
        m_constant_cache.insert({ fn, constant_cache_entry { type_is_scalar(t), r } });
        return r;
    }

    [[noreturn]] void throw_missing_extern(name const & fn, decl_mod mod) {
        string_ref mangled = get_symbol_stem(m_env, mod, fn);
        string_ref boxed_mangled = mk_mangled_boxed_name(mangled);
        throw exception(sstream() << "Could not find native implementation of external declaration '" << fn
                                  << "' (symbols '" << boxed_mangled.data() << "' or '" << mangled.data() << "').\n"
                                  << "For declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` "
                                  << "in the relevant `lean_exe` statement in your `lakefile.lean`.");
    }

    /** \brief Call `fn` with the arguments `vals`. */
    value call_values(name const & fn, b_obj_arg mod, value const * vals, size_t n) {
        const symbol_cache_entry& e = lookup_symbol(fn, mod);
        if (!e.m_native.m_addr) {
            if (decl_tag(e.m_decl) == decl_kind::Extern)
                throw_missing_extern(fn, e.m_mod);
            return bc_call(*this, e.m_decl, vals);
        }
        object ** args = static_cast<object **>(LEAN_ALLOCA(n * sizeof(object *) + 1)); // NOLINT
        for (size_t i = 0; i < n; i++) {
            type t = param_type(decl_params(e.m_decl)[i]);
            args[i] = box_t(vals[i], t);
            if (e.m_native.m_boxed && param_borrow(decl_params(e.m_decl)[i])) {
                // NOTE: If we chose the boxed version where the IR chose the unboxed one, we need to manually increment
                // originally borrowed parameters because the wrapper will decrement these after the call.
                // Basically the wrapper is more homogeneous (removing both unboxed and borrowed parameters) than we
                // would need in this instance.
                // A scalar parameter would break this: `box_t` allocates a box that this call alone owns and the
                // wrapper's decrement frees. `Lean.IR.ToIR.lowerParam` establishes that such a parameter is owned.
                lean_assert(!type_is_scalar(t));
                inc(args[i]);
            }
        }
        type t = decl_type(e.m_decl);
        lean_assert(!type_is_scalar(t) || e.m_native.m_boxed);
        object * o = curry(e.m_native.m_addr, n, args);
        if (!type_is_scalar(t)) return o;
        // NOTE: this unboxing does not exist in the IR, so we should manually consume `o`
        value r = unbox_t(o, t);
        lean_dec(o);
        return r;
    }

    /* the partial application of `fn` to `args` */
    object * mk_pap(name const & fn, b_obj_arg mod, size_t n, object ** args) {
        const symbol_cache_entry& sym = lookup_symbol(fn, mod);
        if (sym.m_native.m_addr) {
            object * cls = alloc_closure(sym.m_native.m_addr, decl_params(sym.m_decl).size(), n);
            for (size_t i = 0; i < n; i++) closure_set(cls, i, args[i]);
            return cls;
        }
        return bc_mk_closure(*this, sym.m_decl, n, args);
    }

public:
    explicit interpreter(elab_environment const & env, options const & opts) : m_env(env), m_opts(opts),
        m_prefer_native(opts.get_bool(*g_interpreter_prefer_native, LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE)),
        m_caches(take_caches(env.raw(), m_prefer_native)), m_constant_cache(m_caches->m_constant_cache),
        m_symbol_cache(m_caches->m_symbol_cache), m_symbol_ptr_cache(m_caches->m_symbol_ptr_cache),
        m_bc_const_tables(m_caches->m_bc_const_tables), m_bc_consts(m_caches->m_bc_consts),
        m_bc_num_consts(m_caches->m_bc_num_consts) {}

    interpreter(interpreter const &) = delete;

    ~interpreter() {
        if (m_caches->m_can_retain) leave_caches(m_caches.release());
    }

    /** A variant of `call` designed for external uses.
     *  * takes (owned) `object *`s instead of `arg`s.
     *  * supports under- and over-application.
     *  * supports "calling" (evaluating) nullary constants. */
    object * call_boxed(name const & fn, unsigned n, object ** args, b_obj_arg mod = box(0)) {
        const symbol_cache_entry& e = lookup_symbol(fn, mod);
        unsigned arity = decl_params(e.m_decl).size();
        object * r;
        if (arity == 0) {
            type t = decl_type(e.m_decl);
            r = box_t(load(fn, mod, t), t);
            if (!type_is_scalar(t)) {
                inc(r);
            }
        } else {
            // First allocate a closure with zero fixed parameters. This is slightly wasteful in the under-application
            // case, but simpler to handle.
            if (e.m_native.m_addr) {
                // `lookup_symbol` always prefers the boxed version for compiled functions, so nothing to do here
                r = alloc_closure(e.m_native.m_addr, arity, 0);
            } else {
                // `lookup_symbol` does not prefer the boxed version for interpreted functions, so check manually.
                decl d = e.m_decl;
                if (option_ref<decl> d_boxed = find_ir_decl_boxed(m_env, e.m_mod, fn)) {
                    d = *d_boxed.get();
                }
                r = bc_mk_closure(*this, d, 0, nullptr);
            }
        }
        if (n > 0) {
            r = apply_n(r, n, args);
        }
        return r;
    }

    uint32 run_main(list_ref<string_ref> const & args) {
        decl d = get_decl("main").first;
        array_ref<param> const & params = decl_params(d);
        buffer<object *> call_args;
        if (params.size() == 2) { // List String -> IO _
            call_args.push_back(args.to_obj_arg());
        } else { // IO _
            lean_assert(params.size() == 1);
        }
        object * w = io_mk_world();
        call_args.push_back(w);
        w = call_boxed("main", call_args.size(), &call_args[0]);
        if (io_result_is_ok(w)) {
            int ret = 0;
            lean::expr ret_ty = m_env.get("main").get_type();
            if (is_arrow(ret_ty)) {
                ret_ty = binding_body(ret_ty);
            }
            // `IO UInt32` or `IO (P)Unit`
            if (is_const(app_arg(ret_ty), get_uint32_name())) {
                ret = unbox_uint32(io_result_get_value(w));
            }
            dec_ref(w);
            return ret;
        } else {
            io_result_show_error(w);
            dec_ref(w);
            return 1;
        }
    }

    /* Evaluates the nullary initializer `fn` declared in the module named `mod`. */
    object * eval_init(name const & fn, b_obj_arg mod) {
        const symbol_cache_entry& e = lookup_symbol(fn, mod);
        if (optional<name> decl_with_sorry = get_sorry_dep_at(m_env, e.m_mod, fn)) {
            throw exception(sstream() << "cannot evaluate code because '" << *decl_with_sorry
                << "' uses 'sorry' and/or contains errors");
        }
        return call_boxed(fn, 0, nullptr, mod);
    }

    /* `mod` is the name of the module declaring `decl` and `init_decl`. */
    object * run_init(name const & decl, name const & init_decl, b_obj_arg mod) {
        try {
            object * args[] = { io_mk_world() };
            object * r = call_boxed(init_decl, 1, args, mod);
            if (io_result_is_ok(r)) {
                object * o = io_result_get_value(r);
                mark_persistent(o);
                dec_ref(r);
                const symbol_cache_entry& e = lookup_symbol(decl, mod);
                if (e.m_native.m_addr) {
                    *((object **)e.m_native.m_addr) = o;
                } else {
                    g_init_globals->insert({ decl, o });
                }
                return lean_io_result_mk_ok(box(0));
            } else {
                return r;
            }
        } catch (exception & ex) {
            return io_result_mk_error(ex.what());
        }
    }
};

interpreter::caches * interpreter::g_all_caches = nullptr;
LEAN_THREAD_VALUE(bool, g_finalizing_caches, false);

std::mutex & interpreter::all_caches_mutex() {
    static std::mutex * m = new std::mutex(); // never destroyed: threads can exit after static destructors
    return *m;
}

interpreter::caches::caches(object * env, bool prefer_native) :
    m_env(env), m_prefer_native(prefer_native),
    m_can_retain(!g_finalizing_caches && lean_environment_imports_permanent(env)) {
    inc(env);
    if (!m_can_retain) return;
    std::lock_guard<std::mutex> lock(all_caches_mutex());
    m_next = g_all_caches;
    if (m_next) m_next->m_prev = this;
    g_all_caches = this;
}

void interpreter::caches::unlink() {
    std::lock_guard<std::mutex> lock(all_caches_mutex());
    if (m_prev) m_prev->m_next = m_next; else g_all_caches = m_next;
    if (m_next) m_next->m_prev = m_prev;
}

interpreter::caches *& interpreter::left_caches() {
    LEAN_THREAD_PTR(caches, g_left_caches);
    return g_left_caches;
}

interpreter::caches * interpreter::take_caches(object * env, bool prefer_native) {
    caches *& left = left_caches();
    caches * c = left;
    if (c && c->m_env == env && c->m_prefer_native == prefer_native) {
        left = nullptr;
        return c;
    }
    return new caches(env, prefer_native);
}

void interpreter::leave_caches(caches * c) {
    caches *& left = left_caches();
    LEAN_THREAD_VALUE(bool, g_finalizer_registered, false);
    if (!g_finalizer_registered) {
        g_finalizer_registered = true;
        register_thread_finalizer([](void *) {
            // A reentrant interpreter must not leave another cache after this finalizer runs.
            g_finalizing_caches = true;
            delete std::exchange(left_caches(), nullptr);
        }, nullptr);
    }
    // Dropping a cached value can synchronously reenter the interpreter.
    delete std::exchange(left, c);
}

#include "library/ir_bytecode.h"

extern "C" object * lean_decl_get_sorry_dep(b_obj_arg env, b_obj_arg n);

optional<name> get_sorry_dep(elab_environment const & env, name const & n) {
    return option_ref<name>(lean_decl_get_sorry_dep(env.raw(), n.raw())).get();
}

object * run_boxed(elab_environment const & env, options const & opts, name const & fn, unsigned n, object **args) {
    if (optional<name> decl_with_sorry = get_sorry_dep(env, fn)) {
        throw exception(sstream() << "cannot evaluate code because '" << *decl_with_sorry
            << "' uses 'sorry' and/or contains errors");
    }
    return interpreter::with_interpreter<object *>(env, opts, fn, [&](interpreter & interp) { return interp.call_boxed(fn, n, args); });
}

uint32 run_main(elab_environment const & env, options const & opts, list_ref<string_ref> const & args) {
    return interpreter::with_interpreter<uint32>(env, opts, "main", [&](interpreter & interp) { return interp.run_main(args); });
}

/* runMain (env : Environment) (opts : Options) (args : List String) : BaseIO UInt32 */
extern "C" LEAN_EXPORT uint32_t lean_eval_main(b_obj_arg env, b_obj_arg opts, b_obj_arg args) {
    uint32 ret = run_main(TO_REF(elab_environment, env), TO_REF(options, opts), TO_REF(list_ref<string_ref>, args));
    return ret;
}

extern "C" LEAN_EXPORT object * lean_eval_const(object * env, object * opts, object * c) {
    try {
        return mk_cnstr(1, run_boxed(TO_REF(elab_environment, env), TO_REF(options, opts), TO_REF(name, c), 0, 0)).steal();
    } catch (exception & ex) {
        return mk_cnstr(0, string_ref(ex.what())).steal();
    }
}

/* runModInitCore (sym : @& String) : IO Bool */
extern "C" LEAN_EXPORT obj_res lean_run_mod_init_core(b_obj_arg  sym) {
    if (void * init = lookup_symbol_in_cur_exe(string_cstr(sym))) {
        auto init_fn = reinterpret_cast<object *(*)(uint8_t)>(init);
        uint8_t builtin = 0;
        object * r = init_fn(builtin);
        if (io_result_is_ok(r)) {
            dec_ref(r);
            return lean_io_result_mk_ok(box(true));
        } else {
            return r;
        }
    } else {
        return lean_io_result_mk_ok(box(false));
    }
}

extern "C" LEAN_EXPORT object * lean_run_init(object * env, object * opts, object * mod, object * decl, object * init_decl) {
    return interpreter::with_interpreter<object *>(TO_REF(elab_environment, env), TO_REF(options, opts), TO_REF(name, decl), [&](interpreter & interp) {
        return interp.run_init(TO_REF(name, decl), TO_REF(name, init_decl), mod);
    });
}

/* evalInitIn (env : @& Environment) (opts : @& Options) (mod constName : @& Name) : Except String α */
extern "C" LEAN_EXPORT object * lean_eval_init_in(object * env, object * opts, object * mod, object * c) {
    try {
        elab_environment const & e = TO_REF(elab_environment, env);
        name const & fn = TO_REF(name, c);
        object * r = interpreter::with_interpreter<object *>(e, TO_REF(options, opts), fn, [&](interpreter & interp) {
            return interp.eval_init(fn, mod);
        });
        return mk_cnstr(1, r).steal();
    } catch (exception & ex) {
        return mk_cnstr(0, string_ref(ex.what())).steal();
    }
}
}

void initialize_ir_interpreter() {
    ir::g_interpreter_prefer_native = new name({"interpreter", "prefer_native"});
    mark_persistent(ir::g_interpreter_prefer_native->raw());
    ir::g_init_globals = new name_hash_map<object *>();
    register_bool_option(*ir::g_interpreter_prefer_native, LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE, "(interpreter) whether to use precompiled code where available");
    ir::g_native_symbol_cache = new name_hash_map<ir::native_symbol_cache_entry>();
    ir::g_non_native_modules = new name_hash_map<bool>();
    ir::g_native_symbol_cache_mutex = new std::shared_mutex();
}

void finalize_ir_interpreter() {
    delete ir::g_native_symbol_cache_mutex;
    delete ir::g_native_symbol_cache;
    delete ir::g_non_native_modules;
    delete ir::g_init_globals;
    delete ir::g_interpreter_prefer_native;
}
}
