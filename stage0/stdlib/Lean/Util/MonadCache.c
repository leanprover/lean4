// Lean compiler output
// Module: Lean.Util.MonadCache
// Imports: public import Std.Data.HashMap.Basic
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* l_ST_Prim_Ref_modifyGetUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_get(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkCache___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkCache___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkCache___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkCache___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadCacheReaderT___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadCacheReaderT___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadCacheReaderT___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadCacheReaderT___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadCacheReaderT___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadCacheReaderT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_instMonadCacheExceptTOfMonad___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instMonadCacheExceptTOfMonad___redArg___closed__0 = (const lean_object*)&l_Lean_instMonadCacheExceptTOfMonad___redArg___closed__0_value;
static const lean_closure_object l_Lean_instMonadCacheExceptTOfMonad___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instMonadCacheExceptTOfMonad___redArg___closed__1 = (const lean_object*)&l_Lean_instMonadCacheExceptTOfMonad___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_instMonadCacheExceptTOfMonad___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadCacheExceptTOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_findCached_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_findCached_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_findCached_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_findCached_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_cache___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_cache___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_cache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_instMonadCacheOfMonad___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_instMonadCacheOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadHashMapCacheAdapter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run___redArg___lam__3(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_MonadCacheT_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadCacheT_run___redArg___closed__0;
static lean_once_cell_t l_Lean_MonadCacheT_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadCacheT_run___redArg___closed__1;
static lean_once_cell_t l_Lean_MonadCacheT_run___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MonadCacheT_run___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__7___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__13___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__13___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadLift___aux__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadLift___aux__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadLift___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadLift___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadLift___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadLift(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__3___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__3___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___aux__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___aux__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__3___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadHashMapCacheAdapter___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadHashMapCacheAdapter___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadHashMapCacheAdapter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadHashMapCacheAdapter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_run___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_run___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_MonadStateCacheT_run___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MonadStateCacheT_run___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MonadStateCacheT_run___redArg___closed__0 = (const lean_object*)&l_Lean_MonadStateCacheT_run___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__3___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__7___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__7___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__9___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__9___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__11___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__13___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadLift___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadLift___aux__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadLift___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadLift___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadLift___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadLift(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__3___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__1___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__1___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally___aux__1___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkCache___redArg___lam__0(lean_object* v_toPure_1_, lean_object* v_b_2_, lean_object* v_____r_3_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = lean_apply_2(v_toPure_1_, lean_box(0), v_b_2_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkCache___redArg___lam__1(lean_object* v_toPure_5_, lean_object* v_cache_6_, lean_object* v_a_7_, lean_object* v_toBind_8_, lean_object* v_b_9_){
_start:
{
lean_object* v___f_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
lean_inc(v_b_9_);
v___f_10_ = lean_alloc_closure((void*)(l_Lean_checkCache___redArg___lam__0), 3, 2);
lean_closure_set(v___f_10_, 0, v_toPure_5_);
lean_closure_set(v___f_10_, 1, v_b_9_);
v___x_11_ = lean_apply_2(v_cache_6_, v_a_7_, v_b_9_);
v___x_12_ = lean_apply_4(v_toBind_8_, lean_box(0), lean_box(0), v___x_11_, v___f_10_);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkCache___redArg___lam__2(lean_object* v_f_13_, lean_object* v_toBind_14_, lean_object* v___f_15_, lean_object* v_toPure_16_, lean_object* v_____do__lift_17_){
_start:
{
if (!lean_is_scalar(v_____do__lift_17_))
{
lean_object* v_val_21_; lean_object* v___x_22_; 
lean_dec(v___f_15_);
lean_dec(v_toBind_14_);
lean_dec(v_f_13_);
v_val_21_ = lean_ctor_get(v_____do__lift_17_, 0);
lean_inc(v_val_21_);
lean_dec_ref_known(v_____do__lift_17_, 1);
v___x_22_ = lean_apply_2(v_toPure_16_, lean_box(0), v_val_21_);
return v___x_22_;
}
else
{
lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
lean_dec(v_toPure_16_);
v___x_18_ = lean_box(0);
v___x_19_ = lean_apply_1(v_f_13_, v___x_18_);
v___x_20_ = lean_apply_4(v_toBind_14_, lean_box(0), lean_box(0), v___x_19_, v___f_15_);
return v___x_20_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkCache___redArg(lean_object* v_inst_23_, lean_object* v_inst_24_, lean_object* v_a_25_, lean_object* v_f_26_){
_start:
{
lean_object* v_toApplicative_27_; lean_object* v_toBind_28_; lean_object* v_findCached_x3f_29_; lean_object* v_cache_30_; lean_object* v_toPure_31_; lean_object* v___x_32_; lean_object* v___f_33_; lean_object* v___f_34_; lean_object* v___x_35_; 
v_toApplicative_27_ = lean_ctor_get(v_inst_24_, 0);
lean_inc_ref(v_toApplicative_27_);
v_toBind_28_ = lean_ctor_get(v_inst_24_, 1);
lean_inc_n(v_toBind_28_, 3);
lean_dec_ref(v_inst_24_);
v_findCached_x3f_29_ = lean_ctor_get(v_inst_23_, 0);
lean_inc(v_findCached_x3f_29_);
v_cache_30_ = lean_ctor_get(v_inst_23_, 1);
lean_inc(v_cache_30_);
lean_dec_ref(v_inst_23_);
v_toPure_31_ = lean_ctor_get(v_toApplicative_27_, 1);
lean_inc_n(v_toPure_31_, 2);
lean_dec_ref(v_toApplicative_27_);
lean_inc(v_a_25_);
v___x_32_ = lean_apply_1(v_findCached_x3f_29_, v_a_25_);
v___f_33_ = lean_alloc_closure((void*)(l_Lean_checkCache___redArg___lam__1), 5, 4);
lean_closure_set(v___f_33_, 0, v_toPure_31_);
lean_closure_set(v___f_33_, 1, v_cache_30_);
lean_closure_set(v___f_33_, 2, v_a_25_);
lean_closure_set(v___f_33_, 3, v_toBind_28_);
v___f_34_ = lean_alloc_closure((void*)(l_Lean_checkCache___redArg___lam__2), 5, 4);
lean_closure_set(v___f_34_, 0, v_f_26_);
lean_closure_set(v___f_34_, 1, v_toBind_28_);
lean_closure_set(v___f_34_, 2, v___f_33_);
lean_closure_set(v___f_34_, 3, v_toPure_31_);
v___x_35_ = lean_apply_4(v_toBind_28_, lean_box(0), lean_box(0), v___x_32_, v___f_34_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkCache(lean_object* v_00_u03b1_36_, lean_object* v_00_u03b2_37_, lean_object* v_m_38_, lean_object* v_inst_39_, lean_object* v_inst_40_, lean_object* v_a_41_, lean_object* v_f_42_){
_start:
{
lean_object* v_toApplicative_43_; lean_object* v_toBind_44_; lean_object* v_findCached_x3f_45_; lean_object* v_cache_46_; lean_object* v_toPure_47_; lean_object* v___x_48_; lean_object* v___f_49_; lean_object* v___f_50_; lean_object* v___x_51_; 
v_toApplicative_43_ = lean_ctor_get(v_inst_40_, 0);
lean_inc_ref(v_toApplicative_43_);
v_toBind_44_ = lean_ctor_get(v_inst_40_, 1);
lean_inc_n(v_toBind_44_, 3);
lean_dec_ref(v_inst_40_);
v_findCached_x3f_45_ = lean_ctor_get(v_inst_39_, 0);
lean_inc(v_findCached_x3f_45_);
v_cache_46_ = lean_ctor_get(v_inst_39_, 1);
lean_inc(v_cache_46_);
lean_dec_ref(v_inst_39_);
v_toPure_47_ = lean_ctor_get(v_toApplicative_43_, 1);
lean_inc_n(v_toPure_47_, 2);
lean_dec_ref(v_toApplicative_43_);
lean_inc(v_a_41_);
v___x_48_ = lean_apply_1(v_findCached_x3f_45_, v_a_41_);
v___f_49_ = lean_alloc_closure((void*)(l_Lean_checkCache___redArg___lam__1), 5, 4);
lean_closure_set(v___f_49_, 0, v_toPure_47_);
lean_closure_set(v___f_49_, 1, v_cache_46_);
lean_closure_set(v___f_49_, 2, v_a_41_);
lean_closure_set(v___f_49_, 3, v_toBind_44_);
v___f_50_ = lean_alloc_closure((void*)(l_Lean_checkCache___redArg___lam__2), 5, 4);
lean_closure_set(v___f_50_, 0, v_f_42_);
lean_closure_set(v___f_50_, 1, v_toBind_44_);
lean_closure_set(v___f_50_, 2, v___f_49_);
lean_closure_set(v___f_50_, 3, v_toPure_47_);
v___x_51_ = lean_apply_4(v_toBind_44_, lean_box(0), lean_box(0), v___x_48_, v___f_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadCacheReaderT___redArg___lam__0(lean_object* v_inst_52_, lean_object* v_a_53_, lean_object* v_x_54_){
_start:
{
lean_object* v_findCached_x3f_55_; lean_object* v___x_56_; 
v_findCached_x3f_55_ = lean_ctor_get(v_inst_52_, 0);
lean_inc(v_findCached_x3f_55_);
lean_dec_ref(v_inst_52_);
v___x_56_ = lean_apply_1(v_findCached_x3f_55_, v_a_53_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadCacheReaderT___redArg___lam__0___boxed(lean_object* v_inst_57_, lean_object* v_a_58_, lean_object* v_x_59_){
_start:
{
lean_object* v_res_60_; 
v_res_60_ = l_Lean_instMonadCacheReaderT___redArg___lam__0(v_inst_57_, v_a_58_, v_x_59_);
lean_dec(v_x_59_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadCacheReaderT___redArg___lam__1(lean_object* v_inst_61_, lean_object* v_a_62_, lean_object* v_b_63_, lean_object* v_x_64_){
_start:
{
lean_object* v_cache_65_; lean_object* v___x_66_; 
v_cache_65_ = lean_ctor_get(v_inst_61_, 1);
lean_inc(v_cache_65_);
lean_dec_ref(v_inst_61_);
v___x_66_ = lean_apply_2(v_cache_65_, v_a_62_, v_b_63_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadCacheReaderT___redArg___lam__1___boxed(lean_object* v_inst_67_, lean_object* v_a_68_, lean_object* v_b_69_, lean_object* v_x_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = l_Lean_instMonadCacheReaderT___redArg___lam__1(v_inst_67_, v_a_68_, v_b_69_, v_x_70_);
lean_dec(v_x_70_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadCacheReaderT___redArg(lean_object* v_inst_72_){
_start:
{
lean_object* v___f_73_; lean_object* v___f_74_; lean_object* v___x_75_; 
lean_inc_ref(v_inst_72_);
v___f_73_ = lean_alloc_closure((void*)(l_Lean_instMonadCacheReaderT___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_73_, 0, v_inst_72_);
v___f_74_ = lean_alloc_closure((void*)(l_Lean_instMonadCacheReaderT___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_74_, 0, v_inst_72_);
v___x_75_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_75_, 0, v___f_73_);
lean_ctor_set(v___x_75_, 1, v___f_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadCacheReaderT(lean_object* v_00_u03b1_76_, lean_object* v_00_u03b2_77_, lean_object* v_00_u03c1_78_, lean_object* v_m_79_, lean_object* v_inst_80_){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = l_Lean_instMonadCacheReaderT___redArg(v_inst_80_);
return v___x_81_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__0(lean_object* v_a_82_){
_start:
{
uint8_t v_tag_83_; 
v_tag_83_ = 1;
struct lean_results_1 _res = {v_a_82_, v_tag_83_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__0___boxed(lean_object* v_a_84_){
_start:
{
lean_object* v_res_85_; 
{
struct lean_results_1 _res = l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__0(v_a_84_);
v_res_85_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_85_, 0, _res.v0);
}
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__1(lean_object* v_inst_86_, lean_object* v_inst_87_, lean_object* v___f_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_toApplicative_90_; lean_object* v_toFunctor_91_; lean_object* v_findCached_x3f_92_; lean_object* v_map_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v_toApplicative_90_ = lean_ctor_get(v_inst_87_, 0);
lean_inc_ref(v_toApplicative_90_);
lean_dec_ref(v_inst_87_);
v_toFunctor_91_ = lean_ctor_get(v_toApplicative_90_, 0);
lean_inc_ref(v_toFunctor_91_);
lean_dec_ref(v_toApplicative_90_);
v_findCached_x3f_92_ = lean_ctor_get(v_inst_86_, 0);
lean_inc(v_findCached_x3f_92_);
lean_dec_ref(v_inst_86_);
v_map_93_ = lean_ctor_get(v_toFunctor_91_, 0);
lean_inc(v_map_93_);
lean_dec_ref(v_toFunctor_91_);
v___x_94_ = lean_apply_1(v_findCached_x3f_92_, v_a_89_);
v___x_95_ = lean_apply_4(v_map_93_, lean_box(0), lean_box(0), v___f_88_, v___x_94_);
return v___x_95_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__2(lean_object* v_a_96_){
_start:
{
uint8_t v_tag_97_; 
v_tag_97_ = 1;
struct lean_results_1 _res = {v_a_96_, v_tag_97_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__2___boxed(lean_object* v_a_98_){
_start:
{
lean_object* v_res_99_; 
{
struct lean_results_1 _res = l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__2(v_a_98_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
return v_res_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__3(lean_object* v_inst_100_, lean_object* v_inst_101_, lean_object* v___f_102_, lean_object* v_a_103_, lean_object* v_b_104_){
_start:
{
lean_object* v_toApplicative_105_; lean_object* v_toFunctor_106_; lean_object* v_cache_107_; lean_object* v_map_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v_toApplicative_105_ = lean_ctor_get(v_inst_101_, 0);
lean_inc_ref(v_toApplicative_105_);
lean_dec_ref(v_inst_101_);
v_toFunctor_106_ = lean_ctor_get(v_toApplicative_105_, 0);
lean_inc_ref(v_toFunctor_106_);
lean_dec_ref(v_toApplicative_105_);
v_cache_107_ = lean_ctor_get(v_inst_100_, 1);
lean_inc(v_cache_107_);
lean_dec_ref(v_inst_100_);
v_map_108_ = lean_ctor_get(v_toFunctor_106_, 0);
lean_inc(v_map_108_);
lean_dec_ref(v_toFunctor_106_);
v___x_109_ = lean_apply_2(v_cache_107_, v_a_103_, v_b_104_);
v___x_110_ = lean_apply_4(v_map_108_, lean_box(0), lean_box(0), v___f_102_, v___x_109_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadCacheExceptTOfMonad___redArg(lean_object* v_inst_113_, lean_object* v_inst_114_){
_start:
{
lean_object* v___f_115_; lean_object* v___f_116_; lean_object* v___f_117_; lean_object* v___f_118_; lean_object* v___x_119_; 
v___f_115_ = ((lean_object*)(l_Lean_instMonadCacheExceptTOfMonad___redArg___closed__0));
lean_inc_ref(v_inst_114_);
lean_inc_ref(v_inst_113_);
v___f_116_ = lean_alloc_closure((void*)(l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__1), 4, 3);
lean_closure_set(v___f_116_, 0, v_inst_113_);
lean_closure_set(v___f_116_, 1, v_inst_114_);
lean_closure_set(v___f_116_, 2, v___f_115_);
v___f_117_ = ((lean_object*)(l_Lean_instMonadCacheExceptTOfMonad___redArg___closed__1));
v___f_118_ = lean_alloc_closure((void*)(l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__3), 5, 3);
lean_closure_set(v___f_118_, 0, v_inst_113_);
lean_closure_set(v___f_118_, 1, v_inst_114_);
lean_closure_set(v___f_118_, 2, v___f_117_);
v___x_119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_119_, 0, v___f_116_);
lean_ctor_set(v___x_119_, 1, v___f_118_);
return v___x_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadCacheExceptTOfMonad(lean_object* v_00_u03b1_120_, lean_object* v_00_u03b2_121_, lean_object* v_00_u03b5_122_, lean_object* v_m_123_, lean_object* v_inst_124_, lean_object* v_inst_125_){
_start:
{
lean_object* v___f_126_; lean_object* v___f_127_; lean_object* v___f_128_; lean_object* v___f_129_; lean_object* v___x_130_; 
v___f_126_ = ((lean_object*)(l_Lean_instMonadCacheExceptTOfMonad___redArg___closed__0));
lean_inc_ref(v_inst_125_);
lean_inc_ref(v_inst_124_);
v___f_127_ = lean_alloc_closure((void*)(l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__1), 4, 3);
lean_closure_set(v___f_127_, 0, v_inst_124_);
lean_closure_set(v___f_127_, 1, v_inst_125_);
lean_closure_set(v___f_127_, 2, v___f_126_);
v___f_128_ = ((lean_object*)(l_Lean_instMonadCacheExceptTOfMonad___redArg___closed__1));
v___f_129_ = lean_alloc_closure((void*)(l_Lean_instMonadCacheExceptTOfMonad___redArg___lam__3), 5, 3);
lean_closure_set(v___f_129_, 0, v_inst_124_);
lean_closure_set(v___f_129_, 1, v_inst_125_);
lean_closure_set(v___f_129_, 2, v___f_128_);
v___x_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_130_, 0, v___f_127_);
lean_ctor_set(v___x_130_, 1, v___f_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_findCached_x3f___redArg___lam__0(lean_object* v_inst_131_, lean_object* v_inst_132_, lean_object* v_a_133_, lean_object* v_toPure_134_, lean_object* v_c_135_){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_136_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_131_, v_inst_132_, v_c_135_, v_a_133_);
v___x_137_ = lean_apply_2(v_toPure_134_, lean_box(0), v___x_136_);
return v___x_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_findCached_x3f___redArg___lam__0___boxed(lean_object* v_inst_138_, lean_object* v_inst_139_, lean_object* v_a_140_, lean_object* v_toPure_141_, lean_object* v_c_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_Lean_MonadHashMapCacheAdapter_findCached_x3f___redArg___lam__0(v_inst_138_, v_inst_139_, v_a_140_, v_toPure_141_, v_c_142_);
lean_dec_ref(v_c_142_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_findCached_x3f___redArg(lean_object* v_inst_144_, lean_object* v_inst_145_, lean_object* v_inst_146_, lean_object* v_inst_147_, lean_object* v_a_148_){
_start:
{
lean_object* v_toApplicative_149_; lean_object* v_toBind_150_; lean_object* v_getCache_151_; lean_object* v_toPure_152_; lean_object* v___f_153_; lean_object* v___x_154_; 
v_toApplicative_149_ = lean_ctor_get(v_inst_146_, 0);
lean_inc_ref(v_toApplicative_149_);
v_toBind_150_ = lean_ctor_get(v_inst_146_, 1);
lean_inc(v_toBind_150_);
lean_dec_ref(v_inst_146_);
v_getCache_151_ = lean_ctor_get(v_inst_147_, 0);
lean_inc(v_getCache_151_);
lean_dec_ref(v_inst_147_);
v_toPure_152_ = lean_ctor_get(v_toApplicative_149_, 1);
lean_inc(v_toPure_152_);
lean_dec_ref(v_toApplicative_149_);
v___f_153_ = lean_alloc_closure((void*)(l_Lean_MonadHashMapCacheAdapter_findCached_x3f___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_153_, 0, v_inst_144_);
lean_closure_set(v___f_153_, 1, v_inst_145_);
lean_closure_set(v___f_153_, 2, v_a_148_);
lean_closure_set(v___f_153_, 3, v_toPure_152_);
v___x_154_ = lean_apply_4(v_toBind_150_, lean_box(0), lean_box(0), v_getCache_151_, v___f_153_);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_findCached_x3f(lean_object* v_00_u03b1_155_, lean_object* v_00_u03b2_156_, lean_object* v_m_157_, lean_object* v_inst_158_, lean_object* v_inst_159_, lean_object* v_inst_160_, lean_object* v_inst_161_, lean_object* v_a_162_){
_start:
{
lean_object* v_toApplicative_163_; lean_object* v_toBind_164_; lean_object* v_getCache_165_; lean_object* v_toPure_166_; lean_object* v___f_167_; lean_object* v___x_168_; 
v_toApplicative_163_ = lean_ctor_get(v_inst_160_, 0);
lean_inc_ref(v_toApplicative_163_);
v_toBind_164_ = lean_ctor_get(v_inst_160_, 1);
lean_inc(v_toBind_164_);
lean_dec_ref(v_inst_160_);
v_getCache_165_ = lean_ctor_get(v_inst_161_, 0);
lean_inc(v_getCache_165_);
lean_dec_ref(v_inst_161_);
v_toPure_166_ = lean_ctor_get(v_toApplicative_163_, 1);
lean_inc(v_toPure_166_);
lean_dec_ref(v_toApplicative_163_);
v___f_167_ = lean_alloc_closure((void*)(l_Lean_MonadHashMapCacheAdapter_findCached_x3f___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_167_, 0, v_inst_158_);
lean_closure_set(v___f_167_, 1, v_inst_159_);
lean_closure_set(v___f_167_, 2, v_a_162_);
lean_closure_set(v___f_167_, 3, v_toPure_166_);
v___x_168_ = lean_apply_4(v_toBind_164_, lean_box(0), lean_box(0), v_getCache_165_, v___f_167_);
return v___x_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_cache___redArg___lam__0(lean_object* v_inst_169_, lean_object* v_inst_170_, lean_object* v_a_171_, lean_object* v_b_172_, lean_object* v_s_173_){
_start:
{
lean_object* v___x_174_; 
v___x_174_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_169_, v_inst_170_, v_s_173_, v_a_171_, v_b_172_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_cache___redArg(lean_object* v_inst_175_, lean_object* v_inst_176_, lean_object* v_inst_177_, lean_object* v_a_178_, lean_object* v_b_179_){
_start:
{
lean_object* v_modifyCache_180_; lean_object* v___f_181_; lean_object* v___x_182_; 
v_modifyCache_180_ = lean_ctor_get(v_inst_177_, 1);
lean_inc(v_modifyCache_180_);
lean_dec_ref(v_inst_177_);
v___f_181_ = lean_alloc_closure((void*)(l_Lean_MonadHashMapCacheAdapter_cache___redArg___lam__0), 5, 4);
lean_closure_set(v___f_181_, 0, v_inst_175_);
lean_closure_set(v___f_181_, 1, v_inst_176_);
lean_closure_set(v___f_181_, 2, v_a_178_);
lean_closure_set(v___f_181_, 3, v_b_179_);
v___x_182_ = lean_apply_1(v_modifyCache_180_, v___f_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_cache(lean_object* v_00_u03b1_183_, lean_object* v_00_u03b2_184_, lean_object* v_m_185_, lean_object* v_inst_186_, lean_object* v_inst_187_, lean_object* v_inst_188_, lean_object* v_a_189_, lean_object* v_b_190_){
_start:
{
lean_object* v_modifyCache_191_; lean_object* v___f_192_; lean_object* v___x_193_; 
v_modifyCache_191_ = lean_ctor_get(v_inst_188_, 1);
lean_inc(v_modifyCache_191_);
lean_dec_ref(v_inst_188_);
v___f_192_ = lean_alloc_closure((void*)(l_Lean_MonadHashMapCacheAdapter_cache___redArg___lam__0), 5, 4);
lean_closure_set(v___f_192_, 0, v_inst_186_);
lean_closure_set(v___f_192_, 1, v_inst_187_);
lean_closure_set(v___f_192_, 2, v_a_189_);
lean_closure_set(v___f_192_, 3, v_b_190_);
v___x_193_ = lean_apply_1(v_modifyCache_191_, v___f_192_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_instMonadCacheOfMonad___redArg(lean_object* v_inst_194_, lean_object* v_inst_195_, lean_object* v_inst_196_, lean_object* v_inst_197_){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
lean_inc_ref(v_inst_197_);
lean_inc_ref(v_inst_195_);
lean_inc_ref(v_inst_194_);
v___x_198_ = lean_alloc_closure((void*)(l_Lean_MonadHashMapCacheAdapter_findCached_x3f), 8, 7);
lean_closure_set(v___x_198_, 0, lean_box(0));
lean_closure_set(v___x_198_, 1, lean_box(0));
lean_closure_set(v___x_198_, 2, lean_box(0));
lean_closure_set(v___x_198_, 3, v_inst_194_);
lean_closure_set(v___x_198_, 4, v_inst_195_);
lean_closure_set(v___x_198_, 5, v_inst_196_);
lean_closure_set(v___x_198_, 6, v_inst_197_);
v___x_199_ = lean_alloc_closure((void*)(l_Lean_MonadHashMapCacheAdapter_cache), 8, 6);
lean_closure_set(v___x_199_, 0, lean_box(0));
lean_closure_set(v___x_199_, 1, lean_box(0));
lean_closure_set(v___x_199_, 2, lean_box(0));
lean_closure_set(v___x_199_, 3, v_inst_194_);
lean_closure_set(v___x_199_, 4, v_inst_195_);
lean_closure_set(v___x_199_, 5, v_inst_197_);
v___x_200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_200_, 0, v___x_198_);
lean_ctor_set(v___x_200_, 1, v___x_199_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadHashMapCacheAdapter_instMonadCacheOfMonad(lean_object* v_00_u03b1_201_, lean_object* v_00_u03b2_202_, lean_object* v_m_203_, lean_object* v_inst_204_, lean_object* v_inst_205_, lean_object* v_inst_206_, lean_object* v_inst_207_){
_start:
{
lean_object* v___x_208_; 
v___x_208_ = l_Lean_MonadHashMapCacheAdapter_instMonadCacheOfMonad___redArg(v_inst_204_, v_inst_205_, v_inst_206_, v_inst_207_);
return v___x_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___redArg___lam__0(lean_object* v_f_209_, lean_object* v_s_210_){
_start:
{
lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_211_ = lean_box(0);
v___x_212_ = lean_apply_1(v_f_209_, v_s_210_);
v___x_213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_213_, 0, v___x_211_);
lean_ctor_set(v___x_213_, 1, v___x_212_);
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___redArg___lam__1(lean_object* v_inst_214_, lean_object* v_f_215_, lean_object* v___y_216_){
_start:
{
lean_object* v___f_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v___f_217_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___redArg___lam__0), 2, 1);
lean_closure_set(v___f_217_, 0, v_f_215_);
lean_inc(v___y_216_);
v___x_218_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_218_, 0, lean_box(0));
lean_closure_set(v___x_218_, 1, lean_box(0));
lean_closure_set(v___x_218_, 2, lean_box(0));
lean_closure_set(v___x_218_, 3, v___y_216_);
lean_closure_set(v___x_218_, 4, v___f_217_);
v___x_219_ = lean_apply_2(v_inst_214_, lean_box(0), v___x_218_);
return v___x_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___redArg___lam__1___boxed(lean_object* v_inst_220_, lean_object* v_f_221_, lean_object* v___y_222_){
_start:
{
lean_object* v_res_223_; 
v_res_223_ = l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___redArg___lam__1(v_inst_220_, v_f_221_, v___y_222_);
lean_dec(v___y_222_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___redArg(lean_object* v_inst_224_){
_start:
{
lean_object* v___f_225_; lean_object* v___x_226_; lean_object* v___x_227_; 
lean_inc(v_inst_224_);
v___f_225_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___redArg___lam__1___boxed), 3, 1);
lean_closure_set(v___f_225_, 0, v_inst_224_);
v___x_226_ = lean_alloc_closure((void*)(l_StateRefT_x27_get___boxed), 5, 4);
lean_closure_set(v___x_226_, 0, lean_box(0));
lean_closure_set(v___x_226_, 1, lean_box(0));
lean_closure_set(v___x_226_, 2, lean_box(0));
lean_closure_set(v___x_226_, 3, v_inst_224_);
v___x_227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_227_, 0, v___x_226_);
lean_ctor_set(v___x_227_, 1, v___f_225_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadHashMapCacheAdapter(lean_object* v_00_u03c9_228_, lean_object* v_00_u03b1_229_, lean_object* v_00_u03b2_230_, lean_object* v_m_231_, lean_object* v_inst_232_, lean_object* v_inst_233_, lean_object* v_inst_234_, lean_object* v_inst_235_){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___redArg(v_inst_235_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadHashMapCacheAdapter___boxed(lean_object* v_00_u03c9_237_, lean_object* v_00_u03b1_238_, lean_object* v_00_u03b2_239_, lean_object* v_m_240_, lean_object* v_inst_241_, lean_object* v_inst_242_, lean_object* v_inst_243_, lean_object* v_inst_244_){
_start:
{
lean_object* v_res_245_; 
v_res_245_ = l_Lean_MonadCacheT_instMonadHashMapCacheAdapter(v_00_u03c9_237_, v_00_u03b1_238_, v_00_u03b2_239_, v_m_240_, v_inst_241_, v_inst_242_, v_inst_243_, v_inst_244_);
lean_dec_ref(v_inst_243_);
lean_dec_ref(v_inst_242_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run___redArg___lam__0(lean_object* v_a_246_, lean_object* v_toPure_247_, lean_object* v_s_248_){
_start:
{
lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_249_, 0, v_a_246_);
lean_ctor_set(v___x_249_, 1, v_s_248_);
v___x_250_ = lean_apply_2(v_toPure_247_, lean_box(0), v___x_249_);
return v___x_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run___redArg___lam__1(lean_object* v_toPure_251_, lean_object* v_ref_252_, lean_object* v_inst_253_, lean_object* v_toBind_254_, lean_object* v_a_255_){
_start:
{
lean_object* v___f_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; 
v___f_256_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_run___redArg___lam__0), 3, 2);
lean_closure_set(v___f_256_, 0, v_a_255_);
lean_closure_set(v___f_256_, 1, v_toPure_251_);
v___x_257_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_257_, 0, lean_box(0));
lean_closure_set(v___x_257_, 1, lean_box(0));
lean_closure_set(v___x_257_, 2, v_ref_252_);
v___x_258_ = lean_apply_2(v_inst_253_, lean_box(0), v___x_257_);
v___x_259_ = lean_apply_4(v_toBind_254_, lean_box(0), lean_box(0), v___x_258_, v___f_256_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run___redArg___lam__2(lean_object* v_toPure_260_, lean_object* v_inst_261_, lean_object* v_toBind_262_, lean_object* v_x_263_, lean_object* v_ref_264_){
_start:
{
lean_object* v___f_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
lean_inc(v_toBind_262_);
lean_inc(v_ref_264_);
v___f_265_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_run___redArg___lam__1), 5, 4);
lean_closure_set(v___f_265_, 0, v_toPure_260_);
lean_closure_set(v___f_265_, 1, v_ref_264_);
lean_closure_set(v___f_265_, 2, v_inst_261_);
lean_closure_set(v___f_265_, 3, v_toBind_262_);
v___x_266_ = lean_apply_1(v_x_263_, v_ref_264_);
v___x_267_ = lean_apply_4(v_toBind_262_, lean_box(0), lean_box(0), v___x_266_, v___f_265_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run___redArg___lam__3(lean_object* v_toPure_268_, lean_object* v_____x_269_){
_start:
{
lean_object* v_fst_270_; lean_object* v___x_271_; 
v_fst_270_ = lean_ctor_get(v_____x_269_, 0);
lean_inc(v_fst_270_);
lean_dec_ref(v_____x_269_);
v___x_271_ = lean_apply_2(v_toPure_268_, lean_box(0), v_fst_270_);
return v___x_271_;
}
}
static lean_object* _init_l_Lean_MonadCacheT_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_272_ = lean_box(0);
v___x_273_ = lean_unsigned_to_nat(16u);
v___x_274_ = lean_mk_array(v___x_273_, v___x_272_);
return v___x_274_;
}
}
static lean_object* _init_l_Lean_MonadCacheT_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_275_ = lean_obj_once(&l_Lean_MonadCacheT_run___redArg___closed__0, &l_Lean_MonadCacheT_run___redArg___closed__0_once, _init_l_Lean_MonadCacheT_run___redArg___closed__0);
v___x_276_ = lean_unsigned_to_nat(0u);
v___x_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
lean_ctor_set(v___x_277_, 1, v___x_275_);
return v___x_277_;
}
}
static lean_object* _init_l_Lean_MonadCacheT_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_278_ = lean_obj_once(&l_Lean_MonadCacheT_run___redArg___closed__1, &l_Lean_MonadCacheT_run___redArg___closed__1_once, _init_l_Lean_MonadCacheT_run___redArg___closed__1);
v___x_279_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_279_, 0, lean_box(0));
lean_closure_set(v___x_279_, 1, lean_box(0));
lean_closure_set(v___x_279_, 2, v___x_278_);
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run___redArg(lean_object* v_inst_280_, lean_object* v_inst_281_, lean_object* v_x_282_){
_start:
{
lean_object* v_toApplicative_283_; lean_object* v_toBind_284_; lean_object* v_toPure_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___f_288_; lean_object* v___f_289_; lean_object* v___x_290_; lean_object* v___x_291_; 
v_toApplicative_283_ = lean_ctor_get(v_inst_281_, 0);
lean_inc_ref(v_toApplicative_283_);
v_toBind_284_ = lean_ctor_get(v_inst_281_, 1);
lean_inc_n(v_toBind_284_, 3);
lean_dec_ref(v_inst_281_);
v_toPure_285_ = lean_ctor_get(v_toApplicative_283_, 1);
lean_inc_n(v_toPure_285_, 2);
lean_dec_ref(v_toApplicative_283_);
v___x_286_ = lean_obj_once(&l_Lean_MonadCacheT_run___redArg___closed__2, &l_Lean_MonadCacheT_run___redArg___closed__2_once, _init_l_Lean_MonadCacheT_run___redArg___closed__2);
lean_inc(v_inst_280_);
v___x_287_ = lean_apply_2(v_inst_280_, lean_box(0), v___x_286_);
v___f_288_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_run___redArg___lam__2), 5, 4);
lean_closure_set(v___f_288_, 0, v_toPure_285_);
lean_closure_set(v___f_288_, 1, v_inst_280_);
lean_closure_set(v___f_288_, 2, v_toBind_284_);
lean_closure_set(v___f_288_, 3, v_x_282_);
v___f_289_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_run___redArg___lam__3), 2, 1);
lean_closure_set(v___f_289_, 0, v_toPure_285_);
v___x_290_ = lean_apply_4(v_toBind_284_, lean_box(0), lean_box(0), v___x_287_, v___f_288_);
v___x_291_ = lean_apply_4(v_toBind_284_, lean_box(0), lean_box(0), v___x_290_, v___f_289_);
return v___x_291_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run(lean_object* v_00_u03c9_292_, lean_object* v_00_u03b1_293_, lean_object* v_00_u03b2_294_, lean_object* v_m_295_, lean_object* v_inst_296_, lean_object* v_inst_297_, lean_object* v_inst_298_, lean_object* v_inst_299_, lean_object* v_inst_300_, lean_object* v_00_u03c3_301_, lean_object* v_x_302_){
_start:
{
lean_object* v_toApplicative_303_; lean_object* v_toBind_304_; lean_object* v_toPure_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___f_308_; lean_object* v___f_309_; lean_object* v___x_310_; lean_object* v___x_311_; 
v_toApplicative_303_ = lean_ctor_get(v_inst_300_, 0);
lean_inc_ref(v_toApplicative_303_);
v_toBind_304_ = lean_ctor_get(v_inst_300_, 1);
lean_inc_n(v_toBind_304_, 3);
lean_dec_ref(v_inst_300_);
v_toPure_305_ = lean_ctor_get(v_toApplicative_303_, 1);
lean_inc_n(v_toPure_305_, 2);
lean_dec_ref(v_toApplicative_303_);
v___x_306_ = lean_obj_once(&l_Lean_MonadCacheT_run___redArg___closed__2, &l_Lean_MonadCacheT_run___redArg___closed__2_once, _init_l_Lean_MonadCacheT_run___redArg___closed__2);
lean_inc(v_inst_299_);
v___x_307_ = lean_apply_2(v_inst_299_, lean_box(0), v___x_306_);
v___f_308_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_run___redArg___lam__2), 5, 4);
lean_closure_set(v___f_308_, 0, v_toPure_305_);
lean_closure_set(v___f_308_, 1, v_inst_299_);
lean_closure_set(v___f_308_, 2, v_toBind_304_);
lean_closure_set(v___f_308_, 3, v_x_302_);
v___f_309_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_run___redArg___lam__3), 2, 1);
lean_closure_set(v___f_309_, 0, v_toPure_305_);
v___x_310_ = lean_apply_4(v_toBind_304_, lean_box(0), lean_box(0), v___x_307_, v___f_308_);
v___x_311_ = lean_apply_4(v_toBind_304_, lean_box(0), lean_box(0), v___x_310_, v___f_309_);
return v___x_311_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_run___boxed(lean_object* v_00_u03c9_312_, lean_object* v_00_u03b1_313_, lean_object* v_00_u03b2_314_, lean_object* v_m_315_, lean_object* v_inst_316_, lean_object* v_inst_317_, lean_object* v_inst_318_, lean_object* v_inst_319_, lean_object* v_inst_320_, lean_object* v_00_u03c3_321_, lean_object* v_x_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l_Lean_MonadCacheT_run(v_00_u03c9_312_, v_00_u03b1_313_, v_00_u03b2_314_, v_m_315_, v_inst_316_, v_inst_317_, v_inst_318_, v_inst_319_, v_inst_320_, v_00_u03c3_321_, v_x_322_);
lean_dec_ref(v_inst_318_);
lean_dec_ref(v_inst_317_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__1___redArg(lean_object* v_inst_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_){
_start:
{
lean_object* v_toApplicative_328_; lean_object* v_toFunctor_329_; lean_object* v_map_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v_toApplicative_328_ = lean_ctor_get(v_inst_324_, 0);
lean_inc_ref(v_toApplicative_328_);
lean_dec_ref(v_inst_324_);
v_toFunctor_329_ = lean_ctor_get(v_toApplicative_328_, 0);
lean_inc_ref(v_toFunctor_329_);
lean_dec_ref(v_toApplicative_328_);
v_map_330_ = lean_ctor_get(v_toFunctor_329_, 0);
lean_inc(v_map_330_);
lean_dec_ref(v_toFunctor_329_);
lean_inc(v_a_327_);
v___x_331_ = lean_apply_1(v_a_326_, v_a_327_);
v___x_332_ = lean_apply_4(v_map_330_, lean_box(0), lean_box(0), v_a_325_, v___x_331_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__1___redArg___boxed(lean_object* v_inst_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v_res_337_; 
v_res_337_ = l_Lean_MonadCacheT_instMonad___aux__1___redArg(v_inst_333_, v_a_334_, v_a_335_, v_a_336_);
lean_dec(v_a_336_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__1(lean_object* v_00_u03c9_338_, lean_object* v_00_u03b1_339_, lean_object* v_00_u03b2_340_, lean_object* v_m_341_, lean_object* v_inst_342_, lean_object* v_inst_343_, lean_object* v_inst_344_, lean_object* v_inst_345_, lean_object* v_00_u03b1_346_, lean_object* v_00_u03b2_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_){
_start:
{
lean_object* v_toApplicative_351_; lean_object* v_toFunctor_352_; lean_object* v_map_353_; lean_object* v___x_354_; lean_object* v___x_355_; 
v_toApplicative_351_ = lean_ctor_get(v_inst_345_, 0);
lean_inc_ref(v_toApplicative_351_);
lean_dec_ref(v_inst_345_);
v_toFunctor_352_ = lean_ctor_get(v_toApplicative_351_, 0);
lean_inc_ref(v_toFunctor_352_);
lean_dec_ref(v_toApplicative_351_);
v_map_353_ = lean_ctor_get(v_toFunctor_352_, 0);
lean_inc(v_map_353_);
lean_dec_ref(v_toFunctor_352_);
lean_inc(v_a_350_);
v___x_354_ = lean_apply_1(v_a_349_, v_a_350_);
v___x_355_ = lean_apply_4(v_map_353_, lean_box(0), lean_box(0), v_a_348_, v___x_354_);
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__1___boxed(lean_object* v_00_u03c9_356_, lean_object* v_00_u03b1_357_, lean_object* v_00_u03b2_358_, lean_object* v_m_359_, lean_object* v_inst_360_, lean_object* v_inst_361_, lean_object* v_inst_362_, lean_object* v_inst_363_, lean_object* v_00_u03b1_364_, lean_object* v_00_u03b2_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_){
_start:
{
lean_object* v_res_369_; 
v_res_369_ = l_Lean_MonadCacheT_instMonad___aux__1(v_00_u03c9_356_, v_00_u03b1_357_, v_00_u03b2_358_, v_m_359_, v_inst_360_, v_inst_361_, v_inst_362_, v_inst_363_, v_00_u03b1_364_, v_00_u03b2_365_, v_a_366_, v_a_367_, v_a_368_);
lean_dec(v_a_368_);
lean_dec_ref(v_inst_362_);
lean_dec_ref(v_inst_361_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__3___redArg(lean_object* v_inst_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_){
_start:
{
lean_object* v_toApplicative_374_; lean_object* v_toFunctor_375_; lean_object* v_mapConst_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v_toApplicative_374_ = lean_ctor_get(v_inst_370_, 0);
lean_inc_ref(v_toApplicative_374_);
lean_dec_ref(v_inst_370_);
v_toFunctor_375_ = lean_ctor_get(v_toApplicative_374_, 0);
lean_inc_ref(v_toFunctor_375_);
lean_dec_ref(v_toApplicative_374_);
v_mapConst_376_ = lean_ctor_get(v_toFunctor_375_, 1);
lean_inc(v_mapConst_376_);
lean_dec_ref(v_toFunctor_375_);
lean_inc(v_a_373_);
v___x_377_ = lean_apply_1(v_a_372_, v_a_373_);
v___x_378_ = lean_apply_4(v_mapConst_376_, lean_box(0), lean_box(0), v_a_371_, v___x_377_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__3___redArg___boxed(lean_object* v_inst_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l_Lean_MonadCacheT_instMonad___aux__3___redArg(v_inst_379_, v_a_380_, v_a_381_, v_a_382_);
lean_dec(v_a_382_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__3(lean_object* v_00_u03c9_384_, lean_object* v_00_u03b1_385_, lean_object* v_00_u03b2_386_, lean_object* v_m_387_, lean_object* v_inst_388_, lean_object* v_inst_389_, lean_object* v_inst_390_, lean_object* v_inst_391_, lean_object* v_00_u03b1_392_, lean_object* v_00_u03b2_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_){
_start:
{
lean_object* v_toApplicative_397_; lean_object* v_toFunctor_398_; lean_object* v_mapConst_399_; lean_object* v___x_400_; lean_object* v___x_401_; 
v_toApplicative_397_ = lean_ctor_get(v_inst_391_, 0);
lean_inc_ref(v_toApplicative_397_);
lean_dec_ref(v_inst_391_);
v_toFunctor_398_ = lean_ctor_get(v_toApplicative_397_, 0);
lean_inc_ref(v_toFunctor_398_);
lean_dec_ref(v_toApplicative_397_);
v_mapConst_399_ = lean_ctor_get(v_toFunctor_398_, 1);
lean_inc(v_mapConst_399_);
lean_dec_ref(v_toFunctor_398_);
lean_inc(v_a_396_);
v___x_400_ = lean_apply_1(v_a_395_, v_a_396_);
v___x_401_ = lean_apply_4(v_mapConst_399_, lean_box(0), lean_box(0), v_a_394_, v___x_400_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__3___boxed(lean_object* v_00_u03c9_402_, lean_object* v_00_u03b1_403_, lean_object* v_00_u03b2_404_, lean_object* v_m_405_, lean_object* v_inst_406_, lean_object* v_inst_407_, lean_object* v_inst_408_, lean_object* v_inst_409_, lean_object* v_00_u03b1_410_, lean_object* v_00_u03b2_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l_Lean_MonadCacheT_instMonad___aux__3(v_00_u03c9_402_, v_00_u03b1_403_, v_00_u03b2_404_, v_m_405_, v_inst_406_, v_inst_407_, v_inst_408_, v_inst_409_, v_00_u03b1_410_, v_00_u03b2_411_, v_a_412_, v_a_413_, v_a_414_);
lean_dec(v_a_414_);
lean_dec_ref(v_inst_408_);
lean_dec_ref(v_inst_407_);
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__5___redArg(lean_object* v_inst_416_, lean_object* v_a_417_){
_start:
{
lean_object* v_toApplicative_418_; lean_object* v_toPure_419_; lean_object* v___x_420_; 
v_toApplicative_418_ = lean_ctor_get(v_inst_416_, 0);
lean_inc_ref(v_toApplicative_418_);
lean_dec_ref(v_inst_416_);
v_toPure_419_ = lean_ctor_get(v_toApplicative_418_, 1);
lean_inc(v_toPure_419_);
lean_dec_ref(v_toApplicative_418_);
v___x_420_ = lean_apply_2(v_toPure_419_, lean_box(0), v_a_417_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__5(lean_object* v_00_u03c9_421_, lean_object* v_00_u03b1_422_, lean_object* v_00_u03b2_423_, lean_object* v_m_424_, lean_object* v_inst_425_, lean_object* v_inst_426_, lean_object* v_inst_427_, lean_object* v_inst_428_, lean_object* v_00_u03b1_429_, lean_object* v_a_430_, lean_object* v_a_431_){
_start:
{
lean_object* v_toApplicative_432_; lean_object* v_toPure_433_; lean_object* v___x_434_; 
v_toApplicative_432_ = lean_ctor_get(v_inst_428_, 0);
lean_inc_ref(v_toApplicative_432_);
lean_dec_ref(v_inst_428_);
v_toPure_433_ = lean_ctor_get(v_toApplicative_432_, 1);
lean_inc(v_toPure_433_);
lean_dec_ref(v_toApplicative_432_);
v___x_434_ = lean_apply_2(v_toPure_433_, lean_box(0), v_a_430_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__5___boxed(lean_object* v_00_u03c9_435_, lean_object* v_00_u03b1_436_, lean_object* v_00_u03b2_437_, lean_object* v_m_438_, lean_object* v_inst_439_, lean_object* v_inst_440_, lean_object* v_inst_441_, lean_object* v_inst_442_, lean_object* v_00_u03b1_443_, lean_object* v_a_444_, lean_object* v_a_445_){
_start:
{
lean_object* v_res_446_; 
v_res_446_ = l_Lean_MonadCacheT_instMonad___aux__5(v_00_u03c9_435_, v_00_u03b1_436_, v_00_u03b2_437_, v_m_438_, v_inst_439_, v_inst_440_, v_inst_441_, v_inst_442_, v_00_u03b1_443_, v_a_444_, v_a_445_);
lean_dec(v_a_445_);
lean_dec_ref(v_inst_441_);
lean_dec_ref(v_inst_440_);
return v_res_446_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__7___redArg___lam__0(lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_x_449_){
_start:
{
lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_450_ = lean_box(0);
lean_inc(v_a_448_);
v___x_451_ = lean_apply_2(v_a_447_, v___x_450_, v_a_448_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__7___redArg___lam__0___boxed(lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_x_454_){
_start:
{
lean_object* v_res_455_; 
v_res_455_ = l_Lean_MonadCacheT_instMonad___aux__7___redArg___lam__0(v_a_452_, v_a_453_, v_x_454_);
lean_dec(v_a_453_);
return v_res_455_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__7___redArg(lean_object* v_inst_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_){
_start:
{
lean_object* v_toApplicative_460_; lean_object* v_toSeq_461_; lean_object* v___f_462_; lean_object* v___x_463_; lean_object* v___x_464_; 
v_toApplicative_460_ = lean_ctor_get(v_inst_456_, 0);
lean_inc_ref(v_toApplicative_460_);
lean_dec_ref(v_inst_456_);
v_toSeq_461_ = lean_ctor_get(v_toApplicative_460_, 2);
lean_inc(v_toSeq_461_);
lean_dec_ref(v_toApplicative_460_);
lean_inc_n(v_a_459_, 2);
v___f_462_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__7___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_462_, 0, v_a_458_);
lean_closure_set(v___f_462_, 1, v_a_459_);
v___x_463_ = lean_apply_1(v_a_457_, v_a_459_);
v___x_464_ = lean_apply_4(v_toSeq_461_, lean_box(0), lean_box(0), v___x_463_, v___f_462_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__7___redArg___boxed(lean_object* v_inst_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_){
_start:
{
lean_object* v_res_469_; 
v_res_469_ = l_Lean_MonadCacheT_instMonad___aux__7___redArg(v_inst_465_, v_a_466_, v_a_467_, v_a_468_);
lean_dec(v_a_468_);
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__7(lean_object* v_00_u03c9_470_, lean_object* v_00_u03b1_471_, lean_object* v_00_u03b2_472_, lean_object* v_m_473_, lean_object* v_inst_474_, lean_object* v_inst_475_, lean_object* v_inst_476_, lean_object* v_inst_477_, lean_object* v_00_u03b1_478_, lean_object* v_00_u03b2_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_){
_start:
{
lean_object* v_toApplicative_483_; lean_object* v_toSeq_484_; lean_object* v___f_485_; lean_object* v___x_486_; lean_object* v___x_487_; 
v_toApplicative_483_ = lean_ctor_get(v_inst_477_, 0);
lean_inc_ref(v_toApplicative_483_);
lean_dec_ref(v_inst_477_);
v_toSeq_484_ = lean_ctor_get(v_toApplicative_483_, 2);
lean_inc(v_toSeq_484_);
lean_dec_ref(v_toApplicative_483_);
lean_inc_n(v_a_482_, 2);
v___f_485_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__7___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_485_, 0, v_a_481_);
lean_closure_set(v___f_485_, 1, v_a_482_);
v___x_486_ = lean_apply_1(v_a_480_, v_a_482_);
v___x_487_ = lean_apply_4(v_toSeq_484_, lean_box(0), lean_box(0), v___x_486_, v___f_485_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__7___boxed(lean_object* v_00_u03c9_488_, lean_object* v_00_u03b1_489_, lean_object* v_00_u03b2_490_, lean_object* v_m_491_, lean_object* v_inst_492_, lean_object* v_inst_493_, lean_object* v_inst_494_, lean_object* v_inst_495_, lean_object* v_00_u03b1_496_, lean_object* v_00_u03b2_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_){
_start:
{
lean_object* v_res_501_; 
v_res_501_ = l_Lean_MonadCacheT_instMonad___aux__7(v_00_u03c9_488_, v_00_u03b1_489_, v_00_u03b2_490_, v_m_491_, v_inst_492_, v_inst_493_, v_inst_494_, v_inst_495_, v_00_u03b1_496_, v_00_u03b2_497_, v_a_498_, v_a_499_, v_a_500_);
lean_dec(v_a_500_);
lean_dec_ref(v_inst_494_);
lean_dec_ref(v_inst_493_);
return v_res_501_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__9___redArg(lean_object* v_inst_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_){
_start:
{
lean_object* v_toApplicative_506_; lean_object* v_toSeqLeft_507_; lean_object* v___f_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v_toApplicative_506_ = lean_ctor_get(v_inst_502_, 0);
lean_inc_ref(v_toApplicative_506_);
lean_dec_ref(v_inst_502_);
v_toSeqLeft_507_ = lean_ctor_get(v_toApplicative_506_, 3);
lean_inc(v_toSeqLeft_507_);
lean_dec_ref(v_toApplicative_506_);
lean_inc_n(v_a_505_, 2);
v___f_508_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__7___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_508_, 0, v_a_504_);
lean_closure_set(v___f_508_, 1, v_a_505_);
v___x_509_ = lean_apply_1(v_a_503_, v_a_505_);
v___x_510_ = lean_apply_4(v_toSeqLeft_507_, lean_box(0), lean_box(0), v___x_509_, v___f_508_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__9___redArg___boxed(lean_object* v_inst_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_){
_start:
{
lean_object* v_res_515_; 
v_res_515_ = l_Lean_MonadCacheT_instMonad___aux__9___redArg(v_inst_511_, v_a_512_, v_a_513_, v_a_514_);
lean_dec(v_a_514_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__9(lean_object* v_00_u03c9_516_, lean_object* v_00_u03b1_517_, lean_object* v_00_u03b2_518_, lean_object* v_m_519_, lean_object* v_inst_520_, lean_object* v_inst_521_, lean_object* v_inst_522_, lean_object* v_inst_523_, lean_object* v_00_u03b1_524_, lean_object* v_00_u03b2_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_){
_start:
{
lean_object* v_toApplicative_529_; lean_object* v_toSeqLeft_530_; lean_object* v___f_531_; lean_object* v___x_532_; lean_object* v___x_533_; 
v_toApplicative_529_ = lean_ctor_get(v_inst_523_, 0);
lean_inc_ref(v_toApplicative_529_);
lean_dec_ref(v_inst_523_);
v_toSeqLeft_530_ = lean_ctor_get(v_toApplicative_529_, 3);
lean_inc(v_toSeqLeft_530_);
lean_dec_ref(v_toApplicative_529_);
lean_inc_n(v_a_528_, 2);
v___f_531_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__7___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_531_, 0, v_a_527_);
lean_closure_set(v___f_531_, 1, v_a_528_);
v___x_532_ = lean_apply_1(v_a_526_, v_a_528_);
v___x_533_ = lean_apply_4(v_toSeqLeft_530_, lean_box(0), lean_box(0), v___x_532_, v___f_531_);
return v___x_533_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__9___boxed(lean_object* v_00_u03c9_534_, lean_object* v_00_u03b1_535_, lean_object* v_00_u03b2_536_, lean_object* v_m_537_, lean_object* v_inst_538_, lean_object* v_inst_539_, lean_object* v_inst_540_, lean_object* v_inst_541_, lean_object* v_00_u03b1_542_, lean_object* v_00_u03b2_543_, lean_object* v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_){
_start:
{
lean_object* v_res_547_; 
v_res_547_ = l_Lean_MonadCacheT_instMonad___aux__9(v_00_u03c9_534_, v_00_u03b1_535_, v_00_u03b2_536_, v_m_537_, v_inst_538_, v_inst_539_, v_inst_540_, v_inst_541_, v_00_u03b1_542_, v_00_u03b2_543_, v_a_544_, v_a_545_, v_a_546_);
lean_dec(v_a_546_);
lean_dec_ref(v_inst_540_);
lean_dec_ref(v_inst_539_);
return v_res_547_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__11___redArg(lean_object* v_inst_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_){
_start:
{
lean_object* v_toApplicative_552_; lean_object* v_toSeqRight_553_; lean_object* v___f_554_; lean_object* v___x_555_; lean_object* v___x_556_; 
v_toApplicative_552_ = lean_ctor_get(v_inst_548_, 0);
lean_inc_ref(v_toApplicative_552_);
lean_dec_ref(v_inst_548_);
v_toSeqRight_553_ = lean_ctor_get(v_toApplicative_552_, 4);
lean_inc(v_toSeqRight_553_);
lean_dec_ref(v_toApplicative_552_);
lean_inc_n(v_a_551_, 2);
v___f_554_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__7___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_554_, 0, v_a_550_);
lean_closure_set(v___f_554_, 1, v_a_551_);
v___x_555_ = lean_apply_1(v_a_549_, v_a_551_);
v___x_556_ = lean_apply_4(v_toSeqRight_553_, lean_box(0), lean_box(0), v___x_555_, v___f_554_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__11___redArg___boxed(lean_object* v_inst_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l_Lean_MonadCacheT_instMonad___aux__11___redArg(v_inst_557_, v_a_558_, v_a_559_, v_a_560_);
lean_dec(v_a_560_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__11(lean_object* v_00_u03c9_562_, lean_object* v_00_u03b1_563_, lean_object* v_00_u03b2_564_, lean_object* v_m_565_, lean_object* v_inst_566_, lean_object* v_inst_567_, lean_object* v_inst_568_, lean_object* v_inst_569_, lean_object* v_00_u03b1_570_, lean_object* v_00_u03b2_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_){
_start:
{
lean_object* v_toApplicative_575_; lean_object* v_toSeqRight_576_; lean_object* v___f_577_; lean_object* v___x_578_; lean_object* v___x_579_; 
v_toApplicative_575_ = lean_ctor_get(v_inst_569_, 0);
lean_inc_ref(v_toApplicative_575_);
lean_dec_ref(v_inst_569_);
v_toSeqRight_576_ = lean_ctor_get(v_toApplicative_575_, 4);
lean_inc(v_toSeqRight_576_);
lean_dec_ref(v_toApplicative_575_);
lean_inc_n(v_a_574_, 2);
v___f_577_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__7___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_577_, 0, v_a_573_);
lean_closure_set(v___f_577_, 1, v_a_574_);
v___x_578_ = lean_apply_1(v_a_572_, v_a_574_);
v___x_579_ = lean_apply_4(v_toSeqRight_576_, lean_box(0), lean_box(0), v___x_578_, v___f_577_);
return v___x_579_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__11___boxed(lean_object* v_00_u03c9_580_, lean_object* v_00_u03b1_581_, lean_object* v_00_u03b2_582_, lean_object* v_m_583_, lean_object* v_inst_584_, lean_object* v_inst_585_, lean_object* v_inst_586_, lean_object* v_inst_587_, lean_object* v_00_u03b1_588_, lean_object* v_00_u03b2_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Lean_MonadCacheT_instMonad___aux__11(v_00_u03c9_580_, v_00_u03b1_581_, v_00_u03b2_582_, v_m_583_, v_inst_584_, v_inst_585_, v_inst_586_, v_inst_587_, v_00_u03b1_588_, v_00_u03b2_589_, v_a_590_, v_a_591_, v_a_592_);
lean_dec(v_a_592_);
lean_dec_ref(v_inst_586_);
lean_dec_ref(v_inst_585_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__13___redArg___lam__0(lean_object* v_f_594_, lean_object* v_a_595_, lean_object* v_a_596_){
_start:
{
lean_object* v___x_597_; 
lean_inc(v_a_595_);
v___x_597_ = lean_apply_2(v_f_594_, v_a_596_, v_a_595_);
return v___x_597_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__13___redArg___lam__0___boxed(lean_object* v_f_598_, lean_object* v_a_599_, lean_object* v_a_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l_Lean_MonadCacheT_instMonad___aux__13___redArg___lam__0(v_f_598_, v_a_599_, v_a_600_);
lean_dec(v_a_599_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__13___redArg(lean_object* v_inst_602_, lean_object* v_x_603_, lean_object* v_f_604_, lean_object* v_a_605_){
_start:
{
lean_object* v_toBind_606_; lean_object* v___f_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v_toBind_606_ = lean_ctor_get(v_inst_602_, 1);
lean_inc(v_toBind_606_);
lean_dec_ref(v_inst_602_);
lean_inc_n(v_a_605_, 2);
v___f_607_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__13___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_607_, 0, v_f_604_);
lean_closure_set(v___f_607_, 1, v_a_605_);
v___x_608_ = lean_apply_1(v_x_603_, v_a_605_);
v___x_609_ = lean_apply_4(v_toBind_606_, lean_box(0), lean_box(0), v___x_608_, v___f_607_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__13___redArg___boxed(lean_object* v_inst_610_, lean_object* v_x_611_, lean_object* v_f_612_, lean_object* v_a_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l_Lean_MonadCacheT_instMonad___aux__13___redArg(v_inst_610_, v_x_611_, v_f_612_, v_a_613_);
lean_dec(v_a_613_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__13(lean_object* v_00_u03c9_615_, lean_object* v_00_u03b1_616_, lean_object* v_00_u03b2_617_, lean_object* v_m_618_, lean_object* v_inst_619_, lean_object* v_inst_620_, lean_object* v_inst_621_, lean_object* v_inst_622_, lean_object* v_00_u03b1_623_, lean_object* v_00_u03b2_624_, lean_object* v_x_625_, lean_object* v_f_626_, lean_object* v_a_627_){
_start:
{
lean_object* v_toBind_628_; lean_object* v___f_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v_toBind_628_ = lean_ctor_get(v_inst_622_, 1);
lean_inc(v_toBind_628_);
lean_dec_ref(v_inst_622_);
lean_inc_n(v_a_627_, 2);
v___f_629_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__13___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_629_, 0, v_f_626_);
lean_closure_set(v___f_629_, 1, v_a_627_);
v___x_630_ = lean_apply_1(v_x_625_, v_a_627_);
v___x_631_ = lean_apply_4(v_toBind_628_, lean_box(0), lean_box(0), v___x_630_, v___f_629_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___aux__13___boxed(lean_object* v_00_u03c9_632_, lean_object* v_00_u03b1_633_, lean_object* v_00_u03b2_634_, lean_object* v_m_635_, lean_object* v_inst_636_, lean_object* v_inst_637_, lean_object* v_inst_638_, lean_object* v_inst_639_, lean_object* v_00_u03b1_640_, lean_object* v_00_u03b2_641_, lean_object* v_x_642_, lean_object* v_f_643_, lean_object* v_a_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l_Lean_MonadCacheT_instMonad___aux__13(v_00_u03c9_632_, v_00_u03b1_633_, v_00_u03b2_634_, v_m_635_, v_inst_636_, v_inst_637_, v_inst_638_, v_inst_639_, v_00_u03b1_640_, v_00_u03b2_641_, v_x_642_, v_f_643_, v_a_644_);
lean_dec(v_a_644_);
lean_dec_ref(v_inst_638_);
lean_dec_ref(v_inst_637_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad___redArg(lean_object* v_inst_646_, lean_object* v_inst_647_, lean_object* v_inst_648_, lean_object* v_inst_649_){
_start:
{
lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; 
lean_inc_ref_n(v_inst_649_, 6);
lean_inc_ref_n(v_inst_648_, 6);
lean_inc_ref_n(v_inst_647_, 6);
v___x_650_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__1___boxed), 13, 8);
lean_closure_set(v___x_650_, 0, lean_box(0));
lean_closure_set(v___x_650_, 1, lean_box(0));
lean_closure_set(v___x_650_, 2, lean_box(0));
lean_closure_set(v___x_650_, 3, lean_box(0));
lean_closure_set(v___x_650_, 4, v_inst_646_);
lean_closure_set(v___x_650_, 5, v_inst_647_);
lean_closure_set(v___x_650_, 6, v_inst_648_);
lean_closure_set(v___x_650_, 7, v_inst_649_);
v___x_651_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__3___boxed), 13, 8);
lean_closure_set(v___x_651_, 0, lean_box(0));
lean_closure_set(v___x_651_, 1, lean_box(0));
lean_closure_set(v___x_651_, 2, lean_box(0));
lean_closure_set(v___x_651_, 3, lean_box(0));
lean_closure_set(v___x_651_, 4, v_inst_646_);
lean_closure_set(v___x_651_, 5, v_inst_647_);
lean_closure_set(v___x_651_, 6, v_inst_648_);
lean_closure_set(v___x_651_, 7, v_inst_649_);
v___x_652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_652_, 0, v___x_650_);
lean_ctor_set(v___x_652_, 1, v___x_651_);
v___x_653_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__5___boxed), 11, 8);
lean_closure_set(v___x_653_, 0, lean_box(0));
lean_closure_set(v___x_653_, 1, lean_box(0));
lean_closure_set(v___x_653_, 2, lean_box(0));
lean_closure_set(v___x_653_, 3, lean_box(0));
lean_closure_set(v___x_653_, 4, v_inst_646_);
lean_closure_set(v___x_653_, 5, v_inst_647_);
lean_closure_set(v___x_653_, 6, v_inst_648_);
lean_closure_set(v___x_653_, 7, v_inst_649_);
v___x_654_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__7___boxed), 13, 8);
lean_closure_set(v___x_654_, 0, lean_box(0));
lean_closure_set(v___x_654_, 1, lean_box(0));
lean_closure_set(v___x_654_, 2, lean_box(0));
lean_closure_set(v___x_654_, 3, lean_box(0));
lean_closure_set(v___x_654_, 4, v_inst_646_);
lean_closure_set(v___x_654_, 5, v_inst_647_);
lean_closure_set(v___x_654_, 6, v_inst_648_);
lean_closure_set(v___x_654_, 7, v_inst_649_);
v___x_655_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__9___boxed), 13, 8);
lean_closure_set(v___x_655_, 0, lean_box(0));
lean_closure_set(v___x_655_, 1, lean_box(0));
lean_closure_set(v___x_655_, 2, lean_box(0));
lean_closure_set(v___x_655_, 3, lean_box(0));
lean_closure_set(v___x_655_, 4, v_inst_646_);
lean_closure_set(v___x_655_, 5, v_inst_647_);
lean_closure_set(v___x_655_, 6, v_inst_648_);
lean_closure_set(v___x_655_, 7, v_inst_649_);
v___x_656_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__11___boxed), 13, 8);
lean_closure_set(v___x_656_, 0, lean_box(0));
lean_closure_set(v___x_656_, 1, lean_box(0));
lean_closure_set(v___x_656_, 2, lean_box(0));
lean_closure_set(v___x_656_, 3, lean_box(0));
lean_closure_set(v___x_656_, 4, v_inst_646_);
lean_closure_set(v___x_656_, 5, v_inst_647_);
lean_closure_set(v___x_656_, 6, v_inst_648_);
lean_closure_set(v___x_656_, 7, v_inst_649_);
v___x_657_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_657_, 0, v___x_652_);
lean_ctor_set(v___x_657_, 1, v___x_653_);
lean_ctor_set(v___x_657_, 2, v___x_654_);
lean_ctor_set(v___x_657_, 3, v___x_655_);
lean_ctor_set(v___x_657_, 4, v___x_656_);
v___x_658_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__13___boxed), 13, 8);
lean_closure_set(v___x_658_, 0, lean_box(0));
lean_closure_set(v___x_658_, 1, lean_box(0));
lean_closure_set(v___x_658_, 2, lean_box(0));
lean_closure_set(v___x_658_, 3, lean_box(0));
lean_closure_set(v___x_658_, 4, v_inst_646_);
lean_closure_set(v___x_658_, 5, v_inst_647_);
lean_closure_set(v___x_658_, 6, v_inst_648_);
lean_closure_set(v___x_658_, 7, v_inst_649_);
v___x_659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_659_, 0, v___x_657_);
lean_ctor_set(v___x_659_, 1, v___x_658_);
return v___x_659_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonad(lean_object* v_00_u03c9_660_, lean_object* v_00_u03b1_661_, lean_object* v_00_u03b2_662_, lean_object* v_m_663_, lean_object* v_inst_664_, lean_object* v_inst_665_, lean_object* v_inst_666_, lean_object* v_inst_667_){
_start:
{
lean_object* v___x_668_; 
v___x_668_ = l_Lean_MonadCacheT_instMonad___redArg(v_inst_664_, v_inst_665_, v_inst_666_, v_inst_667_);
return v___x_668_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadLift___aux__1___redArg(lean_object* v_x_669_){
_start:
{
lean_inc(v_x_669_);
return v_x_669_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadLift___aux__1___redArg___boxed(lean_object* v_x_670_){
_start:
{
lean_object* v_res_671_; 
v_res_671_ = l_Lean_MonadCacheT_instMonadLift___aux__1___redArg(v_x_670_);
lean_dec(v_x_670_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadLift___aux__1(lean_object* v_00_u03c9_672_, lean_object* v_00_u03b1_673_, lean_object* v_00_u03b2_674_, lean_object* v_m_675_, lean_object* v_inst_676_, lean_object* v_inst_677_, lean_object* v_inst_678_, lean_object* v_00_u03b1_679_, lean_object* v_x_680_, lean_object* v_a_681_){
_start:
{
lean_inc(v_x_680_);
return v_x_680_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadLift___aux__1___boxed(lean_object* v_00_u03c9_682_, lean_object* v_00_u03b1_683_, lean_object* v_00_u03b2_684_, lean_object* v_m_685_, lean_object* v_inst_686_, lean_object* v_inst_687_, lean_object* v_inst_688_, lean_object* v_00_u03b1_689_, lean_object* v_x_690_, lean_object* v_a_691_){
_start:
{
lean_object* v_res_692_; 
v_res_692_ = l_Lean_MonadCacheT_instMonadLift___aux__1(v_00_u03c9_682_, v_00_u03b1_683_, v_00_u03b2_684_, v_m_685_, v_inst_686_, v_inst_687_, v_inst_688_, v_00_u03b1_689_, v_x_690_, v_a_691_);
lean_dec(v_a_691_);
lean_dec(v_x_690_);
lean_dec_ref(v_inst_688_);
lean_dec_ref(v_inst_687_);
return v_res_692_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadLift___redArg(lean_object* v_inst_693_, lean_object* v_inst_694_, lean_object* v_inst_695_){
_start:
{
lean_object* v___x_696_; 
v___x_696_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadLift___aux__1___boxed), 10, 7);
lean_closure_set(v___x_696_, 0, lean_box(0));
lean_closure_set(v___x_696_, 1, lean_box(0));
lean_closure_set(v___x_696_, 2, lean_box(0));
lean_closure_set(v___x_696_, 3, lean_box(0));
lean_closure_set(v___x_696_, 4, v_inst_693_);
lean_closure_set(v___x_696_, 5, v_inst_694_);
lean_closure_set(v___x_696_, 6, v_inst_695_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadLift(lean_object* v_00_u03c9_697_, lean_object* v_00_u03b1_698_, lean_object* v_00_u03b2_699_, lean_object* v_m_700_, lean_object* v_inst_701_, lean_object* v_inst_702_, lean_object* v_inst_703_){
_start:
{
lean_object* v___x_704_; 
v___x_704_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadLift___aux__1___boxed), 10, 7);
lean_closure_set(v___x_704_, 0, lean_box(0));
lean_closure_set(v___x_704_, 1, lean_box(0));
lean_closure_set(v___x_704_, 2, lean_box(0));
lean_closure_set(v___x_704_, 3, lean_box(0));
lean_closure_set(v___x_704_, 4, v_inst_701_);
lean_closure_set(v___x_704_, 5, v_inst_702_);
lean_closure_set(v___x_704_, 6, v_inst_703_);
return v___x_704_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__1___redArg(lean_object* v_inst_705_, lean_object* v_a_706_){
_start:
{
lean_object* v_throw_707_; lean_object* v___x_708_; 
v_throw_707_ = lean_ctor_get(v_inst_705_, 0);
lean_inc(v_throw_707_);
lean_dec_ref(v_inst_705_);
v___x_708_ = lean_apply_2(v_throw_707_, lean_box(0), v_a_706_);
return v___x_708_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__1(lean_object* v_00_u03c9_709_, lean_object* v_00_u03b1_710_, lean_object* v_00_u03b2_711_, lean_object* v_m_712_, lean_object* v_inst_713_, lean_object* v_inst_714_, lean_object* v_inst_715_, lean_object* v_00_u03b5_716_, lean_object* v_inst_717_, lean_object* v_00_u03b1_718_, lean_object* v_a_719_, lean_object* v_a_720_){
_start:
{
lean_object* v_throw_721_; lean_object* v___x_722_; 
v_throw_721_ = lean_ctor_get(v_inst_717_, 0);
lean_inc(v_throw_721_);
lean_dec_ref(v_inst_717_);
v___x_722_ = lean_apply_2(v_throw_721_, lean_box(0), v_a_719_);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__1___boxed(lean_object* v_00_u03c9_723_, lean_object* v_00_u03b1_724_, lean_object* v_00_u03b2_725_, lean_object* v_m_726_, lean_object* v_inst_727_, lean_object* v_inst_728_, lean_object* v_inst_729_, lean_object* v_00_u03b5_730_, lean_object* v_inst_731_, lean_object* v_00_u03b1_732_, lean_object* v_a_733_, lean_object* v_a_734_){
_start:
{
lean_object* v_res_735_; 
v_res_735_ = l_Lean_MonadCacheT_instMonadExceptOf___aux__1(v_00_u03c9_723_, v_00_u03b1_724_, v_00_u03b2_725_, v_m_726_, v_inst_727_, v_inst_728_, v_inst_729_, v_00_u03b5_730_, v_inst_731_, v_00_u03b1_732_, v_a_733_, v_a_734_);
lean_dec(v_a_734_);
lean_dec_ref(v_inst_729_);
lean_dec_ref(v_inst_728_);
return v_res_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__3___redArg___lam__0(lean_object* v_c_736_, lean_object* v_s_737_, lean_object* v_e_738_){
_start:
{
lean_object* v___x_739_; 
lean_inc(v_s_737_);
v___x_739_ = lean_apply_2(v_c_736_, v_e_738_, v_s_737_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__3___redArg___lam__0___boxed(lean_object* v_c_740_, lean_object* v_s_741_, lean_object* v_e_742_){
_start:
{
lean_object* v_res_743_; 
v_res_743_ = l_Lean_MonadCacheT_instMonadExceptOf___aux__3___redArg___lam__0(v_c_740_, v_s_741_, v_e_742_);
lean_dec(v_s_741_);
return v_res_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__3___redArg(lean_object* v_inst_744_, lean_object* v_x_745_, lean_object* v_c_746_, lean_object* v_s_747_){
_start:
{
lean_object* v_tryCatch_748_; lean_object* v___f_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
v_tryCatch_748_ = lean_ctor_get(v_inst_744_, 1);
lean_inc(v_tryCatch_748_);
lean_dec_ref(v_inst_744_);
lean_inc_n(v_s_747_, 2);
v___f_749_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadExceptOf___aux__3___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_749_, 0, v_c_746_);
lean_closure_set(v___f_749_, 1, v_s_747_);
v___x_750_ = lean_apply_1(v_x_745_, v_s_747_);
v___x_751_ = lean_apply_3(v_tryCatch_748_, lean_box(0), v___x_750_, v___f_749_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__3___redArg___boxed(lean_object* v_inst_752_, lean_object* v_x_753_, lean_object* v_c_754_, lean_object* v_s_755_){
_start:
{
lean_object* v_res_756_; 
v_res_756_ = l_Lean_MonadCacheT_instMonadExceptOf___aux__3___redArg(v_inst_752_, v_x_753_, v_c_754_, v_s_755_);
lean_dec(v_s_755_);
return v_res_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__3(lean_object* v_00_u03c9_757_, lean_object* v_00_u03b1_758_, lean_object* v_00_u03b2_759_, lean_object* v_m_760_, lean_object* v_inst_761_, lean_object* v_inst_762_, lean_object* v_inst_763_, lean_object* v_00_u03b5_764_, lean_object* v_inst_765_, lean_object* v_00_u03b1_766_, lean_object* v_x_767_, lean_object* v_c_768_, lean_object* v_s_769_){
_start:
{
lean_object* v_tryCatch_770_; lean_object* v___f_771_; lean_object* v___x_772_; lean_object* v___x_773_; 
v_tryCatch_770_ = lean_ctor_get(v_inst_765_, 1);
lean_inc(v_tryCatch_770_);
lean_dec_ref(v_inst_765_);
lean_inc_n(v_s_769_, 2);
v___f_771_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadExceptOf___aux__3___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_771_, 0, v_c_768_);
lean_closure_set(v___f_771_, 1, v_s_769_);
v___x_772_ = lean_apply_1(v_x_767_, v_s_769_);
v___x_773_ = lean_apply_3(v_tryCatch_770_, lean_box(0), v___x_772_, v___f_771_);
return v___x_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___aux__3___boxed(lean_object* v_00_u03c9_774_, lean_object* v_00_u03b1_775_, lean_object* v_00_u03b2_776_, lean_object* v_m_777_, lean_object* v_inst_778_, lean_object* v_inst_779_, lean_object* v_inst_780_, lean_object* v_00_u03b5_781_, lean_object* v_inst_782_, lean_object* v_00_u03b1_783_, lean_object* v_x_784_, lean_object* v_c_785_, lean_object* v_s_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l_Lean_MonadCacheT_instMonadExceptOf___aux__3(v_00_u03c9_774_, v_00_u03b1_775_, v_00_u03b2_776_, v_m_777_, v_inst_778_, v_inst_779_, v_inst_780_, v_00_u03b5_781_, v_inst_782_, v_00_u03b1_783_, v_x_784_, v_c_785_, v_s_786_);
lean_dec(v_s_786_);
lean_dec_ref(v_inst_780_);
lean_dec_ref(v_inst_779_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf___redArg(lean_object* v_inst_788_, lean_object* v_inst_789_, lean_object* v_inst_790_, lean_object* v_inst_791_){
_start:
{
lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; 
lean_inc_ref(v_inst_791_);
lean_inc_ref(v_inst_790_);
lean_inc_ref(v_inst_789_);
v___x_792_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadExceptOf___aux__1___boxed), 12, 9);
lean_closure_set(v___x_792_, 0, lean_box(0));
lean_closure_set(v___x_792_, 1, lean_box(0));
lean_closure_set(v___x_792_, 2, lean_box(0));
lean_closure_set(v___x_792_, 3, lean_box(0));
lean_closure_set(v___x_792_, 4, v_inst_788_);
lean_closure_set(v___x_792_, 5, v_inst_789_);
lean_closure_set(v___x_792_, 6, v_inst_790_);
lean_closure_set(v___x_792_, 7, lean_box(0));
lean_closure_set(v___x_792_, 8, v_inst_791_);
v___x_793_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadExceptOf___aux__3___boxed), 13, 9);
lean_closure_set(v___x_793_, 0, lean_box(0));
lean_closure_set(v___x_793_, 1, lean_box(0));
lean_closure_set(v___x_793_, 2, lean_box(0));
lean_closure_set(v___x_793_, 3, lean_box(0));
lean_closure_set(v___x_793_, 4, v_inst_788_);
lean_closure_set(v___x_793_, 5, v_inst_789_);
lean_closure_set(v___x_793_, 6, v_inst_790_);
lean_closure_set(v___x_793_, 7, lean_box(0));
lean_closure_set(v___x_793_, 8, v_inst_791_);
v___x_794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_794_, 0, v___x_792_);
lean_ctor_set(v___x_794_, 1, v___x_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadExceptOf(lean_object* v_00_u03c9_795_, lean_object* v_00_u03b1_796_, lean_object* v_00_u03b2_797_, lean_object* v_m_798_, lean_object* v_inst_799_, lean_object* v_inst_800_, lean_object* v_inst_801_, lean_object* v_00_u03b5_802_, lean_object* v_inst_803_){
_start:
{
lean_object* v___x_804_; 
v___x_804_ = l_Lean_MonadCacheT_instMonadExceptOf___redArg(v_inst_799_, v_inst_800_, v_inst_801_, v_inst_803_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__1___redArg___lam__0(lean_object* v_a_805_, lean_object* v_00_u03b2_806_, lean_object* v_x_807_){
_start:
{
lean_object* v___x_808_; 
lean_inc(v_a_805_);
v___x_808_ = lean_apply_1(v_x_807_, v_a_805_);
return v___x_808_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__1___redArg___lam__0___boxed(lean_object* v_a_809_, lean_object* v_00_u03b2_810_, lean_object* v_x_811_){
_start:
{
lean_object* v_res_812_; 
v_res_812_ = l_Lean_MonadCacheT_instMonadControl___aux__1___redArg___lam__0(v_a_809_, v_00_u03b2_810_, v_x_811_);
lean_dec(v_a_809_);
return v_res_812_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__1___redArg(lean_object* v_a_813_, lean_object* v_a_814_){
_start:
{
lean_object* v___f_815_; lean_object* v___x_816_; 
lean_inc(v_a_814_);
v___f_815_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadControl___aux__1___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_815_, 0, v_a_814_);
v___x_816_ = lean_apply_1(v_a_813_, v___f_815_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__1___redArg___boxed(lean_object* v_a_817_, lean_object* v_a_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l_Lean_MonadCacheT_instMonadControl___aux__1___redArg(v_a_817_, v_a_818_);
lean_dec(v_a_818_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__1(lean_object* v_00_u03c9_820_, lean_object* v_00_u03b1_821_, lean_object* v_00_u03b2_822_, lean_object* v_m_823_, lean_object* v_inst_824_, lean_object* v_inst_825_, lean_object* v_inst_826_, lean_object* v_00_u03b1_827_, lean_object* v_a_828_, lean_object* v_a_829_){
_start:
{
lean_object* v___f_830_; lean_object* v___x_831_; 
lean_inc(v_a_829_);
v___f_830_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadControl___aux__1___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_830_, 0, v_a_829_);
v___x_831_ = lean_apply_1(v_a_828_, v___f_830_);
return v___x_831_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__1___boxed(lean_object* v_00_u03c9_832_, lean_object* v_00_u03b1_833_, lean_object* v_00_u03b2_834_, lean_object* v_m_835_, lean_object* v_inst_836_, lean_object* v_inst_837_, lean_object* v_inst_838_, lean_object* v_00_u03b1_839_, lean_object* v_a_840_, lean_object* v_a_841_){
_start:
{
lean_object* v_res_842_; 
v_res_842_ = l_Lean_MonadCacheT_instMonadControl___aux__1(v_00_u03c9_832_, v_00_u03b1_833_, v_00_u03b2_834_, v_m_835_, v_inst_836_, v_inst_837_, v_inst_838_, v_00_u03b1_839_, v_a_840_, v_a_841_);
lean_dec(v_a_841_);
lean_dec_ref(v_inst_838_);
lean_dec_ref(v_inst_837_);
return v_res_842_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__3___redArg(lean_object* v_a_843_){
_start:
{
lean_inc(v_a_843_);
return v_a_843_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__3___redArg___boxed(lean_object* v_a_844_){
_start:
{
lean_object* v_res_845_; 
v_res_845_ = l_Lean_MonadCacheT_instMonadControl___aux__3___redArg(v_a_844_);
lean_dec(v_a_844_);
return v_res_845_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__3(lean_object* v_00_u03c9_846_, lean_object* v_00_u03b1_847_, lean_object* v_00_u03b2_848_, lean_object* v_m_849_, lean_object* v_inst_850_, lean_object* v_inst_851_, lean_object* v_inst_852_, lean_object* v_00_u03b1_853_, lean_object* v_a_854_, lean_object* v_a_855_){
_start:
{
lean_inc(v_a_854_);
return v_a_854_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___aux__3___boxed(lean_object* v_00_u03c9_856_, lean_object* v_00_u03b1_857_, lean_object* v_00_u03b2_858_, lean_object* v_m_859_, lean_object* v_inst_860_, lean_object* v_inst_861_, lean_object* v_inst_862_, lean_object* v_00_u03b1_863_, lean_object* v_a_864_, lean_object* v_a_865_){
_start:
{
lean_object* v_res_866_; 
v_res_866_ = l_Lean_MonadCacheT_instMonadControl___aux__3(v_00_u03c9_856_, v_00_u03b1_857_, v_00_u03b2_858_, v_m_859_, v_inst_860_, v_inst_861_, v_inst_862_, v_00_u03b1_863_, v_a_864_, v_a_865_);
lean_dec(v_a_865_);
lean_dec(v_a_864_);
lean_dec_ref(v_inst_862_);
lean_dec_ref(v_inst_861_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl___redArg(lean_object* v_inst_867_, lean_object* v_inst_868_, lean_object* v_inst_869_){
_start:
{
lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; 
lean_inc_ref(v_inst_869_);
lean_inc_ref(v_inst_868_);
v___x_870_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadControl___aux__1___boxed), 10, 7);
lean_closure_set(v___x_870_, 0, lean_box(0));
lean_closure_set(v___x_870_, 1, lean_box(0));
lean_closure_set(v___x_870_, 2, lean_box(0));
lean_closure_set(v___x_870_, 3, lean_box(0));
lean_closure_set(v___x_870_, 4, v_inst_867_);
lean_closure_set(v___x_870_, 5, v_inst_868_);
lean_closure_set(v___x_870_, 6, v_inst_869_);
v___x_871_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadControl___aux__3___boxed), 10, 7);
lean_closure_set(v___x_871_, 0, lean_box(0));
lean_closure_set(v___x_871_, 1, lean_box(0));
lean_closure_set(v___x_871_, 2, lean_box(0));
lean_closure_set(v___x_871_, 3, lean_box(0));
lean_closure_set(v___x_871_, 4, v_inst_867_);
lean_closure_set(v___x_871_, 5, v_inst_868_);
lean_closure_set(v___x_871_, 6, v_inst_869_);
v___x_872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_872_, 0, v___x_870_);
lean_ctor_set(v___x_872_, 1, v___x_871_);
return v___x_872_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadControl(lean_object* v_00_u03c9_873_, lean_object* v_00_u03b1_874_, lean_object* v_00_u03b2_875_, lean_object* v_m_876_, lean_object* v_inst_877_, lean_object* v_inst_878_, lean_object* v_inst_879_){
_start:
{
lean_object* v___x_880_; 
v___x_880_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_inst_877_, v_inst_878_, v_inst_879_);
return v___x_880_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___aux__1___redArg___lam__0(lean_object* v_f_881_, lean_object* v_a_882_, lean_object* v_a_x3f_883_){
_start:
{
lean_object* v___x_884_; 
lean_inc(v_a_882_);
v___x_884_ = lean_apply_2(v_f_881_, v_a_x3f_883_, v_a_882_);
return v___x_884_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___aux__1___redArg___lam__0___boxed(lean_object* v_f_885_, lean_object* v_a_886_, lean_object* v_a_x3f_887_){
_start:
{
lean_object* v_res_888_; 
v_res_888_ = l_Lean_MonadCacheT_instMonadFinally___aux__1___redArg___lam__0(v_f_885_, v_a_886_, v_a_x3f_887_);
lean_dec(v_a_886_);
return v_res_888_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___aux__1___redArg(lean_object* v_inst_889_, lean_object* v_x_890_, lean_object* v_f_891_, lean_object* v_a_892_){
_start:
{
lean_object* v___f_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
lean_inc_n(v_a_892_, 2);
v___f_893_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadFinally___aux__1___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_893_, 0, v_f_891_);
lean_closure_set(v___f_893_, 1, v_a_892_);
v___x_894_ = lean_apply_1(v_x_890_, v_a_892_);
v___x_895_ = lean_apply_4(v_inst_889_, lean_box(0), lean_box(0), v___x_894_, v___f_893_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___aux__1___redArg___boxed(lean_object* v_inst_896_, lean_object* v_x_897_, lean_object* v_f_898_, lean_object* v_a_899_){
_start:
{
lean_object* v_res_900_; 
v_res_900_ = l_Lean_MonadCacheT_instMonadFinally___aux__1___redArg(v_inst_896_, v_x_897_, v_f_898_, v_a_899_);
lean_dec(v_a_899_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___aux__1(lean_object* v_00_u03c9_901_, lean_object* v_00_u03b1_902_, lean_object* v_00_u03b2_903_, lean_object* v_m_904_, lean_object* v_inst_905_, lean_object* v_inst_906_, lean_object* v_inst_907_, lean_object* v_inst_908_, lean_object* v_00_u03b1_909_, lean_object* v_00_u03b2_910_, lean_object* v_x_911_, lean_object* v_f_912_, lean_object* v_a_913_){
_start:
{
lean_object* v___f_914_; lean_object* v___x_915_; lean_object* v___x_916_; 
lean_inc_n(v_a_913_, 2);
v___f_914_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadFinally___aux__1___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_914_, 0, v_f_912_);
lean_closure_set(v___f_914_, 1, v_a_913_);
v___x_915_ = lean_apply_1(v_x_911_, v_a_913_);
v___x_916_ = lean_apply_4(v_inst_908_, lean_box(0), lean_box(0), v___x_915_, v___f_914_);
return v___x_916_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___aux__1___boxed(lean_object* v_00_u03c9_917_, lean_object* v_00_u03b1_918_, lean_object* v_00_u03b2_919_, lean_object* v_m_920_, lean_object* v_inst_921_, lean_object* v_inst_922_, lean_object* v_inst_923_, lean_object* v_inst_924_, lean_object* v_00_u03b1_925_, lean_object* v_00_u03b2_926_, lean_object* v_x_927_, lean_object* v_f_928_, lean_object* v_a_929_){
_start:
{
lean_object* v_res_930_; 
v_res_930_ = l_Lean_MonadCacheT_instMonadFinally___aux__1(v_00_u03c9_917_, v_00_u03b1_918_, v_00_u03b2_919_, v_m_920_, v_inst_921_, v_inst_922_, v_inst_923_, v_inst_924_, v_00_u03b1_925_, v_00_u03b2_926_, v_x_927_, v_f_928_, v_a_929_);
lean_dec(v_a_929_);
lean_dec_ref(v_inst_923_);
lean_dec_ref(v_inst_922_);
return v_res_930_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally___redArg(lean_object* v_inst_931_, lean_object* v_inst_932_, lean_object* v_inst_933_, lean_object* v_inst_934_){
_start:
{
lean_object* v___x_935_; 
v___x_935_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadFinally___aux__1___boxed), 13, 8);
lean_closure_set(v___x_935_, 0, lean_box(0));
lean_closure_set(v___x_935_, 1, lean_box(0));
lean_closure_set(v___x_935_, 2, lean_box(0));
lean_closure_set(v___x_935_, 3, lean_box(0));
lean_closure_set(v___x_935_, 4, v_inst_931_);
lean_closure_set(v___x_935_, 5, v_inst_932_);
lean_closure_set(v___x_935_, 6, v_inst_933_);
lean_closure_set(v___x_935_, 7, v_inst_934_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadFinally(lean_object* v_00_u03c9_936_, lean_object* v_00_u03b1_937_, lean_object* v_00_u03b2_938_, lean_object* v_m_939_, lean_object* v_inst_940_, lean_object* v_inst_941_, lean_object* v_inst_942_, lean_object* v_inst_943_){
_start:
{
lean_object* v___x_944_; 
v___x_944_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadFinally___aux__1___boxed), 13, 8);
lean_closure_set(v___x_944_, 0, lean_box(0));
lean_closure_set(v___x_944_, 1, lean_box(0));
lean_closure_set(v___x_944_, 2, lean_box(0));
lean_closure_set(v___x_944_, 3, lean_box(0));
lean_closure_set(v___x_944_, 4, v_inst_940_);
lean_closure_set(v___x_944_, 5, v_inst_941_);
lean_closure_set(v___x_944_, 6, v_inst_942_);
lean_closure_set(v___x_944_, 7, v_inst_943_);
return v___x_944_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__1___redArg(lean_object* v_inst_945_){
_start:
{
lean_object* v_getRef_946_; 
v_getRef_946_ = lean_ctor_get(v_inst_945_, 0);
lean_inc(v_getRef_946_);
return v_getRef_946_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__1___redArg___boxed(lean_object* v_inst_947_){
_start:
{
lean_object* v_res_948_; 
v_res_948_ = l_Lean_MonadCacheT_instMonadRef___aux__1___redArg(v_inst_947_);
lean_dec_ref(v_inst_947_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__1(lean_object* v_00_u03c9_949_, lean_object* v_00_u03b1_950_, lean_object* v_00_u03b2_951_, lean_object* v_m_952_, lean_object* v_inst_953_, lean_object* v_inst_954_, lean_object* v_inst_955_, lean_object* v_inst_956_, lean_object* v_a_957_){
_start:
{
lean_object* v_getRef_958_; 
v_getRef_958_ = lean_ctor_get(v_inst_956_, 0);
lean_inc(v_getRef_958_);
return v_getRef_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__1___boxed(lean_object* v_00_u03c9_959_, lean_object* v_00_u03b1_960_, lean_object* v_00_u03b2_961_, lean_object* v_m_962_, lean_object* v_inst_963_, lean_object* v_inst_964_, lean_object* v_inst_965_, lean_object* v_inst_966_, lean_object* v_a_967_){
_start:
{
lean_object* v_res_968_; 
v_res_968_ = l_Lean_MonadCacheT_instMonadRef___aux__1(v_00_u03c9_959_, v_00_u03b1_960_, v_00_u03b2_961_, v_m_962_, v_inst_963_, v_inst_964_, v_inst_965_, v_inst_966_, v_a_967_);
lean_dec(v_a_967_);
lean_dec_ref(v_inst_966_);
lean_dec_ref(v_inst_965_);
lean_dec_ref(v_inst_964_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__3___redArg(lean_object* v_inst_969_, lean_object* v_ref_970_, lean_object* v_x_971_, lean_object* v_a_972_){
_start:
{
lean_object* v_withRef_973_; lean_object* v___x_974_; lean_object* v___x_975_; 
v_withRef_973_ = lean_ctor_get(v_inst_969_, 1);
lean_inc(v_withRef_973_);
lean_dec_ref(v_inst_969_);
lean_inc(v_a_972_);
v___x_974_ = lean_apply_1(v_x_971_, v_a_972_);
v___x_975_ = lean_apply_3(v_withRef_973_, lean_box(0), v_ref_970_, v___x_974_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__3___redArg___boxed(lean_object* v_inst_976_, lean_object* v_ref_977_, lean_object* v_x_978_, lean_object* v_a_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l_Lean_MonadCacheT_instMonadRef___aux__3___redArg(v_inst_976_, v_ref_977_, v_x_978_, v_a_979_);
lean_dec(v_a_979_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__3(lean_object* v_00_u03c9_981_, lean_object* v_00_u03b1_982_, lean_object* v_00_u03b2_983_, lean_object* v_m_984_, lean_object* v_inst_985_, lean_object* v_inst_986_, lean_object* v_inst_987_, lean_object* v_inst_988_, lean_object* v_00_u03b1_989_, lean_object* v_ref_990_, lean_object* v_x_991_, lean_object* v_a_992_){
_start:
{
lean_object* v_withRef_993_; lean_object* v___x_994_; lean_object* v___x_995_; 
v_withRef_993_ = lean_ctor_get(v_inst_988_, 1);
lean_inc(v_withRef_993_);
lean_dec_ref(v_inst_988_);
lean_inc(v_a_992_);
v___x_994_ = lean_apply_1(v_x_991_, v_a_992_);
v___x_995_ = lean_apply_3(v_withRef_993_, lean_box(0), v_ref_990_, v___x_994_);
return v___x_995_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___aux__3___boxed(lean_object* v_00_u03c9_996_, lean_object* v_00_u03b1_997_, lean_object* v_00_u03b2_998_, lean_object* v_m_999_, lean_object* v_inst_1000_, lean_object* v_inst_1001_, lean_object* v_inst_1002_, lean_object* v_inst_1003_, lean_object* v_00_u03b1_1004_, lean_object* v_ref_1005_, lean_object* v_x_1006_, lean_object* v_a_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l_Lean_MonadCacheT_instMonadRef___aux__3(v_00_u03c9_996_, v_00_u03b1_997_, v_00_u03b2_998_, v_m_999_, v_inst_1000_, v_inst_1001_, v_inst_1002_, v_inst_1003_, v_00_u03b1_1004_, v_ref_1005_, v_x_1006_, v_a_1007_);
lean_dec(v_a_1007_);
lean_dec_ref(v_inst_1002_);
lean_dec_ref(v_inst_1001_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef___redArg(lean_object* v_inst_1009_, lean_object* v_inst_1010_, lean_object* v_inst_1011_, lean_object* v_inst_1012_){
_start:
{
lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; 
lean_inc_ref(v_inst_1012_);
lean_inc_ref(v_inst_1011_);
lean_inc_ref(v_inst_1010_);
v___x_1013_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadRef___aux__1___boxed), 9, 8);
lean_closure_set(v___x_1013_, 0, lean_box(0));
lean_closure_set(v___x_1013_, 1, lean_box(0));
lean_closure_set(v___x_1013_, 2, lean_box(0));
lean_closure_set(v___x_1013_, 3, lean_box(0));
lean_closure_set(v___x_1013_, 4, v_inst_1009_);
lean_closure_set(v___x_1013_, 5, v_inst_1010_);
lean_closure_set(v___x_1013_, 6, v_inst_1011_);
lean_closure_set(v___x_1013_, 7, v_inst_1012_);
v___x_1014_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadRef___aux__3___boxed), 12, 8);
lean_closure_set(v___x_1014_, 0, lean_box(0));
lean_closure_set(v___x_1014_, 1, lean_box(0));
lean_closure_set(v___x_1014_, 2, lean_box(0));
lean_closure_set(v___x_1014_, 3, lean_box(0));
lean_closure_set(v___x_1014_, 4, v_inst_1009_);
lean_closure_set(v___x_1014_, 5, v_inst_1010_);
lean_closure_set(v___x_1014_, 6, v_inst_1011_);
lean_closure_set(v___x_1014_, 7, v_inst_1012_);
v___x_1015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1015_, 0, v___x_1013_);
lean_ctor_set(v___x_1015_, 1, v___x_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instMonadRef(lean_object* v_00_u03c9_1016_, lean_object* v_00_u03b1_1017_, lean_object* v_00_u03b2_1018_, lean_object* v_m_1019_, lean_object* v_inst_1020_, lean_object* v_inst_1021_, lean_object* v_inst_1022_, lean_object* v_inst_1023_){
_start:
{
lean_object* v___x_1024_; 
v___x_1024_ = l_Lean_MonadCacheT_instMonadRef___redArg(v_inst_1020_, v_inst_1021_, v_inst_1022_, v_inst_1023_);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__1___redArg(lean_object* v_inst_1025_){
_start:
{
lean_object* v_failure_1026_; lean_object* v___x_1027_; 
v_failure_1026_ = lean_ctor_get(v_inst_1025_, 1);
lean_inc(v_failure_1026_);
lean_dec_ref(v_inst_1025_);
v___x_1027_ = lean_apply_1(v_failure_1026_, lean_box(0));
return v___x_1027_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__1(lean_object* v_00_u03c9_1028_, lean_object* v_00_u03b1_1029_, lean_object* v_00_u03b2_1030_, lean_object* v_m_1031_, lean_object* v_inst_1032_, lean_object* v_inst_1033_, lean_object* v_inst_1034_, lean_object* v_inst_1035_, lean_object* v_00_u03b1_1036_, lean_object* v_a_1037_){
_start:
{
lean_object* v_failure_1038_; lean_object* v___x_1039_; 
v_failure_1038_ = lean_ctor_get(v_inst_1035_, 1);
lean_inc(v_failure_1038_);
lean_dec_ref(v_inst_1035_);
v___x_1039_ = lean_apply_1(v_failure_1038_, lean_box(0));
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__1___boxed(lean_object* v_00_u03c9_1040_, lean_object* v_00_u03b1_1041_, lean_object* v_00_u03b2_1042_, lean_object* v_m_1043_, lean_object* v_inst_1044_, lean_object* v_inst_1045_, lean_object* v_inst_1046_, lean_object* v_inst_1047_, lean_object* v_00_u03b1_1048_, lean_object* v_a_1049_){
_start:
{
lean_object* v_res_1050_; 
v_res_1050_ = l_Lean_MonadCacheT_instAlternative___aux__1(v_00_u03c9_1040_, v_00_u03b1_1041_, v_00_u03b2_1042_, v_m_1043_, v_inst_1044_, v_inst_1045_, v_inst_1046_, v_inst_1047_, v_00_u03b1_1048_, v_a_1049_);
lean_dec(v_a_1049_);
lean_dec_ref(v_inst_1046_);
lean_dec_ref(v_inst_1045_);
return v_res_1050_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__3___redArg___lam__0(lean_object* v_x_u2082_1051_, lean_object* v_a_1052_, lean_object* v_x_1053_){
_start:
{
lean_object* v___x_1054_; lean_object* v___x_1055_; 
v___x_1054_ = lean_box(0);
lean_inc(v_a_1052_);
v___x_1055_ = lean_apply_2(v_x_u2082_1051_, v___x_1054_, v_a_1052_);
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__3___redArg___lam__0___boxed(lean_object* v_x_u2082_1056_, lean_object* v_a_1057_, lean_object* v_x_1058_){
_start:
{
lean_object* v_res_1059_; 
v_res_1059_ = l_Lean_MonadCacheT_instAlternative___aux__3___redArg___lam__0(v_x_u2082_1056_, v_a_1057_, v_x_1058_);
lean_dec(v_a_1057_);
return v_res_1059_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__3___redArg(lean_object* v_inst_1060_, lean_object* v_x_u2081_1061_, lean_object* v_x_u2082_1062_, lean_object* v_a_1063_){
_start:
{
lean_object* v_orElse_1064_; lean_object* v___f_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; 
v_orElse_1064_ = lean_ctor_get(v_inst_1060_, 2);
lean_inc(v_orElse_1064_);
lean_dec_ref(v_inst_1060_);
lean_inc_n(v_a_1063_, 2);
v___f_1065_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instAlternative___aux__3___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1065_, 0, v_x_u2082_1062_);
lean_closure_set(v___f_1065_, 1, v_a_1063_);
v___x_1066_ = lean_apply_1(v_x_u2081_1061_, v_a_1063_);
v___x_1067_ = lean_apply_3(v_orElse_1064_, lean_box(0), v___x_1066_, v___f_1065_);
return v___x_1067_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__3___redArg___boxed(lean_object* v_inst_1068_, lean_object* v_x_u2081_1069_, lean_object* v_x_u2082_1070_, lean_object* v_a_1071_){
_start:
{
lean_object* v_res_1072_; 
v_res_1072_ = l_Lean_MonadCacheT_instAlternative___aux__3___redArg(v_inst_1068_, v_x_u2081_1069_, v_x_u2082_1070_, v_a_1071_);
lean_dec(v_a_1071_);
return v_res_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__3(lean_object* v_00_u03c9_1073_, lean_object* v_00_u03b1_1074_, lean_object* v_00_u03b2_1075_, lean_object* v_m_1076_, lean_object* v_inst_1077_, lean_object* v_inst_1078_, lean_object* v_inst_1079_, lean_object* v_inst_1080_, lean_object* v_00_u03b1_1081_, lean_object* v_x_u2081_1082_, lean_object* v_x_u2082_1083_, lean_object* v_a_1084_){
_start:
{
lean_object* v_orElse_1085_; lean_object* v___f_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v_orElse_1085_ = lean_ctor_get(v_inst_1080_, 2);
lean_inc(v_orElse_1085_);
lean_dec_ref(v_inst_1080_);
lean_inc_n(v_a_1084_, 2);
v___f_1086_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instAlternative___aux__3___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1086_, 0, v_x_u2082_1083_);
lean_closure_set(v___f_1086_, 1, v_a_1084_);
v___x_1087_ = lean_apply_1(v_x_u2081_1082_, v_a_1084_);
v___x_1088_ = lean_apply_3(v_orElse_1085_, lean_box(0), v___x_1087_, v___f_1086_);
return v___x_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___aux__3___boxed(lean_object* v_00_u03c9_1089_, lean_object* v_00_u03b1_1090_, lean_object* v_00_u03b2_1091_, lean_object* v_m_1092_, lean_object* v_inst_1093_, lean_object* v_inst_1094_, lean_object* v_inst_1095_, lean_object* v_inst_1096_, lean_object* v_00_u03b1_1097_, lean_object* v_x_u2081_1098_, lean_object* v_x_u2082_1099_, lean_object* v_a_1100_){
_start:
{
lean_object* v_res_1101_; 
v_res_1101_ = l_Lean_MonadCacheT_instAlternative___aux__3(v_00_u03c9_1089_, v_00_u03b1_1090_, v_00_u03b2_1091_, v_m_1092_, v_inst_1093_, v_inst_1094_, v_inst_1095_, v_inst_1096_, v_00_u03b1_1097_, v_x_u2081_1098_, v_x_u2082_1099_, v_a_1100_);
lean_dec(v_a_1100_);
lean_dec_ref(v_inst_1095_);
lean_dec_ref(v_inst_1094_);
return v_res_1101_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative___redArg(lean_object* v_inst_1102_, lean_object* v_inst_1103_, lean_object* v_inst_1104_, lean_object* v_inst_1105_, lean_object* v_inst_1106_){
_start:
{
lean_object* v___x_1107_; lean_object* v_toApplicative_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
lean_inc_ref_n(v_inst_1104_, 2);
lean_inc_ref_n(v_inst_1103_, 2);
v___x_1107_ = l_Lean_MonadCacheT_instMonad___redArg(v_inst_1102_, v_inst_1103_, v_inst_1104_, v_inst_1105_);
v_toApplicative_1108_ = lean_ctor_get(v___x_1107_, 0);
lean_inc_ref(v_toApplicative_1108_);
lean_dec_ref(v___x_1107_);
lean_inc_ref(v_inst_1106_);
v___x_1109_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instAlternative___aux__1___boxed), 10, 8);
lean_closure_set(v___x_1109_, 0, lean_box(0));
lean_closure_set(v___x_1109_, 1, lean_box(0));
lean_closure_set(v___x_1109_, 2, lean_box(0));
lean_closure_set(v___x_1109_, 3, lean_box(0));
lean_closure_set(v___x_1109_, 4, v_inst_1102_);
lean_closure_set(v___x_1109_, 5, v_inst_1103_);
lean_closure_set(v___x_1109_, 6, v_inst_1104_);
lean_closure_set(v___x_1109_, 7, v_inst_1106_);
v___x_1110_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instAlternative___aux__3___boxed), 12, 8);
lean_closure_set(v___x_1110_, 0, lean_box(0));
lean_closure_set(v___x_1110_, 1, lean_box(0));
lean_closure_set(v___x_1110_, 2, lean_box(0));
lean_closure_set(v___x_1110_, 3, lean_box(0));
lean_closure_set(v___x_1110_, 4, v_inst_1102_);
lean_closure_set(v___x_1110_, 5, v_inst_1103_);
lean_closure_set(v___x_1110_, 6, v_inst_1104_);
lean_closure_set(v___x_1110_, 7, v_inst_1106_);
v___x_1111_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1111_, 0, v_toApplicative_1108_);
lean_ctor_set(v___x_1111_, 1, v___x_1109_);
lean_ctor_set(v___x_1111_, 2, v___x_1110_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadCacheT_instAlternative(lean_object* v_00_u03c9_1112_, lean_object* v_00_u03b1_1113_, lean_object* v_00_u03b2_1114_, lean_object* v_m_1115_, lean_object* v_inst_1116_, lean_object* v_inst_1117_, lean_object* v_inst_1118_, lean_object* v_inst_1119_, lean_object* v_inst_1120_){
_start:
{
lean_object* v___x_1121_; 
v___x_1121_ = l_Lean_MonadCacheT_instAlternative___redArg(v_inst_1116_, v_inst_1117_, v_inst_1118_, v_inst_1119_, v_inst_1120_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadHashMapCacheAdapter___redArg___lam__0(lean_object* v_inst_1122_, lean_object* v_f_1123_, lean_object* v___y_1124_){
_start:
{
lean_object* v_toApplicative_1125_; lean_object* v___x_1127_; uint8_t v_isShared_1128_; uint8_t v_isSharedCheck_1136_; 
v_toApplicative_1125_ = lean_ctor_get(v_inst_1122_, 0);
v_isSharedCheck_1136_ = !lean_is_exclusive(v_inst_1122_);
if (v_isSharedCheck_1136_ == 0)
{
lean_object* v_unused_1137_; 
v_unused_1137_ = lean_ctor_get(v_inst_1122_, 1);
lean_dec(v_unused_1137_);
v___x_1127_ = v_inst_1122_;
v_isShared_1128_ = v_isSharedCheck_1136_;
goto v_resetjp_1126_;
}
else
{
lean_inc(v_toApplicative_1125_);
lean_dec(v_inst_1122_);
v___x_1127_ = lean_box(0);
v_isShared_1128_ = v_isSharedCheck_1136_;
goto v_resetjp_1126_;
}
v_resetjp_1126_:
{
lean_object* v_toPure_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1133_; 
v_toPure_1129_ = lean_ctor_get(v_toApplicative_1125_, 1);
lean_inc(v_toPure_1129_);
lean_dec_ref(v_toApplicative_1125_);
v___x_1130_ = lean_box(0);
v___x_1131_ = lean_apply_1(v_f_1123_, v___y_1124_);
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 1, v___x_1131_);
lean_ctor_set(v___x_1127_, 0, v___x_1130_);
v___x_1133_ = v___x_1127_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v___x_1130_);
lean_ctor_set(v_reuseFailAlloc_1135_, 1, v___x_1131_);
v___x_1133_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
lean_object* v___x_1134_; 
v___x_1134_ = lean_apply_2(v_toPure_1129_, lean_box(0), v___x_1133_);
return v___x_1134_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadHashMapCacheAdapter___redArg(lean_object* v_inst_1138_){
_start:
{
lean_object* v___f_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; 
lean_inc_ref(v_inst_1138_);
v___f_1139_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadHashMapCacheAdapter___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1139_, 0, v_inst_1138_);
v___x_1140_ = lean_alloc_closure((void*)(l_StateT_get), 4, 3);
lean_closure_set(v___x_1140_, 0, lean_box(0));
lean_closure_set(v___x_1140_, 1, lean_box(0));
lean_closure_set(v___x_1140_, 2, v_inst_1138_);
v___x_1141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1141_, 0, v___x_1140_);
lean_ctor_set(v___x_1141_, 1, v___f_1139_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadHashMapCacheAdapter(lean_object* v_00_u03b1_1142_, lean_object* v_00_u03b2_1143_, lean_object* v_m_1144_, lean_object* v_inst_1145_, lean_object* v_inst_1146_, lean_object* v_inst_1147_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l_Lean_MonadStateCacheT_instMonadHashMapCacheAdapter___redArg(v_inst_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadHashMapCacheAdapter___boxed(lean_object* v_00_u03b1_1149_, lean_object* v_00_u03b2_1150_, lean_object* v_m_1151_, lean_object* v_inst_1152_, lean_object* v_inst_1153_, lean_object* v_inst_1154_){
_start:
{
lean_object* v_res_1155_; 
v_res_1155_ = l_Lean_MonadStateCacheT_instMonadHashMapCacheAdapter(v_00_u03b1_1149_, v_00_u03b2_1150_, v_m_1151_, v_inst_1152_, v_inst_1153_, v_inst_1154_);
lean_dec_ref(v_inst_1153_);
lean_dec_ref(v_inst_1152_);
return v_res_1155_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_run___redArg___lam__0(lean_object* v_x_1156_){
_start:
{
lean_object* v_fst_1157_; 
v_fst_1157_ = lean_ctor_get(v_x_1156_, 0);
lean_inc(v_fst_1157_);
return v_fst_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_run___redArg___lam__0___boxed(lean_object* v_x_1158_){
_start:
{
lean_object* v_res_1159_; 
v_res_1159_ = l_Lean_MonadStateCacheT_run___redArg___lam__0(v_x_1158_);
lean_dec_ref(v_x_1158_);
return v_res_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_run___redArg(lean_object* v_inst_1161_, lean_object* v_x_1162_){
_start:
{
lean_object* v_toApplicative_1163_; lean_object* v_toFunctor_1164_; lean_object* v_map_1165_; lean_object* v___f_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; 
v_toApplicative_1163_ = lean_ctor_get(v_inst_1161_, 0);
lean_inc_ref(v_toApplicative_1163_);
lean_dec_ref(v_inst_1161_);
v_toFunctor_1164_ = lean_ctor_get(v_toApplicative_1163_, 0);
lean_inc_ref(v_toFunctor_1164_);
lean_dec_ref(v_toApplicative_1163_);
v_map_1165_ = lean_ctor_get(v_toFunctor_1164_, 0);
lean_inc(v_map_1165_);
lean_dec_ref(v_toFunctor_1164_);
v___f_1166_ = ((lean_object*)(l_Lean_MonadStateCacheT_run___redArg___closed__0));
v___x_1167_ = lean_obj_once(&l_Lean_MonadCacheT_run___redArg___closed__1, &l_Lean_MonadCacheT_run___redArg___closed__1_once, _init_l_Lean_MonadCacheT_run___redArg___closed__1);
v___x_1168_ = lean_apply_1(v_x_1162_, v___x_1167_);
v___x_1169_ = lean_apply_4(v_map_1165_, lean_box(0), lean_box(0), v___f_1166_, v___x_1168_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_run(lean_object* v_00_u03b1_1170_, lean_object* v_00_u03b2_1171_, lean_object* v_m_1172_, lean_object* v_inst_1173_, lean_object* v_inst_1174_, lean_object* v_inst_1175_, lean_object* v_00_u03c3_1176_, lean_object* v_x_1177_){
_start:
{
lean_object* v_toApplicative_1178_; lean_object* v_toFunctor_1179_; lean_object* v_map_1180_; lean_object* v___f_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; 
v_toApplicative_1178_ = lean_ctor_get(v_inst_1175_, 0);
lean_inc_ref(v_toApplicative_1178_);
lean_dec_ref(v_inst_1175_);
v_toFunctor_1179_ = lean_ctor_get(v_toApplicative_1178_, 0);
lean_inc_ref(v_toFunctor_1179_);
lean_dec_ref(v_toApplicative_1178_);
v_map_1180_ = lean_ctor_get(v_toFunctor_1179_, 0);
lean_inc(v_map_1180_);
lean_dec_ref(v_toFunctor_1179_);
v___f_1181_ = ((lean_object*)(l_Lean_MonadStateCacheT_run___redArg___closed__0));
v___x_1182_ = lean_obj_once(&l_Lean_MonadCacheT_run___redArg___closed__1, &l_Lean_MonadCacheT_run___redArg___closed__1_once, _init_l_Lean_MonadCacheT_run___redArg___closed__1);
v___x_1183_ = lean_apply_1(v_x_1177_, v___x_1182_);
v___x_1184_ = lean_apply_4(v_map_1180_, lean_box(0), lean_box(0), v___f_1181_, v___x_1183_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_run___boxed(lean_object* v_00_u03b1_1185_, lean_object* v_00_u03b2_1186_, lean_object* v_m_1187_, lean_object* v_inst_1188_, lean_object* v_inst_1189_, lean_object* v_inst_1190_, lean_object* v_00_u03c3_1191_, lean_object* v_x_1192_){
_start:
{
lean_object* v_res_1193_; 
v_res_1193_ = l_Lean_MonadStateCacheT_run(v_00_u03b1_1185_, v_00_u03b2_1186_, v_m_1187_, v_inst_1188_, v_inst_1189_, v_inst_1190_, v_00_u03c3_1191_, v_x_1192_);
lean_dec_ref(v_inst_1189_);
lean_dec_ref(v_inst_1188_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__1___redArg___lam__0(lean_object* v_f_1194_, lean_object* v_toPure_1195_, lean_object* v_____x_1196_){
_start:
{
lean_object* v_fst_1197_; lean_object* v_snd_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1207_; 
v_fst_1197_ = lean_ctor_get(v_____x_1196_, 0);
v_snd_1198_ = lean_ctor_get(v_____x_1196_, 1);
v_isSharedCheck_1207_ = !lean_is_exclusive(v_____x_1196_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1200_ = v_____x_1196_;
v_isShared_1201_ = v_isSharedCheck_1207_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_snd_1198_);
lean_inc(v_fst_1197_);
lean_dec(v_____x_1196_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1207_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v___x_1202_; lean_object* v___x_1204_; 
v___x_1202_ = lean_apply_1(v_f_1194_, v_fst_1197_);
if (v_isShared_1201_ == 0)
{
lean_ctor_set(v___x_1200_, 0, v___x_1202_);
v___x_1204_ = v___x_1200_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v___x_1202_);
lean_ctor_set(v_reuseFailAlloc_1206_, 1, v_snd_1198_);
v___x_1204_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
lean_object* v___x_1205_; 
v___x_1205_ = lean_apply_2(v_toPure_1195_, lean_box(0), v___x_1204_);
return v___x_1205_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__1___redArg(lean_object* v_inst_1208_, lean_object* v_f_1209_, lean_object* v_x_1210_, lean_object* v_a_1211_){
_start:
{
lean_object* v_toApplicative_1212_; lean_object* v_toBind_1213_; lean_object* v_toPure_1214_; lean_object* v___x_1215_; lean_object* v___f_1216_; lean_object* v___x_1217_; 
v_toApplicative_1212_ = lean_ctor_get(v_inst_1208_, 0);
lean_inc_ref(v_toApplicative_1212_);
v_toBind_1213_ = lean_ctor_get(v_inst_1208_, 1);
lean_inc(v_toBind_1213_);
lean_dec_ref(v_inst_1208_);
v_toPure_1214_ = lean_ctor_get(v_toApplicative_1212_, 1);
lean_inc(v_toPure_1214_);
lean_dec_ref(v_toApplicative_1212_);
v___x_1215_ = lean_apply_1(v_x_1210_, v_a_1211_);
v___f_1216_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1216_, 0, v_f_1209_);
lean_closure_set(v___f_1216_, 1, v_toPure_1214_);
v___x_1217_ = lean_apply_4(v_toBind_1213_, lean_box(0), lean_box(0), v___x_1215_, v___f_1216_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__1(lean_object* v_00_u03b1_1218_, lean_object* v_00_u03b2_1219_, lean_object* v_m_1220_, lean_object* v_inst_1221_, lean_object* v_inst_1222_, lean_object* v_inst_1223_, lean_object* v_00_u03b1_1224_, lean_object* v_00_u03b2_1225_, lean_object* v_f_1226_, lean_object* v_x_1227_, lean_object* v_a_1228_){
_start:
{
lean_object* v_toApplicative_1229_; lean_object* v_toBind_1230_; lean_object* v_toPure_1231_; lean_object* v___x_1232_; lean_object* v___f_1233_; lean_object* v___x_1234_; 
v_toApplicative_1229_ = lean_ctor_get(v_inst_1223_, 0);
lean_inc_ref(v_toApplicative_1229_);
v_toBind_1230_ = lean_ctor_get(v_inst_1223_, 1);
lean_inc(v_toBind_1230_);
lean_dec_ref(v_inst_1223_);
v_toPure_1231_ = lean_ctor_get(v_toApplicative_1229_, 1);
lean_inc(v_toPure_1231_);
lean_dec_ref(v_toApplicative_1229_);
v___x_1232_ = lean_apply_1(v_x_1227_, v_a_1228_);
v___f_1233_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1233_, 0, v_f_1226_);
lean_closure_set(v___f_1233_, 1, v_toPure_1231_);
v___x_1234_ = lean_apply_4(v_toBind_1230_, lean_box(0), lean_box(0), v___x_1232_, v___f_1233_);
return v___x_1234_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__1___boxed(lean_object* v_00_u03b1_1235_, lean_object* v_00_u03b2_1236_, lean_object* v_m_1237_, lean_object* v_inst_1238_, lean_object* v_inst_1239_, lean_object* v_inst_1240_, lean_object* v_00_u03b1_1241_, lean_object* v_00_u03b2_1242_, lean_object* v_f_1243_, lean_object* v_x_1244_, lean_object* v_a_1245_){
_start:
{
lean_object* v_res_1246_; 
v_res_1246_ = l_Lean_MonadStateCacheT_instMonad___aux__1(v_00_u03b1_1235_, v_00_u03b2_1236_, v_m_1237_, v_inst_1238_, v_inst_1239_, v_inst_1240_, v_00_u03b1_1241_, v_00_u03b2_1242_, v_f_1243_, v_x_1244_, v_a_1245_);
lean_dec_ref(v_inst_1239_);
lean_dec_ref(v_inst_1238_);
return v_res_1246_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__3___redArg___lam__0(lean_object* v_a_1247_, lean_object* v_toPure_1248_, lean_object* v_____x_1249_){
_start:
{
lean_object* v_snd_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1258_; 
v_snd_1250_ = lean_ctor_get(v_____x_1249_, 1);
v_isSharedCheck_1258_ = !lean_is_exclusive(v_____x_1249_);
if (v_isSharedCheck_1258_ == 0)
{
lean_object* v_unused_1259_; 
v_unused_1259_ = lean_ctor_get(v_____x_1249_, 0);
lean_dec(v_unused_1259_);
v___x_1252_ = v_____x_1249_;
v_isShared_1253_ = v_isSharedCheck_1258_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_snd_1250_);
lean_dec(v_____x_1249_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1258_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1255_; 
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 0, v_a_1247_);
v___x_1255_ = v___x_1252_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v_a_1247_);
lean_ctor_set(v_reuseFailAlloc_1257_, 1, v_snd_1250_);
v___x_1255_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
lean_object* v___x_1256_; 
v___x_1256_ = lean_apply_2(v_toPure_1248_, lean_box(0), v___x_1255_);
return v___x_1256_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__3___redArg(lean_object* v_inst_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_){
_start:
{
lean_object* v_toApplicative_1264_; lean_object* v_toBind_1265_; lean_object* v_toPure_1266_; lean_object* v___x_1267_; lean_object* v___f_1268_; lean_object* v___x_1269_; 
v_toApplicative_1264_ = lean_ctor_get(v_inst_1260_, 0);
lean_inc_ref(v_toApplicative_1264_);
v_toBind_1265_ = lean_ctor_get(v_inst_1260_, 1);
lean_inc(v_toBind_1265_);
lean_dec_ref(v_inst_1260_);
v_toPure_1266_ = lean_ctor_get(v_toApplicative_1264_, 1);
lean_inc(v_toPure_1266_);
lean_dec_ref(v_toApplicative_1264_);
v___x_1267_ = lean_apply_1(v_a_1262_, v_a_1263_);
v___f_1268_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__3___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1268_, 0, v_a_1261_);
lean_closure_set(v___f_1268_, 1, v_toPure_1266_);
v___x_1269_ = lean_apply_4(v_toBind_1265_, lean_box(0), lean_box(0), v___x_1267_, v___f_1268_);
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__3(lean_object* v_00_u03b1_1270_, lean_object* v_00_u03b2_1271_, lean_object* v_m_1272_, lean_object* v_inst_1273_, lean_object* v_inst_1274_, lean_object* v_inst_1275_, lean_object* v_00_u03b1_1276_, lean_object* v_00_u03b2_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_){
_start:
{
lean_object* v_toApplicative_1281_; lean_object* v_toBind_1282_; lean_object* v_toPure_1283_; lean_object* v___x_1284_; lean_object* v___f_1285_; lean_object* v___x_1286_; 
v_toApplicative_1281_ = lean_ctor_get(v_inst_1275_, 0);
lean_inc_ref(v_toApplicative_1281_);
v_toBind_1282_ = lean_ctor_get(v_inst_1275_, 1);
lean_inc(v_toBind_1282_);
lean_dec_ref(v_inst_1275_);
v_toPure_1283_ = lean_ctor_get(v_toApplicative_1281_, 1);
lean_inc(v_toPure_1283_);
lean_dec_ref(v_toApplicative_1281_);
v___x_1284_ = lean_apply_1(v_a_1279_, v_a_1280_);
v___f_1285_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__3___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1285_, 0, v_a_1278_);
lean_closure_set(v___f_1285_, 1, v_toPure_1283_);
v___x_1286_ = lean_apply_4(v_toBind_1282_, lean_box(0), lean_box(0), v___x_1284_, v___f_1285_);
return v___x_1286_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__3___boxed(lean_object* v_00_u03b1_1287_, lean_object* v_00_u03b2_1288_, lean_object* v_m_1289_, lean_object* v_inst_1290_, lean_object* v_inst_1291_, lean_object* v_inst_1292_, lean_object* v_00_u03b1_1293_, lean_object* v_00_u03b2_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_){
_start:
{
lean_object* v_res_1298_; 
v_res_1298_ = l_Lean_MonadStateCacheT_instMonad___aux__3(v_00_u03b1_1287_, v_00_u03b2_1288_, v_m_1289_, v_inst_1290_, v_inst_1291_, v_inst_1292_, v_00_u03b1_1293_, v_00_u03b2_1294_, v_a_1295_, v_a_1296_, v_a_1297_);
lean_dec_ref(v_inst_1291_);
lean_dec_ref(v_inst_1290_);
return v_res_1298_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__5___redArg(lean_object* v_inst_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_){
_start:
{
lean_object* v_toApplicative_1302_; lean_object* v___x_1304_; uint8_t v_isShared_1305_; uint8_t v_isSharedCheck_1311_; 
v_toApplicative_1302_ = lean_ctor_get(v_inst_1299_, 0);
v_isSharedCheck_1311_ = !lean_is_exclusive(v_inst_1299_);
if (v_isSharedCheck_1311_ == 0)
{
lean_object* v_unused_1312_; 
v_unused_1312_ = lean_ctor_get(v_inst_1299_, 1);
lean_dec(v_unused_1312_);
v___x_1304_ = v_inst_1299_;
v_isShared_1305_ = v_isSharedCheck_1311_;
goto v_resetjp_1303_;
}
else
{
lean_inc(v_toApplicative_1302_);
lean_dec(v_inst_1299_);
v___x_1304_ = lean_box(0);
v_isShared_1305_ = v_isSharedCheck_1311_;
goto v_resetjp_1303_;
}
v_resetjp_1303_:
{
lean_object* v_toPure_1306_; lean_object* v___x_1308_; 
v_toPure_1306_ = lean_ctor_get(v_toApplicative_1302_, 1);
lean_inc(v_toPure_1306_);
lean_dec_ref(v_toApplicative_1302_);
if (v_isShared_1305_ == 0)
{
lean_ctor_set(v___x_1304_, 1, v_a_1301_);
lean_ctor_set(v___x_1304_, 0, v_a_1300_);
v___x_1308_ = v___x_1304_;
goto v_reusejp_1307_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v_a_1300_);
lean_ctor_set(v_reuseFailAlloc_1310_, 1, v_a_1301_);
v___x_1308_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1307_;
}
v_reusejp_1307_:
{
lean_object* v___x_1309_; 
v___x_1309_ = lean_apply_2(v_toPure_1306_, lean_box(0), v___x_1308_);
return v___x_1309_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__5(lean_object* v_00_u03b1_1313_, lean_object* v_00_u03b2_1314_, lean_object* v_m_1315_, lean_object* v_inst_1316_, lean_object* v_inst_1317_, lean_object* v_inst_1318_, lean_object* v_00_u03b1_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_){
_start:
{
lean_object* v_toApplicative_1322_; lean_object* v___x_1324_; uint8_t v_isShared_1325_; uint8_t v_isSharedCheck_1331_; 
v_toApplicative_1322_ = lean_ctor_get(v_inst_1318_, 0);
v_isSharedCheck_1331_ = !lean_is_exclusive(v_inst_1318_);
if (v_isSharedCheck_1331_ == 0)
{
lean_object* v_unused_1332_; 
v_unused_1332_ = lean_ctor_get(v_inst_1318_, 1);
lean_dec(v_unused_1332_);
v___x_1324_ = v_inst_1318_;
v_isShared_1325_ = v_isSharedCheck_1331_;
goto v_resetjp_1323_;
}
else
{
lean_inc(v_toApplicative_1322_);
lean_dec(v_inst_1318_);
v___x_1324_ = lean_box(0);
v_isShared_1325_ = v_isSharedCheck_1331_;
goto v_resetjp_1323_;
}
v_resetjp_1323_:
{
lean_object* v_toPure_1326_; lean_object* v___x_1328_; 
v_toPure_1326_ = lean_ctor_get(v_toApplicative_1322_, 1);
lean_inc(v_toPure_1326_);
lean_dec_ref(v_toApplicative_1322_);
if (v_isShared_1325_ == 0)
{
lean_ctor_set(v___x_1324_, 1, v_a_1321_);
lean_ctor_set(v___x_1324_, 0, v_a_1320_);
v___x_1328_ = v___x_1324_;
goto v_reusejp_1327_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v_a_1320_);
lean_ctor_set(v_reuseFailAlloc_1330_, 1, v_a_1321_);
v___x_1328_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1327_;
}
v_reusejp_1327_:
{
lean_object* v___x_1329_; 
v___x_1329_ = lean_apply_2(v_toPure_1326_, lean_box(0), v___x_1328_);
return v___x_1329_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__5___boxed(lean_object* v_00_u03b1_1333_, lean_object* v_00_u03b2_1334_, lean_object* v_m_1335_, lean_object* v_inst_1336_, lean_object* v_inst_1337_, lean_object* v_inst_1338_, lean_object* v_00_u03b1_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_){
_start:
{
lean_object* v_res_1342_; 
v_res_1342_ = l_Lean_MonadStateCacheT_instMonad___aux__5(v_00_u03b1_1333_, v_00_u03b2_1334_, v_m_1335_, v_inst_1336_, v_inst_1337_, v_inst_1338_, v_00_u03b1_1339_, v_a_1340_, v_a_1341_);
lean_dec_ref(v_inst_1337_);
lean_dec_ref(v_inst_1336_);
return v_res_1342_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__7___redArg___lam__0(lean_object* v_fst_1343_, lean_object* v_toPure_1344_, lean_object* v_____x_1345_){
_start:
{
lean_object* v_fst_1346_; lean_object* v_snd_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1356_; 
v_fst_1346_ = lean_ctor_get(v_____x_1345_, 0);
v_snd_1347_ = lean_ctor_get(v_____x_1345_, 1);
v_isSharedCheck_1356_ = !lean_is_exclusive(v_____x_1345_);
if (v_isSharedCheck_1356_ == 0)
{
v___x_1349_ = v_____x_1345_;
v_isShared_1350_ = v_isSharedCheck_1356_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_snd_1347_);
lean_inc(v_fst_1346_);
lean_dec(v_____x_1345_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1356_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1351_; lean_object* v___x_1353_; 
v___x_1351_ = lean_apply_1(v_fst_1343_, v_fst_1346_);
if (v_isShared_1350_ == 0)
{
lean_ctor_set(v___x_1349_, 0, v___x_1351_);
v___x_1353_ = v___x_1349_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v___x_1351_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v_snd_1347_);
v___x_1353_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
lean_object* v___x_1354_; 
v___x_1354_ = lean_apply_2(v_toPure_1344_, lean_box(0), v___x_1353_);
return v___x_1354_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__7___redArg___lam__1(lean_object* v_toApplicative_1357_, lean_object* v_x_1358_, lean_object* v_toBind_1359_, lean_object* v_____x_1360_){
_start:
{
lean_object* v_fst_1361_; lean_object* v_snd_1362_; lean_object* v_toPure_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___f_1366_; lean_object* v___x_1367_; 
v_fst_1361_ = lean_ctor_get(v_____x_1360_, 0);
lean_inc(v_fst_1361_);
v_snd_1362_ = lean_ctor_get(v_____x_1360_, 1);
lean_inc(v_snd_1362_);
lean_dec_ref(v_____x_1360_);
v_toPure_1363_ = lean_ctor_get(v_toApplicative_1357_, 1);
lean_inc(v_toPure_1363_);
lean_dec_ref(v_toApplicative_1357_);
v___x_1364_ = lean_box(0);
v___x_1365_ = lean_apply_2(v_x_1358_, v___x_1364_, v_snd_1362_);
v___f_1366_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__7___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1366_, 0, v_fst_1361_);
lean_closure_set(v___f_1366_, 1, v_toPure_1363_);
v___x_1367_ = lean_apply_4(v_toBind_1359_, lean_box(0), lean_box(0), v___x_1365_, v___f_1366_);
return v___x_1367_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__7___redArg(lean_object* v_inst_1368_, lean_object* v_f_1369_, lean_object* v_x_1370_, lean_object* v_a_1371_){
_start:
{
lean_object* v_toApplicative_1372_; lean_object* v_toBind_1373_; lean_object* v___f_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; 
v_toApplicative_1372_ = lean_ctor_get(v_inst_1368_, 0);
lean_inc_ref(v_toApplicative_1372_);
v_toBind_1373_ = lean_ctor_get(v_inst_1368_, 1);
lean_inc_n(v_toBind_1373_, 2);
lean_dec_ref(v_inst_1368_);
v___f_1374_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__7___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1374_, 0, v_toApplicative_1372_);
lean_closure_set(v___f_1374_, 1, v_x_1370_);
lean_closure_set(v___f_1374_, 2, v_toBind_1373_);
v___x_1375_ = lean_apply_1(v_f_1369_, v_a_1371_);
v___x_1376_ = lean_apply_4(v_toBind_1373_, lean_box(0), lean_box(0), v___x_1375_, v___f_1374_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__7(lean_object* v_00_u03b1_1377_, lean_object* v_00_u03b2_1378_, lean_object* v_m_1379_, lean_object* v_inst_1380_, lean_object* v_inst_1381_, lean_object* v_inst_1382_, lean_object* v_00_u03b1_1383_, lean_object* v_00_u03b2_1384_, lean_object* v_f_1385_, lean_object* v_x_1386_, lean_object* v_a_1387_){
_start:
{
lean_object* v_toApplicative_1388_; lean_object* v_toBind_1389_; lean_object* v___f_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v_toApplicative_1388_ = lean_ctor_get(v_inst_1382_, 0);
lean_inc_ref(v_toApplicative_1388_);
v_toBind_1389_ = lean_ctor_get(v_inst_1382_, 1);
lean_inc_n(v_toBind_1389_, 2);
lean_dec_ref(v_inst_1382_);
v___f_1390_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__7___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1390_, 0, v_toApplicative_1388_);
lean_closure_set(v___f_1390_, 1, v_x_1386_);
lean_closure_set(v___f_1390_, 2, v_toBind_1389_);
v___x_1391_ = lean_apply_1(v_f_1385_, v_a_1387_);
v___x_1392_ = lean_apply_4(v_toBind_1389_, lean_box(0), lean_box(0), v___x_1391_, v___f_1390_);
return v___x_1392_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__7___boxed(lean_object* v_00_u03b1_1393_, lean_object* v_00_u03b2_1394_, lean_object* v_m_1395_, lean_object* v_inst_1396_, lean_object* v_inst_1397_, lean_object* v_inst_1398_, lean_object* v_00_u03b1_1399_, lean_object* v_00_u03b2_1400_, lean_object* v_f_1401_, lean_object* v_x_1402_, lean_object* v_a_1403_){
_start:
{
lean_object* v_res_1404_; 
v_res_1404_ = l_Lean_MonadStateCacheT_instMonad___aux__7(v_00_u03b1_1393_, v_00_u03b2_1394_, v_m_1395_, v_inst_1396_, v_inst_1397_, v_inst_1398_, v_00_u03b1_1399_, v_00_u03b2_1400_, v_f_1401_, v_x_1402_, v_a_1403_);
lean_dec_ref(v_inst_1397_);
lean_dec_ref(v_inst_1396_);
return v_res_1404_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__9___redArg___lam__0(lean_object* v_toApplicative_1405_, lean_object* v_fst_1406_, lean_object* v_____x_1407_){
_start:
{
lean_object* v_snd_1408_; lean_object* v___x_1410_; uint8_t v_isShared_1411_; uint8_t v_isSharedCheck_1417_; 
v_snd_1408_ = lean_ctor_get(v_____x_1407_, 1);
v_isSharedCheck_1417_ = !lean_is_exclusive(v_____x_1407_);
if (v_isSharedCheck_1417_ == 0)
{
lean_object* v_unused_1418_; 
v_unused_1418_ = lean_ctor_get(v_____x_1407_, 0);
lean_dec(v_unused_1418_);
v___x_1410_ = v_____x_1407_;
v_isShared_1411_ = v_isSharedCheck_1417_;
goto v_resetjp_1409_;
}
else
{
lean_inc(v_snd_1408_);
lean_dec(v_____x_1407_);
v___x_1410_ = lean_box(0);
v_isShared_1411_ = v_isSharedCheck_1417_;
goto v_resetjp_1409_;
}
v_resetjp_1409_:
{
lean_object* v_toPure_1412_; lean_object* v___x_1414_; 
v_toPure_1412_ = lean_ctor_get(v_toApplicative_1405_, 1);
lean_inc(v_toPure_1412_);
lean_dec_ref(v_toApplicative_1405_);
if (v_isShared_1411_ == 0)
{
lean_ctor_set(v___x_1410_, 0, v_fst_1406_);
v___x_1414_ = v___x_1410_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v_fst_1406_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v_snd_1408_);
v___x_1414_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
lean_object* v___x_1415_; 
v___x_1415_ = lean_apply_2(v_toPure_1412_, lean_box(0), v___x_1414_);
return v___x_1415_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__9___redArg___lam__1(lean_object* v_toApplicative_1419_, lean_object* v_y_1420_, lean_object* v_toBind_1421_, lean_object* v_____x_1422_){
_start:
{
lean_object* v_fst_1423_; lean_object* v_snd_1424_; lean_object* v___f_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
v_fst_1423_ = lean_ctor_get(v_____x_1422_, 0);
lean_inc(v_fst_1423_);
v_snd_1424_ = lean_ctor_get(v_____x_1422_, 1);
lean_inc(v_snd_1424_);
lean_dec_ref(v_____x_1422_);
v___f_1425_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__9___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1425_, 0, v_toApplicative_1419_);
lean_closure_set(v___f_1425_, 1, v_fst_1423_);
v___x_1426_ = lean_box(0);
v___x_1427_ = lean_apply_2(v_y_1420_, v___x_1426_, v_snd_1424_);
v___x_1428_ = lean_apply_4(v_toBind_1421_, lean_box(0), lean_box(0), v___x_1427_, v___f_1425_);
return v___x_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__9___redArg(lean_object* v_inst_1429_, lean_object* v_x_1430_, lean_object* v_y_1431_, lean_object* v_a_1432_){
_start:
{
lean_object* v_toApplicative_1433_; lean_object* v_toBind_1434_; lean_object* v___f_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; 
v_toApplicative_1433_ = lean_ctor_get(v_inst_1429_, 0);
lean_inc_ref(v_toApplicative_1433_);
v_toBind_1434_ = lean_ctor_get(v_inst_1429_, 1);
lean_inc_n(v_toBind_1434_, 2);
lean_dec_ref(v_inst_1429_);
v___f_1435_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__9___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1435_, 0, v_toApplicative_1433_);
lean_closure_set(v___f_1435_, 1, v_y_1431_);
lean_closure_set(v___f_1435_, 2, v_toBind_1434_);
v___x_1436_ = lean_apply_1(v_x_1430_, v_a_1432_);
v___x_1437_ = lean_apply_4(v_toBind_1434_, lean_box(0), lean_box(0), v___x_1436_, v___f_1435_);
return v___x_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__9(lean_object* v_00_u03b1_1438_, lean_object* v_00_u03b2_1439_, lean_object* v_m_1440_, lean_object* v_inst_1441_, lean_object* v_inst_1442_, lean_object* v_inst_1443_, lean_object* v_00_u03b1_1444_, lean_object* v_00_u03b2_1445_, lean_object* v_x_1446_, lean_object* v_y_1447_, lean_object* v_a_1448_){
_start:
{
lean_object* v_toApplicative_1449_; lean_object* v_toBind_1450_; lean_object* v___f_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; 
v_toApplicative_1449_ = lean_ctor_get(v_inst_1443_, 0);
lean_inc_ref(v_toApplicative_1449_);
v_toBind_1450_ = lean_ctor_get(v_inst_1443_, 1);
lean_inc_n(v_toBind_1450_, 2);
lean_dec_ref(v_inst_1443_);
v___f_1451_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__9___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1451_, 0, v_toApplicative_1449_);
lean_closure_set(v___f_1451_, 1, v_y_1447_);
lean_closure_set(v___f_1451_, 2, v_toBind_1450_);
v___x_1452_ = lean_apply_1(v_x_1446_, v_a_1448_);
v___x_1453_ = lean_apply_4(v_toBind_1450_, lean_box(0), lean_box(0), v___x_1452_, v___f_1451_);
return v___x_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__9___boxed(lean_object* v_00_u03b1_1454_, lean_object* v_00_u03b2_1455_, lean_object* v_m_1456_, lean_object* v_inst_1457_, lean_object* v_inst_1458_, lean_object* v_inst_1459_, lean_object* v_00_u03b1_1460_, lean_object* v_00_u03b2_1461_, lean_object* v_x_1462_, lean_object* v_y_1463_, lean_object* v_a_1464_){
_start:
{
lean_object* v_res_1465_; 
v_res_1465_ = l_Lean_MonadStateCacheT_instMonad___aux__9(v_00_u03b1_1454_, v_00_u03b2_1455_, v_m_1456_, v_inst_1457_, v_inst_1458_, v_inst_1459_, v_00_u03b1_1460_, v_00_u03b2_1461_, v_x_1462_, v_y_1463_, v_a_1464_);
lean_dec_ref(v_inst_1458_);
lean_dec_ref(v_inst_1457_);
return v_res_1465_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__11___redArg___lam__0(lean_object* v_y_1466_, lean_object* v_____x_1467_){
_start:
{
lean_object* v_snd_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; 
v_snd_1468_ = lean_ctor_get(v_____x_1467_, 1);
lean_inc(v_snd_1468_);
lean_dec_ref(v_____x_1467_);
v___x_1469_ = lean_box(0);
v___x_1470_ = lean_apply_2(v_y_1466_, v___x_1469_, v_snd_1468_);
return v___x_1470_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__11___redArg(lean_object* v_inst_1471_, lean_object* v_x_1472_, lean_object* v_y_1473_, lean_object* v_a_1474_){
_start:
{
lean_object* v_toBind_1475_; lean_object* v___f_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
v_toBind_1475_ = lean_ctor_get(v_inst_1471_, 1);
lean_inc(v_toBind_1475_);
lean_dec_ref(v_inst_1471_);
v___f_1476_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__11___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1476_, 0, v_y_1473_);
v___x_1477_ = lean_apply_1(v_x_1472_, v_a_1474_);
v___x_1478_ = lean_apply_4(v_toBind_1475_, lean_box(0), lean_box(0), v___x_1477_, v___f_1476_);
return v___x_1478_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__11(lean_object* v_00_u03b1_1479_, lean_object* v_00_u03b2_1480_, lean_object* v_m_1481_, lean_object* v_inst_1482_, lean_object* v_inst_1483_, lean_object* v_inst_1484_, lean_object* v_00_u03b1_1485_, lean_object* v_00_u03b2_1486_, lean_object* v_x_1487_, lean_object* v_y_1488_, lean_object* v_a_1489_){
_start:
{
lean_object* v_toBind_1490_; lean_object* v___f_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; 
v_toBind_1490_ = lean_ctor_get(v_inst_1484_, 1);
lean_inc(v_toBind_1490_);
lean_dec_ref(v_inst_1484_);
v___f_1491_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__11___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1491_, 0, v_y_1488_);
v___x_1492_ = lean_apply_1(v_x_1487_, v_a_1489_);
v___x_1493_ = lean_apply_4(v_toBind_1490_, lean_box(0), lean_box(0), v___x_1492_, v___f_1491_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__11___boxed(lean_object* v_00_u03b1_1494_, lean_object* v_00_u03b2_1495_, lean_object* v_m_1496_, lean_object* v_inst_1497_, lean_object* v_inst_1498_, lean_object* v_inst_1499_, lean_object* v_00_u03b1_1500_, lean_object* v_00_u03b2_1501_, lean_object* v_x_1502_, lean_object* v_y_1503_, lean_object* v_a_1504_){
_start:
{
lean_object* v_res_1505_; 
v_res_1505_ = l_Lean_MonadStateCacheT_instMonad___aux__11(v_00_u03b1_1494_, v_00_u03b2_1495_, v_m_1496_, v_inst_1497_, v_inst_1498_, v_inst_1499_, v_00_u03b1_1500_, v_00_u03b2_1501_, v_x_1502_, v_y_1503_, v_a_1504_);
lean_dec_ref(v_inst_1498_);
lean_dec_ref(v_inst_1497_);
return v_res_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__13___redArg___lam__0(lean_object* v_f_1506_, lean_object* v_____x_1507_){
_start:
{
lean_object* v_fst_1508_; lean_object* v_snd_1509_; lean_object* v___x_1510_; 
v_fst_1508_ = lean_ctor_get(v_____x_1507_, 0);
lean_inc(v_fst_1508_);
v_snd_1509_ = lean_ctor_get(v_____x_1507_, 1);
lean_inc(v_snd_1509_);
lean_dec_ref(v_____x_1507_);
v___x_1510_ = lean_apply_2(v_f_1506_, v_fst_1508_, v_snd_1509_);
return v___x_1510_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__13___redArg(lean_object* v_inst_1511_, lean_object* v_x_1512_, lean_object* v_f_1513_, lean_object* v_a_1514_){
_start:
{
lean_object* v_toBind_1515_; lean_object* v___f_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; 
v_toBind_1515_ = lean_ctor_get(v_inst_1511_, 1);
lean_inc(v_toBind_1515_);
lean_dec_ref(v_inst_1511_);
v___f_1516_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__13___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1516_, 0, v_f_1513_);
v___x_1517_ = lean_apply_1(v_x_1512_, v_a_1514_);
v___x_1518_ = lean_apply_4(v_toBind_1515_, lean_box(0), lean_box(0), v___x_1517_, v___f_1516_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__13(lean_object* v_00_u03b1_1519_, lean_object* v_00_u03b2_1520_, lean_object* v_m_1521_, lean_object* v_inst_1522_, lean_object* v_inst_1523_, lean_object* v_inst_1524_, lean_object* v_00_u03b1_1525_, lean_object* v_00_u03b2_1526_, lean_object* v_x_1527_, lean_object* v_f_1528_, lean_object* v_a_1529_){
_start:
{
lean_object* v_toBind_1530_; lean_object* v___f_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
v_toBind_1530_ = lean_ctor_get(v_inst_1524_, 1);
lean_inc(v_toBind_1530_);
lean_dec_ref(v_inst_1524_);
v___f_1531_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__13___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1531_, 0, v_f_1528_);
v___x_1532_ = lean_apply_1(v_x_1527_, v_a_1529_);
v___x_1533_ = lean_apply_4(v_toBind_1530_, lean_box(0), lean_box(0), v___x_1532_, v___f_1531_);
return v___x_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___aux__13___boxed(lean_object* v_00_u03b1_1534_, lean_object* v_00_u03b2_1535_, lean_object* v_m_1536_, lean_object* v_inst_1537_, lean_object* v_inst_1538_, lean_object* v_inst_1539_, lean_object* v_00_u03b1_1540_, lean_object* v_00_u03b2_1541_, lean_object* v_x_1542_, lean_object* v_f_1543_, lean_object* v_a_1544_){
_start:
{
lean_object* v_res_1545_; 
v_res_1545_ = l_Lean_MonadStateCacheT_instMonad___aux__13(v_00_u03b1_1534_, v_00_u03b2_1535_, v_m_1536_, v_inst_1537_, v_inst_1538_, v_inst_1539_, v_00_u03b1_1540_, v_00_u03b2_1541_, v_x_1542_, v_f_1543_, v_a_1544_);
lean_dec_ref(v_inst_1538_);
lean_dec_ref(v_inst_1537_);
return v_res_1545_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad___redArg(lean_object* v_inst_1546_, lean_object* v_inst_1547_, lean_object* v_inst_1548_){
_start:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; 
lean_inc_ref_n(v_inst_1548_, 6);
lean_inc_ref_n(v_inst_1547_, 6);
lean_inc_ref_n(v_inst_1546_, 6);
v___x_1549_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__1___boxed), 11, 6);
lean_closure_set(v___x_1549_, 0, lean_box(0));
lean_closure_set(v___x_1549_, 1, lean_box(0));
lean_closure_set(v___x_1549_, 2, lean_box(0));
lean_closure_set(v___x_1549_, 3, v_inst_1546_);
lean_closure_set(v___x_1549_, 4, v_inst_1547_);
lean_closure_set(v___x_1549_, 5, v_inst_1548_);
v___x_1550_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__3___boxed), 11, 6);
lean_closure_set(v___x_1550_, 0, lean_box(0));
lean_closure_set(v___x_1550_, 1, lean_box(0));
lean_closure_set(v___x_1550_, 2, lean_box(0));
lean_closure_set(v___x_1550_, 3, v_inst_1546_);
lean_closure_set(v___x_1550_, 4, v_inst_1547_);
lean_closure_set(v___x_1550_, 5, v_inst_1548_);
v___x_1551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1549_);
lean_ctor_set(v___x_1551_, 1, v___x_1550_);
v___x_1552_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__5___boxed), 9, 6);
lean_closure_set(v___x_1552_, 0, lean_box(0));
lean_closure_set(v___x_1552_, 1, lean_box(0));
lean_closure_set(v___x_1552_, 2, lean_box(0));
lean_closure_set(v___x_1552_, 3, v_inst_1546_);
lean_closure_set(v___x_1552_, 4, v_inst_1547_);
lean_closure_set(v___x_1552_, 5, v_inst_1548_);
v___x_1553_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__7___boxed), 11, 6);
lean_closure_set(v___x_1553_, 0, lean_box(0));
lean_closure_set(v___x_1553_, 1, lean_box(0));
lean_closure_set(v___x_1553_, 2, lean_box(0));
lean_closure_set(v___x_1553_, 3, v_inst_1546_);
lean_closure_set(v___x_1553_, 4, v_inst_1547_);
lean_closure_set(v___x_1553_, 5, v_inst_1548_);
v___x_1554_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__9___boxed), 11, 6);
lean_closure_set(v___x_1554_, 0, lean_box(0));
lean_closure_set(v___x_1554_, 1, lean_box(0));
lean_closure_set(v___x_1554_, 2, lean_box(0));
lean_closure_set(v___x_1554_, 3, v_inst_1546_);
lean_closure_set(v___x_1554_, 4, v_inst_1547_);
lean_closure_set(v___x_1554_, 5, v_inst_1548_);
v___x_1555_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__11___boxed), 11, 6);
lean_closure_set(v___x_1555_, 0, lean_box(0));
lean_closure_set(v___x_1555_, 1, lean_box(0));
lean_closure_set(v___x_1555_, 2, lean_box(0));
lean_closure_set(v___x_1555_, 3, v_inst_1546_);
lean_closure_set(v___x_1555_, 4, v_inst_1547_);
lean_closure_set(v___x_1555_, 5, v_inst_1548_);
v___x_1556_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1551_);
lean_ctor_set(v___x_1556_, 1, v___x_1552_);
lean_ctor_set(v___x_1556_, 2, v___x_1553_);
lean_ctor_set(v___x_1556_, 3, v___x_1554_);
lean_ctor_set(v___x_1556_, 4, v___x_1555_);
v___x_1557_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonad___aux__13___boxed), 11, 6);
lean_closure_set(v___x_1557_, 0, lean_box(0));
lean_closure_set(v___x_1557_, 1, lean_box(0));
lean_closure_set(v___x_1557_, 2, lean_box(0));
lean_closure_set(v___x_1557_, 3, v_inst_1546_);
lean_closure_set(v___x_1557_, 4, v_inst_1547_);
lean_closure_set(v___x_1557_, 5, v_inst_1548_);
v___x_1558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1558_, 0, v___x_1556_);
lean_ctor_set(v___x_1558_, 1, v___x_1557_);
return v___x_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonad(lean_object* v_00_u03b1_1559_, lean_object* v_00_u03b2_1560_, lean_object* v_m_1561_, lean_object* v_inst_1562_, lean_object* v_inst_1563_, lean_object* v_inst_1564_){
_start:
{
lean_object* v___x_1565_; 
v___x_1565_ = l_Lean_MonadStateCacheT_instMonad___redArg(v_inst_1562_, v_inst_1563_, v_inst_1564_);
return v___x_1565_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadLift___aux__1___redArg___lam__0(lean_object* v_a_1566_, lean_object* v_toPure_1567_, lean_object* v_a_1568_){
_start:
{
lean_object* v___x_1569_; lean_object* v___x_1570_; 
v___x_1569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1569_, 0, v_a_1568_);
lean_ctor_set(v___x_1569_, 1, v_a_1566_);
v___x_1570_ = lean_apply_2(v_toPure_1567_, lean_box(0), v___x_1569_);
return v___x_1570_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadLift___aux__1___redArg(lean_object* v_inst_1571_, lean_object* v_t_1572_, lean_object* v_a_1573_){
_start:
{
lean_object* v_toApplicative_1574_; lean_object* v_toBind_1575_; lean_object* v_toPure_1576_; lean_object* v___f_1577_; lean_object* v___x_1578_; 
v_toApplicative_1574_ = lean_ctor_get(v_inst_1571_, 0);
lean_inc_ref(v_toApplicative_1574_);
v_toBind_1575_ = lean_ctor_get(v_inst_1571_, 1);
lean_inc(v_toBind_1575_);
lean_dec_ref(v_inst_1571_);
v_toPure_1576_ = lean_ctor_get(v_toApplicative_1574_, 1);
lean_inc(v_toPure_1576_);
lean_dec_ref(v_toApplicative_1574_);
v___f_1577_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadLift___aux__1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1577_, 0, v_a_1573_);
lean_closure_set(v___f_1577_, 1, v_toPure_1576_);
v___x_1578_ = lean_apply_4(v_toBind_1575_, lean_box(0), lean_box(0), v_t_1572_, v___f_1577_);
return v___x_1578_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadLift___aux__1(lean_object* v_00_u03b1_1579_, lean_object* v_00_u03b2_1580_, lean_object* v_m_1581_, lean_object* v_inst_1582_, lean_object* v_inst_1583_, lean_object* v_inst_1584_, lean_object* v_00_u03b1_1585_, lean_object* v_t_1586_, lean_object* v_a_1587_){
_start:
{
lean_object* v_toApplicative_1588_; lean_object* v_toBind_1589_; lean_object* v_toPure_1590_; lean_object* v___f_1591_; lean_object* v___x_1592_; 
v_toApplicative_1588_ = lean_ctor_get(v_inst_1584_, 0);
lean_inc_ref(v_toApplicative_1588_);
v_toBind_1589_ = lean_ctor_get(v_inst_1584_, 1);
lean_inc(v_toBind_1589_);
lean_dec_ref(v_inst_1584_);
v_toPure_1590_ = lean_ctor_get(v_toApplicative_1588_, 1);
lean_inc(v_toPure_1590_);
lean_dec_ref(v_toApplicative_1588_);
v___f_1591_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadLift___aux__1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1591_, 0, v_a_1587_);
lean_closure_set(v___f_1591_, 1, v_toPure_1590_);
v___x_1592_ = lean_apply_4(v_toBind_1589_, lean_box(0), lean_box(0), v_t_1586_, v___f_1591_);
return v___x_1592_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadLift___aux__1___boxed(lean_object* v_00_u03b1_1593_, lean_object* v_00_u03b2_1594_, lean_object* v_m_1595_, lean_object* v_inst_1596_, lean_object* v_inst_1597_, lean_object* v_inst_1598_, lean_object* v_00_u03b1_1599_, lean_object* v_t_1600_, lean_object* v_a_1601_){
_start:
{
lean_object* v_res_1602_; 
v_res_1602_ = l_Lean_MonadStateCacheT_instMonadLift___aux__1(v_00_u03b1_1593_, v_00_u03b2_1594_, v_m_1595_, v_inst_1596_, v_inst_1597_, v_inst_1598_, v_00_u03b1_1599_, v_t_1600_, v_a_1601_);
lean_dec_ref(v_inst_1597_);
lean_dec_ref(v_inst_1596_);
return v_res_1602_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadLift___redArg(lean_object* v_inst_1603_, lean_object* v_inst_1604_, lean_object* v_inst_1605_){
_start:
{
lean_object* v___x_1606_; 
v___x_1606_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadLift___aux__1___boxed), 9, 6);
lean_closure_set(v___x_1606_, 0, lean_box(0));
lean_closure_set(v___x_1606_, 1, lean_box(0));
lean_closure_set(v___x_1606_, 2, lean_box(0));
lean_closure_set(v___x_1606_, 3, v_inst_1603_);
lean_closure_set(v___x_1606_, 4, v_inst_1604_);
lean_closure_set(v___x_1606_, 5, v_inst_1605_);
return v___x_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadLift(lean_object* v_00_u03b1_1607_, lean_object* v_00_u03b2_1608_, lean_object* v_m_1609_, lean_object* v_inst_1610_, lean_object* v_inst_1611_, lean_object* v_inst_1612_){
_start:
{
lean_object* v___x_1613_; 
v___x_1613_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadLift___aux__1___boxed), 9, 6);
lean_closure_set(v___x_1613_, 0, lean_box(0));
lean_closure_set(v___x_1613_, 1, lean_box(0));
lean_closure_set(v___x_1613_, 2, lean_box(0));
lean_closure_set(v___x_1613_, 3, v_inst_1610_);
lean_closure_set(v___x_1613_, 4, v_inst_1611_);
lean_closure_set(v___x_1613_, 5, v_inst_1612_);
return v___x_1613_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__1___redArg(lean_object* v_inst_1614_, lean_object* v_inst_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_){
_start:
{
lean_object* v_toApplicative_1618_; lean_object* v_throw_1619_; lean_object* v_toBind_1620_; lean_object* v_toPure_1621_; lean_object* v___x_1622_; lean_object* v___f_1623_; lean_object* v___x_1624_; 
v_toApplicative_1618_ = lean_ctor_get(v_inst_1614_, 0);
lean_inc_ref(v_toApplicative_1618_);
v_throw_1619_ = lean_ctor_get(v_inst_1615_, 0);
lean_inc(v_throw_1619_);
lean_dec_ref(v_inst_1615_);
v_toBind_1620_ = lean_ctor_get(v_inst_1614_, 1);
lean_inc(v_toBind_1620_);
lean_dec_ref(v_inst_1614_);
v_toPure_1621_ = lean_ctor_get(v_toApplicative_1618_, 1);
lean_inc(v_toPure_1621_);
lean_dec_ref(v_toApplicative_1618_);
v___x_1622_ = lean_apply_2(v_throw_1619_, lean_box(0), v_a_1616_);
v___f_1623_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadLift___aux__1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1623_, 0, v_a_1617_);
lean_closure_set(v___f_1623_, 1, v_toPure_1621_);
v___x_1624_ = lean_apply_4(v_toBind_1620_, lean_box(0), lean_box(0), v___x_1622_, v___f_1623_);
return v___x_1624_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__1(lean_object* v_00_u03b1_1625_, lean_object* v_00_u03b2_1626_, lean_object* v_m_1627_, lean_object* v_inst_1628_, lean_object* v_inst_1629_, lean_object* v_inst_1630_, lean_object* v_00_u03b5_1631_, lean_object* v_inst_1632_, lean_object* v_00_u03b1_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_){
_start:
{
lean_object* v_toApplicative_1636_; lean_object* v_throw_1637_; lean_object* v_toBind_1638_; lean_object* v_toPure_1639_; lean_object* v___x_1640_; lean_object* v___f_1641_; lean_object* v___x_1642_; 
v_toApplicative_1636_ = lean_ctor_get(v_inst_1630_, 0);
lean_inc_ref(v_toApplicative_1636_);
v_throw_1637_ = lean_ctor_get(v_inst_1632_, 0);
lean_inc(v_throw_1637_);
lean_dec_ref(v_inst_1632_);
v_toBind_1638_ = lean_ctor_get(v_inst_1630_, 1);
lean_inc(v_toBind_1638_);
lean_dec_ref(v_inst_1630_);
v_toPure_1639_ = lean_ctor_get(v_toApplicative_1636_, 1);
lean_inc(v_toPure_1639_);
lean_dec_ref(v_toApplicative_1636_);
v___x_1640_ = lean_apply_2(v_throw_1637_, lean_box(0), v_a_1634_);
v___f_1641_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadLift___aux__1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1641_, 0, v_a_1635_);
lean_closure_set(v___f_1641_, 1, v_toPure_1639_);
v___x_1642_ = lean_apply_4(v_toBind_1638_, lean_box(0), lean_box(0), v___x_1640_, v___f_1641_);
return v___x_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__1___boxed(lean_object* v_00_u03b1_1643_, lean_object* v_00_u03b2_1644_, lean_object* v_m_1645_, lean_object* v_inst_1646_, lean_object* v_inst_1647_, lean_object* v_inst_1648_, lean_object* v_00_u03b5_1649_, lean_object* v_inst_1650_, lean_object* v_00_u03b1_1651_, lean_object* v_a_1652_, lean_object* v_a_1653_){
_start:
{
lean_object* v_res_1654_; 
v_res_1654_ = l_Lean_MonadStateCacheT_instMonadExceptOf___aux__1(v_00_u03b1_1643_, v_00_u03b2_1644_, v_m_1645_, v_inst_1646_, v_inst_1647_, v_inst_1648_, v_00_u03b5_1649_, v_inst_1650_, v_00_u03b1_1651_, v_a_1652_, v_a_1653_);
lean_dec_ref(v_inst_1647_);
lean_dec_ref(v_inst_1646_);
return v_res_1654_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__3___redArg___lam__0(lean_object* v_c_1655_, lean_object* v_s_1656_, lean_object* v_e_1657_){
_start:
{
lean_object* v___x_1658_; 
v___x_1658_ = lean_apply_2(v_c_1655_, v_e_1657_, v_s_1656_);
return v___x_1658_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__3___redArg(lean_object* v_inst_1659_, lean_object* v_x_1660_, lean_object* v_c_1661_, lean_object* v_s_1662_){
_start:
{
lean_object* v_tryCatch_1663_; lean_object* v___f_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
v_tryCatch_1663_ = lean_ctor_get(v_inst_1659_, 1);
lean_inc(v_tryCatch_1663_);
lean_dec_ref(v_inst_1659_);
lean_inc_ref(v_s_1662_);
v___f_1664_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadExceptOf___aux__3___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1664_, 0, v_c_1661_);
lean_closure_set(v___f_1664_, 1, v_s_1662_);
v___x_1665_ = lean_apply_1(v_x_1660_, v_s_1662_);
v___x_1666_ = lean_apply_3(v_tryCatch_1663_, lean_box(0), v___x_1665_, v___f_1664_);
return v___x_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__3(lean_object* v_00_u03b1_1667_, lean_object* v_00_u03b2_1668_, lean_object* v_m_1669_, lean_object* v_inst_1670_, lean_object* v_inst_1671_, lean_object* v_00_u03b5_1672_, lean_object* v_inst_1673_, lean_object* v_00_u03b1_1674_, lean_object* v_x_1675_, lean_object* v_c_1676_, lean_object* v_s_1677_){
_start:
{
lean_object* v_tryCatch_1678_; lean_object* v___f_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; 
v_tryCatch_1678_ = lean_ctor_get(v_inst_1673_, 1);
lean_inc(v_tryCatch_1678_);
lean_dec_ref(v_inst_1673_);
lean_inc_ref(v_s_1677_);
v___f_1679_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadExceptOf___aux__3___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1679_, 0, v_c_1676_);
lean_closure_set(v___f_1679_, 1, v_s_1677_);
v___x_1680_ = lean_apply_1(v_x_1675_, v_s_1677_);
v___x_1681_ = lean_apply_3(v_tryCatch_1678_, lean_box(0), v___x_1680_, v___f_1679_);
return v___x_1681_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___aux__3___boxed(lean_object* v_00_u03b1_1682_, lean_object* v_00_u03b2_1683_, lean_object* v_m_1684_, lean_object* v_inst_1685_, lean_object* v_inst_1686_, lean_object* v_00_u03b5_1687_, lean_object* v_inst_1688_, lean_object* v_00_u03b1_1689_, lean_object* v_x_1690_, lean_object* v_c_1691_, lean_object* v_s_1692_){
_start:
{
lean_object* v_res_1693_; 
v_res_1693_ = l_Lean_MonadStateCacheT_instMonadExceptOf___aux__3(v_00_u03b1_1682_, v_00_u03b2_1683_, v_m_1684_, v_inst_1685_, v_inst_1686_, v_00_u03b5_1687_, v_inst_1688_, v_00_u03b1_1689_, v_x_1690_, v_c_1691_, v_s_1692_);
lean_dec_ref(v_inst_1686_);
lean_dec_ref(v_inst_1685_);
return v_res_1693_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf___redArg(lean_object* v_inst_1694_, lean_object* v_inst_1695_, lean_object* v_inst_1696_, lean_object* v_inst_1697_){
_start:
{
lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; 
lean_inc_ref(v_inst_1697_);
lean_inc_ref(v_inst_1695_);
lean_inc_ref(v_inst_1694_);
v___x_1698_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadExceptOf___aux__1___boxed), 11, 8);
lean_closure_set(v___x_1698_, 0, lean_box(0));
lean_closure_set(v___x_1698_, 1, lean_box(0));
lean_closure_set(v___x_1698_, 2, lean_box(0));
lean_closure_set(v___x_1698_, 3, v_inst_1694_);
lean_closure_set(v___x_1698_, 4, v_inst_1695_);
lean_closure_set(v___x_1698_, 5, v_inst_1696_);
lean_closure_set(v___x_1698_, 6, lean_box(0));
lean_closure_set(v___x_1698_, 7, v_inst_1697_);
v___x_1699_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadExceptOf___aux__3___boxed), 11, 7);
lean_closure_set(v___x_1699_, 0, lean_box(0));
lean_closure_set(v___x_1699_, 1, lean_box(0));
lean_closure_set(v___x_1699_, 2, lean_box(0));
lean_closure_set(v___x_1699_, 3, v_inst_1694_);
lean_closure_set(v___x_1699_, 4, v_inst_1695_);
lean_closure_set(v___x_1699_, 5, lean_box(0));
lean_closure_set(v___x_1699_, 6, v_inst_1697_);
v___x_1700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1700_, 0, v___x_1698_);
lean_ctor_set(v___x_1700_, 1, v___x_1699_);
return v___x_1700_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadExceptOf(lean_object* v_00_u03b1_1701_, lean_object* v_00_u03b2_1702_, lean_object* v_m_1703_, lean_object* v_inst_1704_, lean_object* v_inst_1705_, lean_object* v_inst_1706_, lean_object* v_00_u03b5_1707_, lean_object* v_inst_1708_){
_start:
{
lean_object* v___x_1709_; 
v___x_1709_ = l_Lean_MonadStateCacheT_instMonadExceptOf___redArg(v_inst_1704_, v_inst_1705_, v_inst_1706_, v_inst_1708_);
return v___x_1709_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__1___redArg___lam__0(lean_object* v_fst_1710_, lean_object* v_00_u03b2_1711_, lean_object* v_x_1712_){
_start:
{
lean_object* v___x_1713_; 
v___x_1713_ = lean_apply_1(v_x_1712_, v_fst_1710_);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__1___redArg___lam__1(lean_object* v_snd_1714_, lean_object* v_toPure_1715_, lean_object* v_a_1716_){
_start:
{
lean_object* v___x_1717_; lean_object* v___x_1718_; 
v___x_1717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1717_, 0, v_a_1716_);
lean_ctor_set(v___x_1717_, 1, v_snd_1714_);
v___x_1718_ = lean_apply_2(v_toPure_1715_, lean_box(0), v___x_1717_);
return v___x_1718_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__1___redArg___lam__2(lean_object* v_f_1719_, lean_object* v_toPure_1720_, lean_object* v_toBind_1721_, lean_object* v_____x_1722_){
_start:
{
lean_object* v_fst_1723_; lean_object* v_snd_1724_; lean_object* v___f_1725_; lean_object* v___x_1726_; lean_object* v___f_1727_; lean_object* v___x_1728_; 
v_fst_1723_ = lean_ctor_get(v_____x_1722_, 0);
lean_inc(v_fst_1723_);
v_snd_1724_ = lean_ctor_get(v_____x_1722_, 1);
lean_inc(v_snd_1724_);
lean_dec_ref(v_____x_1722_);
v___f_1725_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadControl___aux__1___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1725_, 0, v_fst_1723_);
v___x_1726_ = lean_apply_1(v_f_1719_, v___f_1725_);
v___f_1727_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadControl___aux__1___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1727_, 0, v_snd_1724_);
lean_closure_set(v___f_1727_, 1, v_toPure_1720_);
v___x_1728_ = lean_apply_4(v_toBind_1721_, lean_box(0), lean_box(0), v___x_1726_, v___f_1727_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__1___redArg(lean_object* v_inst_1729_, lean_object* v_f_1730_, lean_object* v_a_1731_){
_start:
{
lean_object* v_toApplicative_1732_; lean_object* v_toBind_1733_; lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1744_; 
v_toApplicative_1732_ = lean_ctor_get(v_inst_1729_, 0);
v_toBind_1733_ = lean_ctor_get(v_inst_1729_, 1);
v_isSharedCheck_1744_ = !lean_is_exclusive(v_inst_1729_);
if (v_isSharedCheck_1744_ == 0)
{
v___x_1735_ = v_inst_1729_;
v_isShared_1736_ = v_isSharedCheck_1744_;
goto v_resetjp_1734_;
}
else
{
lean_inc(v_toBind_1733_);
lean_inc(v_toApplicative_1732_);
lean_dec(v_inst_1729_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1744_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
lean_object* v_toPure_1737_; lean_object* v___f_1738_; lean_object* v___x_1740_; 
v_toPure_1737_ = lean_ctor_get(v_toApplicative_1732_, 1);
lean_inc_n(v_toPure_1737_, 2);
lean_dec_ref(v_toApplicative_1732_);
lean_inc(v_toBind_1733_);
v___f_1738_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadControl___aux__1___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1738_, 0, v_f_1730_);
lean_closure_set(v___f_1738_, 1, v_toPure_1737_);
lean_closure_set(v___f_1738_, 2, v_toBind_1733_);
lean_inc_ref(v_a_1731_);
if (v_isShared_1736_ == 0)
{
lean_ctor_set(v___x_1735_, 1, v_a_1731_);
lean_ctor_set(v___x_1735_, 0, v_a_1731_);
v___x_1740_ = v___x_1735_;
goto v_reusejp_1739_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v_a_1731_);
lean_ctor_set(v_reuseFailAlloc_1743_, 1, v_a_1731_);
v___x_1740_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1739_;
}
v_reusejp_1739_:
{
lean_object* v___x_1741_; lean_object* v___x_1742_; 
v___x_1741_ = lean_apply_2(v_toPure_1737_, lean_box(0), v___x_1740_);
v___x_1742_ = lean_apply_4(v_toBind_1733_, lean_box(0), lean_box(0), v___x_1741_, v___f_1738_);
return v___x_1742_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__1(lean_object* v_00_u03b1_1745_, lean_object* v_00_u03b2_1746_, lean_object* v_m_1747_, lean_object* v_inst_1748_, lean_object* v_inst_1749_, lean_object* v_inst_1750_, lean_object* v_00_u03b1_1751_, lean_object* v_f_1752_, lean_object* v_a_1753_){
_start:
{
lean_object* v_toApplicative_1754_; lean_object* v_toBind_1755_; lean_object* v___x_1757_; uint8_t v_isShared_1758_; uint8_t v_isSharedCheck_1766_; 
v_toApplicative_1754_ = lean_ctor_get(v_inst_1750_, 0);
v_toBind_1755_ = lean_ctor_get(v_inst_1750_, 1);
v_isSharedCheck_1766_ = !lean_is_exclusive(v_inst_1750_);
if (v_isSharedCheck_1766_ == 0)
{
v___x_1757_ = v_inst_1750_;
v_isShared_1758_ = v_isSharedCheck_1766_;
goto v_resetjp_1756_;
}
else
{
lean_inc(v_toBind_1755_);
lean_inc(v_toApplicative_1754_);
lean_dec(v_inst_1750_);
v___x_1757_ = lean_box(0);
v_isShared_1758_ = v_isSharedCheck_1766_;
goto v_resetjp_1756_;
}
v_resetjp_1756_:
{
lean_object* v_toPure_1759_; lean_object* v___f_1760_; lean_object* v___x_1762_; 
v_toPure_1759_ = lean_ctor_get(v_toApplicative_1754_, 1);
lean_inc_n(v_toPure_1759_, 2);
lean_dec_ref(v_toApplicative_1754_);
lean_inc(v_toBind_1755_);
v___f_1760_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadControl___aux__1___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1760_, 0, v_f_1752_);
lean_closure_set(v___f_1760_, 1, v_toPure_1759_);
lean_closure_set(v___f_1760_, 2, v_toBind_1755_);
lean_inc_ref(v_a_1753_);
if (v_isShared_1758_ == 0)
{
lean_ctor_set(v___x_1757_, 1, v_a_1753_);
lean_ctor_set(v___x_1757_, 0, v_a_1753_);
v___x_1762_ = v___x_1757_;
goto v_reusejp_1761_;
}
else
{
lean_object* v_reuseFailAlloc_1765_; 
v_reuseFailAlloc_1765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1765_, 0, v_a_1753_);
lean_ctor_set(v_reuseFailAlloc_1765_, 1, v_a_1753_);
v___x_1762_ = v_reuseFailAlloc_1765_;
goto v_reusejp_1761_;
}
v_reusejp_1761_:
{
lean_object* v___x_1763_; lean_object* v___x_1764_; 
v___x_1763_ = lean_apply_2(v_toPure_1759_, lean_box(0), v___x_1762_);
v___x_1764_ = lean_apply_4(v_toBind_1755_, lean_box(0), lean_box(0), v___x_1763_, v___f_1760_);
return v___x_1764_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__1___boxed(lean_object* v_00_u03b1_1767_, lean_object* v_00_u03b2_1768_, lean_object* v_m_1769_, lean_object* v_inst_1770_, lean_object* v_inst_1771_, lean_object* v_inst_1772_, lean_object* v_00_u03b1_1773_, lean_object* v_f_1774_, lean_object* v_a_1775_){
_start:
{
lean_object* v_res_1776_; 
v_res_1776_ = l_Lean_MonadStateCacheT_instMonadControl___aux__1(v_00_u03b1_1767_, v_00_u03b2_1768_, v_m_1769_, v_inst_1770_, v_inst_1771_, v_inst_1772_, v_00_u03b1_1773_, v_f_1774_, v_a_1775_);
lean_dec_ref(v_inst_1771_);
lean_dec_ref(v_inst_1770_);
return v_res_1776_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg___lam__0(lean_object* v_fst_1777_, lean_object* v_toPure_1778_, lean_object* v_____x_1779_){
_start:
{
lean_object* v_snd_1780_; lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1788_; 
v_snd_1780_ = lean_ctor_get(v_____x_1779_, 1);
v_isSharedCheck_1788_ = !lean_is_exclusive(v_____x_1779_);
if (v_isSharedCheck_1788_ == 0)
{
lean_object* v_unused_1789_; 
v_unused_1789_ = lean_ctor_get(v_____x_1779_, 0);
lean_dec(v_unused_1789_);
v___x_1782_ = v_____x_1779_;
v_isShared_1783_ = v_isSharedCheck_1788_;
goto v_resetjp_1781_;
}
else
{
lean_inc(v_snd_1780_);
lean_dec(v_____x_1779_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1788_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
lean_object* v___x_1785_; 
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 0, v_fst_1777_);
v___x_1785_ = v___x_1782_;
goto v_reusejp_1784_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v_fst_1777_);
lean_ctor_set(v_reuseFailAlloc_1787_, 1, v_snd_1780_);
v___x_1785_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1784_;
}
v_reusejp_1784_:
{
lean_object* v___x_1786_; 
v___x_1786_ = lean_apply_2(v_toPure_1778_, lean_box(0), v___x_1785_);
return v___x_1786_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg___lam__1(lean_object* v_toPure_1790_, lean_object* v_toBind_1791_, lean_object* v_____x_1792_){
_start:
{
lean_object* v_fst_1793_; lean_object* v_fst_1794_; lean_object* v_snd_1795_; lean_object* v___x_1797_; uint8_t v_isShared_1798_; uint8_t v_isSharedCheck_1806_; 
v_fst_1793_ = lean_ctor_get(v_____x_1792_, 0);
lean_inc(v_fst_1793_);
lean_dec_ref(v_____x_1792_);
v_fst_1794_ = lean_ctor_get(v_fst_1793_, 0);
v_snd_1795_ = lean_ctor_get(v_fst_1793_, 1);
v_isSharedCheck_1806_ = !lean_is_exclusive(v_fst_1793_);
if (v_isSharedCheck_1806_ == 0)
{
v___x_1797_ = v_fst_1793_;
v_isShared_1798_ = v_isSharedCheck_1806_;
goto v_resetjp_1796_;
}
else
{
lean_inc(v_snd_1795_);
lean_inc(v_fst_1794_);
lean_dec(v_fst_1793_);
v___x_1797_ = lean_box(0);
v_isShared_1798_ = v_isSharedCheck_1806_;
goto v_resetjp_1796_;
}
v_resetjp_1796_:
{
lean_object* v___f_1799_; lean_object* v___x_1800_; lean_object* v___x_1802_; 
lean_inc(v_toPure_1790_);
v___f_1799_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1799_, 0, v_fst_1794_);
lean_closure_set(v___f_1799_, 1, v_toPure_1790_);
v___x_1800_ = lean_box(0);
if (v_isShared_1798_ == 0)
{
lean_ctor_set(v___x_1797_, 0, v___x_1800_);
v___x_1802_ = v___x_1797_;
goto v_reusejp_1801_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v___x_1800_);
lean_ctor_set(v_reuseFailAlloc_1805_, 1, v_snd_1795_);
v___x_1802_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1801_;
}
v_reusejp_1801_:
{
lean_object* v___x_1803_; lean_object* v___x_1804_; 
v___x_1803_ = lean_apply_2(v_toPure_1790_, lean_box(0), v___x_1802_);
v___x_1804_ = lean_apply_4(v_toBind_1791_, lean_box(0), lean_box(0), v___x_1803_, v___f_1799_);
return v___x_1804_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg___lam__2(lean_object* v_a_1807_, lean_object* v_toPure_1808_, lean_object* v_a_1809_){
_start:
{
lean_object* v___x_1810_; lean_object* v___x_1811_; 
v___x_1810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1810_, 0, v_a_1809_);
lean_ctor_set(v___x_1810_, 1, v_a_1807_);
v___x_1811_ = lean_apply_2(v_toPure_1808_, lean_box(0), v___x_1810_);
return v___x_1811_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg(lean_object* v_inst_1812_, lean_object* v_x_1813_, lean_object* v_a_1814_){
_start:
{
lean_object* v_toApplicative_1815_; lean_object* v_toBind_1816_; lean_object* v_toPure_1817_; lean_object* v___f_1818_; lean_object* v___f_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; 
v_toApplicative_1815_ = lean_ctor_get(v_inst_1812_, 0);
lean_inc_ref(v_toApplicative_1815_);
v_toBind_1816_ = lean_ctor_get(v_inst_1812_, 1);
lean_inc_n(v_toBind_1816_, 3);
lean_dec_ref(v_inst_1812_);
v_toPure_1817_ = lean_ctor_get(v_toApplicative_1815_, 1);
lean_inc_n(v_toPure_1817_, 2);
lean_dec_ref(v_toApplicative_1815_);
v___f_1818_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1818_, 0, v_toPure_1817_);
lean_closure_set(v___f_1818_, 1, v_toBind_1816_);
v___f_1819_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1819_, 0, v_a_1814_);
lean_closure_set(v___f_1819_, 1, v_toPure_1817_);
v___x_1820_ = lean_apply_4(v_toBind_1816_, lean_box(0), lean_box(0), v_x_1813_, v___f_1819_);
v___x_1821_ = lean_apply_4(v_toBind_1816_, lean_box(0), lean_box(0), v___x_1820_, v___f_1818_);
return v___x_1821_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__3(lean_object* v_00_u03b1_1822_, lean_object* v_00_u03b2_1823_, lean_object* v_m_1824_, lean_object* v_inst_1825_, lean_object* v_inst_1826_, lean_object* v_inst_1827_, lean_object* v_00_u03b1_1828_, lean_object* v_x_1829_, lean_object* v_a_1830_){
_start:
{
lean_object* v_toApplicative_1831_; lean_object* v_toBind_1832_; lean_object* v_toPure_1833_; lean_object* v___f_1834_; lean_object* v___f_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; 
v_toApplicative_1831_ = lean_ctor_get(v_inst_1827_, 0);
lean_inc_ref(v_toApplicative_1831_);
v_toBind_1832_ = lean_ctor_get(v_inst_1827_, 1);
lean_inc_n(v_toBind_1832_, 3);
lean_dec_ref(v_inst_1827_);
v_toPure_1833_ = lean_ctor_get(v_toApplicative_1831_, 1);
lean_inc_n(v_toPure_1833_, 2);
lean_dec_ref(v_toApplicative_1831_);
v___f_1834_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1834_, 0, v_toPure_1833_);
lean_closure_set(v___f_1834_, 1, v_toBind_1832_);
v___f_1835_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadControl___aux__3___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1835_, 0, v_a_1830_);
lean_closure_set(v___f_1835_, 1, v_toPure_1833_);
v___x_1836_ = lean_apply_4(v_toBind_1832_, lean_box(0), lean_box(0), v_x_1829_, v___f_1835_);
v___x_1837_ = lean_apply_4(v_toBind_1832_, lean_box(0), lean_box(0), v___x_1836_, v___f_1834_);
return v___x_1837_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___aux__3___boxed(lean_object* v_00_u03b1_1838_, lean_object* v_00_u03b2_1839_, lean_object* v_m_1840_, lean_object* v_inst_1841_, lean_object* v_inst_1842_, lean_object* v_inst_1843_, lean_object* v_00_u03b1_1844_, lean_object* v_x_1845_, lean_object* v_a_1846_){
_start:
{
lean_object* v_res_1847_; 
v_res_1847_ = l_Lean_MonadStateCacheT_instMonadControl___aux__3(v_00_u03b1_1838_, v_00_u03b2_1839_, v_m_1840_, v_inst_1841_, v_inst_1842_, v_inst_1843_, v_00_u03b1_1844_, v_x_1845_, v_a_1846_);
lean_dec_ref(v_inst_1842_);
lean_dec_ref(v_inst_1841_);
return v_res_1847_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl___redArg(lean_object* v_inst_1848_, lean_object* v_inst_1849_, lean_object* v_inst_1850_){
_start:
{
lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; 
lean_inc_ref(v_inst_1850_);
lean_inc_ref(v_inst_1849_);
lean_inc_ref(v_inst_1848_);
v___x_1851_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadControl___aux__1___boxed), 9, 6);
lean_closure_set(v___x_1851_, 0, lean_box(0));
lean_closure_set(v___x_1851_, 1, lean_box(0));
lean_closure_set(v___x_1851_, 2, lean_box(0));
lean_closure_set(v___x_1851_, 3, v_inst_1848_);
lean_closure_set(v___x_1851_, 4, v_inst_1849_);
lean_closure_set(v___x_1851_, 5, v_inst_1850_);
v___x_1852_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadControl___aux__3___boxed), 9, 6);
lean_closure_set(v___x_1852_, 0, lean_box(0));
lean_closure_set(v___x_1852_, 1, lean_box(0));
lean_closure_set(v___x_1852_, 2, lean_box(0));
lean_closure_set(v___x_1852_, 3, v_inst_1848_);
lean_closure_set(v___x_1852_, 4, v_inst_1849_);
lean_closure_set(v___x_1852_, 5, v_inst_1850_);
v___x_1853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1853_, 0, v___x_1851_);
lean_ctor_set(v___x_1853_, 1, v___x_1852_);
return v___x_1853_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadControl(lean_object* v_00_u03b1_1854_, lean_object* v_00_u03b2_1855_, lean_object* v_m_1856_, lean_object* v_inst_1857_, lean_object* v_inst_1858_, lean_object* v_inst_1859_){
_start:
{
lean_object* v___x_1860_; 
v___x_1860_ = l_Lean_MonadStateCacheT_instMonadControl___redArg(v_inst_1857_, v_inst_1858_, v_inst_1859_);
return v___x_1860_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally___aux__1___redArg___lam__0(lean_object* v_h_1861_, lean_object* v_s_1862_, lean_object* v_x_1863_){
_start:
{
if (!lean_is_scalar(v_x_1863_))
{
lean_object* v_val_1866_; lean_object* v___x_1868_; uint8_t v_isShared_1869_; uint8_t v_isSharedCheck_1876_; 
lean_dec_ref(v_s_1862_);
v_val_1866_ = lean_ctor_get(v_x_1863_, 0);
v_isSharedCheck_1876_ = !lean_is_exclusive(v_x_1863_);
if (v_isSharedCheck_1876_ == 0)
{
v___x_1868_ = v_x_1863_;
v_isShared_1869_ = v_isSharedCheck_1876_;
goto v_resetjp_1867_;
}
else
{
lean_inc(v_val_1866_);
lean_dec(v_x_1863_);
v___x_1868_ = lean_box(0);
v_isShared_1869_ = v_isSharedCheck_1876_;
goto v_resetjp_1867_;
}
v_resetjp_1867_:
{
lean_object* v_fst_1870_; lean_object* v_snd_1871_; lean_object* v___x_1873_; 
v_fst_1870_ = lean_ctor_get(v_val_1866_, 0);
lean_inc(v_fst_1870_);
v_snd_1871_ = lean_ctor_get(v_val_1866_, 1);
lean_inc(v_snd_1871_);
lean_dec(v_val_1866_);
if (v_isShared_1869_ == 0)
{
lean_ctor_set(v___x_1868_, 0, v_fst_1870_);
v___x_1873_ = v___x_1868_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v_fst_1870_);
v___x_1873_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
lean_object* v___x_1874_; 
v___x_1874_ = lean_apply_2(v_h_1861_, v___x_1873_, v_snd_1871_);
return v___x_1874_;
}
}
}
else
{
lean_object* v___x_1864_; lean_object* v___x_1865_; 
v___x_1864_ = lean_box(0);
v___x_1865_ = lean_apply_2(v_h_1861_, v___x_1864_, v_s_1862_);
return v___x_1865_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally___aux__1___redArg___lam__1(lean_object* v_toPure_1877_, lean_object* v_____x_1878_){
_start:
{
lean_object* v_fst_1879_; lean_object* v_snd_1880_; lean_object* v_fst_1881_; lean_object* v___x_1883_; uint8_t v_isShared_1884_; uint8_t v_isSharedCheck_1898_; 
v_fst_1879_ = lean_ctor_get(v_____x_1878_, 0);
lean_inc(v_fst_1879_);
v_snd_1880_ = lean_ctor_get(v_____x_1878_, 1);
lean_inc(v_snd_1880_);
lean_dec_ref(v_____x_1878_);
v_fst_1881_ = lean_ctor_get(v_fst_1879_, 0);
v_isSharedCheck_1898_ = !lean_is_exclusive(v_fst_1879_);
if (v_isSharedCheck_1898_ == 0)
{
lean_object* v_unused_1899_; 
v_unused_1899_ = lean_ctor_get(v_fst_1879_, 1);
lean_dec(v_unused_1899_);
v___x_1883_ = v_fst_1879_;
v_isShared_1884_ = v_isSharedCheck_1898_;
goto v_resetjp_1882_;
}
else
{
lean_inc(v_fst_1881_);
lean_dec(v_fst_1879_);
v___x_1883_ = lean_box(0);
v_isShared_1884_ = v_isSharedCheck_1898_;
goto v_resetjp_1882_;
}
v_resetjp_1882_:
{
lean_object* v_fst_1885_; lean_object* v_snd_1886_; lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1897_; 
v_fst_1885_ = lean_ctor_get(v_snd_1880_, 0);
v_snd_1886_ = lean_ctor_get(v_snd_1880_, 1);
v_isSharedCheck_1897_ = !lean_is_exclusive(v_snd_1880_);
if (v_isSharedCheck_1897_ == 0)
{
v___x_1888_ = v_snd_1880_;
v_isShared_1889_ = v_isSharedCheck_1897_;
goto v_resetjp_1887_;
}
else
{
lean_inc(v_snd_1886_);
lean_inc(v_fst_1885_);
lean_dec(v_snd_1880_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1897_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v___x_1891_; 
if (v_isShared_1889_ == 0)
{
lean_ctor_set(v___x_1888_, 1, v_fst_1885_);
lean_ctor_set(v___x_1888_, 0, v_fst_1881_);
v___x_1891_ = v___x_1888_;
goto v_reusejp_1890_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v_fst_1881_);
lean_ctor_set(v_reuseFailAlloc_1896_, 1, v_fst_1885_);
v___x_1891_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1890_;
}
v_reusejp_1890_:
{
lean_object* v___x_1893_; 
if (v_isShared_1884_ == 0)
{
lean_ctor_set(v___x_1883_, 1, v_snd_1886_);
lean_ctor_set(v___x_1883_, 0, v___x_1891_);
v___x_1893_ = v___x_1883_;
goto v_reusejp_1892_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v___x_1891_);
lean_ctor_set(v_reuseFailAlloc_1895_, 1, v_snd_1886_);
v___x_1893_ = v_reuseFailAlloc_1895_;
goto v_reusejp_1892_;
}
v_reusejp_1892_:
{
lean_object* v___x_1894_; 
v___x_1894_ = lean_apply_2(v_toPure_1877_, lean_box(0), v___x_1893_);
return v___x_1894_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally___aux__1___redArg(lean_object* v_inst_1900_, lean_object* v_inst_1901_, lean_object* v_x_1902_, lean_object* v_h_1903_, lean_object* v_s_1904_){
_start:
{
lean_object* v_toApplicative_1905_; lean_object* v_toBind_1906_; lean_object* v_toPure_1907_; lean_object* v___f_1908_; lean_object* v___x_1909_; lean_object* v___f_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; 
v_toApplicative_1905_ = lean_ctor_get(v_inst_1900_, 0);
lean_inc_ref(v_toApplicative_1905_);
v_toBind_1906_ = lean_ctor_get(v_inst_1900_, 1);
lean_inc(v_toBind_1906_);
lean_dec_ref(v_inst_1900_);
v_toPure_1907_ = lean_ctor_get(v_toApplicative_1905_, 1);
lean_inc(v_toPure_1907_);
lean_dec_ref(v_toApplicative_1905_);
lean_inc_ref(v_s_1904_);
v___f_1908_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadFinally___aux__1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1908_, 0, v_h_1903_);
lean_closure_set(v___f_1908_, 1, v_s_1904_);
v___x_1909_ = lean_apply_1(v_x_1902_, v_s_1904_);
v___f_1910_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadFinally___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1910_, 0, v_toPure_1907_);
v___x_1911_ = lean_apply_4(v_inst_1901_, lean_box(0), lean_box(0), v___x_1909_, v___f_1908_);
v___x_1912_ = lean_apply_4(v_toBind_1906_, lean_box(0), lean_box(0), v___x_1911_, v___f_1910_);
return v___x_1912_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally___aux__1(lean_object* v_00_u03b1_1913_, lean_object* v_00_u03b2_1914_, lean_object* v_m_1915_, lean_object* v_inst_1916_, lean_object* v_inst_1917_, lean_object* v_inst_1918_, lean_object* v_inst_1919_, lean_object* v_00_u03b1_1920_, lean_object* v_00_u03b2_1921_, lean_object* v_x_1922_, lean_object* v_h_1923_, lean_object* v_s_1924_){
_start:
{
lean_object* v_toApplicative_1925_; lean_object* v_toBind_1926_; lean_object* v_toPure_1927_; lean_object* v___f_1928_; lean_object* v___x_1929_; lean_object* v___f_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; 
v_toApplicative_1925_ = lean_ctor_get(v_inst_1918_, 0);
lean_inc_ref(v_toApplicative_1925_);
v_toBind_1926_ = lean_ctor_get(v_inst_1918_, 1);
lean_inc(v_toBind_1926_);
lean_dec_ref(v_inst_1918_);
v_toPure_1927_ = lean_ctor_get(v_toApplicative_1925_, 1);
lean_inc(v_toPure_1927_);
lean_dec_ref(v_toApplicative_1925_);
lean_inc_ref(v_s_1924_);
v___f_1928_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadFinally___aux__1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1928_, 0, v_h_1923_);
lean_closure_set(v___f_1928_, 1, v_s_1924_);
v___x_1929_ = lean_apply_1(v_x_1922_, v_s_1924_);
v___f_1930_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadFinally___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1930_, 0, v_toPure_1927_);
v___x_1931_ = lean_apply_4(v_inst_1919_, lean_box(0), lean_box(0), v___x_1929_, v___f_1928_);
v___x_1932_ = lean_apply_4(v_toBind_1926_, lean_box(0), lean_box(0), v___x_1931_, v___f_1930_);
return v___x_1932_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally___aux__1___boxed(lean_object* v_00_u03b1_1933_, lean_object* v_00_u03b2_1934_, lean_object* v_m_1935_, lean_object* v_inst_1936_, lean_object* v_inst_1937_, lean_object* v_inst_1938_, lean_object* v_inst_1939_, lean_object* v_00_u03b1_1940_, lean_object* v_00_u03b2_1941_, lean_object* v_x_1942_, lean_object* v_h_1943_, lean_object* v_s_1944_){
_start:
{
lean_object* v_res_1945_; 
v_res_1945_ = l_Lean_MonadStateCacheT_instMonadFinally___aux__1(v_00_u03b1_1933_, v_00_u03b2_1934_, v_m_1935_, v_inst_1936_, v_inst_1937_, v_inst_1938_, v_inst_1939_, v_00_u03b1_1940_, v_00_u03b2_1941_, v_x_1942_, v_h_1943_, v_s_1944_);
lean_dec_ref(v_inst_1937_);
lean_dec_ref(v_inst_1936_);
return v_res_1945_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally___redArg(lean_object* v_inst_1946_, lean_object* v_inst_1947_, lean_object* v_inst_1948_, lean_object* v_inst_1949_){
_start:
{
lean_object* v___x_1950_; 
v___x_1950_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadFinally___aux__1___boxed), 12, 7);
lean_closure_set(v___x_1950_, 0, lean_box(0));
lean_closure_set(v___x_1950_, 1, lean_box(0));
lean_closure_set(v___x_1950_, 2, lean_box(0));
lean_closure_set(v___x_1950_, 3, v_inst_1946_);
lean_closure_set(v___x_1950_, 4, v_inst_1947_);
lean_closure_set(v___x_1950_, 5, v_inst_1948_);
lean_closure_set(v___x_1950_, 6, v_inst_1949_);
return v___x_1950_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadFinally(lean_object* v_00_u03b1_1951_, lean_object* v_00_u03b2_1952_, lean_object* v_m_1953_, lean_object* v_inst_1954_, lean_object* v_inst_1955_, lean_object* v_inst_1956_, lean_object* v_inst_1957_){
_start:
{
lean_object* v___x_1958_; 
v___x_1958_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadFinally___aux__1___boxed), 12, 7);
lean_closure_set(v___x_1958_, 0, lean_box(0));
lean_closure_set(v___x_1958_, 1, lean_box(0));
lean_closure_set(v___x_1958_, 2, lean_box(0));
lean_closure_set(v___x_1958_, 3, v_inst_1954_);
lean_closure_set(v___x_1958_, 4, v_inst_1955_);
lean_closure_set(v___x_1958_, 5, v_inst_1956_);
lean_closure_set(v___x_1958_, 6, v_inst_1957_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__1___redArg___lam__0(lean_object* v_a_1959_, lean_object* v_toPure_1960_, lean_object* v_a_1961_){
_start:
{
lean_object* v___x_1962_; lean_object* v___x_1963_; 
v___x_1962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1962_, 0, v_a_1961_);
lean_ctor_set(v___x_1962_, 1, v_a_1959_);
v___x_1963_ = lean_apply_2(v_toPure_1960_, lean_box(0), v___x_1962_);
return v___x_1963_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__1___redArg(lean_object* v_inst_1964_, lean_object* v_inst_1965_, lean_object* v_a_1966_){
_start:
{
lean_object* v_toApplicative_1967_; lean_object* v_getRef_1968_; lean_object* v_toBind_1969_; lean_object* v_toPure_1970_; lean_object* v___f_1971_; lean_object* v___x_1972_; 
v_toApplicative_1967_ = lean_ctor_get(v_inst_1964_, 0);
lean_inc_ref(v_toApplicative_1967_);
v_getRef_1968_ = lean_ctor_get(v_inst_1965_, 0);
lean_inc(v_getRef_1968_);
lean_dec_ref(v_inst_1965_);
v_toBind_1969_ = lean_ctor_get(v_inst_1964_, 1);
lean_inc(v_toBind_1969_);
lean_dec_ref(v_inst_1964_);
v_toPure_1970_ = lean_ctor_get(v_toApplicative_1967_, 1);
lean_inc(v_toPure_1970_);
lean_dec_ref(v_toApplicative_1967_);
v___f_1971_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadRef___aux__1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1971_, 0, v_a_1966_);
lean_closure_set(v___f_1971_, 1, v_toPure_1970_);
v___x_1972_ = lean_apply_4(v_toBind_1969_, lean_box(0), lean_box(0), v_getRef_1968_, v___f_1971_);
return v___x_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__1(lean_object* v_00_u03b1_1973_, lean_object* v_00_u03b2_1974_, lean_object* v_m_1975_, lean_object* v_inst_1976_, lean_object* v_inst_1977_, lean_object* v_inst_1978_, lean_object* v_inst_1979_, lean_object* v_a_1980_){
_start:
{
lean_object* v_toApplicative_1981_; lean_object* v_getRef_1982_; lean_object* v_toBind_1983_; lean_object* v_toPure_1984_; lean_object* v___f_1985_; lean_object* v___x_1986_; 
v_toApplicative_1981_ = lean_ctor_get(v_inst_1978_, 0);
lean_inc_ref(v_toApplicative_1981_);
v_getRef_1982_ = lean_ctor_get(v_inst_1979_, 0);
lean_inc(v_getRef_1982_);
lean_dec_ref(v_inst_1979_);
v_toBind_1983_ = lean_ctor_get(v_inst_1978_, 1);
lean_inc(v_toBind_1983_);
lean_dec_ref(v_inst_1978_);
v_toPure_1984_ = lean_ctor_get(v_toApplicative_1981_, 1);
lean_inc(v_toPure_1984_);
lean_dec_ref(v_toApplicative_1981_);
v___f_1985_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadRef___aux__1___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1985_, 0, v_a_1980_);
lean_closure_set(v___f_1985_, 1, v_toPure_1984_);
v___x_1986_ = lean_apply_4(v_toBind_1983_, lean_box(0), lean_box(0), v_getRef_1982_, v___f_1985_);
return v___x_1986_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__1___boxed(lean_object* v_00_u03b1_1987_, lean_object* v_00_u03b2_1988_, lean_object* v_m_1989_, lean_object* v_inst_1990_, lean_object* v_inst_1991_, lean_object* v_inst_1992_, lean_object* v_inst_1993_, lean_object* v_a_1994_){
_start:
{
lean_object* v_res_1995_; 
v_res_1995_ = l_Lean_MonadStateCacheT_instMonadRef___aux__1(v_00_u03b1_1987_, v_00_u03b2_1988_, v_m_1989_, v_inst_1990_, v_inst_1991_, v_inst_1992_, v_inst_1993_, v_a_1994_);
lean_dec_ref(v_inst_1991_);
lean_dec_ref(v_inst_1990_);
return v_res_1995_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__3___redArg(lean_object* v_inst_1996_, lean_object* v_ref_1997_, lean_object* v_x_1998_, lean_object* v_a_1999_){
_start:
{
lean_object* v_withRef_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; 
v_withRef_2000_ = lean_ctor_get(v_inst_1996_, 1);
lean_inc(v_withRef_2000_);
lean_dec_ref(v_inst_1996_);
v___x_2001_ = lean_apply_1(v_x_1998_, v_a_1999_);
v___x_2002_ = lean_apply_3(v_withRef_2000_, lean_box(0), v_ref_1997_, v___x_2001_);
return v___x_2002_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__3(lean_object* v_00_u03b1_2003_, lean_object* v_00_u03b2_2004_, lean_object* v_m_2005_, lean_object* v_inst_2006_, lean_object* v_inst_2007_, lean_object* v_inst_2008_, lean_object* v_00_u03b1_2009_, lean_object* v_ref_2010_, lean_object* v_x_2011_, lean_object* v_a_2012_){
_start:
{
lean_object* v_withRef_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; 
v_withRef_2013_ = lean_ctor_get(v_inst_2008_, 1);
lean_inc(v_withRef_2013_);
lean_dec_ref(v_inst_2008_);
v___x_2014_ = lean_apply_1(v_x_2011_, v_a_2012_);
v___x_2015_ = lean_apply_3(v_withRef_2013_, lean_box(0), v_ref_2010_, v___x_2014_);
return v___x_2015_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___aux__3___boxed(lean_object* v_00_u03b1_2016_, lean_object* v_00_u03b2_2017_, lean_object* v_m_2018_, lean_object* v_inst_2019_, lean_object* v_inst_2020_, lean_object* v_inst_2021_, lean_object* v_00_u03b1_2022_, lean_object* v_ref_2023_, lean_object* v_x_2024_, lean_object* v_a_2025_){
_start:
{
lean_object* v_res_2026_; 
v_res_2026_ = l_Lean_MonadStateCacheT_instMonadRef___aux__3(v_00_u03b1_2016_, v_00_u03b2_2017_, v_m_2018_, v_inst_2019_, v_inst_2020_, v_inst_2021_, v_00_u03b1_2022_, v_ref_2023_, v_x_2024_, v_a_2025_);
lean_dec_ref(v_inst_2020_);
lean_dec_ref(v_inst_2019_);
return v_res_2026_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef___redArg(lean_object* v_inst_2027_, lean_object* v_inst_2028_, lean_object* v_inst_2029_, lean_object* v_inst_2030_){
_start:
{
lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; 
lean_inc_ref(v_inst_2030_);
lean_inc_ref(v_inst_2028_);
lean_inc_ref(v_inst_2027_);
v___x_2031_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadRef___aux__1___boxed), 8, 7);
lean_closure_set(v___x_2031_, 0, lean_box(0));
lean_closure_set(v___x_2031_, 1, lean_box(0));
lean_closure_set(v___x_2031_, 2, lean_box(0));
lean_closure_set(v___x_2031_, 3, v_inst_2027_);
lean_closure_set(v___x_2031_, 4, v_inst_2028_);
lean_closure_set(v___x_2031_, 5, v_inst_2029_);
lean_closure_set(v___x_2031_, 6, v_inst_2030_);
v___x_2032_ = lean_alloc_closure((void*)(l_Lean_MonadStateCacheT_instMonadRef___aux__3___boxed), 10, 6);
lean_closure_set(v___x_2032_, 0, lean_box(0));
lean_closure_set(v___x_2032_, 1, lean_box(0));
lean_closure_set(v___x_2032_, 2, lean_box(0));
lean_closure_set(v___x_2032_, 3, v_inst_2027_);
lean_closure_set(v___x_2032_, 4, v_inst_2028_);
lean_closure_set(v___x_2032_, 5, v_inst_2030_);
v___x_2033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2033_, 0, v___x_2031_);
lean_ctor_set(v___x_2033_, 1, v___x_2032_);
return v___x_2033_;
}
}
LEAN_EXPORT lean_object* l_Lean_MonadStateCacheT_instMonadRef(lean_object* v_00_u03b1_2034_, lean_object* v_00_u03b2_2035_, lean_object* v_m_2036_, lean_object* v_inst_2037_, lean_object* v_inst_2038_, lean_object* v_inst_2039_, lean_object* v_inst_2040_){
_start:
{
lean_object* v___x_2041_; 
v___x_2041_ = l_Lean_MonadStateCacheT_instMonadRef___redArg(v_inst_2037_, v_inst_2038_, v_inst_2039_, v_inst_2040_);
return v___x_2041_;
}
}
lean_object* runtime_initialize_Std_Data_HashMap_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_MonadCache(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_MonadCache(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_HashMap_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_MonadCache(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_MonadCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_MonadCache(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_MonadCache(builtin);
}
#ifdef __cplusplus
}
#endif
