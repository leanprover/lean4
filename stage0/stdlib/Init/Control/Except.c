// Lean compiler output
// Module: Init.Control.Except
// Imports: public import Init.Control.Basic public import Init.Control.Id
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
LEAN_EXPORT lean_object* l_Except_pure___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Except_pure(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_mapError___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_mapError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_bind___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Except_toBool___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Except_toBool___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Except_toBool(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_toBool___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Except_isOk___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Except_isOk___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Except_isOk(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_isOk___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_toOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Except_toOption(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_tryCatch___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_tryCatch(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_orElseLazy___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_orElseLazy___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_orElseLazy(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_orElseLazy___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_instMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_instMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_instMonad___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Except_instMonad___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Except_instMonad___redArg___closed__0 = (const lean_object*)&l_Except_instMonad___redArg___closed__0_value;
static const lean_closure_object l_Except_instMonad___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__1, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Except_instMonad___redArg___closed__1 = (const lean_object*)&l_Except_instMonad___redArg___closed__1_value;
static const lean_closure_object l_Except_instMonad___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__2___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Except_instMonad___redArg___closed__2 = (const lean_object*)&l_Except_instMonad___redArg___closed__2_value;
static const lean_closure_object l_Except_instMonad___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Except_instMonad___redArg___closed__3 = (const lean_object*)&l_Except_instMonad___redArg___closed__3_value;
static const lean_closure_object l_Except_instMonad___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_map, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Except_instMonad___redArg___closed__4 = (const lean_object*)&l_Except_instMonad___redArg___closed__4_value;
static const lean_ctor_object l_Except_instMonad___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Except_instMonad___redArg___closed__4_value),((lean_object*)&l_Except_instMonad___redArg___closed__0_value)}};
static const lean_object* l_Except_instMonad___redArg___closed__5 = (const lean_object*)&l_Except_instMonad___redArg___closed__5_value;
static const lean_closure_object l_Except_instMonad___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_pure, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Except_instMonad___redArg___closed__6 = (const lean_object*)&l_Except_instMonad___redArg___closed__6_value;
static const lean_ctor_object l_Except_instMonad___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Except_instMonad___redArg___closed__5_value),((lean_object*)&l_Except_instMonad___redArg___closed__6_value),((lean_object*)&l_Except_instMonad___redArg___closed__1_value),((lean_object*)&l_Except_instMonad___redArg___closed__2_value),((lean_object*)&l_Except_instMonad___redArg___closed__3_value)}};
static const lean_object* l_Except_instMonad___redArg___closed__7 = (const lean_object*)&l_Except_instMonad___redArg___closed__7_value;
static const lean_closure_object l_Except_instMonad___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_bind, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Except_instMonad___redArg___closed__8 = (const lean_object*)&l_Except_instMonad___redArg___closed__8_value;
static const lean_ctor_object l_Except_instMonad___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Except_instMonad___redArg___closed__7_value),((lean_object*)&l_Except_instMonad___redArg___closed__8_value)}};
static const lean_object* l_Except_instMonad___redArg___closed__9 = (const lean_object*)&l_Except_instMonad___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Except_instMonad___redArg();
LEAN_EXPORT lean_object* l_Except_instMonad___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Except_instMonad(lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_mk___redArg(lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_mk___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_mk(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_mk___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_run___redArg(lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_run___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_run(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_runK___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_runK___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_runK(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_runCatch___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_runCatch___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_runCatch(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_pure___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_bindCont___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_bindCont(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_bind___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_map___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_map___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_lift___redArg___lam__0(lean_object*);
static const lean_closure_object l_ExceptT_lift___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ExceptT_lift___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_ExceptT_lift___redArg___closed__0 = (const lean_object*)&l_ExceptT_lift___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_ExceptT_lift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_lift(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonadLiftExcept___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonadLiftExcept___redArg(lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonadLiftExcept(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonadLift___redArg(lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonadLift(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_tryCatch___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_tryCatch___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_tryCatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_ExceptT_instMonadFunctor___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ExceptT_instMonadFunctor___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_ExceptT_instMonadFunctor___redArg___closed__0 = (const lean_object*)&l_ExceptT_instMonadFunctor___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_ExceptT_instMonadFunctor___redArg();
LEAN_EXPORT lean_object* l_ExceptT_instMonadFunctor___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonadFunctor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_instMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_adapt___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_adapt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptT___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptT___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptT___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptT(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptTOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptTOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptTOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instInhabitedExceptTOfMonad___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instInhabitedExceptTOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadExceptOfExcept___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_instMonadExceptOfExcept___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadExceptOfExcept___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadExceptOfExcept___redArg___closed__0 = (const lean_object*)&l_instMonadExceptOfExcept___redArg___closed__0_value;
static const lean_closure_object l_instMonadExceptOfExcept___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_tryCatch, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_instMonadExceptOfExcept___redArg___closed__1 = (const lean_object*)&l_instMonadExceptOfExcept___redArg___closed__1_value;
static const lean_ctor_object l_instMonadExceptOfExcept___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_instMonadExceptOfExcept___redArg___closed__0_value),((lean_object*)&l_instMonadExceptOfExcept___redArg___closed__1_value)}};
static const lean_object* l_instMonadExceptOfExcept___redArg___closed__2 = (const lean_object*)&l_instMonadExceptOfExcept___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_instMonadExceptOfExcept___redArg();
LEAN_EXPORT lean_object* l_instMonadExceptOfExcept___redArg___boxed(lean_object*);
static lean_once_cell_t l_instMonadExceptOfExcept___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_instMonadExceptOfExcept___closed__0;
LEAN_EXPORT lean_object* l_instMonadExceptOfExcept(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_observing___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_observing___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_observing___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_observing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_instMonadControlExceptTOfMonad___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadControlExceptTOfMonad___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadControlExceptTOfMonad___redArg___closed__0 = (const lean_object*)&l_instMonadControlExceptTOfMonad___redArg___closed__0_value;
static const lean_closure_object l_instMonadControlExceptTOfMonad___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadControlExceptTOfMonad___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadControlExceptTOfMonad___redArg___closed__1 = (const lean_object*)&l_instMonadControlExceptTOfMonad___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_tryFinally___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_tryFinally___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_tryFinally___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_tryFinally___redArg___lam__1___boxed(lean_object*);
static const lean_closure_object l_tryFinally___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_tryFinally___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_tryFinally___redArg___closed__0 = (const lean_object*)&l_tryFinally___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_tryFinally___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_tryFinally(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Id_finally___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Id_finally___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_finally___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Id_finally___closed__0 = (const lean_object*)&l_Id_finally___closed__0_value;
LEAN_EXPORT const lean_object* l_Id_finally = (const lean_object*)&l_Id_finally___closed__0_value;
LEAN_EXPORT lean_object* l_ExceptT_finally___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_finally___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_finally___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_finally___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_ExceptT_finally(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadAttachExcept___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_instMonadAttachExcept___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadAttachExcept___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadAttachExcept___redArg___closed__0 = (const lean_object*)&l_instMonadAttachExcept___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_instMonadAttachExcept___redArg();
LEAN_EXPORT lean_object* l_instMonadAttachExcept___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_instMonadAttachExcept(lean_object*);
LEAN_EXPORT lean_object* l_instMonadAttachExceptTOfMonad___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_instMonadAttachExceptTOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_instMonadAttachExceptTOfMonad___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadAttachExceptTOfMonad___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_instMonadAttachExceptTOfMonad___redArg___closed__0 = (const lean_object*)&l_instMonadAttachExceptTOfMonad___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_instMonadAttachExceptTOfMonad___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instMonadAttachExceptTOfMonad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Except_pure___redArg(lean_object* v_a_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2_, 0, v_a_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Except_pure(lean_object* v_00_u03b5_3_, lean_object* v_00_u03b1_4_, lean_object* v_a_5_){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6_, 0, v_a_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_Except_map___redArg(lean_object* v_f_7_, lean_object* v_x_8_){
_start:
{
if (lean_obj_tag(v_x_8_) == 0)
{
lean_object* v_a_9_; lean_object* v___x_11_; uint8_t v_isShared_12_; uint8_t v_isSharedCheck_16_; 
lean_dec(v_f_7_);
v_a_9_ = lean_ctor_get(v_x_8_, 0);
v_isSharedCheck_16_ = !lean_is_exclusive(v_x_8_);
if (v_isSharedCheck_16_ == 0)
{
v___x_11_ = v_x_8_;
v_isShared_12_ = v_isSharedCheck_16_;
goto v_resetjp_10_;
}
else
{
lean_inc(v_a_9_);
lean_dec(v_x_8_);
v___x_11_ = lean_box(0);
v_isShared_12_ = v_isSharedCheck_16_;
goto v_resetjp_10_;
}
v_resetjp_10_:
{
lean_object* v___x_14_; 
if (v_isShared_12_ == 0)
{
v___x_14_ = v___x_11_;
goto v_reusejp_13_;
}
else
{
lean_object* v_reuseFailAlloc_15_; 
v_reuseFailAlloc_15_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_15_, 0, v_a_9_);
v___x_14_ = v_reuseFailAlloc_15_;
goto v_reusejp_13_;
}
v_reusejp_13_:
{
return v___x_14_;
}
}
}
else
{
lean_object* v_a_17_; lean_object* v___x_19_; uint8_t v_isShared_20_; uint8_t v_isSharedCheck_25_; 
v_a_17_ = lean_ctor_get(v_x_8_, 0);
v_isSharedCheck_25_ = !lean_is_exclusive(v_x_8_);
if (v_isSharedCheck_25_ == 0)
{
v___x_19_ = v_x_8_;
v_isShared_20_ = v_isSharedCheck_25_;
goto v_resetjp_18_;
}
else
{
lean_inc(v_a_17_);
lean_dec(v_x_8_);
v___x_19_ = lean_box(0);
v_isShared_20_ = v_isSharedCheck_25_;
goto v_resetjp_18_;
}
v_resetjp_18_:
{
lean_object* v___x_21_; lean_object* v___x_23_; 
v___x_21_ = lean_apply_1(v_f_7_, v_a_17_);
if (v_isShared_20_ == 0)
{
lean_ctor_set(v___x_19_, 0, v___x_21_);
v___x_23_ = v___x_19_;
goto v_reusejp_22_;
}
else
{
lean_object* v_reuseFailAlloc_24_; 
v_reuseFailAlloc_24_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_24_, 0, v___x_21_);
v___x_23_ = v_reuseFailAlloc_24_;
goto v_reusejp_22_;
}
v_reusejp_22_:
{
return v___x_23_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Except_map(lean_object* v_00_u03b5_26_, lean_object* v_00_u03b1_27_, lean_object* v_00_u03b2_28_, lean_object* v_f_29_, lean_object* v_x_30_){
_start:
{
if (lean_obj_tag(v_x_30_) == 0)
{
lean_object* v_a_31_; lean_object* v___x_33_; uint8_t v_isShared_34_; uint8_t v_isSharedCheck_38_; 
lean_dec(v_f_29_);
v_a_31_ = lean_ctor_get(v_x_30_, 0);
v_isSharedCheck_38_ = !lean_is_exclusive(v_x_30_);
if (v_isSharedCheck_38_ == 0)
{
v___x_33_ = v_x_30_;
v_isShared_34_ = v_isSharedCheck_38_;
goto v_resetjp_32_;
}
else
{
lean_inc(v_a_31_);
lean_dec(v_x_30_);
v___x_33_ = lean_box(0);
v_isShared_34_ = v_isSharedCheck_38_;
goto v_resetjp_32_;
}
v_resetjp_32_:
{
lean_object* v___x_36_; 
if (v_isShared_34_ == 0)
{
v___x_36_ = v___x_33_;
goto v_reusejp_35_;
}
else
{
lean_object* v_reuseFailAlloc_37_; 
v_reuseFailAlloc_37_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_37_, 0, v_a_31_);
v___x_36_ = v_reuseFailAlloc_37_;
goto v_reusejp_35_;
}
v_reusejp_35_:
{
return v___x_36_;
}
}
}
else
{
lean_object* v_a_39_; lean_object* v___x_41_; uint8_t v_isShared_42_; uint8_t v_isSharedCheck_47_; 
v_a_39_ = lean_ctor_get(v_x_30_, 0);
v_isSharedCheck_47_ = !lean_is_exclusive(v_x_30_);
if (v_isSharedCheck_47_ == 0)
{
v___x_41_ = v_x_30_;
v_isShared_42_ = v_isSharedCheck_47_;
goto v_resetjp_40_;
}
else
{
lean_inc(v_a_39_);
lean_dec(v_x_30_);
v___x_41_ = lean_box(0);
v_isShared_42_ = v_isSharedCheck_47_;
goto v_resetjp_40_;
}
v_resetjp_40_:
{
lean_object* v___x_43_; lean_object* v___x_45_; 
v___x_43_ = lean_apply_1(v_f_29_, v_a_39_);
if (v_isShared_42_ == 0)
{
lean_ctor_set(v___x_41_, 0, v___x_43_);
v___x_45_ = v___x_41_;
goto v_reusejp_44_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v___x_43_);
v___x_45_ = v_reuseFailAlloc_46_;
goto v_reusejp_44_;
}
v_reusejp_44_:
{
return v___x_45_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Except_mapError___redArg(lean_object* v_f_48_, lean_object* v_x_49_){
_start:
{
if (lean_obj_tag(v_x_49_) == 0)
{
lean_object* v_a_50_; lean_object* v___x_52_; uint8_t v_isShared_53_; uint8_t v_isSharedCheck_58_; 
v_a_50_ = lean_ctor_get(v_x_49_, 0);
v_isSharedCheck_58_ = !lean_is_exclusive(v_x_49_);
if (v_isSharedCheck_58_ == 0)
{
v___x_52_ = v_x_49_;
v_isShared_53_ = v_isSharedCheck_58_;
goto v_resetjp_51_;
}
else
{
lean_inc(v_a_50_);
lean_dec(v_x_49_);
v___x_52_ = lean_box(0);
v_isShared_53_ = v_isSharedCheck_58_;
goto v_resetjp_51_;
}
v_resetjp_51_:
{
lean_object* v___x_54_; lean_object* v___x_56_; 
v___x_54_ = lean_apply_1(v_f_48_, v_a_50_);
if (v_isShared_53_ == 0)
{
lean_ctor_set(v___x_52_, 0, v___x_54_);
v___x_56_ = v___x_52_;
goto v_reusejp_55_;
}
else
{
lean_object* v_reuseFailAlloc_57_; 
v_reuseFailAlloc_57_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_57_, 0, v___x_54_);
v___x_56_ = v_reuseFailAlloc_57_;
goto v_reusejp_55_;
}
v_reusejp_55_:
{
return v___x_56_;
}
}
}
else
{
lean_object* v_a_59_; lean_object* v___x_61_; uint8_t v_isShared_62_; uint8_t v_isSharedCheck_66_; 
lean_dec(v_f_48_);
v_a_59_ = lean_ctor_get(v_x_49_, 0);
v_isSharedCheck_66_ = !lean_is_exclusive(v_x_49_);
if (v_isSharedCheck_66_ == 0)
{
v___x_61_ = v_x_49_;
v_isShared_62_ = v_isSharedCheck_66_;
goto v_resetjp_60_;
}
else
{
lean_inc(v_a_59_);
lean_dec(v_x_49_);
v___x_61_ = lean_box(0);
v_isShared_62_ = v_isSharedCheck_66_;
goto v_resetjp_60_;
}
v_resetjp_60_:
{
lean_object* v___x_64_; 
if (v_isShared_62_ == 0)
{
v___x_64_ = v___x_61_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_65_; 
v_reuseFailAlloc_65_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_65_, 0, v_a_59_);
v___x_64_ = v_reuseFailAlloc_65_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
return v___x_64_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Except_mapError(lean_object* v_00_u03b5_67_, lean_object* v_00_u03b5_x27_68_, lean_object* v_00_u03b1_69_, lean_object* v_f_70_, lean_object* v_x_71_){
_start:
{
if (lean_obj_tag(v_x_71_) == 0)
{
lean_object* v_a_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_80_; 
v_a_72_ = lean_ctor_get(v_x_71_, 0);
v_isSharedCheck_80_ = !lean_is_exclusive(v_x_71_);
if (v_isSharedCheck_80_ == 0)
{
v___x_74_ = v_x_71_;
v_isShared_75_ = v_isSharedCheck_80_;
goto v_resetjp_73_;
}
else
{
lean_inc(v_a_72_);
lean_dec(v_x_71_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_80_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
lean_object* v___x_76_; lean_object* v___x_78_; 
v___x_76_ = lean_apply_1(v_f_70_, v_a_72_);
if (v_isShared_75_ == 0)
{
lean_ctor_set(v___x_74_, 0, v___x_76_);
v___x_78_ = v___x_74_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v___x_76_);
v___x_78_ = v_reuseFailAlloc_79_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
return v___x_78_;
}
}
}
else
{
lean_object* v_a_81_; lean_object* v___x_83_; uint8_t v_isShared_84_; uint8_t v_isSharedCheck_88_; 
lean_dec(v_f_70_);
v_a_81_ = lean_ctor_get(v_x_71_, 0);
v_isSharedCheck_88_ = !lean_is_exclusive(v_x_71_);
if (v_isSharedCheck_88_ == 0)
{
v___x_83_ = v_x_71_;
v_isShared_84_ = v_isSharedCheck_88_;
goto v_resetjp_82_;
}
else
{
lean_inc(v_a_81_);
lean_dec(v_x_71_);
v___x_83_ = lean_box(0);
v_isShared_84_ = v_isSharedCheck_88_;
goto v_resetjp_82_;
}
v_resetjp_82_:
{
lean_object* v___x_86_; 
if (v_isShared_84_ == 0)
{
v___x_86_ = v___x_83_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v_a_81_);
v___x_86_ = v_reuseFailAlloc_87_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
return v___x_86_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Except_bind___redArg(lean_object* v_ma_89_, lean_object* v_f_90_){
_start:
{
if (lean_obj_tag(v_ma_89_) == 0)
{
lean_object* v_a_91_; lean_object* v___x_93_; uint8_t v_isShared_94_; uint8_t v_isSharedCheck_98_; 
lean_dec_ref(v_f_90_);
v_a_91_ = lean_ctor_get(v_ma_89_, 0);
v_isSharedCheck_98_ = !lean_is_exclusive(v_ma_89_);
if (v_isSharedCheck_98_ == 0)
{
v___x_93_ = v_ma_89_;
v_isShared_94_ = v_isSharedCheck_98_;
goto v_resetjp_92_;
}
else
{
lean_inc(v_a_91_);
lean_dec(v_ma_89_);
v___x_93_ = lean_box(0);
v_isShared_94_ = v_isSharedCheck_98_;
goto v_resetjp_92_;
}
v_resetjp_92_:
{
lean_object* v___x_96_; 
if (v_isShared_94_ == 0)
{
v___x_96_ = v___x_93_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_97_; 
v_reuseFailAlloc_97_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_97_, 0, v_a_91_);
v___x_96_ = v_reuseFailAlloc_97_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
return v___x_96_;
}
}
}
else
{
lean_object* v_a_99_; lean_object* v___x_100_; 
v_a_99_ = lean_ctor_get(v_ma_89_, 0);
lean_inc(v_a_99_);
lean_dec_ref_known(v_ma_89_, 1);
v___x_100_ = lean_apply_1(v_f_90_, v_a_99_);
return v___x_100_;
}
}
}
LEAN_EXPORT lean_object* l_Except_bind(lean_object* v_00_u03b5_101_, lean_object* v_00_u03b1_102_, lean_object* v_00_u03b2_103_, lean_object* v_ma_104_, lean_object* v_f_105_){
_start:
{
if (lean_obj_tag(v_ma_104_) == 0)
{
lean_object* v_a_106_; lean_object* v___x_108_; uint8_t v_isShared_109_; uint8_t v_isSharedCheck_113_; 
lean_dec_ref(v_f_105_);
v_a_106_ = lean_ctor_get(v_ma_104_, 0);
v_isSharedCheck_113_ = !lean_is_exclusive(v_ma_104_);
if (v_isSharedCheck_113_ == 0)
{
v___x_108_ = v_ma_104_;
v_isShared_109_ = v_isSharedCheck_113_;
goto v_resetjp_107_;
}
else
{
lean_inc(v_a_106_);
lean_dec(v_ma_104_);
v___x_108_ = lean_box(0);
v_isShared_109_ = v_isSharedCheck_113_;
goto v_resetjp_107_;
}
v_resetjp_107_:
{
lean_object* v___x_111_; 
if (v_isShared_109_ == 0)
{
v___x_111_ = v___x_108_;
goto v_reusejp_110_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v_a_106_);
v___x_111_ = v_reuseFailAlloc_112_;
goto v_reusejp_110_;
}
v_reusejp_110_:
{
return v___x_111_;
}
}
}
else
{
lean_object* v_a_114_; lean_object* v___x_115_; 
v_a_114_ = lean_ctor_get(v_ma_104_, 0);
lean_inc(v_a_114_);
lean_dec_ref_known(v_ma_104_, 1);
v___x_115_ = lean_apply_1(v_f_105_, v_a_114_);
return v___x_115_;
}
}
}
LEAN_EXPORT uint8_t l_Except_toBool___redArg(lean_object* v_x_116_){
_start:
{
if (lean_obj_tag(v_x_116_) == 0)
{
uint8_t v___x_117_; 
v___x_117_ = 0;
return v___x_117_;
}
else
{
uint8_t v___x_118_; 
v___x_118_ = 1;
return v___x_118_;
}
}
}
LEAN_EXPORT lean_object* l_Except_toBool___redArg___boxed(lean_object* v_x_119_){
_start:
{
uint8_t v_res_120_; lean_object* v_r_121_; 
v_res_120_ = l_Except_toBool___redArg(v_x_119_);
lean_dec_ref(v_x_119_);
v_r_121_ = lean_box(v_res_120_);
return v_r_121_;
}
}
LEAN_EXPORT uint8_t l_Except_toBool(lean_object* v_00_u03b5_122_, lean_object* v_00_u03b1_123_, lean_object* v_x_124_){
_start:
{
if (lean_obj_tag(v_x_124_) == 0)
{
uint8_t v___x_125_; 
v___x_125_ = 0;
return v___x_125_;
}
else
{
uint8_t v___x_126_; 
v___x_126_ = 1;
return v___x_126_;
}
}
}
LEAN_EXPORT lean_object* l_Except_toBool___boxed(lean_object* v_00_u03b5_127_, lean_object* v_00_u03b1_128_, lean_object* v_x_129_){
_start:
{
uint8_t v_res_130_; lean_object* v_r_131_; 
v_res_130_ = l_Except_toBool(v_00_u03b5_127_, v_00_u03b1_128_, v_x_129_);
lean_dec_ref(v_x_129_);
v_r_131_ = lean_box(v_res_130_);
return v_r_131_;
}
}
LEAN_EXPORT uint8_t l_Except_isOk___redArg(lean_object* v_a_132_){
_start:
{
if (lean_obj_tag(v_a_132_) == 0)
{
uint8_t v___x_133_; 
v___x_133_ = 0;
return v___x_133_;
}
else
{
uint8_t v___x_134_; 
v___x_134_ = 1;
return v___x_134_;
}
}
}
LEAN_EXPORT lean_object* l_Except_isOk___redArg___boxed(lean_object* v_a_135_){
_start:
{
uint8_t v_res_136_; lean_object* v_r_137_; 
v_res_136_ = l_Except_isOk___redArg(v_a_135_);
lean_dec_ref(v_a_135_);
v_r_137_ = lean_box(v_res_136_);
return v_r_137_;
}
}
LEAN_EXPORT uint8_t l_Except_isOk(lean_object* v_00_u03b5_138_, lean_object* v_00_u03b1_139_, lean_object* v_a_140_){
_start:
{
if (lean_obj_tag(v_a_140_) == 0)
{
uint8_t v___x_141_; 
v___x_141_ = 0;
return v___x_141_;
}
else
{
uint8_t v___x_142_; 
v___x_142_ = 1;
return v___x_142_;
}
}
}
LEAN_EXPORT lean_object* l_Except_isOk___boxed(lean_object* v_00_u03b5_143_, lean_object* v_00_u03b1_144_, lean_object* v_a_145_){
_start:
{
uint8_t v_res_146_; lean_object* v_r_147_; 
v_res_146_ = l_Except_isOk(v_00_u03b5_143_, v_00_u03b1_144_, v_a_145_);
lean_dec_ref(v_a_145_);
v_r_147_ = lean_box(v_res_146_);
return v_r_147_;
}
}
LEAN_EXPORT lean_object* l_Except_toOption___redArg(lean_object* v_x_148_){
_start:
{
if (lean_obj_tag(v_x_148_) == 0)
{
lean_object* v___x_149_; 
lean_dec_ref_known(v_x_148_, 1);
v___x_149_ = lean_box(0);
return v___x_149_;
}
else
{
lean_object* v_a_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_157_; 
v_a_150_ = lean_ctor_get(v_x_148_, 0);
v_isSharedCheck_157_ = !lean_is_exclusive(v_x_148_);
if (v_isSharedCheck_157_ == 0)
{
v___x_152_ = v_x_148_;
v_isShared_153_ = v_isSharedCheck_157_;
goto v_resetjp_151_;
}
else
{
lean_inc(v_a_150_);
lean_dec(v_x_148_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_157_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
lean_object* v___x_155_; 
if (v_isShared_153_ == 0)
{
v___x_155_ = v___x_152_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v_a_150_);
v___x_155_ = v_reuseFailAlloc_156_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
return v___x_155_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Except_toOption(lean_object* v_00_u03b5_158_, lean_object* v_00_u03b1_159_, lean_object* v_x_160_){
_start:
{
if (lean_obj_tag(v_x_160_) == 0)
{
lean_object* v___x_161_; 
lean_dec_ref_known(v_x_160_, 1);
v___x_161_ = lean_box(0);
return v___x_161_;
}
else
{
lean_object* v_a_162_; lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_169_; 
v_a_162_ = lean_ctor_get(v_x_160_, 0);
v_isSharedCheck_169_ = !lean_is_exclusive(v_x_160_);
if (v_isSharedCheck_169_ == 0)
{
v___x_164_ = v_x_160_;
v_isShared_165_ = v_isSharedCheck_169_;
goto v_resetjp_163_;
}
else
{
lean_inc(v_a_162_);
lean_dec(v_x_160_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_169_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v___x_167_; 
if (v_isShared_165_ == 0)
{
v___x_167_ = v___x_164_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v_a_162_);
v___x_167_ = v_reuseFailAlloc_168_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
return v___x_167_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Except_tryCatch___redArg(lean_object* v_ma_170_, lean_object* v_handle_171_){
_start:
{
if (lean_obj_tag(v_ma_170_) == 0)
{
lean_object* v_a_172_; lean_object* v___x_173_; 
v_a_172_ = lean_ctor_get(v_ma_170_, 0);
lean_inc(v_a_172_);
lean_dec_ref_known(v_ma_170_, 1);
v___x_173_ = lean_apply_1(v_handle_171_, v_a_172_);
return v___x_173_;
}
else
{
lean_dec_ref(v_handle_171_);
return v_ma_170_;
}
}
}
LEAN_EXPORT lean_object* l_Except_tryCatch(lean_object* v_00_u03b5_174_, lean_object* v_00_u03b1_175_, lean_object* v_ma_176_, lean_object* v_handle_177_){
_start:
{
if (lean_obj_tag(v_ma_176_) == 0)
{
lean_object* v_a_178_; lean_object* v___x_179_; 
v_a_178_ = lean_ctor_get(v_ma_176_, 0);
lean_inc(v_a_178_);
lean_dec_ref_known(v_ma_176_, 1);
v___x_179_ = lean_apply_1(v_handle_177_, v_a_178_);
return v___x_179_;
}
else
{
lean_dec_ref(v_handle_177_);
return v_ma_176_;
}
}
}
LEAN_EXPORT lean_object* l_Except_orElseLazy___redArg(lean_object* v_x_180_, lean_object* v_y_181_){
_start:
{
if (lean_obj_tag(v_x_180_) == 0)
{
lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_182_ = lean_box(0);
v___x_183_ = lean_apply_1(v_y_181_, v___x_182_);
return v___x_183_;
}
else
{
lean_dec_ref(v_y_181_);
lean_inc_ref(v_x_180_);
return v_x_180_;
}
}
}
LEAN_EXPORT lean_object* l_Except_orElseLazy___redArg___boxed(lean_object* v_x_184_, lean_object* v_y_185_){
_start:
{
lean_object* v_res_186_; 
v_res_186_ = l_Except_orElseLazy___redArg(v_x_184_, v_y_185_);
lean_dec_ref(v_x_184_);
return v_res_186_;
}
}
LEAN_EXPORT lean_object* l_Except_orElseLazy(lean_object* v_00_u03b5_187_, lean_object* v_00_u03b1_188_, lean_object* v_x_189_, lean_object* v_y_190_){
_start:
{
lean_object* v___x_191_; 
v___x_191_ = l_Except_orElseLazy___redArg(v_x_189_, v_y_190_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_Except_orElseLazy___boxed(lean_object* v_00_u03b5_192_, lean_object* v_00_u03b1_193_, lean_object* v_x_194_, lean_object* v_y_195_){
_start:
{
lean_object* v_res_196_; 
v_res_196_ = l_Except_orElseLazy(v_00_u03b5_192_, v_00_u03b1_193_, v_x_194_, v_y_195_);
lean_dec_ref(v_x_194_);
return v_res_196_;
}
}
LEAN_EXPORT lean_object* l_Except_instMonad___redArg___lam__0(lean_object* v_00_u03b1_197_, lean_object* v_00_u03b2_198_, lean_object* v___y_199_, lean_object* v___y_200_){
_start:
{
if (lean_obj_tag(v___y_200_) == 0)
{
lean_object* v_a_201_; lean_object* v___x_203_; uint8_t v_isShared_204_; uint8_t v_isSharedCheck_208_; 
lean_dec(v___y_199_);
v_a_201_ = lean_ctor_get(v___y_200_, 0);
v_isSharedCheck_208_ = !lean_is_exclusive(v___y_200_);
if (v_isSharedCheck_208_ == 0)
{
v___x_203_ = v___y_200_;
v_isShared_204_ = v_isSharedCheck_208_;
goto v_resetjp_202_;
}
else
{
lean_inc(v_a_201_);
lean_dec(v___y_200_);
v___x_203_ = lean_box(0);
v_isShared_204_ = v_isSharedCheck_208_;
goto v_resetjp_202_;
}
v_resetjp_202_:
{
lean_object* v___x_206_; 
if (v_isShared_204_ == 0)
{
v___x_206_ = v___x_203_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v_a_201_);
v___x_206_ = v_reuseFailAlloc_207_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
return v___x_206_;
}
}
}
else
{
lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_215_; 
v_isSharedCheck_215_ = !lean_is_exclusive(v___y_200_);
if (v_isSharedCheck_215_ == 0)
{
lean_object* v_unused_216_; 
v_unused_216_ = lean_ctor_get(v___y_200_, 0);
lean_dec(v_unused_216_);
v___x_210_ = v___y_200_;
v_isShared_211_ = v_isSharedCheck_215_;
goto v_resetjp_209_;
}
else
{
lean_dec(v___y_200_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_215_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_213_; 
if (v_isShared_211_ == 0)
{
lean_ctor_set(v___x_210_, 0, v___y_199_);
v___x_213_ = v___x_210_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___y_199_);
v___x_213_ = v_reuseFailAlloc_214_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
return v___x_213_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Except_instMonad___redArg___lam__1(lean_object* v_00_u03b1_217_, lean_object* v_00_u03b2_218_, lean_object* v_f_219_, lean_object* v_x_220_){
_start:
{
if (lean_obj_tag(v_f_219_) == 0)
{
lean_object* v_a_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_228_; 
lean_dec_ref(v_x_220_);
v_a_221_ = lean_ctor_get(v_f_219_, 0);
v_isSharedCheck_228_ = !lean_is_exclusive(v_f_219_);
if (v_isSharedCheck_228_ == 0)
{
v___x_223_ = v_f_219_;
v_isShared_224_ = v_isSharedCheck_228_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_a_221_);
lean_dec(v_f_219_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_228_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v___x_226_; 
if (v_isShared_224_ == 0)
{
v___x_226_ = v___x_223_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v_a_221_);
v___x_226_ = v_reuseFailAlloc_227_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
return v___x_226_;
}
}
}
else
{
lean_object* v_a_229_; lean_object* v___x_230_; lean_object* v___x_231_; 
v_a_229_ = lean_ctor_get(v_f_219_, 0);
lean_inc(v_a_229_);
lean_dec_ref_known(v_f_219_, 1);
v___x_230_ = lean_box(0);
v___x_231_ = lean_apply_1(v_x_220_, v___x_230_);
if (lean_obj_tag(v___x_231_) == 0)
{
lean_object* v_a_232_; lean_object* v___x_234_; uint8_t v_isShared_235_; uint8_t v_isSharedCheck_239_; 
lean_dec(v_a_229_);
v_a_232_ = lean_ctor_get(v___x_231_, 0);
v_isSharedCheck_239_ = !lean_is_exclusive(v___x_231_);
if (v_isSharedCheck_239_ == 0)
{
v___x_234_ = v___x_231_;
v_isShared_235_ = v_isSharedCheck_239_;
goto v_resetjp_233_;
}
else
{
lean_inc(v_a_232_);
lean_dec(v___x_231_);
v___x_234_ = lean_box(0);
v_isShared_235_ = v_isSharedCheck_239_;
goto v_resetjp_233_;
}
v_resetjp_233_:
{
lean_object* v___x_237_; 
if (v_isShared_235_ == 0)
{
v___x_237_ = v___x_234_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v_a_232_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
return v___x_237_;
}
}
}
else
{
lean_object* v_a_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_248_; 
v_a_240_ = lean_ctor_get(v___x_231_, 0);
v_isSharedCheck_248_ = !lean_is_exclusive(v___x_231_);
if (v_isSharedCheck_248_ == 0)
{
v___x_242_ = v___x_231_;
v_isShared_243_ = v_isSharedCheck_248_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_a_240_);
lean_dec(v___x_231_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_248_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v___x_244_; lean_object* v___x_246_; 
v___x_244_ = lean_apply_1(v_a_229_, v_a_240_);
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 0, v___x_244_);
v___x_246_ = v___x_242_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v___x_244_);
v___x_246_ = v_reuseFailAlloc_247_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
return v___x_246_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Except_instMonad___redArg___lam__2(lean_object* v_00_u03b1_249_, lean_object* v_00_u03b2_250_, lean_object* v_x_251_, lean_object* v_y_252_){
_start:
{
if (lean_obj_tag(v_x_251_) == 0)
{
lean_dec_ref(v_y_252_);
lean_inc_ref(v_x_251_);
return v_x_251_;
}
else
{
lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_253_ = lean_box(0);
v___x_254_ = lean_apply_1(v_y_252_, v___x_253_);
if (lean_obj_tag(v___x_254_) == 0)
{
lean_object* v_a_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_262_; 
v_a_255_ = lean_ctor_get(v___x_254_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v___x_254_);
if (v_isSharedCheck_262_ == 0)
{
v___x_257_ = v___x_254_;
v_isShared_258_ = v_isSharedCheck_262_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_a_255_);
lean_dec(v___x_254_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_262_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_260_; 
if (v_isShared_258_ == 0)
{
v___x_260_ = v___x_257_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v_a_255_);
v___x_260_ = v_reuseFailAlloc_261_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
return v___x_260_;
}
}
}
else
{
lean_dec_ref_known(v___x_254_, 1);
lean_inc_ref(v_x_251_);
return v_x_251_;
}
}
}
}
LEAN_EXPORT lean_object* l_Except_instMonad___redArg___lam__2___boxed(lean_object* v_00_u03b1_263_, lean_object* v_00_u03b2_264_, lean_object* v_x_265_, lean_object* v_y_266_){
_start:
{
lean_object* v_res_267_; 
v_res_267_ = l_Except_instMonad___redArg___lam__2(v_00_u03b1_263_, v_00_u03b2_264_, v_x_265_, v_y_266_);
lean_dec_ref(v_x_265_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l_Except_instMonad___redArg___lam__3(lean_object* v_00_u03b1_268_, lean_object* v_00_u03b2_269_, lean_object* v_x_270_, lean_object* v_y_271_){
_start:
{
if (lean_obj_tag(v_x_270_) == 0)
{
lean_object* v_a_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_279_; 
lean_dec_ref(v_y_271_);
v_a_272_ = lean_ctor_get(v_x_270_, 0);
v_isSharedCheck_279_ = !lean_is_exclusive(v_x_270_);
if (v_isSharedCheck_279_ == 0)
{
v___x_274_ = v_x_270_;
v_isShared_275_ = v_isSharedCheck_279_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_a_272_);
lean_dec(v_x_270_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_279_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_277_; 
if (v_isShared_275_ == 0)
{
v___x_277_ = v___x_274_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v_a_272_);
v___x_277_ = v_reuseFailAlloc_278_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
return v___x_277_;
}
}
}
else
{
lean_object* v___x_280_; lean_object* v___x_281_; 
lean_dec_ref_known(v_x_270_, 1);
v___x_280_ = lean_box(0);
v___x_281_ = lean_apply_1(v_y_271_, v___x_280_);
return v___x_281_;
}
}
}
LEAN_EXPORT lean_object* l_Except_instMonad___redArg(){
_start:
{
lean_object* v___x_302_; 
v___x_302_ = ((lean_object*)(l_Except_instMonad___redArg___closed__9));
return v___x_302_;
}
}
LEAN_EXPORT lean_object* l_Except_instMonad___redArg___boxed(lean_object* v___dummy_303_){
_start:
{
lean_object* v_res_304_; 
v_res_304_ = l_Except_instMonad___redArg();
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l_Except_instMonad(lean_object* v_00_u03b5_305_){
_start:
{
lean_object* v___x_306_; 
v___x_306_ = ((lean_object*)(l_Except_instMonad___redArg___closed__9));
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_mk___redArg(lean_object* v_x_307_){
_start:
{
lean_inc(v_x_307_);
return v_x_307_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_mk___redArg___boxed(lean_object* v_x_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_ExceptT_mk___redArg(v_x_308_);
lean_dec(v_x_308_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_mk(lean_object* v_00_u03b5_310_, lean_object* v_m_311_, lean_object* v_00_u03b1_312_, lean_object* v_x_313_){
_start:
{
lean_inc(v_x_313_);
return v_x_313_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_mk___boxed(lean_object* v_00_u03b5_314_, lean_object* v_m_315_, lean_object* v_00_u03b1_316_, lean_object* v_x_317_){
_start:
{
lean_object* v_res_318_; 
v_res_318_ = l_ExceptT_mk(v_00_u03b5_314_, v_m_315_, v_00_u03b1_316_, v_x_317_);
lean_dec(v_x_317_);
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_run___redArg(lean_object* v_x_319_){
_start:
{
lean_inc(v_x_319_);
return v_x_319_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_run___redArg___boxed(lean_object* v_x_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_ExceptT_run___redArg(v_x_320_);
lean_dec(v_x_320_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_run(lean_object* v_00_u03b5_322_, lean_object* v_m_323_, lean_object* v_00_u03b1_324_, lean_object* v_x_325_){
_start:
{
lean_inc(v_x_325_);
return v_x_325_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_run___boxed(lean_object* v_00_u03b5_326_, lean_object* v_m_327_, lean_object* v_00_u03b1_328_, lean_object* v_x_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_ExceptT_run(v_00_u03b5_326_, v_m_327_, v_00_u03b1_328_, v_x_329_);
lean_dec(v_x_329_);
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_runK___redArg___lam__0(lean_object* v_error_331_, lean_object* v_ok_332_, lean_object* v_x_333_){
_start:
{
if (lean_obj_tag(v_x_333_) == 0)
{
lean_object* v_a_334_; lean_object* v___x_335_; 
lean_dec(v_ok_332_);
v_a_334_ = lean_ctor_get(v_x_333_, 0);
lean_inc(v_a_334_);
lean_dec_ref_known(v_x_333_, 1);
v___x_335_ = lean_apply_1(v_error_331_, v_a_334_);
return v___x_335_;
}
else
{
lean_object* v_a_336_; lean_object* v___x_337_; 
lean_dec(v_error_331_);
v_a_336_ = lean_ctor_get(v_x_333_, 0);
lean_inc(v_a_336_);
lean_dec_ref_known(v_x_333_, 1);
v___x_337_ = lean_apply_1(v_ok_332_, v_a_336_);
return v___x_337_;
}
}
}
LEAN_EXPORT lean_object* l_ExceptT_runK___redArg(lean_object* v_inst_338_, lean_object* v_x_339_, lean_object* v_ok_340_, lean_object* v_error_341_){
_start:
{
lean_object* v_toBind_342_; lean_object* v___f_343_; lean_object* v___x_344_; 
v_toBind_342_ = lean_ctor_get(v_inst_338_, 1);
lean_inc(v_toBind_342_);
lean_dec_ref(v_inst_338_);
v___f_343_ = lean_alloc_closure((void*)(l_ExceptT_runK___redArg___lam__0), 3, 2);
lean_closure_set(v___f_343_, 0, v_error_341_);
lean_closure_set(v___f_343_, 1, v_ok_340_);
v___x_344_ = lean_apply_4(v_toBind_342_, lean_box(0), lean_box(0), v_x_339_, v___f_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_runK(lean_object* v_m_345_, lean_object* v_00_u03b5_346_, lean_object* v_00_u03b1_347_, lean_object* v_00_u03b2_348_, lean_object* v_inst_349_, lean_object* v_x_350_, lean_object* v_ok_351_, lean_object* v_error_352_){
_start:
{
lean_object* v_toBind_353_; lean_object* v___f_354_; lean_object* v___x_355_; 
v_toBind_353_ = lean_ctor_get(v_inst_349_, 1);
lean_inc(v_toBind_353_);
lean_dec_ref(v_inst_349_);
v___f_354_ = lean_alloc_closure((void*)(l_ExceptT_runK___redArg___lam__0), 3, 2);
lean_closure_set(v___f_354_, 0, v_error_352_);
lean_closure_set(v___f_354_, 1, v_ok_351_);
v___x_355_ = lean_apply_4(v_toBind_353_, lean_box(0), lean_box(0), v_x_350_, v___f_354_);
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_runCatch___redArg___lam__0(lean_object* v_toPure_356_, lean_object* v_x_357_){
_start:
{
lean_object* v_a_358_; lean_object* v___x_359_; 
v_a_358_ = lean_ctor_get(v_x_357_, 0);
lean_inc(v_a_358_);
lean_dec_ref(v_x_357_);
v___x_359_ = lean_apply_2(v_toPure_356_, lean_box(0), v_a_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_runCatch___redArg(lean_object* v_inst_360_, lean_object* v_x_361_){
_start:
{
lean_object* v_toApplicative_362_; lean_object* v_toBind_363_; lean_object* v_toPure_364_; lean_object* v___f_365_; lean_object* v___x_366_; 
v_toApplicative_362_ = lean_ctor_get(v_inst_360_, 0);
lean_inc_ref(v_toApplicative_362_);
v_toBind_363_ = lean_ctor_get(v_inst_360_, 1);
lean_inc(v_toBind_363_);
lean_dec_ref(v_inst_360_);
v_toPure_364_ = lean_ctor_get(v_toApplicative_362_, 1);
lean_inc(v_toPure_364_);
lean_dec_ref(v_toApplicative_362_);
v___f_365_ = lean_alloc_closure((void*)(l_ExceptT_runCatch___redArg___lam__0), 2, 1);
lean_closure_set(v___f_365_, 0, v_toPure_364_);
v___x_366_ = lean_apply_4(v_toBind_363_, lean_box(0), lean_box(0), v_x_361_, v___f_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_runCatch(lean_object* v_m_367_, lean_object* v_00_u03b1_368_, lean_object* v_inst_369_, lean_object* v_x_370_){
_start:
{
lean_object* v_toApplicative_371_; lean_object* v_toBind_372_; lean_object* v_toPure_373_; lean_object* v___f_374_; lean_object* v___x_375_; 
v_toApplicative_371_ = lean_ctor_get(v_inst_369_, 0);
lean_inc_ref(v_toApplicative_371_);
v_toBind_372_ = lean_ctor_get(v_inst_369_, 1);
lean_inc(v_toBind_372_);
lean_dec_ref(v_inst_369_);
v_toPure_373_ = lean_ctor_get(v_toApplicative_371_, 1);
lean_inc(v_toPure_373_);
lean_dec_ref(v_toApplicative_371_);
v___f_374_ = lean_alloc_closure((void*)(l_ExceptT_runCatch___redArg___lam__0), 2, 1);
lean_closure_set(v___f_374_, 0, v_toPure_373_);
v___x_375_ = lean_apply_4(v_toBind_372_, lean_box(0), lean_box(0), v_x_370_, v___f_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_pure___redArg(lean_object* v_inst_376_, lean_object* v_a_377_){
_start:
{
lean_object* v_toApplicative_378_; lean_object* v_toPure_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v_toApplicative_378_ = lean_ctor_get(v_inst_376_, 0);
lean_inc_ref(v_toApplicative_378_);
lean_dec_ref(v_inst_376_);
v_toPure_379_ = lean_ctor_get(v_toApplicative_378_, 1);
lean_inc(v_toPure_379_);
lean_dec_ref(v_toApplicative_378_);
v___x_380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_380_, 0, v_a_377_);
v___x_381_ = lean_apply_2(v_toPure_379_, lean_box(0), v___x_380_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_pure(lean_object* v_00_u03b5_382_, lean_object* v_m_383_, lean_object* v_inst_384_, lean_object* v_00_u03b1_385_, lean_object* v_a_386_){
_start:
{
lean_object* v_toApplicative_387_; lean_object* v_toPure_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v_toApplicative_387_ = lean_ctor_get(v_inst_384_, 0);
lean_inc_ref(v_toApplicative_387_);
lean_dec_ref(v_inst_384_);
v_toPure_388_ = lean_ctor_get(v_toApplicative_387_, 1);
lean_inc(v_toPure_388_);
lean_dec_ref(v_toApplicative_387_);
v___x_389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_389_, 0, v_a_386_);
v___x_390_ = lean_apply_2(v_toPure_388_, lean_box(0), v___x_389_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_bindCont___redArg(lean_object* v_inst_391_, lean_object* v_f_392_, lean_object* v_x_393_){
_start:
{
lean_object* v_toApplicative_394_; 
v_toApplicative_394_ = lean_ctor_get(v_inst_391_, 0);
lean_inc_ref(v_toApplicative_394_);
lean_dec_ref(v_inst_391_);
if (lean_obj_tag(v_x_393_) == 0)
{
lean_object* v_toPure_395_; lean_object* v_a_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_404_; 
lean_dec(v_f_392_);
v_toPure_395_ = lean_ctor_get(v_toApplicative_394_, 1);
lean_inc(v_toPure_395_);
lean_dec_ref(v_toApplicative_394_);
v_a_396_ = lean_ctor_get(v_x_393_, 0);
v_isSharedCheck_404_ = !lean_is_exclusive(v_x_393_);
if (v_isSharedCheck_404_ == 0)
{
v___x_398_ = v_x_393_;
v_isShared_399_ = v_isSharedCheck_404_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_a_396_);
lean_dec(v_x_393_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_404_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v___x_401_; 
if (v_isShared_399_ == 0)
{
v___x_401_ = v___x_398_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_a_396_);
v___x_401_ = v_reuseFailAlloc_403_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
lean_object* v___x_402_; 
v___x_402_ = lean_apply_2(v_toPure_395_, lean_box(0), v___x_401_);
return v___x_402_;
}
}
}
else
{
lean_object* v_a_405_; lean_object* v___x_406_; 
lean_dec_ref(v_toApplicative_394_);
v_a_405_ = lean_ctor_get(v_x_393_, 0);
lean_inc(v_a_405_);
lean_dec_ref_known(v_x_393_, 1);
v___x_406_ = lean_apply_1(v_f_392_, v_a_405_);
return v___x_406_;
}
}
}
LEAN_EXPORT lean_object* l_ExceptT_bindCont(lean_object* v_00_u03b5_407_, lean_object* v_m_408_, lean_object* v_inst_409_, lean_object* v_00_u03b1_410_, lean_object* v_00_u03b2_411_, lean_object* v_f_412_, lean_object* v_x_413_){
_start:
{
lean_object* v_toApplicative_414_; 
v_toApplicative_414_ = lean_ctor_get(v_inst_409_, 0);
lean_inc_ref(v_toApplicative_414_);
lean_dec_ref(v_inst_409_);
if (lean_obj_tag(v_x_413_) == 0)
{
lean_object* v_toPure_415_; lean_object* v_a_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_424_; 
lean_dec(v_f_412_);
v_toPure_415_ = lean_ctor_get(v_toApplicative_414_, 1);
lean_inc(v_toPure_415_);
lean_dec_ref(v_toApplicative_414_);
v_a_416_ = lean_ctor_get(v_x_413_, 0);
v_isSharedCheck_424_ = !lean_is_exclusive(v_x_413_);
if (v_isSharedCheck_424_ == 0)
{
v___x_418_ = v_x_413_;
v_isShared_419_ = v_isSharedCheck_424_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_a_416_);
lean_dec(v_x_413_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_424_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
lean_object* v___x_421_; 
if (v_isShared_419_ == 0)
{
v___x_421_ = v___x_418_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v_a_416_);
v___x_421_ = v_reuseFailAlloc_423_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
lean_object* v___x_422_; 
v___x_422_ = lean_apply_2(v_toPure_415_, lean_box(0), v___x_421_);
return v___x_422_;
}
}
}
else
{
lean_object* v_a_425_; lean_object* v___x_426_; 
lean_dec_ref(v_toApplicative_414_);
v_a_425_ = lean_ctor_get(v_x_413_, 0);
lean_inc(v_a_425_);
lean_dec_ref_known(v_x_413_, 1);
v___x_426_ = lean_apply_1(v_f_412_, v_a_425_);
return v___x_426_;
}
}
}
LEAN_EXPORT lean_object* l_ExceptT_bind___redArg(lean_object* v_inst_427_, lean_object* v_ma_428_, lean_object* v_f_429_){
_start:
{
lean_object* v_toBind_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
v_toBind_430_ = lean_ctor_get(v_inst_427_, 1);
lean_inc(v_toBind_430_);
v___x_431_ = lean_alloc_closure((void*)(l_ExceptT_bindCont), 7, 6);
lean_closure_set(v___x_431_, 0, lean_box(0));
lean_closure_set(v___x_431_, 1, lean_box(0));
lean_closure_set(v___x_431_, 2, v_inst_427_);
lean_closure_set(v___x_431_, 3, lean_box(0));
lean_closure_set(v___x_431_, 4, lean_box(0));
lean_closure_set(v___x_431_, 5, v_f_429_);
v___x_432_ = lean_apply_4(v_toBind_430_, lean_box(0), lean_box(0), v_ma_428_, v___x_431_);
return v___x_432_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_bind(lean_object* v_00_u03b5_433_, lean_object* v_m_434_, lean_object* v_inst_435_, lean_object* v_00_u03b1_436_, lean_object* v_00_u03b2_437_, lean_object* v_ma_438_, lean_object* v_f_439_){
_start:
{
lean_object* v_toBind_440_; lean_object* v___x_441_; lean_object* v___x_442_; 
v_toBind_440_ = lean_ctor_get(v_inst_435_, 1);
lean_inc(v_toBind_440_);
v___x_441_ = lean_alloc_closure((void*)(l_ExceptT_bindCont), 7, 6);
lean_closure_set(v___x_441_, 0, lean_box(0));
lean_closure_set(v___x_441_, 1, lean_box(0));
lean_closure_set(v___x_441_, 2, v_inst_435_);
lean_closure_set(v___x_441_, 3, lean_box(0));
lean_closure_set(v___x_441_, 4, lean_box(0));
lean_closure_set(v___x_441_, 5, v_f_439_);
v___x_442_ = lean_apply_4(v_toBind_440_, lean_box(0), lean_box(0), v_ma_438_, v___x_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_map___redArg___lam__0(lean_object* v_toPure_443_, lean_object* v_f_444_, lean_object* v_a_445_){
_start:
{
if (lean_obj_tag(v_a_445_) == 0)
{
lean_object* v_a_446_; lean_object* v___x_448_; uint8_t v_isShared_449_; uint8_t v_isSharedCheck_454_; 
lean_dec(v_f_444_);
v_a_446_ = lean_ctor_get(v_a_445_, 0);
v_isSharedCheck_454_ = !lean_is_exclusive(v_a_445_);
if (v_isSharedCheck_454_ == 0)
{
v___x_448_ = v_a_445_;
v_isShared_449_ = v_isSharedCheck_454_;
goto v_resetjp_447_;
}
else
{
lean_inc(v_a_446_);
lean_dec(v_a_445_);
v___x_448_ = lean_box(0);
v_isShared_449_ = v_isSharedCheck_454_;
goto v_resetjp_447_;
}
v_resetjp_447_:
{
lean_object* v___x_451_; 
if (v_isShared_449_ == 0)
{
v___x_451_ = v___x_448_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_a_446_);
v___x_451_ = v_reuseFailAlloc_453_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
lean_object* v___x_452_; 
v___x_452_ = lean_apply_2(v_toPure_443_, lean_box(0), v___x_451_);
return v___x_452_;
}
}
}
else
{
lean_object* v_a_455_; lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_464_; 
v_a_455_ = lean_ctor_get(v_a_445_, 0);
v_isSharedCheck_464_ = !lean_is_exclusive(v_a_445_);
if (v_isSharedCheck_464_ == 0)
{
v___x_457_ = v_a_445_;
v_isShared_458_ = v_isSharedCheck_464_;
goto v_resetjp_456_;
}
else
{
lean_inc(v_a_455_);
lean_dec(v_a_445_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_464_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___x_459_; lean_object* v___x_461_; 
v___x_459_ = lean_apply_1(v_f_444_, v_a_455_);
if (v_isShared_458_ == 0)
{
lean_ctor_set(v___x_457_, 0, v___x_459_);
v___x_461_ = v___x_457_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v___x_459_);
v___x_461_ = v_reuseFailAlloc_463_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
lean_object* v___x_462_; 
v___x_462_ = lean_apply_2(v_toPure_443_, lean_box(0), v___x_461_);
return v___x_462_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_ExceptT_map___redArg(lean_object* v_inst_465_, lean_object* v_f_466_, lean_object* v_x_467_){
_start:
{
lean_object* v_toApplicative_468_; lean_object* v_toBind_469_; lean_object* v_toPure_470_; lean_object* v___f_471_; lean_object* v___x_472_; 
v_toApplicative_468_ = lean_ctor_get(v_inst_465_, 0);
lean_inc_ref(v_toApplicative_468_);
v_toBind_469_ = lean_ctor_get(v_inst_465_, 1);
lean_inc(v_toBind_469_);
lean_dec_ref(v_inst_465_);
v_toPure_470_ = lean_ctor_get(v_toApplicative_468_, 1);
lean_inc(v_toPure_470_);
lean_dec_ref(v_toApplicative_468_);
v___f_471_ = lean_alloc_closure((void*)(l_ExceptT_map___redArg___lam__0), 3, 2);
lean_closure_set(v___f_471_, 0, v_toPure_470_);
lean_closure_set(v___f_471_, 1, v_f_466_);
v___x_472_ = lean_apply_4(v_toBind_469_, lean_box(0), lean_box(0), v_x_467_, v___f_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_map(lean_object* v_00_u03b5_473_, lean_object* v_m_474_, lean_object* v_inst_475_, lean_object* v_00_u03b1_476_, lean_object* v_00_u03b2_477_, lean_object* v_f_478_, lean_object* v_x_479_){
_start:
{
lean_object* v_toApplicative_480_; lean_object* v_toBind_481_; lean_object* v_toPure_482_; lean_object* v___f_483_; lean_object* v___x_484_; 
v_toApplicative_480_ = lean_ctor_get(v_inst_475_, 0);
lean_inc_ref(v_toApplicative_480_);
v_toBind_481_ = lean_ctor_get(v_inst_475_, 1);
lean_inc(v_toBind_481_);
lean_dec_ref(v_inst_475_);
v_toPure_482_ = lean_ctor_get(v_toApplicative_480_, 1);
lean_inc(v_toPure_482_);
lean_dec_ref(v_toApplicative_480_);
v___f_483_ = lean_alloc_closure((void*)(l_ExceptT_map___redArg___lam__0), 3, 2);
lean_closure_set(v___f_483_, 0, v_toPure_482_);
lean_closure_set(v___f_483_, 1, v_f_478_);
v___x_484_ = lean_apply_4(v_toBind_481_, lean_box(0), lean_box(0), v_x_479_, v___f_483_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_lift___redArg___lam__0(lean_object* v_a_485_){
_start:
{
lean_object* v___x_486_; 
v___x_486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_486_, 0, v_a_485_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_lift___redArg(lean_object* v_inst_488_, lean_object* v_t_489_){
_start:
{
lean_object* v_toApplicative_490_; lean_object* v_toFunctor_491_; lean_object* v_map_492_; lean_object* v___f_493_; lean_object* v___x_494_; 
v_toApplicative_490_ = lean_ctor_get(v_inst_488_, 0);
lean_inc_ref(v_toApplicative_490_);
lean_dec_ref(v_inst_488_);
v_toFunctor_491_ = lean_ctor_get(v_toApplicative_490_, 0);
lean_inc_ref(v_toFunctor_491_);
lean_dec_ref(v_toApplicative_490_);
v_map_492_ = lean_ctor_get(v_toFunctor_491_, 0);
lean_inc(v_map_492_);
lean_dec_ref(v_toFunctor_491_);
v___f_493_ = ((lean_object*)(l_ExceptT_lift___redArg___closed__0));
v___x_494_ = lean_apply_4(v_map_492_, lean_box(0), lean_box(0), v___f_493_, v_t_489_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_lift(lean_object* v_00_u03b5_495_, lean_object* v_m_496_, lean_object* v_inst_497_, lean_object* v_00_u03b1_498_, lean_object* v_t_499_){
_start:
{
lean_object* v_toApplicative_500_; lean_object* v_toFunctor_501_; lean_object* v_map_502_; lean_object* v___f_503_; lean_object* v___x_504_; 
v_toApplicative_500_ = lean_ctor_get(v_inst_497_, 0);
lean_inc_ref(v_toApplicative_500_);
lean_dec_ref(v_inst_497_);
v_toFunctor_501_ = lean_ctor_get(v_toApplicative_500_, 0);
lean_inc_ref(v_toFunctor_501_);
lean_dec_ref(v_toApplicative_500_);
v_map_502_ = lean_ctor_get(v_toFunctor_501_, 0);
lean_inc(v_map_502_);
lean_dec_ref(v_toFunctor_501_);
v___f_503_ = ((lean_object*)(l_ExceptT_lift___redArg___closed__0));
v___x_504_ = lean_apply_4(v_map_502_, lean_box(0), lean_box(0), v___f_503_, v_t_499_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonadLiftExcept___redArg___lam__0(lean_object* v_toPure_505_, lean_object* v_00_u03b1_506_, lean_object* v_e_507_){
_start:
{
lean_object* v___x_508_; 
v___x_508_ = lean_apply_2(v_toPure_505_, lean_box(0), v_e_507_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonadLiftExcept___redArg(lean_object* v_inst_509_){
_start:
{
lean_object* v_toApplicative_510_; lean_object* v_toPure_511_; lean_object* v___f_512_; 
v_toApplicative_510_ = lean_ctor_get(v_inst_509_, 0);
lean_inc_ref(v_toApplicative_510_);
lean_dec_ref(v_inst_509_);
v_toPure_511_ = lean_ctor_get(v_toApplicative_510_, 1);
lean_inc(v_toPure_511_);
lean_dec_ref(v_toApplicative_510_);
v___f_512_ = lean_alloc_closure((void*)(l_ExceptT_instMonadLiftExcept___redArg___lam__0), 3, 1);
lean_closure_set(v___f_512_, 0, v_toPure_511_);
return v___f_512_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonadLiftExcept(lean_object* v_00_u03b5_513_, lean_object* v_m_514_, lean_object* v_inst_515_){
_start:
{
lean_object* v_toApplicative_516_; lean_object* v_toPure_517_; lean_object* v___f_518_; 
v_toApplicative_516_ = lean_ctor_get(v_inst_515_, 0);
lean_inc_ref(v_toApplicative_516_);
lean_dec_ref(v_inst_515_);
v_toPure_517_ = lean_ctor_get(v_toApplicative_516_, 1);
lean_inc(v_toPure_517_);
lean_dec_ref(v_toApplicative_516_);
v___f_518_ = lean_alloc_closure((void*)(l_ExceptT_instMonadLiftExcept___redArg___lam__0), 3, 1);
lean_closure_set(v___f_518_, 0, v_toPure_517_);
return v___f_518_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonadLift___redArg(lean_object* v_inst_519_){
_start:
{
lean_object* v___x_520_; 
v___x_520_ = lean_alloc_closure((void*)(l_ExceptT_lift), 5, 3);
lean_closure_set(v___x_520_, 0, lean_box(0));
lean_closure_set(v___x_520_, 1, lean_box(0));
lean_closure_set(v___x_520_, 2, v_inst_519_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonadLift(lean_object* v_00_u03b5_521_, lean_object* v_m_522_, lean_object* v_inst_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = lean_alloc_closure((void*)(l_ExceptT_lift), 5, 3);
lean_closure_set(v___x_524_, 0, lean_box(0));
lean_closure_set(v___x_524_, 1, lean_box(0));
lean_closure_set(v___x_524_, 2, v_inst_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_tryCatch___redArg___lam__0(lean_object* v_handle_525_, lean_object* v_toPure_526_, lean_object* v_res_527_){
_start:
{
if (lean_obj_tag(v_res_527_) == 0)
{
lean_object* v_a_528_; lean_object* v___x_529_; 
lean_dec(v_toPure_526_);
v_a_528_ = lean_ctor_get(v_res_527_, 0);
lean_inc(v_a_528_);
lean_dec_ref_known(v_res_527_, 1);
v___x_529_ = lean_apply_1(v_handle_525_, v_a_528_);
return v___x_529_;
}
else
{
lean_object* v___x_530_; 
lean_dec(v_handle_525_);
v___x_530_ = lean_apply_2(v_toPure_526_, lean_box(0), v_res_527_);
return v___x_530_;
}
}
}
LEAN_EXPORT lean_object* l_ExceptT_tryCatch___redArg(lean_object* v_inst_531_, lean_object* v_ma_532_, lean_object* v_handle_533_){
_start:
{
lean_object* v_toApplicative_534_; lean_object* v_toBind_535_; lean_object* v_toPure_536_; lean_object* v___f_537_; lean_object* v___x_538_; 
v_toApplicative_534_ = lean_ctor_get(v_inst_531_, 0);
lean_inc_ref(v_toApplicative_534_);
v_toBind_535_ = lean_ctor_get(v_inst_531_, 1);
lean_inc(v_toBind_535_);
lean_dec_ref(v_inst_531_);
v_toPure_536_ = lean_ctor_get(v_toApplicative_534_, 1);
lean_inc(v_toPure_536_);
lean_dec_ref(v_toApplicative_534_);
v___f_537_ = lean_alloc_closure((void*)(l_ExceptT_tryCatch___redArg___lam__0), 3, 2);
lean_closure_set(v___f_537_, 0, v_handle_533_);
lean_closure_set(v___f_537_, 1, v_toPure_536_);
v___x_538_ = lean_apply_4(v_toBind_535_, lean_box(0), lean_box(0), v_ma_532_, v___f_537_);
return v___x_538_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_tryCatch(lean_object* v_00_u03b5_539_, lean_object* v_m_540_, lean_object* v_inst_541_, lean_object* v_00_u03b1_542_, lean_object* v_ma_543_, lean_object* v_handle_544_){
_start:
{
lean_object* v_toApplicative_545_; lean_object* v_toBind_546_; lean_object* v_toPure_547_; lean_object* v___f_548_; lean_object* v___x_549_; 
v_toApplicative_545_ = lean_ctor_get(v_inst_541_, 0);
lean_inc_ref(v_toApplicative_545_);
v_toBind_546_ = lean_ctor_get(v_inst_541_, 1);
lean_inc(v_toBind_546_);
lean_dec_ref(v_inst_541_);
v_toPure_547_ = lean_ctor_get(v_toApplicative_545_, 1);
lean_inc(v_toPure_547_);
lean_dec_ref(v_toApplicative_545_);
v___f_548_ = lean_alloc_closure((void*)(l_ExceptT_tryCatch___redArg___lam__0), 3, 2);
lean_closure_set(v___f_548_, 0, v_handle_544_);
lean_closure_set(v___f_548_, 1, v_toPure_547_);
v___x_549_ = lean_apply_4(v_toBind_546_, lean_box(0), lean_box(0), v_ma_543_, v___f_548_);
return v___x_549_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonadFunctor___redArg___lam__0(lean_object* v_00_u03b1_550_, lean_object* v_f_551_, lean_object* v_x_552_){
_start:
{
lean_object* v___x_553_; 
v___x_553_ = lean_apply_2(v_f_551_, lean_box(0), v_x_552_);
return v___x_553_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonadFunctor___redArg(){
_start:
{
lean_object* v___f_556_; 
v___f_556_ = ((lean_object*)(l_ExceptT_instMonadFunctor___redArg___closed__0));
return v___f_556_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonadFunctor___redArg___boxed(lean_object* v___dummy_557_){
_start:
{
lean_object* v_res_558_; 
v_res_558_ = l_ExceptT_instMonadFunctor___redArg();
return v_res_558_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonadFunctor(lean_object* v_00_u03b5_559_, lean_object* v_m_560_){
_start:
{
lean_object* v___f_561_; 
v___f_561_ = ((lean_object*)(l_ExceptT_instMonadFunctor___redArg___closed__0));
return v___f_561_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__0(lean_object* v_toPure_562_, lean_object* v___y_563_, lean_object* v_a_564_){
_start:
{
if (lean_obj_tag(v_a_564_) == 0)
{
lean_object* v_a_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_573_; 
lean_dec(v___y_563_);
v_a_565_ = lean_ctor_get(v_a_564_, 0);
v_isSharedCheck_573_ = !lean_is_exclusive(v_a_564_);
if (v_isSharedCheck_573_ == 0)
{
v___x_567_ = v_a_564_;
v_isShared_568_ = v_isSharedCheck_573_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_a_565_);
lean_dec(v_a_564_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_573_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v___x_570_; 
if (v_isShared_568_ == 0)
{
v___x_570_ = v___x_567_;
goto v_reusejp_569_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v_a_565_);
v___x_570_ = v_reuseFailAlloc_572_;
goto v_reusejp_569_;
}
v_reusejp_569_:
{
lean_object* v___x_571_; 
v___x_571_ = lean_apply_2(v_toPure_562_, lean_box(0), v___x_570_);
return v___x_571_;
}
}
}
else
{
lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_581_; 
v_isSharedCheck_581_ = !lean_is_exclusive(v_a_564_);
if (v_isSharedCheck_581_ == 0)
{
lean_object* v_unused_582_; 
v_unused_582_ = lean_ctor_get(v_a_564_, 0);
lean_dec(v_unused_582_);
v___x_575_ = v_a_564_;
v_isShared_576_ = v_isSharedCheck_581_;
goto v_resetjp_574_;
}
else
{
lean_dec(v_a_564_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_581_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_578_; 
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___y_563_);
v___x_578_ = v___x_575_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v___y_563_);
v___x_578_ = v_reuseFailAlloc_580_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
lean_object* v___x_579_; 
v___x_579_ = lean_apply_2(v_toPure_562_, lean_box(0), v___x_578_);
return v___x_579_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__1(lean_object* v_inst_583_, lean_object* v_00_u03b1_584_, lean_object* v_00_u03b2_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
lean_object* v_toApplicative_588_; lean_object* v_toBind_589_; lean_object* v_toPure_590_; lean_object* v___f_591_; lean_object* v___x_592_; 
v_toApplicative_588_ = lean_ctor_get(v_inst_583_, 0);
lean_inc_ref(v_toApplicative_588_);
v_toBind_589_ = lean_ctor_get(v_inst_583_, 1);
lean_inc(v_toBind_589_);
lean_dec_ref(v_inst_583_);
v_toPure_590_ = lean_ctor_get(v_toApplicative_588_, 1);
lean_inc(v_toPure_590_);
lean_dec_ref(v_toApplicative_588_);
v___f_591_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__0), 3, 2);
lean_closure_set(v___f_591_, 0, v_toPure_590_);
lean_closure_set(v___f_591_, 1, v___y_586_);
v___x_592_ = lean_apply_4(v_toBind_589_, lean_box(0), lean_box(0), v___y_587_, v___f_591_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__2(lean_object* v_toPure_593_, lean_object* v_y_594_, lean_object* v_a_595_){
_start:
{
if (lean_obj_tag(v_a_595_) == 0)
{
lean_object* v_a_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_604_; 
lean_dec(v_y_594_);
v_a_596_ = lean_ctor_get(v_a_595_, 0);
v_isSharedCheck_604_ = !lean_is_exclusive(v_a_595_);
if (v_isSharedCheck_604_ == 0)
{
v___x_598_ = v_a_595_;
v_isShared_599_ = v_isSharedCheck_604_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_a_596_);
lean_dec(v_a_595_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_604_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_601_; 
if (v_isShared_599_ == 0)
{
v___x_601_ = v___x_598_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v_a_596_);
v___x_601_ = v_reuseFailAlloc_603_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
lean_object* v___x_602_; 
v___x_602_ = lean_apply_2(v_toPure_593_, lean_box(0), v___x_601_);
return v___x_602_;
}
}
}
else
{
lean_object* v_a_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_614_; 
v_a_605_ = lean_ctor_get(v_a_595_, 0);
v_isSharedCheck_614_ = !lean_is_exclusive(v_a_595_);
if (v_isSharedCheck_614_ == 0)
{
v___x_607_ = v_a_595_;
v_isShared_608_ = v_isSharedCheck_614_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_a_605_);
lean_dec(v_a_595_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_614_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_609_; lean_object* v___x_611_; 
v___x_609_ = lean_apply_1(v_y_594_, v_a_605_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 0, v___x_609_);
v___x_611_ = v___x_607_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v___x_609_);
v___x_611_ = v_reuseFailAlloc_613_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
lean_object* v___x_612_; 
v___x_612_ = lean_apply_2(v_toPure_593_, lean_box(0), v___x_611_);
return v___x_612_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__3(lean_object* v_toApplicative_615_, lean_object* v_x_616_, lean_object* v_toBind_617_, lean_object* v_y_618_){
_start:
{
lean_object* v_toPure_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___f_622_; lean_object* v___x_623_; 
v_toPure_619_ = lean_ctor_get(v_toApplicative_615_, 1);
lean_inc(v_toPure_619_);
lean_dec_ref(v_toApplicative_615_);
v___x_620_ = lean_box(0);
v___x_621_ = lean_apply_1(v_x_616_, v___x_620_);
v___f_622_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__2), 3, 2);
lean_closure_set(v___f_622_, 0, v_toPure_619_);
lean_closure_set(v___f_622_, 1, v_y_618_);
v___x_623_ = lean_apply_4(v_toBind_617_, lean_box(0), lean_box(0), v___x_621_, v___f_622_);
return v___x_623_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__4(lean_object* v_inst_624_, lean_object* v_00_u03b1_625_, lean_object* v_00_u03b2_626_, lean_object* v_f_627_, lean_object* v_x_628_){
_start:
{
lean_object* v_toApplicative_629_; lean_object* v_toBind_630_; lean_object* v___f_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v_toApplicative_629_ = lean_ctor_get(v_inst_624_, 0);
v_toBind_630_ = lean_ctor_get(v_inst_624_, 1);
lean_inc_n(v_toBind_630_, 2);
lean_inc_ref(v_toApplicative_629_);
v___f_631_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__3), 4, 3);
lean_closure_set(v___f_631_, 0, v_toApplicative_629_);
lean_closure_set(v___f_631_, 1, v_x_628_);
lean_closure_set(v___f_631_, 2, v_toBind_630_);
v___x_632_ = lean_alloc_closure((void*)(l_ExceptT_bindCont), 7, 6);
lean_closure_set(v___x_632_, 0, lean_box(0));
lean_closure_set(v___x_632_, 1, lean_box(0));
lean_closure_set(v___x_632_, 2, v_inst_624_);
lean_closure_set(v___x_632_, 3, lean_box(0));
lean_closure_set(v___x_632_, 4, lean_box(0));
lean_closure_set(v___x_632_, 5, v___f_631_);
v___x_633_ = lean_apply_4(v_toBind_630_, lean_box(0), lean_box(0), v_f_627_, v___x_632_);
return v___x_633_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__5(lean_object* v_toApplicative_634_, lean_object* v_a_635_, lean_object* v_x_636_){
_start:
{
lean_object* v_toPure_637_; lean_object* v___x_638_; lean_object* v___x_639_; 
v_toPure_637_ = lean_ctor_get(v_toApplicative_634_, 1);
lean_inc(v_toPure_637_);
lean_dec_ref(v_toApplicative_634_);
v___x_638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_638_, 0, v_a_635_);
v___x_639_ = lean_apply_2(v_toPure_637_, lean_box(0), v___x_638_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__5___boxed(lean_object* v_toApplicative_640_, lean_object* v_a_641_, lean_object* v_x_642_){
_start:
{
lean_object* v_res_643_; 
v_res_643_ = l_ExceptT_instMonad___redArg___lam__5(v_toApplicative_640_, v_a_641_, v_x_642_);
lean_dec(v_x_642_);
return v_res_643_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__6(lean_object* v_toApplicative_644_, lean_object* v_y_645_, lean_object* v_inst_646_, lean_object* v_toBind_647_, lean_object* v_a_648_){
_start:
{
lean_object* v___f_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; 
v___f_649_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__5___boxed), 3, 2);
lean_closure_set(v___f_649_, 0, v_toApplicative_644_);
lean_closure_set(v___f_649_, 1, v_a_648_);
v___x_650_ = lean_box(0);
v___x_651_ = lean_apply_1(v_y_645_, v___x_650_);
v___x_652_ = lean_alloc_closure((void*)(l_ExceptT_bindCont), 7, 6);
lean_closure_set(v___x_652_, 0, lean_box(0));
lean_closure_set(v___x_652_, 1, lean_box(0));
lean_closure_set(v___x_652_, 2, v_inst_646_);
lean_closure_set(v___x_652_, 3, lean_box(0));
lean_closure_set(v___x_652_, 4, lean_box(0));
lean_closure_set(v___x_652_, 5, v___f_649_);
v___x_653_ = lean_apply_4(v_toBind_647_, lean_box(0), lean_box(0), v___x_651_, v___x_652_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__7(lean_object* v_inst_654_, lean_object* v_00_u03b1_655_, lean_object* v_00_u03b2_656_, lean_object* v_x_657_, lean_object* v_y_658_){
_start:
{
lean_object* v_toApplicative_659_; lean_object* v_toBind_660_; lean_object* v___f_661_; lean_object* v___x_662_; lean_object* v___x_663_; 
v_toApplicative_659_ = lean_ctor_get(v_inst_654_, 0);
v_toBind_660_ = lean_ctor_get(v_inst_654_, 1);
lean_inc_n(v_toBind_660_, 2);
lean_inc_ref(v_inst_654_);
lean_inc_ref(v_toApplicative_659_);
v___f_661_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__6), 5, 4);
lean_closure_set(v___f_661_, 0, v_toApplicative_659_);
lean_closure_set(v___f_661_, 1, v_y_658_);
lean_closure_set(v___f_661_, 2, v_inst_654_);
lean_closure_set(v___f_661_, 3, v_toBind_660_);
v___x_662_ = lean_alloc_closure((void*)(l_ExceptT_bindCont), 7, 6);
lean_closure_set(v___x_662_, 0, lean_box(0));
lean_closure_set(v___x_662_, 1, lean_box(0));
lean_closure_set(v___x_662_, 2, v_inst_654_);
lean_closure_set(v___x_662_, 3, lean_box(0));
lean_closure_set(v___x_662_, 4, lean_box(0));
lean_closure_set(v___x_662_, 5, v___f_661_);
v___x_663_ = lean_apply_4(v_toBind_660_, lean_box(0), lean_box(0), v_x_657_, v___x_662_);
return v___x_663_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__8(lean_object* v_y_664_, lean_object* v_x_665_){
_start:
{
lean_object* v___x_666_; lean_object* v___x_667_; 
v___x_666_ = lean_box(0);
v___x_667_ = lean_apply_1(v_y_664_, v___x_666_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__8___boxed(lean_object* v_y_668_, lean_object* v_x_669_){
_start:
{
lean_object* v_res_670_; 
v_res_670_ = l_ExceptT_instMonad___redArg___lam__8(v_y_668_, v_x_669_);
lean_dec(v_x_669_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg___lam__9(lean_object* v_inst_671_, lean_object* v_00_u03b1_672_, lean_object* v_00_u03b2_673_, lean_object* v_x_674_, lean_object* v_y_675_){
_start:
{
lean_object* v_toBind_676_; lean_object* v___f_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
v_toBind_676_ = lean_ctor_get(v_inst_671_, 1);
lean_inc(v_toBind_676_);
v___f_677_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__8___boxed), 2, 1);
lean_closure_set(v___f_677_, 0, v_y_675_);
v___x_678_ = lean_alloc_closure((void*)(l_ExceptT_bindCont), 7, 6);
lean_closure_set(v___x_678_, 0, lean_box(0));
lean_closure_set(v___x_678_, 1, lean_box(0));
lean_closure_set(v___x_678_, 2, v_inst_671_);
lean_closure_set(v___x_678_, 3, lean_box(0));
lean_closure_set(v___x_678_, 4, lean_box(0));
lean_closure_set(v___x_678_, 5, v___f_677_);
v___x_679_ = lean_apply_4(v_toBind_676_, lean_box(0), lean_box(0), v_x_674_, v___x_678_);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad___redArg(lean_object* v_inst_680_){
_start:
{
lean_object* v___f_681_; lean_object* v___f_682_; lean_object* v___f_683_; lean_object* v___f_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; 
lean_inc_ref_n(v_inst_680_, 6);
v___f_681_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_681_, 0, v_inst_680_);
v___f_682_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_682_, 0, v_inst_680_);
v___f_683_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_683_, 0, v_inst_680_);
v___f_684_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_684_, 0, v_inst_680_);
v___x_685_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_685_, 0, lean_box(0));
lean_closure_set(v___x_685_, 1, lean_box(0));
lean_closure_set(v___x_685_, 2, v_inst_680_);
v___x_686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_686_, 0, v___x_685_);
lean_ctor_set(v___x_686_, 1, v___f_681_);
v___x_687_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_687_, 0, lean_box(0));
lean_closure_set(v___x_687_, 1, lean_box(0));
lean_closure_set(v___x_687_, 2, v_inst_680_);
v___x_688_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_688_, 0, v___x_686_);
lean_ctor_set(v___x_688_, 1, v___x_687_);
lean_ctor_set(v___x_688_, 2, v___f_682_);
lean_ctor_set(v___x_688_, 3, v___f_683_);
lean_ctor_set(v___x_688_, 4, v___f_684_);
v___x_689_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_689_, 0, lean_box(0));
lean_closure_set(v___x_689_, 1, lean_box(0));
lean_closure_set(v___x_689_, 2, v_inst_680_);
v___x_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_690_, 0, v___x_688_);
lean_ctor_set(v___x_690_, 1, v___x_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_instMonad(lean_object* v_00_u03b5_691_, lean_object* v_m_692_, lean_object* v_inst_693_){
_start:
{
lean_object* v___f_694_; lean_object* v___f_695_; lean_object* v___f_696_; lean_object* v___f_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; 
lean_inc_ref_n(v_inst_693_, 6);
v___f_694_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_694_, 0, v_inst_693_);
v___f_695_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_695_, 0, v_inst_693_);
v___f_696_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_696_, 0, v_inst_693_);
v___f_697_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_697_, 0, v_inst_693_);
v___x_698_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_698_, 0, lean_box(0));
lean_closure_set(v___x_698_, 1, lean_box(0));
lean_closure_set(v___x_698_, 2, v_inst_693_);
v___x_699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_699_, 0, v___x_698_);
lean_ctor_set(v___x_699_, 1, v___f_694_);
v___x_700_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_700_, 0, lean_box(0));
lean_closure_set(v___x_700_, 1, lean_box(0));
lean_closure_set(v___x_700_, 2, v_inst_693_);
v___x_701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_701_, 0, v___x_699_);
lean_ctor_set(v___x_701_, 1, v___x_700_);
lean_ctor_set(v___x_701_, 2, v___f_695_);
lean_ctor_set(v___x_701_, 3, v___f_696_);
lean_ctor_set(v___x_701_, 4, v___f_697_);
v___x_702_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_702_, 0, lean_box(0));
lean_closure_set(v___x_702_, 1, lean_box(0));
lean_closure_set(v___x_702_, 2, v_inst_693_);
v___x_703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_703_, 0, v___x_701_);
lean_ctor_set(v___x_703_, 1, v___x_702_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_adapt___redArg(lean_object* v_inst_704_, lean_object* v_f_705_, lean_object* v_x_706_){
_start:
{
lean_object* v_toApplicative_707_; lean_object* v_toFunctor_708_; lean_object* v_map_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v_toApplicative_707_ = lean_ctor_get(v_inst_704_, 0);
lean_inc_ref(v_toApplicative_707_);
lean_dec_ref(v_inst_704_);
v_toFunctor_708_ = lean_ctor_get(v_toApplicative_707_, 0);
lean_inc_ref(v_toFunctor_708_);
lean_dec_ref(v_toApplicative_707_);
v_map_709_ = lean_ctor_get(v_toFunctor_708_, 0);
lean_inc(v_map_709_);
lean_dec_ref(v_toFunctor_708_);
v___x_710_ = lean_alloc_closure((void*)(l_Except_mapError), 5, 4);
lean_closure_set(v___x_710_, 0, lean_box(0));
lean_closure_set(v___x_710_, 1, lean_box(0));
lean_closure_set(v___x_710_, 2, lean_box(0));
lean_closure_set(v___x_710_, 3, v_f_705_);
v___x_711_ = lean_apply_4(v_map_709_, lean_box(0), lean_box(0), v___x_710_, v_x_706_);
return v___x_711_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_adapt(lean_object* v_00_u03b5_712_, lean_object* v_m_713_, lean_object* v_inst_714_, lean_object* v_00_u03b5_x27_715_, lean_object* v_00_u03b1_716_, lean_object* v_f_717_, lean_object* v_x_718_){
_start:
{
lean_object* v_toApplicative_719_; lean_object* v_toFunctor_720_; lean_object* v_map_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v_toApplicative_719_ = lean_ctor_get(v_inst_714_, 0);
lean_inc_ref(v_toApplicative_719_);
lean_dec_ref(v_inst_714_);
v_toFunctor_720_ = lean_ctor_get(v_toApplicative_719_, 0);
lean_inc_ref(v_toFunctor_720_);
lean_dec_ref(v_toApplicative_719_);
v_map_721_ = lean_ctor_get(v_toFunctor_720_, 0);
lean_inc(v_map_721_);
lean_dec_ref(v_toFunctor_720_);
v___x_722_ = lean_alloc_closure((void*)(l_Except_mapError), 5, 4);
lean_closure_set(v___x_722_, 0, lean_box(0));
lean_closure_set(v___x_722_, 1, lean_box(0));
lean_closure_set(v___x_722_, 2, lean_box(0));
lean_closure_set(v___x_722_, 3, v_f_717_);
v___x_723_ = lean_apply_4(v_map_721_, lean_box(0), lean_box(0), v___x_722_, v_x_718_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptT___redArg___lam__0(lean_object* v_inst_724_, lean_object* v_00_u03b1_725_, lean_object* v_e_726_){
_start:
{
lean_object* v_throw_727_; lean_object* v___x_728_; 
v_throw_727_ = lean_ctor_get(v_inst_724_, 0);
lean_inc(v_throw_727_);
lean_dec_ref(v_inst_724_);
v___x_728_ = lean_apply_2(v_throw_727_, lean_box(0), v_e_726_);
return v___x_728_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptT___redArg___lam__1(lean_object* v_inst_729_, lean_object* v_00_u03b1_730_, lean_object* v_x_731_, lean_object* v_handle_732_){
_start:
{
lean_object* v_tryCatch_733_; lean_object* v___x_734_; 
v_tryCatch_733_ = lean_ctor_get(v_inst_729_, 1);
lean_inc(v_tryCatch_733_);
lean_dec_ref(v_inst_729_);
v___x_734_ = lean_apply_3(v_tryCatch_733_, lean_box(0), v_x_731_, v_handle_732_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptT___redArg(lean_object* v_inst_735_){
_start:
{
lean_object* v___f_736_; lean_object* v___f_737_; lean_object* v___x_738_; 
lean_inc_ref(v_inst_735_);
v___f_736_ = lean_alloc_closure((void*)(l_instMonadExceptOfExceptT___redArg___lam__0), 3, 1);
lean_closure_set(v___f_736_, 0, v_inst_735_);
v___f_737_ = lean_alloc_closure((void*)(l_instMonadExceptOfExceptT___redArg___lam__1), 4, 1);
lean_closure_set(v___f_737_, 0, v_inst_735_);
v___x_738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_738_, 0, v___f_736_);
lean_ctor_set(v___x_738_, 1, v___f_737_);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptT(lean_object* v_m_739_, lean_object* v_00_u03b5_u2081_740_, lean_object* v_00_u03b5_u2082_741_, lean_object* v_inst_742_){
_start:
{
lean_object* v___f_743_; lean_object* v___f_744_; lean_object* v___x_745_; 
lean_inc_ref(v_inst_742_);
v___f_743_ = lean_alloc_closure((void*)(l_instMonadExceptOfExceptT___redArg___lam__0), 3, 1);
lean_closure_set(v___f_743_, 0, v_inst_742_);
v___f_744_ = lean_alloc_closure((void*)(l_instMonadExceptOfExceptT___redArg___lam__1), 4, 1);
lean_closure_set(v___f_744_, 0, v_inst_742_);
v___x_745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_745_, 0, v___f_743_);
lean_ctor_set(v___x_745_, 1, v___f_744_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptTOfMonad___redArg___lam__0(lean_object* v_toPure_746_, lean_object* v_00_u03b1_747_, lean_object* v_e_748_){
_start:
{
lean_object* v___x_749_; lean_object* v___x_750_; 
v___x_749_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_749_, 0, v_e_748_);
v___x_750_ = lean_apply_2(v_toPure_746_, lean_box(0), v___x_749_);
return v___x_750_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptTOfMonad___redArg(lean_object* v_inst_751_){
_start:
{
lean_object* v_toApplicative_752_; lean_object* v_toPure_753_; lean_object* v___f_754_; lean_object* v___x_755_; lean_object* v___x_756_; 
v_toApplicative_752_ = lean_ctor_get(v_inst_751_, 0);
v_toPure_753_ = lean_ctor_get(v_toApplicative_752_, 1);
lean_inc(v_toPure_753_);
v___f_754_ = lean_alloc_closure((void*)(l_instMonadExceptOfExceptTOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_754_, 0, v_toPure_753_);
v___x_755_ = lean_alloc_closure((void*)(l_ExceptT_tryCatch), 6, 3);
lean_closure_set(v___x_755_, 0, lean_box(0));
lean_closure_set(v___x_755_, 1, lean_box(0));
lean_closure_set(v___x_755_, 2, v_inst_751_);
v___x_756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_756_, 0, v___f_754_);
lean_ctor_set(v___x_756_, 1, v___x_755_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfExceptTOfMonad(lean_object* v_m_757_, lean_object* v_00_u03b5_758_, lean_object* v_inst_759_){
_start:
{
lean_object* v_toApplicative_760_; lean_object* v_toPure_761_; lean_object* v___f_762_; lean_object* v___x_763_; lean_object* v___x_764_; 
v_toApplicative_760_ = lean_ctor_get(v_inst_759_, 0);
v_toPure_761_ = lean_ctor_get(v_toApplicative_760_, 1);
lean_inc(v_toPure_761_);
v___f_762_ = lean_alloc_closure((void*)(l_instMonadExceptOfExceptTOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_762_, 0, v_toPure_761_);
v___x_763_ = lean_alloc_closure((void*)(l_ExceptT_tryCatch), 6, 3);
lean_closure_set(v___x_763_, 0, lean_box(0));
lean_closure_set(v___x_763_, 1, lean_box(0));
lean_closure_set(v___x_763_, 2, v_inst_759_);
v___x_764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_764_, 0, v___f_762_);
lean_ctor_set(v___x_764_, 1, v___x_763_);
return v___x_764_;
}
}
LEAN_EXPORT lean_object* l_instInhabitedExceptTOfMonad___redArg(lean_object* v_inst_765_, lean_object* v_inst_766_){
_start:
{
lean_object* v_toApplicative_767_; lean_object* v_toPure_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
v_toApplicative_767_ = lean_ctor_get(v_inst_765_, 0);
lean_inc_ref(v_toApplicative_767_);
lean_dec_ref(v_inst_765_);
v_toPure_768_ = lean_ctor_get(v_toApplicative_767_, 1);
lean_inc(v_toPure_768_);
lean_dec_ref(v_toApplicative_767_);
v___x_769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_769_, 0, v_inst_766_);
v___x_770_ = lean_apply_2(v_toPure_768_, lean_box(0), v___x_769_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_instInhabitedExceptTOfMonad(lean_object* v_m_771_, lean_object* v_00_u03b5_772_, lean_object* v_00_u03b1_773_, lean_object* v_inst_774_, lean_object* v_inst_775_){
_start:
{
lean_object* v___x_776_; 
v___x_776_ = l_instInhabitedExceptTOfMonad___redArg(v_inst_774_, v_inst_775_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfExcept___redArg___lam__0(lean_object* v_00_u03b1_777_, lean_object* v___y_778_){
_start:
{
lean_object* v___x_779_; 
v___x_779_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_779_, 0, v___y_778_);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfExcept___redArg(){
_start:
{
lean_object* v___x_786_; 
v___x_786_ = ((lean_object*)(l_instMonadExceptOfExcept___redArg___closed__2));
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfExcept___redArg___boxed(lean_object* v___dummy_787_){
_start:
{
lean_object* v_res_788_; 
v_res_788_ = l_instMonadExceptOfExcept___redArg();
return v_res_788_;
}
}
static lean_object* _init_l_instMonadExceptOfExcept___closed__0(void){
_start:
{
lean_object* v___x_789_; 
v___x_789_ = l_instMonadExceptOfExcept___redArg();
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l_instMonadExceptOfExcept(lean_object* v_00_u03b5_790_){
_start:
{
lean_object* v___x_791_; 
v___x_791_ = lean_obj_once(&l_instMonadExceptOfExcept___closed__0, &l_instMonadExceptOfExcept___closed__0_once, _init_l_instMonadExceptOfExcept___closed__0);
return v___x_791_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___redArg___lam__0(uint8_t v_useFirstEx_792_, lean_object* v_throw_793_, lean_object* v_e_u2081_794_, lean_object* v_e_u2082_795_){
_start:
{
if (v_useFirstEx_792_ == 0)
{
lean_object* v___x_796_; 
lean_dec(v_e_u2081_794_);
v___x_796_ = lean_apply_2(v_throw_793_, lean_box(0), v_e_u2082_795_);
return v___x_796_;
}
else
{
lean_object* v___x_797_; 
lean_dec(v_e_u2082_795_);
v___x_797_ = lean_apply_2(v_throw_793_, lean_box(0), v_e_u2081_794_);
return v___x_797_;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___redArg___lam__0___boxed(lean_object* v_useFirstEx_798_, lean_object* v_throw_799_, lean_object* v_e_u2081_800_, lean_object* v_e_u2082_801_){
_start:
{
uint8_t v_useFirstEx_boxed_802_; lean_object* v_res_803_; 
v_useFirstEx_boxed_802_ = lean_unbox(v_useFirstEx_798_);
v_res_803_ = l_MonadExcept_orelse_x27___redArg___lam__0(v_useFirstEx_boxed_802_, v_throw_799_, v_e_u2081_800_, v_e_u2082_801_);
return v_res_803_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___redArg___lam__1(uint8_t v_useFirstEx_804_, lean_object* v_throw_805_, lean_object* v_tryCatch_806_, lean_object* v_t_u2082_807_, lean_object* v_e_u2081_808_){
_start:
{
lean_object* v___x_809_; lean_object* v___f_810_; lean_object* v___x_811_; 
v___x_809_ = lean_box(v_useFirstEx_804_);
v___f_810_ = lean_alloc_closure((void*)(l_MonadExcept_orelse_x27___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_810_, 0, v___x_809_);
lean_closure_set(v___f_810_, 1, v_throw_805_);
lean_closure_set(v___f_810_, 2, v_e_u2081_808_);
v___x_811_ = lean_apply_3(v_tryCatch_806_, lean_box(0), v_t_u2082_807_, v___f_810_);
return v___x_811_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___redArg___lam__1___boxed(lean_object* v_useFirstEx_812_, lean_object* v_throw_813_, lean_object* v_tryCatch_814_, lean_object* v_t_u2082_815_, lean_object* v_e_u2081_816_){
_start:
{
uint8_t v_useFirstEx_boxed_817_; lean_object* v_res_818_; 
v_useFirstEx_boxed_817_ = lean_unbox(v_useFirstEx_812_);
v_res_818_ = l_MonadExcept_orelse_x27___redArg___lam__1(v_useFirstEx_boxed_817_, v_throw_813_, v_tryCatch_814_, v_t_u2082_815_, v_e_u2081_816_);
return v_res_818_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___redArg(lean_object* v_inst_819_, lean_object* v_t_u2081_820_, lean_object* v_t_u2082_821_, uint8_t v_useFirstEx_822_){
_start:
{
lean_object* v_throw_823_; lean_object* v_tryCatch_824_; lean_object* v___x_825_; lean_object* v___f_826_; lean_object* v___x_827_; 
v_throw_823_ = lean_ctor_get(v_inst_819_, 0);
lean_inc(v_throw_823_);
v_tryCatch_824_ = lean_ctor_get(v_inst_819_, 1);
lean_inc_n(v_tryCatch_824_, 2);
lean_dec_ref(v_inst_819_);
v___x_825_ = lean_box(v_useFirstEx_822_);
v___f_826_ = lean_alloc_closure((void*)(l_MonadExcept_orelse_x27___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_826_, 0, v___x_825_);
lean_closure_set(v___f_826_, 1, v_throw_823_);
lean_closure_set(v___f_826_, 2, v_tryCatch_824_);
lean_closure_set(v___f_826_, 3, v_t_u2082_821_);
v___x_827_ = lean_apply_3(v_tryCatch_824_, lean_box(0), v_t_u2081_820_, v___f_826_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___redArg___boxed(lean_object* v_inst_828_, lean_object* v_t_u2081_829_, lean_object* v_t_u2082_830_, lean_object* v_useFirstEx_831_){
_start:
{
uint8_t v_useFirstEx_boxed_832_; lean_object* v_res_833_; 
v_useFirstEx_boxed_832_ = lean_unbox(v_useFirstEx_831_);
v_res_833_ = l_MonadExcept_orelse_x27___redArg(v_inst_828_, v_t_u2081_829_, v_t_u2082_830_, v_useFirstEx_boxed_832_);
return v_res_833_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27(lean_object* v_00_u03b5_834_, lean_object* v_m_835_, lean_object* v_inst_836_, lean_object* v_00_u03b1_837_, lean_object* v_t_u2081_838_, lean_object* v_t_u2082_839_, uint8_t v_useFirstEx_840_){
_start:
{
lean_object* v_throw_841_; lean_object* v_tryCatch_842_; lean_object* v___x_843_; lean_object* v___f_844_; lean_object* v___x_845_; 
v_throw_841_ = lean_ctor_get(v_inst_836_, 0);
lean_inc(v_throw_841_);
v_tryCatch_842_ = lean_ctor_get(v_inst_836_, 1);
lean_inc_n(v_tryCatch_842_, 2);
lean_dec_ref(v_inst_836_);
v___x_843_ = lean_box(v_useFirstEx_840_);
v___f_844_ = lean_alloc_closure((void*)(l_MonadExcept_orelse_x27___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_844_, 0, v___x_843_);
lean_closure_set(v___f_844_, 1, v_throw_841_);
lean_closure_set(v___f_844_, 2, v_tryCatch_842_);
lean_closure_set(v___f_844_, 3, v_t_u2082_839_);
v___x_845_ = lean_apply_3(v_tryCatch_842_, lean_box(0), v_t_u2081_838_, v___f_844_);
return v___x_845_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_orelse_x27___boxed(lean_object* v_00_u03b5_846_, lean_object* v_m_847_, lean_object* v_inst_848_, lean_object* v_00_u03b1_849_, lean_object* v_t_u2081_850_, lean_object* v_t_u2082_851_, lean_object* v_useFirstEx_852_){
_start:
{
uint8_t v_useFirstEx_boxed_853_; lean_object* v_res_854_; 
v_useFirstEx_boxed_853_ = lean_unbox(v_useFirstEx_852_);
v_res_854_ = l_MonadExcept_orelse_x27(v_00_u03b5_846_, v_m_847_, v_inst_848_, v_00_u03b1_849_, v_t_u2081_850_, v_t_u2082_851_, v_useFirstEx_boxed_853_);
return v_res_854_;
}
}
LEAN_EXPORT lean_object* l_observing___redArg___lam__0(lean_object* v_toPure_855_, lean_object* v_a_856_){
_start:
{
lean_object* v___x_857_; lean_object* v___x_858_; 
v___x_857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_857_, 0, v_a_856_);
v___x_858_ = lean_apply_2(v_toPure_855_, lean_box(0), v___x_857_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_observing___redArg___lam__1(lean_object* v_toPure_859_, lean_object* v_ex_860_){
_start:
{
lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_861_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_861_, 0, v_ex_860_);
v___x_862_ = lean_apply_2(v_toPure_859_, lean_box(0), v___x_861_);
return v___x_862_;
}
}
LEAN_EXPORT lean_object* l_observing___redArg(lean_object* v_inst_863_, lean_object* v_inst_864_, lean_object* v_x_865_){
_start:
{
lean_object* v_toApplicative_866_; lean_object* v_tryCatch_867_; lean_object* v_toBind_868_; lean_object* v_toPure_869_; lean_object* v___f_870_; lean_object* v___f_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
v_toApplicative_866_ = lean_ctor_get(v_inst_863_, 0);
lean_inc_ref(v_toApplicative_866_);
v_tryCatch_867_ = lean_ctor_get(v_inst_864_, 1);
lean_inc(v_tryCatch_867_);
lean_dec_ref(v_inst_864_);
v_toBind_868_ = lean_ctor_get(v_inst_863_, 1);
lean_inc(v_toBind_868_);
lean_dec_ref(v_inst_863_);
v_toPure_869_ = lean_ctor_get(v_toApplicative_866_, 1);
lean_inc_n(v_toPure_869_, 2);
lean_dec_ref(v_toApplicative_866_);
v___f_870_ = lean_alloc_closure((void*)(l_observing___redArg___lam__0), 2, 1);
lean_closure_set(v___f_870_, 0, v_toPure_869_);
v___f_871_ = lean_alloc_closure((void*)(l_observing___redArg___lam__1), 2, 1);
lean_closure_set(v___f_871_, 0, v_toPure_869_);
v___x_872_ = lean_apply_4(v_toBind_868_, lean_box(0), lean_box(0), v_x_865_, v___f_870_);
v___x_873_ = lean_apply_3(v_tryCatch_867_, lean_box(0), v___x_872_, v___f_871_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_observing(lean_object* v_00_u03b5_874_, lean_object* v_00_u03b1_875_, lean_object* v_m_876_, lean_object* v_inst_877_, lean_object* v_inst_878_, lean_object* v_x_879_){
_start:
{
lean_object* v_toApplicative_880_; lean_object* v_tryCatch_881_; lean_object* v_toBind_882_; lean_object* v_toPure_883_; lean_object* v___f_884_; lean_object* v___f_885_; lean_object* v___x_886_; lean_object* v___x_887_; 
v_toApplicative_880_ = lean_ctor_get(v_inst_877_, 0);
lean_inc_ref(v_toApplicative_880_);
v_tryCatch_881_ = lean_ctor_get(v_inst_878_, 1);
lean_inc(v_tryCatch_881_);
lean_dec_ref(v_inst_878_);
v_toBind_882_ = lean_ctor_get(v_inst_877_, 1);
lean_inc(v_toBind_882_);
lean_dec_ref(v_inst_877_);
v_toPure_883_ = lean_ctor_get(v_toApplicative_880_, 1);
lean_inc_n(v_toPure_883_, 2);
lean_dec_ref(v_toApplicative_880_);
v___f_884_ = lean_alloc_closure((void*)(l_observing___redArg___lam__0), 2, 1);
lean_closure_set(v___f_884_, 0, v_toPure_883_);
v___f_885_ = lean_alloc_closure((void*)(l_observing___redArg___lam__1), 2, 1);
lean_closure_set(v___f_885_, 0, v_toPure_883_);
v___x_886_ = lean_apply_4(v_toBind_882_, lean_box(0), lean_box(0), v_x_879_, v___f_884_);
v___x_887_ = lean_apply_3(v_tryCatch_881_, lean_box(0), v___x_886_, v___f_885_);
return v___x_887_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___redArg(lean_object* v_inst_888_, lean_object* v_inst_889_, lean_object* v_x_890_){
_start:
{
if (lean_obj_tag(v_x_890_) == 0)
{
lean_object* v_a_891_; lean_object* v_throw_892_; lean_object* v___x_893_; 
lean_dec(v_inst_889_);
v_a_891_ = lean_ctor_get(v_x_890_, 0);
lean_inc(v_a_891_);
lean_dec_ref_known(v_x_890_, 1);
v_throw_892_ = lean_ctor_get(v_inst_888_, 0);
lean_inc(v_throw_892_);
lean_dec_ref(v_inst_888_);
v___x_893_ = lean_apply_2(v_throw_892_, lean_box(0), v_a_891_);
return v___x_893_;
}
else
{
lean_object* v_a_894_; lean_object* v___x_895_; 
lean_dec_ref(v_inst_888_);
v_a_894_ = lean_ctor_get(v_x_890_, 0);
lean_inc(v_a_894_);
lean_dec_ref_known(v_x_890_, 1);
v___x_895_ = lean_apply_2(v_inst_889_, lean_box(0), v_a_894_);
return v___x_895_;
}
}
}
LEAN_EXPORT lean_object* l_liftExcept(lean_object* v_00_u03b5_896_, lean_object* v_m_897_, lean_object* v_00_u03b1_898_, lean_object* v_inst_899_, lean_object* v_inst_900_, lean_object* v_x_901_){
_start:
{
lean_object* v___x_902_; 
v___x_902_ = l_liftExcept___redArg(v_inst_899_, v_inst_900_, v_x_901_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad___redArg___lam__0(lean_object* v_00_u03b2_903_, lean_object* v_x_904_){
_start:
{
lean_inc(v_x_904_);
return v_x_904_;
}
}
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad___redArg___lam__0___boxed(lean_object* v_00_u03b2_905_, lean_object* v_x_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l_instMonadControlExceptTOfMonad___redArg___lam__0(v_00_u03b2_905_, v_x_906_);
lean_dec(v_x_906_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad___redArg___lam__2(lean_object* v_inst_908_, lean_object* v___f_909_, lean_object* v___f_910_, lean_object* v_00_u03b1_911_, lean_object* v_f_912_){
_start:
{
lean_object* v_toApplicative_913_; lean_object* v_toFunctor_914_; lean_object* v_map_915_; lean_object* v___x_916_; lean_object* v___x_917_; 
v_toApplicative_913_ = lean_ctor_get(v_inst_908_, 0);
lean_inc_ref(v_toApplicative_913_);
lean_dec_ref(v_inst_908_);
v_toFunctor_914_ = lean_ctor_get(v_toApplicative_913_, 0);
lean_inc_ref(v_toFunctor_914_);
lean_dec_ref(v_toApplicative_913_);
v_map_915_ = lean_ctor_get(v_toFunctor_914_, 0);
lean_inc(v_map_915_);
lean_dec_ref(v_toFunctor_914_);
v___x_916_ = lean_apply_1(v_f_912_, v___f_909_);
v___x_917_ = lean_apply_4(v_map_915_, lean_box(0), lean_box(0), v___f_910_, v___x_916_);
return v___x_917_;
}
}
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad___redArg___lam__1(lean_object* v_00_u03b1_918_, lean_object* v_x_919_){
_start:
{
lean_inc(v_x_919_);
return v_x_919_;
}
}
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad___redArg___lam__1___boxed(lean_object* v_00_u03b1_920_, lean_object* v_x_921_){
_start:
{
lean_object* v_res_922_; 
v_res_922_ = l_instMonadControlExceptTOfMonad___redArg___lam__1(v_00_u03b1_920_, v_x_921_);
lean_dec(v_x_921_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad___redArg(lean_object* v_inst_925_){
_start:
{
lean_object* v___f_926_; lean_object* v___f_927_; lean_object* v___f_928_; lean_object* v___f_929_; lean_object* v___x_930_; 
v___f_926_ = ((lean_object*)(l_instMonadControlExceptTOfMonad___redArg___closed__0));
v___f_927_ = ((lean_object*)(l_ExceptT_lift___redArg___closed__0));
v___f_928_ = lean_alloc_closure((void*)(l_instMonadControlExceptTOfMonad___redArg___lam__2), 5, 3);
lean_closure_set(v___f_928_, 0, v_inst_925_);
lean_closure_set(v___f_928_, 1, v___f_926_);
lean_closure_set(v___f_928_, 2, v___f_927_);
v___f_929_ = ((lean_object*)(l_instMonadControlExceptTOfMonad___redArg___closed__1));
v___x_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_930_, 0, v___f_928_);
lean_ctor_set(v___x_930_, 1, v___f_929_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l_instMonadControlExceptTOfMonad(lean_object* v_00_u03b5_931_, lean_object* v_m_932_, lean_object* v_inst_933_){
_start:
{
lean_object* v___x_934_; 
v___x_934_ = l_instMonadControlExceptTOfMonad___redArg(v_inst_933_);
return v___x_934_;
}
}
LEAN_EXPORT lean_object* l_tryFinally___redArg___lam__0(lean_object* v_finalizer_935_, lean_object* v_x_936_){
_start:
{
lean_inc(v_finalizer_935_);
return v_finalizer_935_;
}
}
LEAN_EXPORT lean_object* l_tryFinally___redArg___lam__0___boxed(lean_object* v_finalizer_937_, lean_object* v_x_938_){
_start:
{
lean_object* v_res_939_; 
v_res_939_ = l_tryFinally___redArg___lam__0(v_finalizer_937_, v_x_938_);
lean_dec(v_x_938_);
lean_dec(v_finalizer_937_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l_tryFinally___redArg___lam__1(lean_object* v_x_940_){
_start:
{
lean_object* v_fst_941_; 
v_fst_941_ = lean_ctor_get(v_x_940_, 0);
lean_inc(v_fst_941_);
return v_fst_941_;
}
}
LEAN_EXPORT lean_object* l_tryFinally___redArg___lam__1___boxed(lean_object* v_x_942_){
_start:
{
lean_object* v_res_943_; 
v_res_943_ = l_tryFinally___redArg___lam__1(v_x_942_);
lean_dec_ref(v_x_942_);
return v_res_943_;
}
}
LEAN_EXPORT lean_object* l_tryFinally___redArg(lean_object* v_inst_945_, lean_object* v_inst_946_, lean_object* v_x_947_, lean_object* v_finalizer_948_){
_start:
{
lean_object* v_map_949_; lean_object* v___f_950_; lean_object* v___f_951_; lean_object* v_y_952_; lean_object* v___x_953_; 
v_map_949_ = lean_ctor_get(v_inst_946_, 0);
lean_inc(v_map_949_);
lean_dec_ref(v_inst_946_);
v___f_950_ = lean_alloc_closure((void*)(l_tryFinally___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_950_, 0, v_finalizer_948_);
v___f_951_ = ((lean_object*)(l_tryFinally___redArg___closed__0));
v_y_952_ = lean_apply_4(v_inst_945_, lean_box(0), lean_box(0), v_x_947_, v___f_950_);
v___x_953_ = lean_apply_4(v_map_949_, lean_box(0), lean_box(0), v___f_951_, v_y_952_);
return v___x_953_;
}
}
LEAN_EXPORT lean_object* l_tryFinally(lean_object* v_m_954_, lean_object* v_00_u03b1_955_, lean_object* v_00_u03b2_956_, lean_object* v_inst_957_, lean_object* v_inst_958_, lean_object* v_x_959_, lean_object* v_finalizer_960_){
_start:
{
lean_object* v_map_961_; lean_object* v___f_962_; lean_object* v___f_963_; lean_object* v_y_964_; lean_object* v___x_965_; 
v_map_961_ = lean_ctor_get(v_inst_958_, 0);
lean_inc(v_map_961_);
lean_dec_ref(v_inst_958_);
v___f_962_ = lean_alloc_closure((void*)(l_tryFinally___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_962_, 0, v_finalizer_960_);
v___f_963_ = ((lean_object*)(l_tryFinally___redArg___closed__0));
v_y_964_ = lean_apply_4(v_inst_957_, lean_box(0), lean_box(0), v_x_959_, v___f_962_);
v___x_965_ = lean_apply_4(v_map_961_, lean_box(0), lean_box(0), v___f_963_, v_y_964_);
return v___x_965_;
}
}
LEAN_EXPORT lean_object* l_Id_finally___lam__0(lean_object* v_00_u03b1_966_, lean_object* v_00_u03b2_967_, lean_object* v_x_968_, lean_object* v_h_969_){
_start:
{
lean_object* v___x_970_; lean_object* v_b_971_; lean_object* v___x_972_; 
lean_inc(v_x_968_);
v___x_970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_970_, 0, v_x_968_);
v_b_971_ = lean_apply_1(v_h_969_, v___x_970_);
v___x_972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_972_, 0, v_x_968_);
lean_ctor_set(v___x_972_, 1, v_b_971_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_finally___redArg___lam__0(lean_object* v_toPure_975_, lean_object* v_r_976_){
_start:
{
lean_object* v_e_978_; lean_object* v_fst_981_; 
v_fst_981_ = lean_ctor_get(v_r_976_, 0);
lean_inc(v_fst_981_);
if (lean_obj_tag(v_fst_981_) == 0)
{
lean_object* v_snd_982_; 
v_snd_982_ = lean_ctor_get(v_r_976_, 1);
lean_inc(v_snd_982_);
lean_dec_ref(v_r_976_);
if (lean_obj_tag(v_snd_982_) == 0)
{
lean_object* v_a_983_; 
lean_dec_ref_known(v_fst_981_, 1);
v_a_983_ = lean_ctor_get(v_snd_982_, 0);
lean_inc(v_a_983_);
lean_dec_ref_known(v_snd_982_, 1);
v_e_978_ = v_a_983_;
goto v___jp_977_;
}
else
{
lean_object* v_a_984_; lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_992_; 
v_a_984_ = lean_ctor_get(v_fst_981_, 0);
lean_inc(v_a_984_);
lean_dec_ref_known(v_fst_981_, 1);
v_isSharedCheck_992_ = !lean_is_exclusive(v_snd_982_);
if (v_isSharedCheck_992_ == 0)
{
lean_object* v_unused_993_; 
v_unused_993_ = lean_ctor_get(v_snd_982_, 0);
lean_dec(v_unused_993_);
v___x_986_ = v_snd_982_;
v_isShared_987_ = v_isSharedCheck_992_;
goto v_resetjp_985_;
}
else
{
lean_dec(v_snd_982_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_992_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
lean_object* v___x_989_; 
if (v_isShared_987_ == 0)
{
lean_ctor_set_tag(v___x_986_, 0);
lean_ctor_set(v___x_986_, 0, v_a_984_);
v___x_989_ = v___x_986_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v_a_984_);
v___x_989_ = v_reuseFailAlloc_991_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
lean_object* v___x_990_; 
v___x_990_ = lean_apply_2(v_toPure_975_, lean_box(0), v___x_989_);
return v___x_990_;
}
}
}
}
else
{
lean_object* v_snd_994_; lean_object* v___x_996_; uint8_t v_isShared_997_; uint8_t v_isSharedCheck_1012_; 
v_snd_994_ = lean_ctor_get(v_r_976_, 1);
v_isSharedCheck_1012_ = !lean_is_exclusive(v_r_976_);
if (v_isSharedCheck_1012_ == 0)
{
lean_object* v_unused_1013_; 
v_unused_1013_ = lean_ctor_get(v_r_976_, 0);
lean_dec(v_unused_1013_);
v___x_996_ = v_r_976_;
v_isShared_997_ = v_isSharedCheck_1012_;
goto v_resetjp_995_;
}
else
{
lean_inc(v_snd_994_);
lean_dec(v_r_976_);
v___x_996_ = lean_box(0);
v_isShared_997_ = v_isSharedCheck_1012_;
goto v_resetjp_995_;
}
v_resetjp_995_:
{
if (lean_obj_tag(v_snd_994_) == 0)
{
lean_object* v_a_998_; 
lean_del_object(v___x_996_);
lean_dec_ref_known(v_fst_981_, 1);
v_a_998_ = lean_ctor_get(v_snd_994_, 0);
lean_inc(v_a_998_);
lean_dec_ref_known(v_snd_994_, 1);
v_e_978_ = v_a_998_;
goto v___jp_977_;
}
else
{
lean_object* v_a_999_; lean_object* v_a_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1011_; 
v_a_999_ = lean_ctor_get(v_fst_981_, 0);
lean_inc(v_a_999_);
lean_dec_ref_known(v_fst_981_, 1);
v_a_1000_ = lean_ctor_get(v_snd_994_, 0);
v_isSharedCheck_1011_ = !lean_is_exclusive(v_snd_994_);
if (v_isSharedCheck_1011_ == 0)
{
v___x_1002_ = v_snd_994_;
v_isShared_1003_ = v_isSharedCheck_1011_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_a_1000_);
lean_dec(v_snd_994_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1011_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1005_; 
if (v_isShared_997_ == 0)
{
lean_ctor_set(v___x_996_, 1, v_a_1000_);
lean_ctor_set(v___x_996_, 0, v_a_999_);
v___x_1005_ = v___x_996_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v_a_999_);
lean_ctor_set(v_reuseFailAlloc_1010_, 1, v_a_1000_);
v___x_1005_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
lean_object* v___x_1007_; 
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 0, v___x_1005_);
v___x_1007_ = v___x_1002_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v___x_1005_);
v___x_1007_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
lean_object* v___x_1008_; 
v___x_1008_ = lean_apply_2(v_toPure_975_, lean_box(0), v___x_1007_);
return v___x_1008_;
}
}
}
}
}
}
v___jp_977_:
{
lean_object* v___x_979_; lean_object* v___x_980_; 
v___x_979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_979_, 0, v_e_978_);
v___x_980_ = lean_apply_2(v_toPure_975_, lean_box(0), v___x_979_);
return v___x_980_;
}
}
}
LEAN_EXPORT lean_object* l_ExceptT_finally___redArg___lam__1(lean_object* v_h_1014_, lean_object* v_e_x3f_1015_){
_start:
{
if (lean_obj_tag(v_e_x3f_1015_) == 0)
{
goto v___jp_1016_;
}
else
{
lean_object* v_val_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1028_; 
v_val_1019_ = lean_ctor_get(v_e_x3f_1015_, 0);
v_isSharedCheck_1028_ = !lean_is_exclusive(v_e_x3f_1015_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_1021_ = v_e_x3f_1015_;
v_isShared_1022_ = v_isSharedCheck_1028_;
goto v_resetjp_1020_;
}
else
{
lean_inc(v_val_1019_);
lean_dec(v_e_x3f_1015_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1028_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
if (lean_obj_tag(v_val_1019_) == 0)
{
lean_dec_ref_known(v_val_1019_, 1);
lean_del_object(v___x_1021_);
goto v___jp_1016_;
}
else
{
lean_object* v_a_1023_; lean_object* v___x_1025_; 
v_a_1023_ = lean_ctor_get(v_val_1019_, 0);
lean_inc(v_a_1023_);
lean_dec_ref_known(v_val_1019_, 1);
if (v_isShared_1022_ == 0)
{
lean_ctor_set(v___x_1021_, 0, v_a_1023_);
v___x_1025_ = v___x_1021_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v_a_1023_);
v___x_1025_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
lean_object* v___x_1026_; 
v___x_1026_ = lean_apply_1(v_h_1014_, v___x_1025_);
return v___x_1026_;
}
}
}
}
v___jp_1016_:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1017_ = lean_box(0);
v___x_1018_ = lean_apply_1(v_h_1014_, v___x_1017_);
return v___x_1018_;
}
}
}
LEAN_EXPORT lean_object* l_ExceptT_finally___redArg___lam__2(lean_object* v_inst_1029_, lean_object* v_toBind_1030_, lean_object* v___f_1031_, lean_object* v_00_u03b1_1032_, lean_object* v_00_u03b2_1033_, lean_object* v_x_1034_, lean_object* v_h_1035_){
_start:
{
lean_object* v___f_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___f_1036_ = lean_alloc_closure((void*)(l_ExceptT_finally___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1036_, 0, v_h_1035_);
v___x_1037_ = lean_apply_4(v_inst_1029_, lean_box(0), lean_box(0), v_x_1034_, v___f_1036_);
v___x_1038_ = lean_apply_4(v_toBind_1030_, lean_box(0), lean_box(0), v___x_1037_, v___f_1031_);
return v___x_1038_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_finally___redArg(lean_object* v_inst_1039_, lean_object* v_inst_1040_){
_start:
{
lean_object* v_toApplicative_1041_; lean_object* v_toBind_1042_; lean_object* v_toPure_1043_; lean_object* v___f_1044_; lean_object* v___f_1045_; 
v_toApplicative_1041_ = lean_ctor_get(v_inst_1040_, 0);
lean_inc_ref(v_toApplicative_1041_);
v_toBind_1042_ = lean_ctor_get(v_inst_1040_, 1);
lean_inc(v_toBind_1042_);
lean_dec_ref(v_inst_1040_);
v_toPure_1043_ = lean_ctor_get(v_toApplicative_1041_, 1);
lean_inc(v_toPure_1043_);
lean_dec_ref(v_toApplicative_1041_);
v___f_1044_ = lean_alloc_closure((void*)(l_ExceptT_finally___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1044_, 0, v_toPure_1043_);
v___f_1045_ = lean_alloc_closure((void*)(l_ExceptT_finally___redArg___lam__2), 7, 3);
lean_closure_set(v___f_1045_, 0, v_inst_1039_);
lean_closure_set(v___f_1045_, 1, v_toBind_1042_);
lean_closure_set(v___f_1045_, 2, v___f_1044_);
return v___f_1045_;
}
}
LEAN_EXPORT lean_object* l_ExceptT_finally(lean_object* v_m_1046_, lean_object* v_00_u03b5_1047_, lean_object* v_inst_1048_, lean_object* v_inst_1049_){
_start:
{
lean_object* v_toApplicative_1050_; lean_object* v_toBind_1051_; lean_object* v_toPure_1052_; lean_object* v___f_1053_; lean_object* v___f_1054_; 
v_toApplicative_1050_ = lean_ctor_get(v_inst_1049_, 0);
lean_inc_ref(v_toApplicative_1050_);
v_toBind_1051_ = lean_ctor_get(v_inst_1049_, 1);
lean_inc(v_toBind_1051_);
lean_dec_ref(v_inst_1049_);
v_toPure_1052_ = lean_ctor_get(v_toApplicative_1050_, 1);
lean_inc(v_toPure_1052_);
lean_dec_ref(v_toApplicative_1050_);
v___f_1053_ = lean_alloc_closure((void*)(l_ExceptT_finally___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1053_, 0, v_toPure_1052_);
v___f_1054_ = lean_alloc_closure((void*)(l_ExceptT_finally___redArg___lam__2), 7, 3);
lean_closure_set(v___f_1054_, 0, v_inst_1048_);
lean_closure_set(v___f_1054_, 1, v_toBind_1051_);
lean_closure_set(v___f_1054_, 2, v___f_1053_);
return v___f_1054_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachExcept___redArg___lam__0(lean_object* v_00_u03b1_1055_, lean_object* v_x_1056_){
_start:
{
if (lean_obj_tag(v_x_1056_) == 0)
{
lean_object* v_a_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1064_; 
v_a_1057_ = lean_ctor_get(v_x_1056_, 0);
v_isSharedCheck_1064_ = !lean_is_exclusive(v_x_1056_);
if (v_isSharedCheck_1064_ == 0)
{
v___x_1059_ = v_x_1056_;
v_isShared_1060_ = v_isSharedCheck_1064_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_a_1057_);
lean_dec(v_x_1056_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1064_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
lean_object* v___x_1062_; 
if (v_isShared_1060_ == 0)
{
v___x_1062_ = v___x_1059_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v_a_1057_);
v___x_1062_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
return v___x_1062_;
}
}
}
else
{
lean_object* v_a_1065_; lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1072_; 
v_a_1065_ = lean_ctor_get(v_x_1056_, 0);
v_isSharedCheck_1072_ = !lean_is_exclusive(v_x_1056_);
if (v_isSharedCheck_1072_ == 0)
{
v___x_1067_ = v_x_1056_;
v_isShared_1068_ = v_isSharedCheck_1072_;
goto v_resetjp_1066_;
}
else
{
lean_inc(v_a_1065_);
lean_dec(v_x_1056_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1072_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
lean_object* v___x_1070_; 
if (v_isShared_1068_ == 0)
{
v___x_1070_ = v___x_1067_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_a_1065_);
v___x_1070_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
return v___x_1070_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instMonadAttachExcept___redArg(){
_start:
{
lean_object* v___f_1075_; 
v___f_1075_ = ((lean_object*)(l_instMonadAttachExcept___redArg___closed__0));
return v___f_1075_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachExcept___redArg___boxed(lean_object* v___dummy_1076_){
_start:
{
lean_object* v_res_1077_; 
v_res_1077_ = l_instMonadAttachExcept___redArg();
return v_res_1077_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachExcept(lean_object* v_00_u03b5_1078_){
_start:
{
lean_object* v___f_1079_; 
v___f_1079_ = ((lean_object*)(l_instMonadAttachExcept___redArg___closed__0));
return v___f_1079_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachExceptTOfMonad___redArg___lam__0(lean_object* v_x_1080_){
_start:
{
if (lean_obj_tag(v_x_1080_) == 0)
{
lean_object* v_a_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1088_; 
v_a_1081_ = lean_ctor_get(v_x_1080_, 0);
v_isSharedCheck_1088_ = !lean_is_exclusive(v_x_1080_);
if (v_isSharedCheck_1088_ == 0)
{
v___x_1083_ = v_x_1080_;
v_isShared_1084_ = v_isSharedCheck_1088_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_a_1081_);
lean_dec(v_x_1080_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1088_;
goto v_resetjp_1082_;
}
v_resetjp_1082_:
{
lean_object* v___x_1086_; 
if (v_isShared_1084_ == 0)
{
v___x_1086_ = v___x_1083_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_a_1081_);
v___x_1086_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
return v___x_1086_;
}
}
}
else
{
lean_object* v_a_1089_; lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1096_; 
v_a_1089_ = lean_ctor_get(v_x_1080_, 0);
v_isSharedCheck_1096_ = !lean_is_exclusive(v_x_1080_);
if (v_isSharedCheck_1096_ == 0)
{
v___x_1091_ = v_x_1080_;
v_isShared_1092_ = v_isSharedCheck_1096_;
goto v_resetjp_1090_;
}
else
{
lean_inc(v_a_1089_);
lean_dec(v_x_1080_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1096_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
lean_object* v___x_1094_; 
if (v_isShared_1092_ == 0)
{
v___x_1094_ = v___x_1091_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v_a_1089_);
v___x_1094_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
return v___x_1094_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instMonadAttachExceptTOfMonad___redArg___lam__1(lean_object* v_toFunctor_1097_, lean_object* v_inst_1098_, lean_object* v___f_1099_, lean_object* v_00_u03b1_1100_, lean_object* v_x_1101_){
_start:
{
lean_object* v_map_1102_; lean_object* v___x_1103_; lean_object* v_this_1104_; 
v_map_1102_ = lean_ctor_get(v_toFunctor_1097_, 0);
lean_inc(v_map_1102_);
lean_dec_ref(v_toFunctor_1097_);
v___x_1103_ = lean_apply_2(v_inst_1098_, lean_box(0), v_x_1101_);
v_this_1104_ = lean_apply_4(v_map_1102_, lean_box(0), lean_box(0), v___f_1099_, v___x_1103_);
return v_this_1104_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachExceptTOfMonad___redArg(lean_object* v_inst_1106_, lean_object* v_inst_1107_){
_start:
{
lean_object* v_toApplicative_1108_; lean_object* v_toFunctor_1109_; lean_object* v___f_1110_; lean_object* v___f_1111_; 
v_toApplicative_1108_ = lean_ctor_get(v_inst_1106_, 0);
lean_inc_ref(v_toApplicative_1108_);
lean_dec_ref(v_inst_1106_);
v_toFunctor_1109_ = lean_ctor_get(v_toApplicative_1108_, 0);
lean_inc_ref(v_toFunctor_1109_);
lean_dec_ref(v_toApplicative_1108_);
v___f_1110_ = ((lean_object*)(l_instMonadAttachExceptTOfMonad___redArg___closed__0));
v___f_1111_ = lean_alloc_closure((void*)(l_instMonadAttachExceptTOfMonad___redArg___lam__1), 5, 3);
lean_closure_set(v___f_1111_, 0, v_toFunctor_1109_);
lean_closure_set(v___f_1111_, 1, v_inst_1107_);
lean_closure_set(v___f_1111_, 2, v___f_1110_);
return v___f_1111_;
}
}
LEAN_EXPORT lean_object* l_instMonadAttachExceptTOfMonad(lean_object* v_m_1112_, lean_object* v_00_u03b5_1113_, lean_object* v_inst_1114_, lean_object* v_inst_1115_){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = l_instMonadAttachExceptTOfMonad___redArg(v_inst_1114_, v_inst_1115_);
return v___x_1116_;
}
}
lean_object* runtime_initialize_Init_Control_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_Id(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Control_Except(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Control_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Id(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Control_Except(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Control_Basic(uint8_t builtin);
lean_object* initialize_Init_Control_Id(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Control_Except(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Control_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_Id(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Except(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Control_Except(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Control_Except(builtin);
}
#ifdef __cplusplus
}
#endif
