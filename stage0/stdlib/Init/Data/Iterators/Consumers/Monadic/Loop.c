// Lean compiler output
// Module: Init.Data.Iterators.Consumers.Monadic.Loop
// Imports: public import Init.Data.Iterators.Consumers.Monadic.Partial public import Init.Data.Iterators.Internal.LawfulMonadLiftFunction public import Init.WFExtrinsicFix public import Init.Data.Iterators.Consumers.Monadic.Total import Init.PropLemmas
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
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_instForInOfForIn_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_IteratorLoop_WithWF_instWellFoundedRelation___redArg();
LEAN_EXPORT lean_object* l_Std_Internal_IteratorLoop_WithWF_instWellFoundedRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_IteratorLoop_WithWF_instWellFoundedRelation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_IteratorLoop_WithWF_instWellFoundedRelation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wf___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForInOfIteratorLoop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForInOfIteratorLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForInOfIteratorLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForIn_x27___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForIn_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForIn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForIn_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_instForIn_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_instForIn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_instForIn_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForInOfIteratorLoop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForInOfIteratorLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForInOfIteratorLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForMOfItreratorLoop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForMOfItreratorLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForMOfItreratorLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_foldM___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_foldM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_IterM_foldM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_IterM_foldM___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_IterM_foldM___redArg___closed__0 = (const lean_object*)&l_Std_IterM_foldM___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_IterM_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_foldM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_foldM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_foldM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_fold___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_fold___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_fold___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_fold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_fold___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_fold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_fold___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_fold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_drain___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_drain___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_drain___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_drain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_drain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_drain___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_drain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_drain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_drain___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_drain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_drain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__0(uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_anyM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_anyM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_anyM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_anyM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_anyM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_anyM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_anyM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_anyM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_any___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_any___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_any___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_any___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_allM___redArg___lam__2(lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_IterM_allM___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_allM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_allM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_allM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_allM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_allM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_allM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_allM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_allM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_allM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_all___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_all(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_all___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_all(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_all___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_all(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSomeM_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSomeM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSomeM_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSomeM_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSomeM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSomeM_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSome_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSome_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSome_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSome_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSome_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSome_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg___lam__3(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findM_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findM_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_findM_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_findM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_findM_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_first_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_first_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_first_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_IterM_isEmpty___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_IterM_isEmpty___redArg___lam__1___closed__0 = (const lean_object*)&l_Std_IterM_isEmpty___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_isEmpty___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_isEmpty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Total_isEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_length___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_length___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_length___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_length___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_length(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_length___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_count___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_count(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_count___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_size___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_size(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_size___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_count___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_count(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_count___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_size___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_size(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_IterM_Partial_size___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_IteratorLoop_WithWF_instWellFoundedRelation___redArg(){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_box(0);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_IteratorLoop_WithWF_instWellFoundedRelation___redArg___boxed(lean_object* v___dummy_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Std_Internal_IteratorLoop_WithWF_instWellFoundedRelation___redArg();
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_IteratorLoop_WithWF_instWellFoundedRelation(lean_object* v_00_u03b1_5_, lean_object* v_m_6_, lean_object* v_00_u03b2_7_, lean_object* v_inst_8_, lean_object* v_00_u03b3_9_, lean_object* v_PlausibleForInStep_10_, lean_object* v_hwf_11_){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = lean_box(0);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_IteratorLoop_WithWF_instWellFoundedRelation___boxed(lean_object* v_00_u03b1_13_, lean_object* v_m_14_, lean_object* v_00_u03b2_15_, lean_object* v_inst_16_, lean_object* v_00_u03b3_17_, lean_object* v_PlausibleForInStep_18_, lean_object* v_hwf_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Std_Internal_IteratorLoop_WithWF_instWellFoundedRelation(v_00_u03b1_13_, v_m_14_, v_00_u03b2_15_, v_inst_16_, v_00_u03b3_17_, v_PlausibleForInStep_18_, v_hwf_19_);
lean_dec(v_inst_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27___redArg___lam__0(lean_object* v_toPure_21_, lean_object* v_recur_22_, lean_object* v_it_23_, lean_object* v_____do__lift_24_){
_start:
{
if (lean_ptr_tag(v_____do__lift_24_) == 0)
{
lean_object* v_a_25_; lean_object* v___x_26_; 
lean_dec(v_it_23_);
lean_dec(v_recur_22_);
v_a_25_ = lean_ctor_get(v_____do__lift_24_, 0);
lean_inc(v_a_25_);
lean_dec_ref_known(v_____do__lift_24_, 1);
v___x_26_ = lean_apply_2(v_toPure_21_, lean_box(0), v_a_25_);
return v___x_26_;
}
else
{
lean_object* v_a_27_; lean_object* v___x_28_; 
lean_dec(v_toPure_21_);
v_a_27_ = lean_ctor_get(v_____do__lift_24_, 0);
lean_inc(v_a_27_);
lean_dec_ref_known(v_____do__lift_24_, 1);
v___x_28_ = lean_apply_4(v_recur_22_, v_it_23_, v_a_27_, lean_box(0), lean_box(0));
return v___x_28_;
}
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27___redArg___lam__1(lean_object* v_toPure_29_, lean_object* v_recur_30_, lean_object* v_f_31_, lean_object* v_acc_32_, lean_object* v_toBind_33_, lean_object* v_s_34_){
_start:
{
switch(lean_obj_tag(v_s_34_))
{
case 0:
{
lean_object* v_it_35_; lean_object* v_out_36_; lean_object* v___f_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v_it_35_ = lean_ctor_get(v_s_34_, 0);
lean_inc(v_it_35_);
v_out_36_ = lean_ctor_get(v_s_34_, 1);
lean_inc(v_out_36_);
lean_dec_ref_known(v_s_34_, 2);
v___f_37_ = lean_alloc_closure((void*)(l_Std_IterM_DefaultConsumers_forIn_x27___redArg___lam__0), 4, 3);
lean_closure_set(v___f_37_, 0, v_toPure_29_);
lean_closure_set(v___f_37_, 1, v_recur_30_);
lean_closure_set(v___f_37_, 2, v_it_35_);
v___x_38_ = lean_apply_3(v_f_31_, v_out_36_, lean_box(0), v_acc_32_);
v___x_39_ = lean_apply_4(v_toBind_33_, lean_box(0), lean_box(0), v___x_38_, v___f_37_);
return v___x_39_;
}
case 1:
{
lean_object* v_it_40_; lean_object* v___x_41_; 
lean_dec(v_toBind_33_);
lean_dec(v_f_31_);
lean_dec(v_toPure_29_);
v_it_40_ = lean_ctor_get(v_s_34_, 0);
lean_inc(v_it_40_);
lean_dec_ref_known(v_s_34_, 1);
v___x_41_ = lean_apply_4(v_recur_30_, v_it_40_, v_acc_32_, lean_box(0), lean_box(0));
return v___x_41_;
}
case 2:
{
lean_object* v___x_42_; 
lean_dec(v_toBind_33_);
lean_dec(v_f_31_);
lean_dec(v_recur_30_);
v___x_42_ = lean_apply_2(v_toPure_29_, lean_box(0), v_acc_32_);
return v___x_42_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27___redArg___lam__2(lean_object* v_toPure_43_, lean_object* v_f_44_, lean_object* v_toBind_45_, lean_object* v_inst_46_, lean_object* v_lift_47_, lean_object* v_it_48_, lean_object* v_acc_49_, lean_object* v_hP_50_, lean_object* v_recur_51_){
_start:
{
lean_object* v___f_52_; lean_object* v___x_53_; lean_object* v___x_54_; 
v___f_52_ = lean_alloc_closure((void*)(l_Std_IterM_DefaultConsumers_forIn_x27___redArg___lam__1), 6, 5);
lean_closure_set(v___f_52_, 0, v_toPure_43_);
lean_closure_set(v___f_52_, 1, v_recur_51_);
lean_closure_set(v___f_52_, 2, v_f_44_);
lean_closure_set(v___f_52_, 3, v_acc_49_);
lean_closure_set(v___f_52_, 4, v_toBind_45_);
v___x_53_ = lean_apply_1(v_inst_46_, v_it_48_);
v___x_54_ = lean_apply_4(v_lift_47_, lean_box(0), lean_box(0), v___f_52_, v___x_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27___redArg(lean_object* v_inst_55_, lean_object* v_inst_56_, lean_object* v_lift_57_, lean_object* v_it_58_, lean_object* v_init_59_, lean_object* v_f_60_){
_start:
{
lean_object* v_toApplicative_61_; lean_object* v_toBind_62_; lean_object* v_toPure_63_; lean_object* v___f_64_; lean_object* v___x_65_; 
v_toApplicative_61_ = lean_ctor_get(v_inst_56_, 0);
lean_inc_ref(v_toApplicative_61_);
v_toBind_62_ = lean_ctor_get(v_inst_56_, 1);
lean_inc(v_toBind_62_);
lean_dec_ref(v_inst_56_);
v_toPure_63_ = lean_ctor_get(v_toApplicative_61_, 1);
lean_inc(v_toPure_63_);
lean_dec_ref(v_toApplicative_61_);
v___f_64_ = lean_alloc_closure((void*)(l_Std_IterM_DefaultConsumers_forIn_x27___redArg___lam__2), 9, 5);
lean_closure_set(v___f_64_, 0, v_toPure_63_);
lean_closure_set(v___f_64_, 1, v_f_60_);
lean_closure_set(v___f_64_, 2, v_toBind_62_);
lean_closure_set(v___f_64_, 3, v_inst_55_);
lean_closure_set(v___f_64_, 4, v_lift_57_);
v___x_65_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_64_, v_it_58_, v_init_59_, lean_box(0));
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27(lean_object* v_m_66_, lean_object* v_00_u03b1_67_, lean_object* v_00_u03b2_68_, lean_object* v_inst_69_, lean_object* v_n_70_, lean_object* v_inst_71_, lean_object* v_lift_72_, lean_object* v_00_u03b3_73_, lean_object* v_PlausibleForInStep_74_, lean_object* v_it_75_, lean_object* v_init_76_, lean_object* v_P_77_, lean_object* v_hP_78_, lean_object* v_f_79_){
_start:
{
lean_object* v_toApplicative_80_; lean_object* v_toBind_81_; lean_object* v_toPure_82_; lean_object* v___f_83_; lean_object* v___x_84_; 
v_toApplicative_80_ = lean_ctor_get(v_inst_71_, 0);
lean_inc_ref(v_toApplicative_80_);
v_toBind_81_ = lean_ctor_get(v_inst_71_, 1);
lean_inc(v_toBind_81_);
lean_dec_ref(v_inst_71_);
v_toPure_82_ = lean_ctor_get(v_toApplicative_80_, 1);
lean_inc(v_toPure_82_);
lean_dec_ref(v_toApplicative_80_);
v___f_83_ = lean_alloc_closure((void*)(l_Std_IterM_DefaultConsumers_forIn_x27___redArg___lam__2), 9, 5);
lean_closure_set(v___f_83_, 0, v_toPure_82_);
lean_closure_set(v___f_83_, 1, v_f_79_);
lean_closure_set(v___f_83_, 2, v_toBind_81_);
lean_closure_set(v___f_83_, 3, v_inst_69_);
lean_closure_set(v___f_83_, 4, v_lift_72_);
v___x_84_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_83_, v_it_75_, v_init_76_, lean_box(0));
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg___lam__1(lean_object* v_toPure_85_, lean_object* v_inst_86_, lean_object* v_inst_87_, lean_object* v_lift_88_, lean_object* v_f_89_, lean_object* v_init_90_, lean_object* v_toBind_91_, lean_object* v_s_92_){
_start:
{
switch(lean_obj_tag(v_s_92_))
{
case 0:
{
lean_object* v_it_93_; lean_object* v_out_94_; lean_object* v___f_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v_it_93_ = lean_ctor_get(v_s_92_, 0);
lean_inc(v_it_93_);
v_out_94_ = lean_ctor_get(v_s_92_, 1);
lean_inc(v_out_94_);
lean_dec_ref_known(v_s_92_, 2);
lean_inc(v_f_89_);
v___f_95_ = lean_alloc_closure((void*)(l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg___lam__0), 7, 6);
lean_closure_set(v___f_95_, 0, v_toPure_85_);
lean_closure_set(v___f_95_, 1, v_inst_86_);
lean_closure_set(v___f_95_, 2, v_inst_87_);
lean_closure_set(v___f_95_, 3, v_lift_88_);
lean_closure_set(v___f_95_, 4, v_it_93_);
lean_closure_set(v___f_95_, 5, v_f_89_);
v___x_96_ = lean_apply_3(v_f_89_, v_out_94_, lean_box(0), v_init_90_);
v___x_97_ = lean_apply_4(v_toBind_91_, lean_box(0), lean_box(0), v___x_96_, v___f_95_);
return v___x_97_;
}
case 1:
{
lean_object* v_it_98_; lean_object* v___x_99_; 
lean_dec(v_toBind_91_);
lean_dec(v_toPure_85_);
v_it_98_ = lean_ctor_get(v_s_92_, 0);
lean_inc(v_it_98_);
lean_dec_ref_known(v_s_92_, 1);
v___x_99_ = l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg(v_inst_86_, v_inst_87_, v_lift_88_, v_it_98_, v_init_90_, v_f_89_);
return v___x_99_;
}
case 2:
{
lean_object* v___x_100_; 
lean_dec(v_toBind_91_);
lean_dec(v_f_89_);
lean_dec(v_lift_88_);
lean_dec_ref(v_inst_87_);
lean_dec(v_inst_86_);
v___x_100_ = lean_apply_2(v_toPure_85_, lean_box(0), v_init_90_);
return v___x_100_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg(lean_object* v_inst_101_, lean_object* v_inst_102_, lean_object* v_lift_103_, lean_object* v_it_104_, lean_object* v_init_105_, lean_object* v_f_106_){
_start:
{
lean_object* v_toApplicative_107_; lean_object* v_toBind_108_; lean_object* v_toPure_109_; lean_object* v___f_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v_toApplicative_107_ = lean_ctor_get(v_inst_102_, 0);
v_toBind_108_ = lean_ctor_get(v_inst_102_, 1);
lean_inc(v_toBind_108_);
v_toPure_109_ = lean_ctor_get(v_toApplicative_107_, 1);
lean_inc(v_toPure_109_);
lean_inc(v_lift_103_);
lean_inc(v_inst_101_);
v___f_110_ = lean_alloc_closure((void*)(l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg___lam__1), 8, 7);
lean_closure_set(v___f_110_, 0, v_toPure_109_);
lean_closure_set(v___f_110_, 1, v_inst_101_);
lean_closure_set(v___f_110_, 2, v_inst_102_);
lean_closure_set(v___f_110_, 3, v_lift_103_);
lean_closure_set(v___f_110_, 4, v_f_106_);
lean_closure_set(v___f_110_, 5, v_init_105_);
lean_closure_set(v___f_110_, 6, v_toBind_108_);
v___x_111_ = lean_apply_1(v_inst_101_, v_it_104_);
v___x_112_ = lean_apply_4(v_lift_103_, lean_box(0), lean_box(0), v___f_110_, v___x_111_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg___lam__0(lean_object* v_toPure_113_, lean_object* v_inst_114_, lean_object* v_inst_115_, lean_object* v_lift_116_, lean_object* v_it_117_, lean_object* v_f_118_, lean_object* v_____do__lift_119_){
_start:
{
if (lean_ptr_tag(v_____do__lift_119_) == 0)
{
lean_object* v_a_120_; lean_object* v___x_121_; 
lean_dec(v_f_118_);
lean_dec(v_it_117_);
lean_dec(v_lift_116_);
lean_dec_ref(v_inst_115_);
lean_dec(v_inst_114_);
v_a_120_ = lean_ctor_get(v_____do__lift_119_, 0);
lean_inc(v_a_120_);
lean_dec_ref_known(v_____do__lift_119_, 1);
v___x_121_ = lean_apply_2(v_toPure_113_, lean_box(0), v_a_120_);
return v___x_121_;
}
else
{
lean_object* v_a_122_; lean_object* v___x_123_; 
lean_dec(v_toPure_113_);
v_a_122_ = lean_ctor_get(v_____do__lift_119_, 0);
lean_inc(v_a_122_);
lean_dec_ref_known(v_____do__lift_119_, 1);
v___x_123_ = l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg(v_inst_114_, v_inst_115_, v_lift_116_, v_it_117_, v_a_122_, v_f_118_);
return v___x_123_;
}
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded(lean_object* v_m_124_, lean_object* v_00_u03b1_125_, lean_object* v_00_u03b2_126_, lean_object* v_inst_127_, lean_object* v_n_128_, lean_object* v_inst_129_, lean_object* v_lift_130_, lean_object* v_00_u03b3_131_, lean_object* v_PlausibleForInStep_132_, lean_object* v_wf_133_, lean_object* v_it_134_, lean_object* v_init_135_, lean_object* v_P_136_, lean_object* v_hP_137_, lean_object* v_f_138_){
_start:
{
lean_object* v___x_139_; 
v___x_139_ = l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg(v_inst_127_, v_inst_129_, v_lift_130_, v_it_134_, v_init_135_, v_f_138_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wf___redArg(lean_object* v_inst_140_, lean_object* v_inst_141_, lean_object* v_lift_142_, lean_object* v_it_143_, lean_object* v_init_144_, lean_object* v_f_145_){
_start:
{
lean_object* v___x_146_; 
v___x_146_ = l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg(v_inst_140_, v_inst_141_, v_lift_142_, v_it_143_, v_init_144_, v_f_145_);
return v___x_146_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wf(lean_object* v_m_147_, lean_object* v_00_u03b1_148_, lean_object* v_00_u03b2_149_, lean_object* v_inst_150_, lean_object* v_n_151_, lean_object* v_inst_152_, lean_object* v_lift_153_, lean_object* v_00_u03b3_154_, lean_object* v_PlausibleForInStep_155_, lean_object* v_wf_156_, lean_object* v_it_157_, lean_object* v_init_158_, lean_object* v_P_159_, lean_object* v_hP_160_, lean_object* v_f_161_){
_start:
{
lean_object* v___x_162_; 
v___x_162_ = l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg(v_inst_150_, v_inst_152_, v_lift_153_, v_it_157_, v_init_158_, v_f_161_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation___redArg___lam__1(lean_object* v_toPure_163_, lean_object* v_recur_164_, lean_object* v___y_165_, lean_object* v_acc_166_, lean_object* v_toBind_167_, lean_object* v_s_168_){
_start:
{
switch(lean_obj_tag(v_s_168_))
{
case 0:
{
lean_object* v_it_169_; lean_object* v_out_170_; lean_object* v___f_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v_it_169_ = lean_ctor_get(v_s_168_, 0);
lean_inc(v_it_169_);
v_out_170_ = lean_ctor_get(v_s_168_, 1);
lean_inc(v_out_170_);
lean_dec_ref_known(v_s_168_, 2);
v___f_171_ = lean_alloc_closure((void*)(l_Std_IterM_DefaultConsumers_forIn_x27___redArg___lam__0), 4, 3);
lean_closure_set(v___f_171_, 0, v_toPure_163_);
lean_closure_set(v___f_171_, 1, v_recur_164_);
lean_closure_set(v___f_171_, 2, v_it_169_);
v___x_172_ = lean_apply_3(v___y_165_, v_out_170_, lean_box(0), v_acc_166_);
v___x_173_ = lean_apply_4(v_toBind_167_, lean_box(0), lean_box(0), v___x_172_, v___f_171_);
return v___x_173_;
}
case 1:
{
lean_object* v_it_174_; lean_object* v___x_175_; 
lean_dec(v_toBind_167_);
lean_dec(v___y_165_);
lean_dec(v_toPure_163_);
v_it_174_ = lean_ctor_get(v_s_168_, 0);
lean_inc(v_it_174_);
lean_dec_ref_known(v_s_168_, 1);
v___x_175_ = lean_apply_4(v_recur_164_, v_it_174_, v_acc_166_, lean_box(0), lean_box(0));
return v___x_175_;
}
case 2:
{
lean_object* v___x_176_; 
lean_dec(v_toBind_167_);
lean_dec(v___y_165_);
lean_dec(v_recur_164_);
v___x_176_ = lean_apply_2(v_toPure_163_, lean_box(0), v_acc_166_);
return v___x_176_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation___redArg___lam__0(lean_object* v_toPure_177_, lean_object* v___y_178_, lean_object* v_toBind_179_, lean_object* v_inst_180_, lean_object* v_lift_181_, lean_object* v_it_182_, lean_object* v_acc_183_, lean_object* v_hP_184_, lean_object* v_recur_185_){
_start:
{
lean_object* v___f_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v___f_186_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_defaultImplementation___redArg___lam__1), 6, 5);
lean_closure_set(v___f_186_, 0, v_toPure_177_);
lean_closure_set(v___f_186_, 1, v_recur_185_);
lean_closure_set(v___f_186_, 2, v___y_178_);
lean_closure_set(v___f_186_, 3, v_acc_183_);
lean_closure_set(v___f_186_, 4, v_toBind_179_);
v___x_187_ = lean_apply_1(v_inst_180_, v_it_182_);
v___x_188_ = lean_apply_4(v_lift_181_, lean_box(0), lean_box(0), v___f_186_, v___x_187_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation___redArg___lam__2(lean_object* v_inst_189_, lean_object* v_inst_190_, lean_object* v_lift_191_, lean_object* v_00_u03b3_192_, lean_object* v_Pl_193_, lean_object* v_it_194_, lean_object* v_init_195_, lean_object* v___y_196_){
_start:
{
lean_object* v_toApplicative_197_; lean_object* v_toBind_198_; lean_object* v_toPure_199_; lean_object* v___f_200_; lean_object* v___x_201_; 
v_toApplicative_197_ = lean_ctor_get(v_inst_189_, 0);
lean_inc_ref(v_toApplicative_197_);
v_toBind_198_ = lean_ctor_get(v_inst_189_, 1);
lean_inc(v_toBind_198_);
lean_dec_ref(v_inst_189_);
v_toPure_199_ = lean_ctor_get(v_toApplicative_197_, 1);
lean_inc(v_toPure_199_);
lean_dec_ref(v_toApplicative_197_);
v___f_200_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_defaultImplementation___redArg___lam__0), 9, 5);
lean_closure_set(v___f_200_, 0, v_toPure_199_);
lean_closure_set(v___f_200_, 1, v___y_196_);
lean_closure_set(v___f_200_, 2, v_toBind_198_);
lean_closure_set(v___f_200_, 3, v_inst_190_);
lean_closure_set(v___f_200_, 4, v_lift_191_);
v___x_201_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_200_, v_it_194_, v_init_195_, lean_box(0));
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation___redArg(lean_object* v_inst_202_, lean_object* v_inst_203_){
_start:
{
lean_object* v___f_204_; 
v___f_204_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_defaultImplementation___redArg___lam__2), 8, 2);
lean_closure_set(v___f_204_, 0, v_inst_202_);
lean_closure_set(v___f_204_, 1, v_inst_203_);
return v___f_204_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation(lean_object* v_00_u03b2_205_, lean_object* v_00_u03b1_206_, lean_object* v_m_207_, lean_object* v_n_208_, lean_object* v_inst_209_, lean_object* v_inst_210_){
_start:
{
lean_object* v___f_211_; 
v___f_211_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_defaultImplementation___redArg___lam__2), 8, 2);
lean_closure_set(v___f_211_, 0, v_inst_209_);
lean_closure_set(v___f_211_, 1, v_inst_210_);
return v___f_211_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0(lean_object* v_toPure_212_, lean_object* v_____do__lift_213_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = lean_apply_2(v_toPure_212_, lean_box(0), v_____do__lift_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__1(lean_object* v_f_215_, lean_object* v_toBind_216_, lean_object* v___f_217_, lean_object* v_x1_218_, lean_object* v_x2_219_, lean_object* v_x3_220_){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_221_ = lean_apply_3(v_f_215_, v_x1_218_, lean_box(0), v_x3_220_);
v___x_222_ = lean_apply_4(v_toBind_216_, lean_box(0), lean_box(0), v___x_221_, v___f_217_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__2(lean_object* v_toBind_223_, lean_object* v___f_224_, lean_object* v_inst_225_, lean_object* v_lift_226_, lean_object* v_00_u03b3_227_, lean_object* v_it_228_, lean_object* v_init_229_, lean_object* v_f_230_){
_start:
{
lean_object* v___f_231_; lean_object* v___x_232_; 
v___f_231_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__1), 6, 3);
lean_closure_set(v___f_231_, 0, v_f_230_);
lean_closure_set(v___f_231_, 1, v_toBind_223_);
lean_closure_set(v___f_231_, 2, v___f_224_);
v___x_232_ = lean_apply_6(v_inst_225_, v_lift_226_, lean_box(0), lean_box(0), v_it_228_, v_init_229_, v___f_231_);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___redArg(lean_object* v_inst_233_, lean_object* v_inst_234_, lean_object* v_lift_235_){
_start:
{
lean_object* v_toApplicative_236_; lean_object* v_toBind_237_; lean_object* v_toPure_238_; lean_object* v___f_239_; lean_object* v___f_240_; 
v_toApplicative_236_ = lean_ctor_get(v_inst_234_, 0);
lean_inc_ref(v_toApplicative_236_);
v_toBind_237_ = lean_ctor_get(v_inst_234_, 1);
lean_inc(v_toBind_237_);
lean_dec_ref(v_inst_234_);
v_toPure_238_ = lean_ctor_get(v_toApplicative_236_, 1);
lean_inc(v_toPure_238_);
lean_dec_ref(v_toApplicative_236_);
v___f_239_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_239_, 0, v_toPure_238_);
v___f_240_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__2), 8, 4);
lean_closure_set(v___f_240_, 0, v_toBind_237_);
lean_closure_set(v___f_240_, 1, v___f_239_);
lean_closure_set(v___f_240_, 2, v_inst_233_);
lean_closure_set(v___f_240_, 3, v_lift_235_);
return v___f_240_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27(lean_object* v_m_241_, lean_object* v_n_242_, lean_object* v_00_u03b1_243_, lean_object* v_00_u03b2_244_, lean_object* v_inst_245_, lean_object* v_inst_246_, lean_object* v_inst_247_, lean_object* v_lift_248_){
_start:
{
lean_object* v_toApplicative_249_; lean_object* v_toBind_250_; lean_object* v_toPure_251_; lean_object* v___f_252_; lean_object* v___f_253_; 
v_toApplicative_249_ = lean_ctor_get(v_inst_247_, 0);
lean_inc_ref(v_toApplicative_249_);
v_toBind_250_ = lean_ctor_get(v_inst_247_, 1);
lean_inc(v_toBind_250_);
lean_dec_ref(v_inst_247_);
v_toPure_251_ = lean_ctor_get(v_toApplicative_249_, 1);
lean_inc(v_toPure_251_);
lean_dec_ref(v_toApplicative_249_);
v___f_252_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_252_, 0, v_toPure_251_);
v___f_253_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__2), 8, 4);
lean_closure_set(v___f_253_, 0, v_toBind_250_);
lean_closure_set(v___f_253_, 1, v___f_252_);
lean_closure_set(v___f_253_, 2, v_inst_246_);
lean_closure_set(v___f_253_, 3, v_lift_248_);
return v___f_253_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___boxed(lean_object* v_m_254_, lean_object* v_n_255_, lean_object* v_00_u03b1_256_, lean_object* v_00_u03b2_257_, lean_object* v_inst_258_, lean_object* v_inst_259_, lean_object* v_inst_260_, lean_object* v_lift_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l_Std_IteratorLoop_finiteForIn_x27(v_m_254_, v_n_255_, v_00_u03b1_256_, v_00_u03b2_257_, v_inst_258_, v_inst_259_, v_inst_260_, v_lift_261_);
lean_dec(v_inst_258_);
return v_res_262_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27___redArg___lam__0(lean_object* v_inst_263_, lean_object* v_toBind_264_, lean_object* v_x_265_, lean_object* v_x_266_, lean_object* v_f_267_, lean_object* v_x_268_){
_start:
{
lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_269_ = lean_apply_2(v_inst_263_, lean_box(0), v_x_268_);
v___x_270_ = lean_apply_4(v_toBind_264_, lean_box(0), lean_box(0), v___x_269_, v_f_267_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27___redArg___lam__3(lean_object* v_toBind_271_, lean_object* v___f_272_, lean_object* v_inst_273_, lean_object* v___f_274_, lean_object* v_00_u03b3_275_, lean_object* v_it_276_, lean_object* v_init_277_, lean_object* v_f_278_){
_start:
{
lean_object* v___f_279_; lean_object* v___x_280_; 
v___f_279_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__1), 6, 3);
lean_closure_set(v___f_279_, 0, v_f_278_);
lean_closure_set(v___f_279_, 1, v_toBind_271_);
lean_closure_set(v___f_279_, 2, v___f_272_);
v___x_280_ = lean_apply_6(v_inst_273_, v___f_274_, lean_box(0), lean_box(0), v_it_276_, v_init_277_, v___f_279_);
return v___x_280_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27___redArg(lean_object* v_inst_281_, lean_object* v_inst_282_, lean_object* v_inst_283_){
_start:
{
lean_object* v_toApplicative_284_; lean_object* v_toBind_285_; lean_object* v_toPure_286_; lean_object* v___f_287_; lean_object* v___f_288_; lean_object* v___f_289_; 
v_toApplicative_284_ = lean_ctor_get(v_inst_282_, 0);
lean_inc_ref(v_toApplicative_284_);
v_toBind_285_ = lean_ctor_get(v_inst_282_, 1);
lean_inc_n(v_toBind_285_, 2);
lean_dec_ref(v_inst_282_);
v_toPure_286_ = lean_ctor_get(v_toApplicative_284_, 1);
lean_inc(v_toPure_286_);
lean_dec_ref(v_toApplicative_284_);
v___f_287_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_287_, 0, v_inst_283_);
lean_closure_set(v___f_287_, 1, v_toBind_285_);
v___f_288_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_288_, 0, v_toPure_286_);
v___f_289_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_289_, 0, v_toBind_285_);
lean_closure_set(v___f_289_, 1, v___f_288_);
lean_closure_set(v___f_289_, 2, v_inst_281_);
lean_closure_set(v___f_289_, 3, v___f_287_);
return v___f_289_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27(lean_object* v_m_290_, lean_object* v_n_291_, lean_object* v_00_u03b1_292_, lean_object* v_00_u03b2_293_, lean_object* v_inst_294_, lean_object* v_inst_295_, lean_object* v_inst_296_, lean_object* v_inst_297_){
_start:
{
lean_object* v_toApplicative_298_; lean_object* v_toBind_299_; lean_object* v_toPure_300_; lean_object* v___f_301_; lean_object* v___f_302_; lean_object* v___f_303_; 
v_toApplicative_298_ = lean_ctor_get(v_inst_296_, 0);
lean_inc_ref(v_toApplicative_298_);
v_toBind_299_ = lean_ctor_get(v_inst_296_, 1);
lean_inc_n(v_toBind_299_, 2);
lean_dec_ref(v_inst_296_);
v_toPure_300_ = lean_ctor_get(v_toApplicative_298_, 1);
lean_inc(v_toPure_300_);
lean_dec_ref(v_toApplicative_298_);
v___f_301_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_301_, 0, v_inst_297_);
lean_closure_set(v___f_301_, 1, v_toBind_299_);
v___f_302_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_302_, 0, v_toPure_300_);
v___f_303_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_303_, 0, v_toBind_299_);
lean_closure_set(v___f_303_, 1, v___f_302_);
lean_closure_set(v___f_303_, 2, v_inst_295_);
lean_closure_set(v___f_303_, 3, v___f_301_);
return v___f_303_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27___boxed(lean_object* v_m_304_, lean_object* v_n_305_, lean_object* v_00_u03b1_306_, lean_object* v_00_u03b2_307_, lean_object* v_inst_308_, lean_object* v_inst_309_, lean_object* v_inst_310_, lean_object* v_inst_311_){
_start:
{
lean_object* v_res_312_; 
v_res_312_ = l_Std_IterM_instForIn_x27(v_m_304_, v_n_305_, v_00_u03b1_306_, v_00_u03b2_307_, v_inst_308_, v_inst_309_, v_inst_310_, v_inst_311_);
lean_dec(v_inst_308_);
return v_res_312_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForInOfIteratorLoop___redArg(lean_object* v_inst_313_, lean_object* v_inst_314_, lean_object* v_inst_315_){
_start:
{
lean_object* v_toApplicative_316_; lean_object* v_toBind_317_; lean_object* v_toPure_318_; lean_object* v___f_319_; lean_object* v___f_320_; lean_object* v___f_321_; lean_object* v___f_322_; 
v_toApplicative_316_ = lean_ctor_get(v_inst_315_, 0);
lean_inc_ref(v_toApplicative_316_);
v_toBind_317_ = lean_ctor_get(v_inst_315_, 1);
lean_inc_n(v_toBind_317_, 2);
lean_dec_ref(v_inst_315_);
v_toPure_318_ = lean_ctor_get(v_toApplicative_316_, 1);
lean_inc(v_toPure_318_);
lean_dec_ref(v_toApplicative_316_);
v___f_319_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_319_, 0, v_inst_314_);
lean_closure_set(v___f_319_, 1, v_toBind_317_);
v___f_320_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_320_, 0, v_toPure_318_);
v___f_321_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_321_, 0, v_toBind_317_);
lean_closure_set(v___f_321_, 1, v___f_320_);
lean_closure_set(v___f_321_, 2, v_inst_313_);
lean_closure_set(v___f_321_, 3, v___f_319_);
v___f_322_ = lean_alloc_closure((void*)(l_instForInOfForIn_x27___redArg___lam__1), 5, 1);
lean_closure_set(v___f_322_, 0, v___f_321_);
return v___f_322_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForInOfIteratorLoop(lean_object* v_m_323_, lean_object* v_n_324_, lean_object* v_00_u03b1_325_, lean_object* v_00_u03b2_326_, lean_object* v_inst_327_, lean_object* v_inst_328_, lean_object* v_inst_329_, lean_object* v_inst_330_){
_start:
{
lean_object* v___x_331_; 
v___x_331_ = l_Std_IterM_instForInOfIteratorLoop___redArg(v_inst_328_, v_inst_329_, v_inst_330_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForInOfIteratorLoop___boxed(lean_object* v_m_332_, lean_object* v_n_333_, lean_object* v_00_u03b1_334_, lean_object* v_00_u03b2_335_, lean_object* v_inst_336_, lean_object* v_inst_337_, lean_object* v_inst_338_, lean_object* v_inst_339_){
_start:
{
lean_object* v_res_340_; 
v_res_340_ = l_Std_IterM_instForInOfIteratorLoop(v_m_332_, v_n_333_, v_00_u03b1_334_, v_00_u03b2_335_, v_inst_336_, v_inst_337_, v_inst_338_, v_inst_339_);
lean_dec(v_inst_336_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForIn_x27___redArg___lam__3(lean_object* v_toBind_341_, lean_object* v___f_342_, lean_object* v_inst_343_, lean_object* v___f_344_, lean_object* v_00_u03b2_345_, lean_object* v_it_346_, lean_object* v_init_347_, lean_object* v_f_348_){
_start:
{
lean_object* v___f_349_; lean_object* v___x_350_; 
v___f_349_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__1), 6, 3);
lean_closure_set(v___f_349_, 0, v_f_348_);
lean_closure_set(v___f_349_, 1, v_toBind_341_);
lean_closure_set(v___f_349_, 2, v___f_342_);
v___x_350_ = lean_apply_6(v_inst_343_, v___f_344_, lean_box(0), lean_box(0), v_it_346_, v_init_347_, v___f_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForIn_x27___redArg(lean_object* v_inst_351_, lean_object* v_inst_352_, lean_object* v_inst_353_){
_start:
{
lean_object* v_toApplicative_354_; lean_object* v_toBind_355_; lean_object* v_toPure_356_; lean_object* v___f_357_; lean_object* v___f_358_; lean_object* v___f_359_; 
v_toApplicative_354_ = lean_ctor_get(v_inst_353_, 0);
lean_inc_ref(v_toApplicative_354_);
v_toBind_355_ = lean_ctor_get(v_inst_353_, 1);
lean_inc_n(v_toBind_355_, 2);
lean_dec_ref(v_inst_353_);
v_toPure_356_ = lean_ctor_get(v_toApplicative_354_, 1);
lean_inc(v_toPure_356_);
lean_dec_ref(v_toApplicative_354_);
v___f_357_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_357_, 0, v_inst_352_);
lean_closure_set(v___f_357_, 1, v_toBind_355_);
v___f_358_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_358_, 0, v_toPure_356_);
v___f_359_ = lean_alloc_closure((void*)(l_Std_IterM_Partial_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_359_, 0, v_toBind_355_);
lean_closure_set(v___f_359_, 1, v___f_358_);
lean_closure_set(v___f_359_, 2, v_inst_351_);
lean_closure_set(v___f_359_, 3, v___f_357_);
return v___f_359_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForIn_x27(lean_object* v_m_360_, lean_object* v_n_361_, lean_object* v_00_u03b1_362_, lean_object* v_00_u03b2_363_, lean_object* v_inst_364_, lean_object* v_inst_365_, lean_object* v_inst_366_, lean_object* v_inst_367_){
_start:
{
lean_object* v_toApplicative_368_; lean_object* v_toBind_369_; lean_object* v_toPure_370_; lean_object* v___f_371_; lean_object* v___f_372_; lean_object* v___f_373_; 
v_toApplicative_368_ = lean_ctor_get(v_inst_367_, 0);
lean_inc_ref(v_toApplicative_368_);
v_toBind_369_ = lean_ctor_get(v_inst_367_, 1);
lean_inc_n(v_toBind_369_, 2);
lean_dec_ref(v_inst_367_);
v_toPure_370_ = lean_ctor_get(v_toApplicative_368_, 1);
lean_inc(v_toPure_370_);
lean_dec_ref(v_toApplicative_368_);
v___f_371_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_371_, 0, v_inst_366_);
lean_closure_set(v___f_371_, 1, v_toBind_369_);
v___f_372_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_372_, 0, v_toPure_370_);
v___f_373_ = lean_alloc_closure((void*)(l_Std_IterM_Partial_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_373_, 0, v_toBind_369_);
lean_closure_set(v___f_373_, 1, v___f_372_);
lean_closure_set(v___f_373_, 2, v_inst_365_);
lean_closure_set(v___f_373_, 3, v___f_371_);
return v___f_373_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForIn_x27___boxed(lean_object* v_m_374_, lean_object* v_n_375_, lean_object* v_00_u03b1_376_, lean_object* v_00_u03b2_377_, lean_object* v_inst_378_, lean_object* v_inst_379_, lean_object* v_inst_380_, lean_object* v_inst_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_Std_IterM_Partial_instForIn_x27(v_m_374_, v_n_375_, v_00_u03b1_376_, v_00_u03b2_377_, v_inst_378_, v_inst_379_, v_inst_380_, v_inst_381_);
lean_dec(v_inst_378_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_instForIn_x27___redArg(lean_object* v_inst_383_, lean_object* v_inst_384_, lean_object* v_inst_385_){
_start:
{
lean_object* v_toApplicative_386_; lean_object* v_toBind_387_; lean_object* v_toPure_388_; lean_object* v___f_389_; lean_object* v___f_390_; lean_object* v___f_391_; 
v_toApplicative_386_ = lean_ctor_get(v_inst_385_, 0);
lean_inc_ref(v_toApplicative_386_);
v_toBind_387_ = lean_ctor_get(v_inst_385_, 1);
lean_inc_n(v_toBind_387_, 2);
lean_dec_ref(v_inst_385_);
v_toPure_388_ = lean_ctor_get(v_toApplicative_386_, 1);
lean_inc(v_toPure_388_);
lean_dec_ref(v_toApplicative_386_);
v___f_389_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_389_, 0, v_inst_384_);
lean_closure_set(v___f_389_, 1, v_toBind_387_);
v___f_390_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_390_, 0, v_toPure_388_);
v___f_391_ = lean_alloc_closure((void*)(l_Std_IterM_Partial_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_391_, 0, v_toBind_387_);
lean_closure_set(v___f_391_, 1, v___f_390_);
lean_closure_set(v___f_391_, 2, v_inst_383_);
lean_closure_set(v___f_391_, 3, v___f_389_);
return v___f_391_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_instForIn_x27(lean_object* v_m_392_, lean_object* v_n_393_, lean_object* v_00_u03b1_394_, lean_object* v_00_u03b2_395_, lean_object* v_inst_396_, lean_object* v_inst_397_, lean_object* v_inst_398_, lean_object* v_inst_399_, lean_object* v_inst_400_){
_start:
{
lean_object* v_toApplicative_401_; lean_object* v_toBind_402_; lean_object* v_toPure_403_; lean_object* v___f_404_; lean_object* v___f_405_; lean_object* v___f_406_; 
v_toApplicative_401_ = lean_ctor_get(v_inst_399_, 0);
lean_inc_ref(v_toApplicative_401_);
v_toBind_402_ = lean_ctor_get(v_inst_399_, 1);
lean_inc_n(v_toBind_402_, 2);
lean_dec_ref(v_inst_399_);
v_toPure_403_ = lean_ctor_get(v_toApplicative_401_, 1);
lean_inc(v_toPure_403_);
lean_dec_ref(v_toApplicative_401_);
v___f_404_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_404_, 0, v_inst_398_);
lean_closure_set(v___f_404_, 1, v_toBind_402_);
v___f_405_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_405_, 0, v_toPure_403_);
v___f_406_ = lean_alloc_closure((void*)(l_Std_IterM_Partial_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_406_, 0, v_toBind_402_);
lean_closure_set(v___f_406_, 1, v___f_405_);
lean_closure_set(v___f_406_, 2, v_inst_397_);
lean_closure_set(v___f_406_, 3, v___f_404_);
return v___f_406_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_instForIn_x27___boxed(lean_object* v_m_407_, lean_object* v_n_408_, lean_object* v_00_u03b1_409_, lean_object* v_00_u03b2_410_, lean_object* v_inst_411_, lean_object* v_inst_412_, lean_object* v_inst_413_, lean_object* v_inst_414_, lean_object* v_inst_415_){
_start:
{
lean_object* v_res_416_; 
v_res_416_ = l_Std_IterM_Total_instForIn_x27(v_m_407_, v_n_408_, v_00_u03b1_409_, v_00_u03b2_410_, v_inst_411_, v_inst_412_, v_inst_413_, v_inst_414_, v_inst_415_);
lean_dec(v_inst_411_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForInOfIteratorLoop___redArg(lean_object* v_inst_417_, lean_object* v_inst_418_, lean_object* v_inst_419_){
_start:
{
lean_object* v_toApplicative_420_; lean_object* v_toBind_421_; lean_object* v_toPure_422_; lean_object* v___f_423_; lean_object* v___f_424_; lean_object* v___f_425_; lean_object* v___f_426_; 
v_toApplicative_420_ = lean_ctor_get(v_inst_419_, 0);
lean_inc_ref(v_toApplicative_420_);
v_toBind_421_ = lean_ctor_get(v_inst_419_, 1);
lean_inc_n(v_toBind_421_, 2);
lean_dec_ref(v_inst_419_);
v_toPure_422_ = lean_ctor_get(v_toApplicative_420_, 1);
lean_inc(v_toPure_422_);
lean_dec_ref(v_toApplicative_420_);
v___f_423_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_423_, 0, v_inst_418_);
lean_closure_set(v___f_423_, 1, v_toBind_421_);
v___f_424_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_424_, 0, v_toPure_422_);
v___f_425_ = lean_alloc_closure((void*)(l_Std_IterM_Partial_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_425_, 0, v_toBind_421_);
lean_closure_set(v___f_425_, 1, v___f_424_);
lean_closure_set(v___f_425_, 2, v_inst_417_);
lean_closure_set(v___f_425_, 3, v___f_423_);
v___f_426_ = lean_alloc_closure((void*)(l_instForInOfForIn_x27___redArg___lam__1), 5, 1);
lean_closure_set(v___f_426_, 0, v___f_425_);
return v___f_426_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForInOfIteratorLoop(lean_object* v_m_427_, lean_object* v_n_428_, lean_object* v_00_u03b1_429_, lean_object* v_00_u03b2_430_, lean_object* v_inst_431_, lean_object* v_inst_432_, lean_object* v_inst_433_, lean_object* v_inst_434_){
_start:
{
lean_object* v___x_435_; 
v___x_435_ = l_Std_IterM_Partial_instForInOfIteratorLoop___redArg(v_inst_432_, v_inst_433_, v_inst_434_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForInOfIteratorLoop___boxed(lean_object* v_m_436_, lean_object* v_n_437_, lean_object* v_00_u03b1_438_, lean_object* v_00_u03b2_439_, lean_object* v_inst_440_, lean_object* v_inst_441_, lean_object* v_inst_442_, lean_object* v_inst_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_Std_IterM_Partial_instForInOfIteratorLoop(v_m_436_, v_n_437_, v_00_u03b1_438_, v_00_u03b2_439_, v_inst_440_, v_inst_441_, v_inst_442_, v_inst_443_);
lean_dec(v_inst_440_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite___redArg(lean_object* v_inst_445_, lean_object* v_inst_446_, lean_object* v_inst_447_){
_start:
{
lean_object* v_toApplicative_448_; lean_object* v_toBind_449_; lean_object* v_toPure_450_; lean_object* v___f_451_; lean_object* v___f_452_; lean_object* v___f_453_; lean_object* v___f_454_; 
v_toApplicative_448_ = lean_ctor_get(v_inst_447_, 0);
lean_inc_ref(v_toApplicative_448_);
v_toBind_449_ = lean_ctor_get(v_inst_447_, 1);
lean_inc_n(v_toBind_449_, 2);
lean_dec_ref(v_inst_447_);
v_toPure_450_ = lean_ctor_get(v_toApplicative_448_, 1);
lean_inc(v_toPure_450_);
lean_dec_ref(v_toApplicative_448_);
v___f_451_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_451_, 0, v_inst_446_);
lean_closure_set(v___f_451_, 1, v_toBind_449_);
v___f_452_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_452_, 0, v_toPure_450_);
v___f_453_ = lean_alloc_closure((void*)(l_Std_IterM_Partial_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_453_, 0, v_toBind_449_);
lean_closure_set(v___f_453_, 1, v___f_452_);
lean_closure_set(v___f_453_, 2, v_inst_445_);
lean_closure_set(v___f_453_, 3, v___f_451_);
v___f_454_ = lean_alloc_closure((void*)(l_instForInOfForIn_x27___redArg___lam__1), 5, 1);
lean_closure_set(v___f_454_, 0, v___f_453_);
return v___f_454_;
}
}
LEAN_EXPORT lean_object* l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite(lean_object* v_m_455_, lean_object* v_n_456_, lean_object* v_00_u03b1_457_, lean_object* v_00_u03b2_458_, lean_object* v_inst_459_, lean_object* v_inst_460_, lean_object* v_inst_461_, lean_object* v_inst_462_, lean_object* v_inst_463_){
_start:
{
lean_object* v___x_464_; 
v___x_464_ = l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite___redArg(v_inst_460_, v_inst_461_, v_inst_462_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite___boxed(lean_object* v_m_465_, lean_object* v_n_466_, lean_object* v_00_u03b1_467_, lean_object* v_00_u03b2_468_, lean_object* v_inst_469_, lean_object* v_inst_470_, lean_object* v_inst_471_, lean_object* v_inst_472_, lean_object* v_inst_473_){
_start:
{
lean_object* v_res_474_; 
v_res_474_ = l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite(v_m_465_, v_n_466_, v_00_u03b1_467_, v_00_u03b2_468_, v_inst_469_, v_inst_470_, v_inst_471_, v_inst_472_, v_inst_473_);
lean_dec(v_inst_469_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1(lean_object* v_toPure_475_, lean_object* v_____do__lift_476_){
_start:
{
lean_object* v___x_477_; 
v___x_477_ = lean_apply_2(v_toPure_475_, lean_box(0), v_____do__lift_476_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg___lam__0(lean_object* v___x_478_, lean_object* v_toPure_479_, lean_object* v_____r_480_){
_start:
{
lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_481_, 0, v___x_478_);
v___x_482_ = lean_apply_2(v_toPure_479_, lean_box(0), v___x_481_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg___lam__2(lean_object* v_f_483_, lean_object* v_toBind_484_, lean_object* v___f_485_, lean_object* v___f_486_, lean_object* v_x1_487_, lean_object* v_x2_488_, lean_object* v_x3_489_){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; 
v___x_490_ = lean_apply_1(v_f_483_, v_x1_487_);
lean_inc(v_toBind_484_);
v___x_491_ = lean_apply_4(v_toBind_484_, lean_box(0), lean_box(0), v___x_490_, v___f_485_);
v___x_492_ = lean_apply_4(v_toBind_484_, lean_box(0), lean_box(0), v___x_491_, v___f_486_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg___lam__3(lean_object* v_toPure_493_, lean_object* v_toBind_494_, lean_object* v___f_495_, lean_object* v_inst_496_, lean_object* v___f_497_, lean_object* v_it_498_, lean_object* v_f_499_){
_start:
{
lean_object* v___x_500_; lean_object* v___f_501_; lean_object* v___f_502_; lean_object* v___x_503_; 
v___x_500_ = lean_box(0);
v___f_501_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__0), 3, 2);
lean_closure_set(v___f_501_, 0, v___x_500_);
lean_closure_set(v___f_501_, 1, v_toPure_493_);
v___f_502_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__2), 7, 4);
lean_closure_set(v___f_502_, 0, v_f_499_);
lean_closure_set(v___f_502_, 1, v_toBind_494_);
lean_closure_set(v___f_502_, 2, v___f_501_);
lean_closure_set(v___f_502_, 3, v___f_495_);
v___x_503_ = lean_apply_6(v_inst_496_, v___f_497_, lean_box(0), lean_box(0), v_it_498_, v___x_500_, v___f_502_);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg(lean_object* v_inst_504_, lean_object* v_inst_505_, lean_object* v_inst_506_){
_start:
{
lean_object* v_toApplicative_507_; lean_object* v_toBind_508_; lean_object* v_toPure_509_; lean_object* v___f_510_; lean_object* v___f_511_; lean_object* v___f_512_; 
v_toApplicative_507_ = lean_ctor_get(v_inst_505_, 0);
lean_inc_ref(v_toApplicative_507_);
v_toBind_508_ = lean_ctor_get(v_inst_505_, 1);
lean_inc_n(v_toBind_508_, 2);
lean_dec_ref(v_inst_505_);
v_toPure_509_ = lean_ctor_get(v_toApplicative_507_, 1);
lean_inc_n(v_toPure_509_, 2);
lean_dec_ref(v_toApplicative_507_);
v___f_510_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_510_, 0, v_inst_506_);
lean_closure_set(v___f_510_, 1, v_toBind_508_);
v___f_511_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_511_, 0, v_toPure_509_);
v___f_512_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__3), 7, 5);
lean_closure_set(v___f_512_, 0, v_toPure_509_);
lean_closure_set(v___f_512_, 1, v_toBind_508_);
lean_closure_set(v___f_512_, 2, v___f_511_);
lean_closure_set(v___f_512_, 3, v_inst_504_);
lean_closure_set(v___f_512_, 4, v___f_510_);
return v___f_512_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop(lean_object* v_m_513_, lean_object* v_n_514_, lean_object* v_00_u03b1_515_, lean_object* v_00_u03b2_516_, lean_object* v_inst_517_, lean_object* v_inst_518_, lean_object* v_inst_519_, lean_object* v_inst_520_){
_start:
{
lean_object* v___x_521_; 
v___x_521_ = l_Std_IterM_instForMOfIteratorLoop___redArg(v_inst_518_, v_inst_519_, v_inst_520_);
return v___x_521_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___boxed(lean_object* v_m_522_, lean_object* v_n_523_, lean_object* v_00_u03b1_524_, lean_object* v_00_u03b2_525_, lean_object* v_inst_526_, lean_object* v_inst_527_, lean_object* v_inst_528_, lean_object* v_inst_529_){
_start:
{
lean_object* v_res_530_; 
v_res_530_ = l_Std_IterM_instForMOfIteratorLoop(v_m_522_, v_n_523_, v_00_u03b1_524_, v_00_u03b2_525_, v_inst_526_, v_inst_527_, v_inst_528_, v_inst_529_);
lean_dec(v_inst_526_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForMOfItreratorLoop___redArg(lean_object* v_inst_531_, lean_object* v_inst_532_, lean_object* v_inst_533_){
_start:
{
lean_object* v_toApplicative_534_; lean_object* v_toBind_535_; lean_object* v_toPure_536_; lean_object* v___f_537_; lean_object* v___f_538_; lean_object* v___f_539_; 
v_toApplicative_534_ = lean_ctor_get(v_inst_531_, 0);
lean_inc_ref(v_toApplicative_534_);
v_toBind_535_ = lean_ctor_get(v_inst_531_, 1);
lean_inc_n(v_toBind_535_, 2);
lean_dec_ref(v_inst_531_);
v_toPure_536_ = lean_ctor_get(v_toApplicative_534_, 1);
lean_inc_n(v_toPure_536_, 2);
lean_dec_ref(v_toApplicative_534_);
v___f_537_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_537_, 0, v_inst_533_);
lean_closure_set(v___f_537_, 1, v_toBind_535_);
v___f_538_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_538_, 0, v_toPure_536_);
v___f_539_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__3), 7, 5);
lean_closure_set(v___f_539_, 0, v_toPure_536_);
lean_closure_set(v___f_539_, 1, v_toBind_535_);
lean_closure_set(v___f_539_, 2, v___f_538_);
lean_closure_set(v___f_539_, 3, v_inst_532_);
lean_closure_set(v___f_539_, 4, v___f_537_);
return v___f_539_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForMOfItreratorLoop(lean_object* v_m_540_, lean_object* v_n_541_, lean_object* v_00_u03b1_542_, lean_object* v_00_u03b2_543_, lean_object* v_inst_544_, lean_object* v_inst_545_, lean_object* v_inst_546_, lean_object* v_inst_547_){
_start:
{
lean_object* v___x_548_; 
v___x_548_ = l_Std_IterM_Partial_instForMOfItreratorLoop___redArg(v_inst_544_, v_inst_546_, v_inst_547_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForMOfItreratorLoop___boxed(lean_object* v_m_549_, lean_object* v_n_550_, lean_object* v_00_u03b1_551_, lean_object* v_00_u03b2_552_, lean_object* v_inst_553_, lean_object* v_inst_554_, lean_object* v_inst_555_, lean_object* v_inst_556_){
_start:
{
lean_object* v_res_557_; 
v_res_557_ = l_Std_IterM_Partial_instForMOfItreratorLoop(v_m_549_, v_n_550_, v_00_u03b1_551_, v_00_u03b2_552_, v_inst_553_, v_inst_554_, v_inst_555_, v_inst_556_);
lean_dec(v_inst_554_);
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite___redArg(lean_object* v_inst_558_, lean_object* v_inst_559_, lean_object* v_inst_560_){
_start:
{
lean_object* v_toApplicative_561_; lean_object* v_toBind_562_; lean_object* v_toPure_563_; lean_object* v___f_564_; lean_object* v___f_565_; lean_object* v___f_566_; 
v_toApplicative_561_ = lean_ctor_get(v_inst_559_, 0);
lean_inc_ref(v_toApplicative_561_);
v_toBind_562_ = lean_ctor_get(v_inst_559_, 1);
lean_inc_n(v_toBind_562_, 2);
lean_dec_ref(v_inst_559_);
v_toPure_563_ = lean_ctor_get(v_toApplicative_561_, 1);
lean_inc_n(v_toPure_563_, 2);
lean_dec_ref(v_toApplicative_561_);
v___f_564_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_564_, 0, v_inst_560_);
lean_closure_set(v___f_564_, 1, v_toBind_562_);
v___f_565_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_565_, 0, v_toPure_563_);
v___f_566_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__3), 7, 5);
lean_closure_set(v___f_566_, 0, v_toPure_563_);
lean_closure_set(v___f_566_, 1, v_toBind_562_);
lean_closure_set(v___f_566_, 2, v___f_565_);
lean_closure_set(v___f_566_, 3, v_inst_558_);
lean_closure_set(v___f_566_, 4, v___f_564_);
return v___f_566_;
}
}
LEAN_EXPORT lean_object* l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite(lean_object* v_m_567_, lean_object* v_n_568_, lean_object* v_00_u03b1_569_, lean_object* v_00_u03b2_570_, lean_object* v_inst_571_, lean_object* v_inst_572_, lean_object* v_inst_573_, lean_object* v_inst_574_, lean_object* v_inst_575_){
_start:
{
lean_object* v___x_576_; 
v___x_576_ = l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite___redArg(v_inst_572_, v_inst_573_, v_inst_574_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite___boxed(lean_object* v_m_577_, lean_object* v_n_578_, lean_object* v_00_u03b1_579_, lean_object* v_00_u03b2_580_, lean_object* v_inst_581_, lean_object* v_inst_582_, lean_object* v_inst_583_, lean_object* v_inst_584_, lean_object* v_inst_585_){
_start:
{
lean_object* v_res_586_; 
v_res_586_ = l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite(v_m_577_, v_n_578_, v_00_u03b1_579_, v_00_u03b2_580_, v_inst_581_, v_inst_582_, v_inst_583_, v_inst_584_, v_inst_585_);
lean_dec(v_inst_581_);
return v_res_586_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_foldM___redArg___lam__0(lean_object* v_a_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_588_, 0, v_a_587_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_foldM___redArg___lam__3(lean_object* v_toFunctor_589_, lean_object* v_f_590_, lean_object* v___f_591_, lean_object* v_toBind_592_, lean_object* v___f_593_, lean_object* v_x1_594_, lean_object* v_x2_595_, lean_object* v_x3_596_){
_start:
{
lean_object* v_map_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v_map_597_ = lean_ctor_get(v_toFunctor_589_, 0);
lean_inc(v_map_597_);
lean_dec_ref(v_toFunctor_589_);
v___x_598_ = lean_apply_2(v_f_590_, v_x3_596_, v_x1_594_);
v___x_599_ = lean_apply_4(v_map_597_, lean_box(0), lean_box(0), v___f_591_, v___x_598_);
v___x_600_ = lean_apply_4(v_toBind_592_, lean_box(0), lean_box(0), v___x_599_, v___f_593_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_foldM___redArg(lean_object* v_inst_602_, lean_object* v_inst_603_, lean_object* v_inst_604_, lean_object* v_f_605_, lean_object* v_init_606_, lean_object* v_it_607_){
_start:
{
lean_object* v_toApplicative_608_; lean_object* v_toBind_609_; lean_object* v_toFunctor_610_; lean_object* v_toPure_611_; lean_object* v___f_612_; lean_object* v___f_613_; lean_object* v___f_614_; lean_object* v___f_615_; lean_object* v___x_616_; 
v_toApplicative_608_ = lean_ctor_get(v_inst_602_, 0);
lean_inc_ref(v_toApplicative_608_);
v_toBind_609_ = lean_ctor_get(v_inst_602_, 1);
lean_inc_n(v_toBind_609_, 2);
lean_dec_ref(v_inst_602_);
v_toFunctor_610_ = lean_ctor_get(v_toApplicative_608_, 0);
lean_inc_ref(v_toFunctor_610_);
v_toPure_611_ = lean_ctor_get(v_toApplicative_608_, 1);
lean_inc(v_toPure_611_);
lean_dec_ref(v_toApplicative_608_);
v___f_612_ = ((lean_object*)(l_Std_IterM_foldM___redArg___closed__0));
v___f_613_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_613_, 0, v_inst_604_);
lean_closure_set(v___f_613_, 1, v_toBind_609_);
v___f_614_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_614_, 0, v_toPure_611_);
v___f_615_ = lean_alloc_closure((void*)(l_Std_IterM_foldM___redArg___lam__3), 8, 5);
lean_closure_set(v___f_615_, 0, v_toFunctor_610_);
lean_closure_set(v___f_615_, 1, v_f_605_);
lean_closure_set(v___f_615_, 2, v___f_612_);
lean_closure_set(v___f_615_, 3, v_toBind_609_);
lean_closure_set(v___f_615_, 4, v___f_614_);
v___x_616_ = lean_apply_6(v_inst_603_, v___f_613_, lean_box(0), lean_box(0), v_it_607_, v_init_606_, v___f_615_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_foldM(lean_object* v_m_617_, lean_object* v_n_618_, lean_object* v_inst_619_, lean_object* v_00_u03b1_620_, lean_object* v_00_u03b2_621_, lean_object* v_00_u03b3_622_, lean_object* v_inst_623_, lean_object* v_inst_624_, lean_object* v_inst_625_, lean_object* v_f_626_, lean_object* v_init_627_, lean_object* v_it_628_){
_start:
{
lean_object* v_toApplicative_629_; lean_object* v_toBind_630_; lean_object* v_toFunctor_631_; lean_object* v_toPure_632_; lean_object* v___f_633_; lean_object* v___f_634_; lean_object* v___f_635_; lean_object* v___f_636_; lean_object* v___x_637_; 
v_toApplicative_629_ = lean_ctor_get(v_inst_619_, 0);
lean_inc_ref(v_toApplicative_629_);
v_toBind_630_ = lean_ctor_get(v_inst_619_, 1);
lean_inc_n(v_toBind_630_, 2);
lean_dec_ref(v_inst_619_);
v_toFunctor_631_ = lean_ctor_get(v_toApplicative_629_, 0);
lean_inc_ref(v_toFunctor_631_);
v_toPure_632_ = lean_ctor_get(v_toApplicative_629_, 1);
lean_inc(v_toPure_632_);
lean_dec_ref(v_toApplicative_629_);
v___f_633_ = ((lean_object*)(l_Std_IterM_foldM___redArg___closed__0));
v___f_634_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_634_, 0, v_inst_625_);
lean_closure_set(v___f_634_, 1, v_toBind_630_);
v___f_635_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_635_, 0, v_toPure_632_);
v___f_636_ = lean_alloc_closure((void*)(l_Std_IterM_foldM___redArg___lam__3), 8, 5);
lean_closure_set(v___f_636_, 0, v_toFunctor_631_);
lean_closure_set(v___f_636_, 1, v_f_626_);
lean_closure_set(v___f_636_, 2, v___f_633_);
lean_closure_set(v___f_636_, 3, v_toBind_630_);
lean_closure_set(v___f_636_, 4, v___f_635_);
v___x_637_ = lean_apply_6(v_inst_624_, v___f_634_, lean_box(0), lean_box(0), v_it_628_, v_init_627_, v___f_636_);
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_foldM___boxed(lean_object* v_m_638_, lean_object* v_n_639_, lean_object* v_inst_640_, lean_object* v_00_u03b1_641_, lean_object* v_00_u03b2_642_, lean_object* v_00_u03b3_643_, lean_object* v_inst_644_, lean_object* v_inst_645_, lean_object* v_inst_646_, lean_object* v_f_647_, lean_object* v_init_648_, lean_object* v_it_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_Std_IterM_foldM(v_m_638_, v_n_639_, v_inst_640_, v_00_u03b1_641_, v_00_u03b2_642_, v_00_u03b3_643_, v_inst_644_, v_inst_645_, v_inst_646_, v_f_647_, v_init_648_, v_it_649_);
lean_dec(v_inst_644_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_foldM___redArg(lean_object* v_inst_651_, lean_object* v_inst_652_, lean_object* v_inst_653_, lean_object* v_f_654_, lean_object* v_init_655_, lean_object* v_it_656_){
_start:
{
lean_object* v_toApplicative_657_; lean_object* v_toBind_658_; lean_object* v_toFunctor_659_; lean_object* v_toPure_660_; lean_object* v___f_661_; lean_object* v___f_662_; lean_object* v___f_663_; lean_object* v___f_664_; lean_object* v___x_665_; 
v_toApplicative_657_ = lean_ctor_get(v_inst_651_, 0);
lean_inc_ref(v_toApplicative_657_);
v_toBind_658_ = lean_ctor_get(v_inst_651_, 1);
lean_inc_n(v_toBind_658_, 2);
lean_dec_ref(v_inst_651_);
v_toFunctor_659_ = lean_ctor_get(v_toApplicative_657_, 0);
lean_inc_ref(v_toFunctor_659_);
v_toPure_660_ = lean_ctor_get(v_toApplicative_657_, 1);
lean_inc(v_toPure_660_);
lean_dec_ref(v_toApplicative_657_);
v___f_661_ = ((lean_object*)(l_Std_IterM_foldM___redArg___closed__0));
v___f_662_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_662_, 0, v_inst_653_);
lean_closure_set(v___f_662_, 1, v_toBind_658_);
v___f_663_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_663_, 0, v_toPure_660_);
v___f_664_ = lean_alloc_closure((void*)(l_Std_IterM_foldM___redArg___lam__3), 8, 5);
lean_closure_set(v___f_664_, 0, v_toFunctor_659_);
lean_closure_set(v___f_664_, 1, v_f_654_);
lean_closure_set(v___f_664_, 2, v___f_661_);
lean_closure_set(v___f_664_, 3, v_toBind_658_);
lean_closure_set(v___f_664_, 4, v___f_663_);
v___x_665_ = lean_apply_6(v_inst_652_, v___f_662_, lean_box(0), lean_box(0), v_it_656_, v_init_655_, v___f_664_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_foldM(lean_object* v_m_666_, lean_object* v_n_667_, lean_object* v_inst_668_, lean_object* v_00_u03b1_669_, lean_object* v_00_u03b2_670_, lean_object* v_00_u03b3_671_, lean_object* v_inst_672_, lean_object* v_inst_673_, lean_object* v_inst_674_, lean_object* v_f_675_, lean_object* v_init_676_, lean_object* v_it_677_){
_start:
{
lean_object* v_toApplicative_678_; lean_object* v_toBind_679_; lean_object* v_toFunctor_680_; lean_object* v_toPure_681_; lean_object* v___f_682_; lean_object* v___f_683_; lean_object* v___f_684_; lean_object* v___f_685_; lean_object* v___x_686_; 
v_toApplicative_678_ = lean_ctor_get(v_inst_668_, 0);
lean_inc_ref(v_toApplicative_678_);
v_toBind_679_ = lean_ctor_get(v_inst_668_, 1);
lean_inc_n(v_toBind_679_, 2);
lean_dec_ref(v_inst_668_);
v_toFunctor_680_ = lean_ctor_get(v_toApplicative_678_, 0);
lean_inc_ref(v_toFunctor_680_);
v_toPure_681_ = lean_ctor_get(v_toApplicative_678_, 1);
lean_inc(v_toPure_681_);
lean_dec_ref(v_toApplicative_678_);
v___f_682_ = ((lean_object*)(l_Std_IterM_foldM___redArg___closed__0));
v___f_683_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_683_, 0, v_inst_674_);
lean_closure_set(v___f_683_, 1, v_toBind_679_);
v___f_684_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_684_, 0, v_toPure_681_);
v___f_685_ = lean_alloc_closure((void*)(l_Std_IterM_foldM___redArg___lam__3), 8, 5);
lean_closure_set(v___f_685_, 0, v_toFunctor_680_);
lean_closure_set(v___f_685_, 1, v_f_675_);
lean_closure_set(v___f_685_, 2, v___f_682_);
lean_closure_set(v___f_685_, 3, v_toBind_679_);
lean_closure_set(v___f_685_, 4, v___f_684_);
v___x_686_ = lean_apply_6(v_inst_673_, v___f_683_, lean_box(0), lean_box(0), v_it_677_, v_init_676_, v___f_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_foldM___boxed(lean_object* v_m_687_, lean_object* v_n_688_, lean_object* v_inst_689_, lean_object* v_00_u03b1_690_, lean_object* v_00_u03b2_691_, lean_object* v_00_u03b3_692_, lean_object* v_inst_693_, lean_object* v_inst_694_, lean_object* v_inst_695_, lean_object* v_f_696_, lean_object* v_init_697_, lean_object* v_it_698_){
_start:
{
lean_object* v_res_699_; 
v_res_699_ = l_Std_IterM_Partial_foldM(v_m_687_, v_n_688_, v_inst_689_, v_00_u03b1_690_, v_00_u03b2_691_, v_00_u03b3_692_, v_inst_693_, v_inst_694_, v_inst_695_, v_f_696_, v_init_697_, v_it_698_);
lean_dec(v_inst_693_);
return v_res_699_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_foldM___redArg(lean_object* v_inst_700_, lean_object* v_inst_701_, lean_object* v_inst_702_, lean_object* v_f_703_, lean_object* v_init_704_, lean_object* v_it_705_){
_start:
{
lean_object* v_toApplicative_706_; lean_object* v_toBind_707_; lean_object* v_toFunctor_708_; lean_object* v_toPure_709_; lean_object* v___f_710_; lean_object* v___f_711_; lean_object* v___f_712_; lean_object* v___f_713_; lean_object* v___x_714_; 
v_toApplicative_706_ = lean_ctor_get(v_inst_700_, 0);
lean_inc_ref(v_toApplicative_706_);
v_toBind_707_ = lean_ctor_get(v_inst_700_, 1);
lean_inc_n(v_toBind_707_, 2);
lean_dec_ref(v_inst_700_);
v_toFunctor_708_ = lean_ctor_get(v_toApplicative_706_, 0);
lean_inc_ref(v_toFunctor_708_);
v_toPure_709_ = lean_ctor_get(v_toApplicative_706_, 1);
lean_inc(v_toPure_709_);
lean_dec_ref(v_toApplicative_706_);
v___f_710_ = ((lean_object*)(l_Std_IterM_foldM___redArg___closed__0));
v___f_711_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_711_, 0, v_inst_702_);
lean_closure_set(v___f_711_, 1, v_toBind_707_);
v___f_712_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_712_, 0, v_toPure_709_);
v___f_713_ = lean_alloc_closure((void*)(l_Std_IterM_foldM___redArg___lam__3), 8, 5);
lean_closure_set(v___f_713_, 0, v_toFunctor_708_);
lean_closure_set(v___f_713_, 1, v_f_703_);
lean_closure_set(v___f_713_, 2, v___f_710_);
lean_closure_set(v___f_713_, 3, v_toBind_707_);
lean_closure_set(v___f_713_, 4, v___f_712_);
v___x_714_ = lean_apply_6(v_inst_701_, v___f_711_, lean_box(0), lean_box(0), v_it_705_, v_init_704_, v___f_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_foldM(lean_object* v_m_715_, lean_object* v_n_716_, lean_object* v_inst_717_, lean_object* v_00_u03b1_718_, lean_object* v_00_u03b2_719_, lean_object* v_00_u03b3_720_, lean_object* v_inst_721_, lean_object* v_inst_722_, lean_object* v_inst_723_, lean_object* v_inst_724_, lean_object* v_f_725_, lean_object* v_init_726_, lean_object* v_it_727_){
_start:
{
lean_object* v_toApplicative_728_; lean_object* v_toBind_729_; lean_object* v_toFunctor_730_; lean_object* v_toPure_731_; lean_object* v___f_732_; lean_object* v___f_733_; lean_object* v___f_734_; lean_object* v___f_735_; lean_object* v___x_736_; 
v_toApplicative_728_ = lean_ctor_get(v_inst_717_, 0);
lean_inc_ref(v_toApplicative_728_);
v_toBind_729_ = lean_ctor_get(v_inst_717_, 1);
lean_inc_n(v_toBind_729_, 2);
lean_dec_ref(v_inst_717_);
v_toFunctor_730_ = lean_ctor_get(v_toApplicative_728_, 0);
lean_inc_ref(v_toFunctor_730_);
v_toPure_731_ = lean_ctor_get(v_toApplicative_728_, 1);
lean_inc(v_toPure_731_);
lean_dec_ref(v_toApplicative_728_);
v___f_732_ = ((lean_object*)(l_Std_IterM_foldM___redArg___closed__0));
v___f_733_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_733_, 0, v_inst_723_);
lean_closure_set(v___f_733_, 1, v_toBind_729_);
v___f_734_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_734_, 0, v_toPure_731_);
v___f_735_ = lean_alloc_closure((void*)(l_Std_IterM_foldM___redArg___lam__3), 8, 5);
lean_closure_set(v___f_735_, 0, v_toFunctor_730_);
lean_closure_set(v___f_735_, 1, v_f_725_);
lean_closure_set(v___f_735_, 2, v___f_732_);
lean_closure_set(v___f_735_, 3, v_toBind_729_);
lean_closure_set(v___f_735_, 4, v___f_734_);
v___x_736_ = lean_apply_6(v_inst_722_, v___f_733_, lean_box(0), lean_box(0), v_it_727_, v_init_726_, v___f_735_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_foldM___boxed(lean_object* v_m_737_, lean_object* v_n_738_, lean_object* v_inst_739_, lean_object* v_00_u03b1_740_, lean_object* v_00_u03b2_741_, lean_object* v_00_u03b3_742_, lean_object* v_inst_743_, lean_object* v_inst_744_, lean_object* v_inst_745_, lean_object* v_inst_746_, lean_object* v_f_747_, lean_object* v_init_748_, lean_object* v_it_749_){
_start:
{
lean_object* v_res_750_; 
v_res_750_ = l_Std_IterM_Total_foldM(v_m_737_, v_n_738_, v_inst_739_, v_00_u03b1_740_, v_00_u03b2_741_, v_00_u03b3_742_, v_inst_743_, v_inst_744_, v_inst_745_, v_inst_746_, v_f_747_, v_init_748_, v_it_749_);
lean_dec(v_inst_743_);
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_fold___redArg___lam__0(lean_object* v_toBind_751_, lean_object* v_x_752_, lean_object* v_x_753_, lean_object* v_f_754_, lean_object* v_x_755_){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = lean_apply_4(v_toBind_751_, lean_box(0), lean_box(0), v_x_755_, v_f_754_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_fold___redArg___lam__2(lean_object* v_f_757_, lean_object* v_toPure_758_, lean_object* v_toBind_759_, lean_object* v___f_760_, lean_object* v_x1_761_, lean_object* v_x2_762_, lean_object* v_x3_763_){
_start:
{
lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
v___x_764_ = lean_apply_2(v_f_757_, v_x3_763_, v_x1_761_);
v___x_765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_765_, 0, v___x_764_);
v___x_766_ = lean_apply_2(v_toPure_758_, lean_box(0), v___x_765_);
v___x_767_ = lean_apply_4(v_toBind_759_, lean_box(0), lean_box(0), v___x_766_, v___f_760_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_fold___redArg(lean_object* v_inst_768_, lean_object* v_inst_769_, lean_object* v_f_770_, lean_object* v_init_771_, lean_object* v_it_772_){
_start:
{
lean_object* v_toApplicative_773_; lean_object* v_toBind_774_; lean_object* v_toPure_775_; lean_object* v___f_776_; lean_object* v___f_777_; lean_object* v___f_778_; lean_object* v___x_779_; 
v_toApplicative_773_ = lean_ctor_get(v_inst_768_, 0);
lean_inc_ref(v_toApplicative_773_);
v_toBind_774_ = lean_ctor_get(v_inst_768_, 1);
lean_inc_n(v_toBind_774_, 2);
lean_dec_ref(v_inst_768_);
v_toPure_775_ = lean_ctor_get(v_toApplicative_773_, 1);
lean_inc_n(v_toPure_775_, 2);
lean_dec_ref(v_toApplicative_773_);
v___f_776_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_776_, 0, v_toBind_774_);
v___f_777_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_777_, 0, v_toPure_775_);
v___f_778_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__2), 7, 4);
lean_closure_set(v___f_778_, 0, v_f_770_);
lean_closure_set(v___f_778_, 1, v_toPure_775_);
lean_closure_set(v___f_778_, 2, v_toBind_774_);
lean_closure_set(v___f_778_, 3, v___f_777_);
v___x_779_ = lean_apply_6(v_inst_769_, v___f_776_, lean_box(0), lean_box(0), v_it_772_, v_init_771_, v___f_778_);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_fold(lean_object* v_m_780_, lean_object* v_00_u03b1_781_, lean_object* v_00_u03b2_782_, lean_object* v_00_u03b3_783_, lean_object* v_inst_784_, lean_object* v_inst_785_, lean_object* v_inst_786_, lean_object* v_f_787_, lean_object* v_init_788_, lean_object* v_it_789_){
_start:
{
lean_object* v_toApplicative_790_; lean_object* v_toBind_791_; lean_object* v_toPure_792_; lean_object* v___f_793_; lean_object* v___f_794_; lean_object* v___f_795_; lean_object* v___x_796_; 
v_toApplicative_790_ = lean_ctor_get(v_inst_784_, 0);
lean_inc_ref(v_toApplicative_790_);
v_toBind_791_ = lean_ctor_get(v_inst_784_, 1);
lean_inc_n(v_toBind_791_, 2);
lean_dec_ref(v_inst_784_);
v_toPure_792_ = lean_ctor_get(v_toApplicative_790_, 1);
lean_inc_n(v_toPure_792_, 2);
lean_dec_ref(v_toApplicative_790_);
v___f_793_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_793_, 0, v_toBind_791_);
v___f_794_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_794_, 0, v_toPure_792_);
v___f_795_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__2), 7, 4);
lean_closure_set(v___f_795_, 0, v_f_787_);
lean_closure_set(v___f_795_, 1, v_toPure_792_);
lean_closure_set(v___f_795_, 2, v_toBind_791_);
lean_closure_set(v___f_795_, 3, v___f_794_);
v___x_796_ = lean_apply_6(v_inst_786_, v___f_793_, lean_box(0), lean_box(0), v_it_789_, v_init_788_, v___f_795_);
return v___x_796_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_fold___boxed(lean_object* v_m_797_, lean_object* v_00_u03b1_798_, lean_object* v_00_u03b2_799_, lean_object* v_00_u03b3_800_, lean_object* v_inst_801_, lean_object* v_inst_802_, lean_object* v_inst_803_, lean_object* v_f_804_, lean_object* v_init_805_, lean_object* v_it_806_){
_start:
{
lean_object* v_res_807_; 
v_res_807_ = l_Std_IterM_fold(v_m_797_, v_00_u03b1_798_, v_00_u03b2_799_, v_00_u03b3_800_, v_inst_801_, v_inst_802_, v_inst_803_, v_f_804_, v_init_805_, v_it_806_);
lean_dec(v_inst_802_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_fold___redArg(lean_object* v_inst_808_, lean_object* v_inst_809_, lean_object* v_f_810_, lean_object* v_init_811_, lean_object* v_it_812_){
_start:
{
lean_object* v_toApplicative_813_; lean_object* v_toBind_814_; lean_object* v_toPure_815_; lean_object* v___f_816_; lean_object* v___f_817_; lean_object* v___f_818_; lean_object* v___x_819_; 
v_toApplicative_813_ = lean_ctor_get(v_inst_808_, 0);
lean_inc_ref(v_toApplicative_813_);
v_toBind_814_ = lean_ctor_get(v_inst_808_, 1);
lean_inc_n(v_toBind_814_, 2);
lean_dec_ref(v_inst_808_);
v_toPure_815_ = lean_ctor_get(v_toApplicative_813_, 1);
lean_inc_n(v_toPure_815_, 2);
lean_dec_ref(v_toApplicative_813_);
v___f_816_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_816_, 0, v_toBind_814_);
v___f_817_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_817_, 0, v_toPure_815_);
v___f_818_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__2), 7, 4);
lean_closure_set(v___f_818_, 0, v_f_810_);
lean_closure_set(v___f_818_, 1, v_toPure_815_);
lean_closure_set(v___f_818_, 2, v_toBind_814_);
lean_closure_set(v___f_818_, 3, v___f_817_);
v___x_819_ = lean_apply_6(v_inst_809_, v___f_816_, lean_box(0), lean_box(0), v_it_812_, v_init_811_, v___f_818_);
return v___x_819_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_fold(lean_object* v_m_820_, lean_object* v_00_u03b1_821_, lean_object* v_00_u03b2_822_, lean_object* v_00_u03b3_823_, lean_object* v_inst_824_, lean_object* v_inst_825_, lean_object* v_inst_826_, lean_object* v_f_827_, lean_object* v_init_828_, lean_object* v_it_829_){
_start:
{
lean_object* v_toApplicative_830_; lean_object* v_toBind_831_; lean_object* v_toPure_832_; lean_object* v___f_833_; lean_object* v___f_834_; lean_object* v___f_835_; lean_object* v___x_836_; 
v_toApplicative_830_ = lean_ctor_get(v_inst_824_, 0);
lean_inc_ref(v_toApplicative_830_);
v_toBind_831_ = lean_ctor_get(v_inst_824_, 1);
lean_inc_n(v_toBind_831_, 2);
lean_dec_ref(v_inst_824_);
v_toPure_832_ = lean_ctor_get(v_toApplicative_830_, 1);
lean_inc_n(v_toPure_832_, 2);
lean_dec_ref(v_toApplicative_830_);
v___f_833_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_833_, 0, v_toBind_831_);
v___f_834_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_834_, 0, v_toPure_832_);
v___f_835_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__2), 7, 4);
lean_closure_set(v___f_835_, 0, v_f_827_);
lean_closure_set(v___f_835_, 1, v_toPure_832_);
lean_closure_set(v___f_835_, 2, v_toBind_831_);
lean_closure_set(v___f_835_, 3, v___f_834_);
v___x_836_ = lean_apply_6(v_inst_826_, v___f_833_, lean_box(0), lean_box(0), v_it_829_, v_init_828_, v___f_835_);
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_fold___boxed(lean_object* v_m_837_, lean_object* v_00_u03b1_838_, lean_object* v_00_u03b2_839_, lean_object* v_00_u03b3_840_, lean_object* v_inst_841_, lean_object* v_inst_842_, lean_object* v_inst_843_, lean_object* v_f_844_, lean_object* v_init_845_, lean_object* v_it_846_){
_start:
{
lean_object* v_res_847_; 
v_res_847_ = l_Std_IterM_Partial_fold(v_m_837_, v_00_u03b1_838_, v_00_u03b2_839_, v_00_u03b3_840_, v_inst_841_, v_inst_842_, v_inst_843_, v_f_844_, v_init_845_, v_it_846_);
lean_dec(v_inst_842_);
return v_res_847_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_fold___redArg(lean_object* v_inst_848_, lean_object* v_inst_849_, lean_object* v_f_850_, lean_object* v_init_851_, lean_object* v_it_852_){
_start:
{
lean_object* v_toApplicative_853_; lean_object* v_toBind_854_; lean_object* v_toPure_855_; lean_object* v___f_856_; lean_object* v___f_857_; lean_object* v___f_858_; lean_object* v___x_859_; 
v_toApplicative_853_ = lean_ctor_get(v_inst_848_, 0);
lean_inc_ref(v_toApplicative_853_);
v_toBind_854_ = lean_ctor_get(v_inst_848_, 1);
lean_inc_n(v_toBind_854_, 2);
lean_dec_ref(v_inst_848_);
v_toPure_855_ = lean_ctor_get(v_toApplicative_853_, 1);
lean_inc_n(v_toPure_855_, 2);
lean_dec_ref(v_toApplicative_853_);
v___f_856_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_856_, 0, v_toBind_854_);
v___f_857_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_857_, 0, v_toPure_855_);
v___f_858_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__2), 7, 4);
lean_closure_set(v___f_858_, 0, v_f_850_);
lean_closure_set(v___f_858_, 1, v_toPure_855_);
lean_closure_set(v___f_858_, 2, v_toBind_854_);
lean_closure_set(v___f_858_, 3, v___f_857_);
v___x_859_ = lean_apply_6(v_inst_849_, v___f_856_, lean_box(0), lean_box(0), v_it_852_, v_init_851_, v___f_858_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_fold(lean_object* v_m_860_, lean_object* v_00_u03b1_861_, lean_object* v_00_u03b2_862_, lean_object* v_00_u03b3_863_, lean_object* v_inst_864_, lean_object* v_inst_865_, lean_object* v_inst_866_, lean_object* v_inst_867_, lean_object* v_f_868_, lean_object* v_init_869_, lean_object* v_it_870_){
_start:
{
lean_object* v_toApplicative_871_; lean_object* v_toBind_872_; lean_object* v_toPure_873_; lean_object* v___f_874_; lean_object* v___f_875_; lean_object* v___f_876_; lean_object* v___x_877_; 
v_toApplicative_871_ = lean_ctor_get(v_inst_864_, 0);
lean_inc_ref(v_toApplicative_871_);
v_toBind_872_ = lean_ctor_get(v_inst_864_, 1);
lean_inc_n(v_toBind_872_, 2);
lean_dec_ref(v_inst_864_);
v_toPure_873_ = lean_ctor_get(v_toApplicative_871_, 1);
lean_inc_n(v_toPure_873_, 2);
lean_dec_ref(v_toApplicative_871_);
v___f_874_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_874_, 0, v_toBind_872_);
v___f_875_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_875_, 0, v_toPure_873_);
v___f_876_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__2), 7, 4);
lean_closure_set(v___f_876_, 0, v_f_868_);
lean_closure_set(v___f_876_, 1, v_toPure_873_);
lean_closure_set(v___f_876_, 2, v_toBind_872_);
lean_closure_set(v___f_876_, 3, v___f_875_);
v___x_877_ = lean_apply_6(v_inst_866_, v___f_874_, lean_box(0), lean_box(0), v_it_870_, v_init_869_, v___f_876_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_fold___boxed(lean_object* v_m_878_, lean_object* v_00_u03b1_879_, lean_object* v_00_u03b2_880_, lean_object* v_00_u03b3_881_, lean_object* v_inst_882_, lean_object* v_inst_883_, lean_object* v_inst_884_, lean_object* v_inst_885_, lean_object* v_f_886_, lean_object* v_init_887_, lean_object* v_it_888_){
_start:
{
lean_object* v_res_889_; 
v_res_889_ = l_Std_IterM_Total_fold(v_m_878_, v_00_u03b1_879_, v_00_u03b2_880_, v_00_u03b3_881_, v_inst_882_, v_inst_883_, v_inst_884_, v_inst_885_, v_f_886_, v_init_887_, v_it_888_);
lean_dec(v_inst_883_);
return v_res_889_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_drain___redArg___lam__2(lean_object* v___x_890_, lean_object* v_toPure_891_, lean_object* v_toBind_892_, lean_object* v___f_893_, lean_object* v_x1_894_, lean_object* v_x2_895_, lean_object* v_x3_896_){
_start:
{
lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; 
v___x_897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_897_, 0, v___x_890_);
v___x_898_ = lean_apply_2(v_toPure_891_, lean_box(0), v___x_897_);
v___x_899_ = lean_apply_4(v_toBind_892_, lean_box(0), lean_box(0), v___x_898_, v___f_893_);
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_drain___redArg___lam__2___boxed(lean_object* v___x_900_, lean_object* v_toPure_901_, lean_object* v_toBind_902_, lean_object* v___f_903_, lean_object* v_x1_904_, lean_object* v_x2_905_, lean_object* v_x3_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l_Std_IterM_drain___redArg___lam__2(v___x_900_, v_toPure_901_, v_toBind_902_, v___f_903_, v_x1_904_, v_x2_905_, v_x3_906_);
lean_dec(v_x1_904_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_drain___redArg(lean_object* v_inst_908_, lean_object* v_it_909_, lean_object* v_inst_910_){
_start:
{
lean_object* v_toApplicative_911_; lean_object* v_toBind_912_; lean_object* v_toPure_913_; lean_object* v___x_914_; lean_object* v___f_915_; lean_object* v___f_916_; lean_object* v___f_917_; lean_object* v___x_918_; 
v_toApplicative_911_ = lean_ctor_get(v_inst_908_, 0);
lean_inc_ref(v_toApplicative_911_);
v_toBind_912_ = lean_ctor_get(v_inst_908_, 1);
lean_inc_n(v_toBind_912_, 2);
lean_dec_ref(v_inst_908_);
v_toPure_913_ = lean_ctor_get(v_toApplicative_911_, 1);
lean_inc_n(v_toPure_913_, 2);
lean_dec_ref(v_toApplicative_911_);
v___x_914_ = lean_box(0);
v___f_915_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_915_, 0, v_toBind_912_);
v___f_916_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_916_, 0, v_toPure_913_);
v___f_917_ = lean_alloc_closure((void*)(l_Std_IterM_drain___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_917_, 0, v___x_914_);
lean_closure_set(v___f_917_, 1, v_toPure_913_);
lean_closure_set(v___f_917_, 2, v_toBind_912_);
lean_closure_set(v___f_917_, 3, v___f_916_);
v___x_918_ = lean_apply_6(v_inst_910_, v___f_915_, lean_box(0), lean_box(0), v_it_909_, v___x_914_, v___f_917_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_drain(lean_object* v_00_u03b1_919_, lean_object* v_m_920_, lean_object* v_inst_921_, lean_object* v_00_u03b2_922_, lean_object* v_inst_923_, lean_object* v_it_924_, lean_object* v_inst_925_){
_start:
{
lean_object* v_toApplicative_926_; lean_object* v_toBind_927_; lean_object* v_toPure_928_; lean_object* v___x_929_; lean_object* v___f_930_; lean_object* v___f_931_; lean_object* v___f_932_; lean_object* v___x_933_; 
v_toApplicative_926_ = lean_ctor_get(v_inst_921_, 0);
lean_inc_ref(v_toApplicative_926_);
v_toBind_927_ = lean_ctor_get(v_inst_921_, 1);
lean_inc_n(v_toBind_927_, 2);
lean_dec_ref(v_inst_921_);
v_toPure_928_ = lean_ctor_get(v_toApplicative_926_, 1);
lean_inc_n(v_toPure_928_, 2);
lean_dec_ref(v_toApplicative_926_);
v___x_929_ = lean_box(0);
v___f_930_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_930_, 0, v_toBind_927_);
v___f_931_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_931_, 0, v_toPure_928_);
v___f_932_ = lean_alloc_closure((void*)(l_Std_IterM_drain___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_932_, 0, v___x_929_);
lean_closure_set(v___f_932_, 1, v_toPure_928_);
lean_closure_set(v___f_932_, 2, v_toBind_927_);
lean_closure_set(v___f_932_, 3, v___f_931_);
v___x_933_ = lean_apply_6(v_inst_925_, v___f_930_, lean_box(0), lean_box(0), v_it_924_, v___x_929_, v___f_932_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_drain___boxed(lean_object* v_00_u03b1_934_, lean_object* v_m_935_, lean_object* v_inst_936_, lean_object* v_00_u03b2_937_, lean_object* v_inst_938_, lean_object* v_it_939_, lean_object* v_inst_940_){
_start:
{
lean_object* v_res_941_; 
v_res_941_ = l_Std_IterM_drain(v_00_u03b1_934_, v_m_935_, v_inst_936_, v_00_u03b2_937_, v_inst_938_, v_it_939_, v_inst_940_);
lean_dec(v_inst_938_);
return v_res_941_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_drain___redArg(lean_object* v_inst_942_, lean_object* v_it_943_, lean_object* v_inst_944_){
_start:
{
lean_object* v_toApplicative_945_; lean_object* v_toBind_946_; lean_object* v_toPure_947_; lean_object* v___x_948_; lean_object* v___f_949_; lean_object* v___f_950_; lean_object* v___f_951_; lean_object* v___x_952_; 
v_toApplicative_945_ = lean_ctor_get(v_inst_942_, 0);
lean_inc_ref(v_toApplicative_945_);
v_toBind_946_ = lean_ctor_get(v_inst_942_, 1);
lean_inc_n(v_toBind_946_, 2);
lean_dec_ref(v_inst_942_);
v_toPure_947_ = lean_ctor_get(v_toApplicative_945_, 1);
lean_inc_n(v_toPure_947_, 2);
lean_dec_ref(v_toApplicative_945_);
v___x_948_ = lean_box(0);
v___f_949_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_949_, 0, v_toBind_946_);
v___f_950_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_950_, 0, v_toPure_947_);
v___f_951_ = lean_alloc_closure((void*)(l_Std_IterM_drain___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_951_, 0, v___x_948_);
lean_closure_set(v___f_951_, 1, v_toPure_947_);
lean_closure_set(v___f_951_, 2, v_toBind_946_);
lean_closure_set(v___f_951_, 3, v___f_950_);
v___x_952_ = lean_apply_6(v_inst_944_, v___f_949_, lean_box(0), lean_box(0), v_it_943_, v___x_948_, v___f_951_);
return v___x_952_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_drain(lean_object* v_00_u03b1_953_, lean_object* v_m_954_, lean_object* v_inst_955_, lean_object* v_00_u03b2_956_, lean_object* v_inst_957_, lean_object* v_it_958_, lean_object* v_inst_959_){
_start:
{
lean_object* v_toApplicative_960_; lean_object* v_toBind_961_; lean_object* v_toPure_962_; lean_object* v___x_963_; lean_object* v___f_964_; lean_object* v___f_965_; lean_object* v___f_966_; lean_object* v___x_967_; 
v_toApplicative_960_ = lean_ctor_get(v_inst_955_, 0);
lean_inc_ref(v_toApplicative_960_);
v_toBind_961_ = lean_ctor_get(v_inst_955_, 1);
lean_inc_n(v_toBind_961_, 2);
lean_dec_ref(v_inst_955_);
v_toPure_962_ = lean_ctor_get(v_toApplicative_960_, 1);
lean_inc_n(v_toPure_962_, 2);
lean_dec_ref(v_toApplicative_960_);
v___x_963_ = lean_box(0);
v___f_964_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_964_, 0, v_toBind_961_);
v___f_965_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_965_, 0, v_toPure_962_);
v___f_966_ = lean_alloc_closure((void*)(l_Std_IterM_drain___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_966_, 0, v___x_963_);
lean_closure_set(v___f_966_, 1, v_toPure_962_);
lean_closure_set(v___f_966_, 2, v_toBind_961_);
lean_closure_set(v___f_966_, 3, v___f_965_);
v___x_967_ = lean_apply_6(v_inst_959_, v___f_964_, lean_box(0), lean_box(0), v_it_958_, v___x_963_, v___f_966_);
return v___x_967_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_drain___boxed(lean_object* v_00_u03b1_968_, lean_object* v_m_969_, lean_object* v_inst_970_, lean_object* v_00_u03b2_971_, lean_object* v_inst_972_, lean_object* v_it_973_, lean_object* v_inst_974_){
_start:
{
lean_object* v_res_975_; 
v_res_975_ = l_Std_IterM_Partial_drain(v_00_u03b1_968_, v_m_969_, v_inst_970_, v_00_u03b2_971_, v_inst_972_, v_it_973_, v_inst_974_);
lean_dec(v_inst_972_);
return v_res_975_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_drain___redArg(lean_object* v_inst_976_, lean_object* v_it_977_, lean_object* v_inst_978_){
_start:
{
lean_object* v_toApplicative_979_; lean_object* v_toBind_980_; lean_object* v_toPure_981_; lean_object* v___x_982_; lean_object* v___f_983_; lean_object* v___f_984_; lean_object* v___f_985_; lean_object* v___x_986_; 
v_toApplicative_979_ = lean_ctor_get(v_inst_976_, 0);
lean_inc_ref(v_toApplicative_979_);
v_toBind_980_ = lean_ctor_get(v_inst_976_, 1);
lean_inc_n(v_toBind_980_, 2);
lean_dec_ref(v_inst_976_);
v_toPure_981_ = lean_ctor_get(v_toApplicative_979_, 1);
lean_inc_n(v_toPure_981_, 2);
lean_dec_ref(v_toApplicative_979_);
v___x_982_ = lean_box(0);
v___f_983_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_983_, 0, v_toBind_980_);
v___f_984_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_984_, 0, v_toPure_981_);
v___f_985_ = lean_alloc_closure((void*)(l_Std_IterM_drain___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_985_, 0, v___x_982_);
lean_closure_set(v___f_985_, 1, v_toPure_981_);
lean_closure_set(v___f_985_, 2, v_toBind_980_);
lean_closure_set(v___f_985_, 3, v___f_984_);
v___x_986_ = lean_apply_6(v_inst_978_, v___f_983_, lean_box(0), lean_box(0), v_it_977_, v___x_982_, v___f_985_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_drain(lean_object* v_00_u03b1_987_, lean_object* v_m_988_, lean_object* v_inst_989_, lean_object* v_00_u03b2_990_, lean_object* v_inst_991_, lean_object* v_inst_992_, lean_object* v_it_993_, lean_object* v_inst_994_){
_start:
{
lean_object* v_toApplicative_995_; lean_object* v_toBind_996_; lean_object* v_toPure_997_; lean_object* v___x_998_; lean_object* v___f_999_; lean_object* v___f_1000_; lean_object* v___f_1001_; lean_object* v___x_1002_; 
v_toApplicative_995_ = lean_ctor_get(v_inst_989_, 0);
lean_inc_ref(v_toApplicative_995_);
v_toBind_996_ = lean_ctor_get(v_inst_989_, 1);
lean_inc_n(v_toBind_996_, 2);
lean_dec_ref(v_inst_989_);
v_toPure_997_ = lean_ctor_get(v_toApplicative_995_, 1);
lean_inc_n(v_toPure_997_, 2);
lean_dec_ref(v_toApplicative_995_);
v___x_998_ = lean_box(0);
v___f_999_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_999_, 0, v_toBind_996_);
v___f_1000_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1000_, 0, v_toPure_997_);
v___f_1001_ = lean_alloc_closure((void*)(l_Std_IterM_drain___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1001_, 0, v___x_998_);
lean_closure_set(v___f_1001_, 1, v_toPure_997_);
lean_closure_set(v___f_1001_, 2, v_toBind_996_);
lean_closure_set(v___f_1001_, 3, v___f_1000_);
v___x_1002_ = lean_apply_6(v_inst_994_, v___f_999_, lean_box(0), lean_box(0), v_it_993_, v___x_998_, v___f_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_drain___boxed(lean_object* v_00_u03b1_1003_, lean_object* v_m_1004_, lean_object* v_inst_1005_, lean_object* v_00_u03b2_1006_, lean_object* v_inst_1007_, lean_object* v_inst_1008_, lean_object* v_it_1009_, lean_object* v_inst_1010_){
_start:
{
lean_object* v_res_1011_; 
v_res_1011_ = l_Std_IterM_Total_drain(v_00_u03b1_1003_, v_m_1004_, v_inst_1005_, v_00_u03b2_1006_, v_inst_1007_, v_inst_1008_, v_it_1009_, v_inst_1010_);
lean_dec(v_inst_1007_);
return v_res_1011_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__1(lean_object* v_toPure_1012_, lean_object* v_____do__lift_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = lean_apply_2(v_toPure_1012_, lean_box(0), v_____do__lift_1013_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__0(uint8_t v___x_1015_, lean_object* v_toPure_1016_, uint8_t v_____do__lift_1017_){
_start:
{
if (v_____do__lift_1017_ == 0)
{
lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; 
v___x_1018_ = lean_box(v___x_1015_);
v___x_1019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1019_, 0, v___x_1018_);
v___x_1020_ = lean_apply_2(v_toPure_1016_, lean_box(0), v___x_1019_);
return v___x_1020_;
}
else
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1021_ = lean_box(v_____do__lift_1017_);
v___x_1022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1021_);
v___x_1023_ = lean_apply_2(v_toPure_1016_, lean_box(0), v___x_1022_);
return v___x_1023_;
}
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__0___boxed(lean_object* v___x_1024_, lean_object* v_toPure_1025_, lean_object* v_____do__lift_1026_){
_start:
{
uint8_t v___x_155__boxed_1027_; uint8_t v_____do__lift_156__boxed_1028_; lean_object* v_res_1029_; 
v___x_155__boxed_1027_ = lean_unbox(v___x_1024_);
v_____do__lift_156__boxed_1028_ = lean_unbox(v_____do__lift_1026_);
v_res_1029_ = l_Std_IterM_anyM___redArg___lam__0(v___x_155__boxed_1027_, v_toPure_1025_, v_____do__lift_156__boxed_1028_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__2(lean_object* v_p_1030_, lean_object* v_toBind_1031_, lean_object* v___f_1032_, lean_object* v___f_1033_, lean_object* v_x1_1034_, lean_object* v_x2_1035_, uint8_t v_x3_1036_){
_start:
{
lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; 
v___x_1037_ = lean_apply_1(v_p_1030_, v_x1_1034_);
lean_inc(v_toBind_1031_);
v___x_1038_ = lean_apply_4(v_toBind_1031_, lean_box(0), lean_box(0), v___x_1037_, v___f_1032_);
v___x_1039_ = lean_apply_4(v_toBind_1031_, lean_box(0), lean_box(0), v___x_1038_, v___f_1033_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__2___boxed(lean_object* v_p_1040_, lean_object* v_toBind_1041_, lean_object* v___f_1042_, lean_object* v___f_1043_, lean_object* v_x1_1044_, lean_object* v_x2_1045_, lean_object* v_x3_1046_){
_start:
{
uint8_t v_x3_177__boxed_1047_; lean_object* v_res_1048_; 
v_x3_177__boxed_1047_ = lean_unbox(v_x3_1046_);
v_res_1048_ = l_Std_IterM_anyM___redArg___lam__2(v_p_1040_, v_toBind_1041_, v___f_1042_, v___f_1043_, v_x1_1044_, v_x2_1045_, v_x3_177__boxed_1047_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg(lean_object* v_inst_1049_, lean_object* v_inst_1050_, lean_object* v_p_1051_, lean_object* v_it_1052_){
_start:
{
lean_object* v_toApplicative_1053_; lean_object* v_toBind_1054_; lean_object* v_toPure_1055_; lean_object* v___f_1056_; lean_object* v___f_1057_; uint8_t v___x_1058_; lean_object* v___x_1059_; lean_object* v___f_1060_; lean_object* v___f_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v_toApplicative_1053_ = lean_ctor_get(v_inst_1049_, 0);
lean_inc_ref(v_toApplicative_1053_);
v_toBind_1054_ = lean_ctor_get(v_inst_1049_, 1);
lean_inc_n(v_toBind_1054_, 2);
lean_dec_ref(v_inst_1049_);
v_toPure_1055_ = lean_ctor_get(v_toApplicative_1053_, 1);
lean_inc_n(v_toPure_1055_, 2);
lean_dec_ref(v_toApplicative_1053_);
v___f_1056_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1056_, 0, v_toBind_1054_);
v___f_1057_ = lean_alloc_closure((void*)(l_Std_IterM_anyM___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1057_, 0, v_toPure_1055_);
v___x_1058_ = 0;
v___x_1059_ = lean_box(v___x_1058_);
v___f_1060_ = lean_alloc_closure((void*)(l_Std_IterM_anyM___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1060_, 0, v___x_1059_);
lean_closure_set(v___f_1060_, 1, v_toPure_1055_);
v___f_1061_ = lean_alloc_closure((void*)(l_Std_IterM_anyM___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1061_, 0, v_p_1051_);
lean_closure_set(v___f_1061_, 1, v_toBind_1054_);
lean_closure_set(v___f_1061_, 2, v___f_1060_);
lean_closure_set(v___f_1061_, 3, v___f_1057_);
v___x_1062_ = lean_box(v___x_1058_);
v___x_1063_ = lean_apply_6(v_inst_1050_, v___f_1056_, lean_box(0), lean_box(0), v_it_1052_, v___x_1062_, v___f_1061_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM(lean_object* v_00_u03b1_1064_, lean_object* v_00_u03b2_1065_, lean_object* v_m_1066_, lean_object* v_inst_1067_, lean_object* v_inst_1068_, lean_object* v_inst_1069_, lean_object* v_p_1070_, lean_object* v_it_1071_){
_start:
{
lean_object* v___x_1072_; 
v___x_1072_ = l_Std_IterM_anyM___redArg(v_inst_1067_, v_inst_1069_, v_p_1070_, v_it_1071_);
return v___x_1072_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___boxed(lean_object* v_00_u03b1_1073_, lean_object* v_00_u03b2_1074_, lean_object* v_m_1075_, lean_object* v_inst_1076_, lean_object* v_inst_1077_, lean_object* v_inst_1078_, lean_object* v_p_1079_, lean_object* v_it_1080_){
_start:
{
lean_object* v_res_1081_; 
v_res_1081_ = l_Std_IterM_anyM(v_00_u03b1_1073_, v_00_u03b2_1074_, v_m_1075_, v_inst_1076_, v_inst_1077_, v_inst_1078_, v_p_1079_, v_it_1080_);
lean_dec(v_inst_1077_);
return v_res_1081_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_anyM___redArg(lean_object* v_inst_1082_, lean_object* v_inst_1083_, lean_object* v_p_1084_, lean_object* v_it_1085_){
_start:
{
lean_object* v___x_1086_; 
v___x_1086_ = l_Std_IterM_anyM___redArg(v_inst_1082_, v_inst_1083_, v_p_1084_, v_it_1085_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_anyM(lean_object* v_00_u03b1_1087_, lean_object* v_00_u03b2_1088_, lean_object* v_m_1089_, lean_object* v_inst_1090_, lean_object* v_inst_1091_, lean_object* v_inst_1092_, lean_object* v_p_1093_, lean_object* v_it_1094_){
_start:
{
lean_object* v___x_1095_; 
v___x_1095_ = l_Std_IterM_anyM___redArg(v_inst_1090_, v_inst_1092_, v_p_1093_, v_it_1094_);
return v___x_1095_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_anyM___boxed(lean_object* v_00_u03b1_1096_, lean_object* v_00_u03b2_1097_, lean_object* v_m_1098_, lean_object* v_inst_1099_, lean_object* v_inst_1100_, lean_object* v_inst_1101_, lean_object* v_p_1102_, lean_object* v_it_1103_){
_start:
{
lean_object* v_res_1104_; 
v_res_1104_ = l_Std_IterM_Partial_anyM(v_00_u03b1_1096_, v_00_u03b2_1097_, v_m_1098_, v_inst_1099_, v_inst_1100_, v_inst_1101_, v_p_1102_, v_it_1103_);
lean_dec(v_inst_1100_);
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_anyM___redArg(lean_object* v_inst_1105_, lean_object* v_inst_1106_, lean_object* v_p_1107_, lean_object* v_it_1108_){
_start:
{
lean_object* v___x_1109_; 
v___x_1109_ = l_Std_IterM_anyM___redArg(v_inst_1105_, v_inst_1106_, v_p_1107_, v_it_1108_);
return v___x_1109_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_anyM(lean_object* v_00_u03b1_1110_, lean_object* v_00_u03b2_1111_, lean_object* v_m_1112_, lean_object* v_inst_1113_, lean_object* v_inst_1114_, lean_object* v_inst_1115_, lean_object* v_inst_1116_, lean_object* v_p_1117_, lean_object* v_it_1118_){
_start:
{
lean_object* v___x_1119_; 
v___x_1119_ = l_Std_IterM_anyM___redArg(v_inst_1113_, v_inst_1115_, v_p_1117_, v_it_1118_);
return v___x_1119_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_anyM___boxed(lean_object* v_00_u03b1_1120_, lean_object* v_00_u03b2_1121_, lean_object* v_m_1122_, lean_object* v_inst_1123_, lean_object* v_inst_1124_, lean_object* v_inst_1125_, lean_object* v_inst_1126_, lean_object* v_p_1127_, lean_object* v_it_1128_){
_start:
{
lean_object* v_res_1129_; 
v_res_1129_ = l_Std_IterM_Total_anyM(v_00_u03b1_1120_, v_00_u03b2_1121_, v_m_1122_, v_inst_1123_, v_inst_1124_, v_inst_1125_, v_inst_1126_, v_p_1127_, v_it_1128_);
lean_dec(v_inst_1124_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_any___redArg___lam__0(lean_object* v_p_1130_, lean_object* v_toPure_1131_, lean_object* v_x_1132_){
_start:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1133_ = lean_apply_1(v_p_1130_, v_x_1132_);
v___x_1134_ = lean_apply_2(v_toPure_1131_, lean_box(0), v___x_1133_);
return v___x_1134_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_any___redArg(lean_object* v_inst_1135_, lean_object* v_inst_1136_, lean_object* v_p_1137_, lean_object* v_it_1138_){
_start:
{
lean_object* v_toApplicative_1139_; lean_object* v_toPure_1140_; lean_object* v___f_1141_; lean_object* v___x_1142_; 
v_toApplicative_1139_ = lean_ctor_get(v_inst_1135_, 0);
v_toPure_1140_ = lean_ctor_get(v_toApplicative_1139_, 1);
lean_inc(v_toPure_1140_);
v___f_1141_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1141_, 0, v_p_1137_);
lean_closure_set(v___f_1141_, 1, v_toPure_1140_);
v___x_1142_ = l_Std_IterM_anyM___redArg(v_inst_1135_, v_inst_1136_, v___f_1141_, v_it_1138_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_any(lean_object* v_00_u03b1_1143_, lean_object* v_00_u03b2_1144_, lean_object* v_m_1145_, lean_object* v_inst_1146_, lean_object* v_inst_1147_, lean_object* v_inst_1148_, lean_object* v_p_1149_, lean_object* v_it_1150_){
_start:
{
lean_object* v_toApplicative_1151_; lean_object* v_toPure_1152_; lean_object* v___f_1153_; lean_object* v___x_1154_; 
v_toApplicative_1151_ = lean_ctor_get(v_inst_1146_, 0);
v_toPure_1152_ = lean_ctor_get(v_toApplicative_1151_, 1);
lean_inc(v_toPure_1152_);
v___f_1153_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1153_, 0, v_p_1149_);
lean_closure_set(v___f_1153_, 1, v_toPure_1152_);
v___x_1154_ = l_Std_IterM_anyM___redArg(v_inst_1146_, v_inst_1148_, v___f_1153_, v_it_1150_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_any___boxed(lean_object* v_00_u03b1_1155_, lean_object* v_00_u03b2_1156_, lean_object* v_m_1157_, lean_object* v_inst_1158_, lean_object* v_inst_1159_, lean_object* v_inst_1160_, lean_object* v_p_1161_, lean_object* v_it_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l_Std_IterM_any(v_00_u03b1_1155_, v_00_u03b2_1156_, v_m_1157_, v_inst_1158_, v_inst_1159_, v_inst_1160_, v_p_1161_, v_it_1162_);
lean_dec(v_inst_1159_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_any___redArg(lean_object* v_inst_1164_, lean_object* v_inst_1165_, lean_object* v_p_1166_, lean_object* v_it_1167_){
_start:
{
lean_object* v_toApplicative_1168_; lean_object* v_toPure_1169_; lean_object* v___f_1170_; lean_object* v___x_1171_; 
v_toApplicative_1168_ = lean_ctor_get(v_inst_1164_, 0);
v_toPure_1169_ = lean_ctor_get(v_toApplicative_1168_, 1);
lean_inc(v_toPure_1169_);
v___f_1170_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1170_, 0, v_p_1166_);
lean_closure_set(v___f_1170_, 1, v_toPure_1169_);
v___x_1171_ = l_Std_IterM_anyM___redArg(v_inst_1164_, v_inst_1165_, v___f_1170_, v_it_1167_);
return v___x_1171_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_any(lean_object* v_00_u03b1_1172_, lean_object* v_00_u03b2_1173_, lean_object* v_m_1174_, lean_object* v_inst_1175_, lean_object* v_inst_1176_, lean_object* v_inst_1177_, lean_object* v_p_1178_, lean_object* v_it_1179_){
_start:
{
lean_object* v_toApplicative_1180_; lean_object* v_toPure_1181_; lean_object* v___f_1182_; lean_object* v___x_1183_; 
v_toApplicative_1180_ = lean_ctor_get(v_inst_1175_, 0);
v_toPure_1181_ = lean_ctor_get(v_toApplicative_1180_, 1);
lean_inc(v_toPure_1181_);
v___f_1182_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1182_, 0, v_p_1178_);
lean_closure_set(v___f_1182_, 1, v_toPure_1181_);
v___x_1183_ = l_Std_IterM_anyM___redArg(v_inst_1175_, v_inst_1177_, v___f_1182_, v_it_1179_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_any___boxed(lean_object* v_00_u03b1_1184_, lean_object* v_00_u03b2_1185_, lean_object* v_m_1186_, lean_object* v_inst_1187_, lean_object* v_inst_1188_, lean_object* v_inst_1189_, lean_object* v_p_1190_, lean_object* v_it_1191_){
_start:
{
lean_object* v_res_1192_; 
v_res_1192_ = l_Std_IterM_Partial_any(v_00_u03b1_1184_, v_00_u03b2_1185_, v_m_1186_, v_inst_1187_, v_inst_1188_, v_inst_1189_, v_p_1190_, v_it_1191_);
lean_dec(v_inst_1188_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_any___redArg(lean_object* v_inst_1193_, lean_object* v_inst_1194_, lean_object* v_p_1195_, lean_object* v_it_1196_){
_start:
{
lean_object* v_toApplicative_1197_; lean_object* v_toPure_1198_; lean_object* v___f_1199_; lean_object* v___x_1200_; 
v_toApplicative_1197_ = lean_ctor_get(v_inst_1193_, 0);
v_toPure_1198_ = lean_ctor_get(v_toApplicative_1197_, 1);
lean_inc(v_toPure_1198_);
v___f_1199_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1199_, 0, v_p_1195_);
lean_closure_set(v___f_1199_, 1, v_toPure_1198_);
v___x_1200_ = l_Std_IterM_anyM___redArg(v_inst_1193_, v_inst_1194_, v___f_1199_, v_it_1196_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_any(lean_object* v_00_u03b1_1201_, lean_object* v_00_u03b2_1202_, lean_object* v_m_1203_, lean_object* v_inst_1204_, lean_object* v_inst_1205_, lean_object* v_inst_1206_, lean_object* v_inst_1207_, lean_object* v_p_1208_, lean_object* v_it_1209_){
_start:
{
lean_object* v_toApplicative_1210_; lean_object* v_toPure_1211_; lean_object* v___f_1212_; lean_object* v___x_1213_; 
v_toApplicative_1210_ = lean_ctor_get(v_inst_1204_, 0);
v_toPure_1211_ = lean_ctor_get(v_toApplicative_1210_, 1);
lean_inc(v_toPure_1211_);
v___f_1212_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1212_, 0, v_p_1208_);
lean_closure_set(v___f_1212_, 1, v_toPure_1211_);
v___x_1213_ = l_Std_IterM_anyM___redArg(v_inst_1204_, v_inst_1206_, v___f_1212_, v_it_1209_);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_any___boxed(lean_object* v_00_u03b1_1214_, lean_object* v_00_u03b2_1215_, lean_object* v_m_1216_, lean_object* v_inst_1217_, lean_object* v_inst_1218_, lean_object* v_inst_1219_, lean_object* v_inst_1220_, lean_object* v_p_1221_, lean_object* v_it_1222_){
_start:
{
lean_object* v_res_1223_; 
v_res_1223_ = l_Std_IterM_Total_any(v_00_u03b1_1214_, v_00_u03b2_1215_, v_m_1216_, v_inst_1217_, v_inst_1218_, v_inst_1219_, v_inst_1220_, v_p_1221_, v_it_1222_);
lean_dec(v_inst_1218_);
return v_res_1223_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_allM___redArg___lam__2(lean_object* v_toPure_1224_, uint8_t v___x_1225_, uint8_t v_____do__lift_1226_){
_start:
{
if (v_____do__lift_1226_ == 0)
{
lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; 
v___x_1227_ = lean_box(v_____do__lift_1226_);
v___x_1228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1228_, 0, v___x_1227_);
v___x_1229_ = lean_apply_2(v_toPure_1224_, lean_box(0), v___x_1228_);
return v___x_1229_;
}
else
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; 
v___x_1230_ = lean_box(v___x_1225_);
v___x_1231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1231_, 0, v___x_1230_);
v___x_1232_ = lean_apply_2(v_toPure_1224_, lean_box(0), v___x_1231_);
return v___x_1232_;
}
}
}
LEAN_EXPORT lean_object* l_Std_IterM_allM___redArg___lam__2___boxed(lean_object* v_toPure_1233_, lean_object* v___x_1234_, lean_object* v_____do__lift_1235_){
_start:
{
uint8_t v___x_149__boxed_1236_; uint8_t v_____do__lift_150__boxed_1237_; lean_object* v_res_1238_; 
v___x_149__boxed_1236_ = lean_unbox(v___x_1234_);
v_____do__lift_150__boxed_1237_ = lean_unbox(v_____do__lift_1235_);
v_res_1238_ = l_Std_IterM_allM___redArg___lam__2(v_toPure_1233_, v___x_149__boxed_1236_, v_____do__lift_150__boxed_1237_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_allM___redArg(lean_object* v_inst_1239_, lean_object* v_inst_1240_, lean_object* v_p_1241_, lean_object* v_it_1242_){
_start:
{
lean_object* v_toApplicative_1243_; lean_object* v_toBind_1244_; lean_object* v_toPure_1245_; lean_object* v___f_1246_; lean_object* v___f_1247_; uint8_t v___x_1248_; lean_object* v___x_1249_; lean_object* v___f_1250_; lean_object* v___f_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; 
v_toApplicative_1243_ = lean_ctor_get(v_inst_1239_, 0);
lean_inc_ref(v_toApplicative_1243_);
v_toBind_1244_ = lean_ctor_get(v_inst_1239_, 1);
lean_inc_n(v_toBind_1244_, 2);
lean_dec_ref(v_inst_1239_);
v_toPure_1245_ = lean_ctor_get(v_toApplicative_1243_, 1);
lean_inc_n(v_toPure_1245_, 2);
lean_dec_ref(v_toApplicative_1243_);
v___f_1246_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1246_, 0, v_toBind_1244_);
v___f_1247_ = lean_alloc_closure((void*)(l_Std_IterM_anyM___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1247_, 0, v_toPure_1245_);
v___x_1248_ = 1;
v___x_1249_ = lean_box(v___x_1248_);
v___f_1250_ = lean_alloc_closure((void*)(l_Std_IterM_allM___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_1250_, 0, v_toPure_1245_);
lean_closure_set(v___f_1250_, 1, v___x_1249_);
v___f_1251_ = lean_alloc_closure((void*)(l_Std_IterM_anyM___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1251_, 0, v_p_1241_);
lean_closure_set(v___f_1251_, 1, v_toBind_1244_);
lean_closure_set(v___f_1251_, 2, v___f_1250_);
lean_closure_set(v___f_1251_, 3, v___f_1247_);
v___x_1252_ = lean_box(v___x_1248_);
v___x_1253_ = lean_apply_6(v_inst_1240_, v___f_1246_, lean_box(0), lean_box(0), v_it_1242_, v___x_1252_, v___f_1251_);
return v___x_1253_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_allM(lean_object* v_00_u03b1_1254_, lean_object* v_00_u03b2_1255_, lean_object* v_m_1256_, lean_object* v_inst_1257_, lean_object* v_inst_1258_, lean_object* v_inst_1259_, lean_object* v_p_1260_, lean_object* v_it_1261_){
_start:
{
lean_object* v___x_1262_; 
v___x_1262_ = l_Std_IterM_allM___redArg(v_inst_1257_, v_inst_1259_, v_p_1260_, v_it_1261_);
return v___x_1262_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_allM___boxed(lean_object* v_00_u03b1_1263_, lean_object* v_00_u03b2_1264_, lean_object* v_m_1265_, lean_object* v_inst_1266_, lean_object* v_inst_1267_, lean_object* v_inst_1268_, lean_object* v_p_1269_, lean_object* v_it_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l_Std_IterM_allM(v_00_u03b1_1263_, v_00_u03b2_1264_, v_m_1265_, v_inst_1266_, v_inst_1267_, v_inst_1268_, v_p_1269_, v_it_1270_);
lean_dec(v_inst_1267_);
return v_res_1271_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_allM___redArg(lean_object* v_inst_1272_, lean_object* v_inst_1273_, lean_object* v_p_1274_, lean_object* v_it_1275_){
_start:
{
lean_object* v___x_1276_; 
v___x_1276_ = l_Std_IterM_allM___redArg(v_inst_1272_, v_inst_1273_, v_p_1274_, v_it_1275_);
return v___x_1276_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_allM(lean_object* v_00_u03b1_1277_, lean_object* v_00_u03b2_1278_, lean_object* v_m_1279_, lean_object* v_inst_1280_, lean_object* v_inst_1281_, lean_object* v_inst_1282_, lean_object* v_p_1283_, lean_object* v_it_1284_){
_start:
{
lean_object* v___x_1285_; 
v___x_1285_ = l_Std_IterM_allM___redArg(v_inst_1280_, v_inst_1282_, v_p_1283_, v_it_1284_);
return v___x_1285_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_allM___boxed(lean_object* v_00_u03b1_1286_, lean_object* v_00_u03b2_1287_, lean_object* v_m_1288_, lean_object* v_inst_1289_, lean_object* v_inst_1290_, lean_object* v_inst_1291_, lean_object* v_p_1292_, lean_object* v_it_1293_){
_start:
{
lean_object* v_res_1294_; 
v_res_1294_ = l_Std_IterM_Partial_allM(v_00_u03b1_1286_, v_00_u03b2_1287_, v_m_1288_, v_inst_1289_, v_inst_1290_, v_inst_1291_, v_p_1292_, v_it_1293_);
lean_dec(v_inst_1290_);
return v_res_1294_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_allM___redArg(lean_object* v_inst_1295_, lean_object* v_inst_1296_, lean_object* v_p_1297_, lean_object* v_it_1298_){
_start:
{
lean_object* v___x_1299_; 
v___x_1299_ = l_Std_IterM_allM___redArg(v_inst_1295_, v_inst_1296_, v_p_1297_, v_it_1298_);
return v___x_1299_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_allM(lean_object* v_00_u03b1_1300_, lean_object* v_00_u03b2_1301_, lean_object* v_m_1302_, lean_object* v_inst_1303_, lean_object* v_inst_1304_, lean_object* v_inst_1305_, lean_object* v_inst_1306_, lean_object* v_p_1307_, lean_object* v_it_1308_){
_start:
{
lean_object* v___x_1309_; 
v___x_1309_ = l_Std_IterM_allM___redArg(v_inst_1303_, v_inst_1305_, v_p_1307_, v_it_1308_);
return v___x_1309_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_allM___boxed(lean_object* v_00_u03b1_1310_, lean_object* v_00_u03b2_1311_, lean_object* v_m_1312_, lean_object* v_inst_1313_, lean_object* v_inst_1314_, lean_object* v_inst_1315_, lean_object* v_inst_1316_, lean_object* v_p_1317_, lean_object* v_it_1318_){
_start:
{
lean_object* v_res_1319_; 
v_res_1319_ = l_Std_IterM_Total_allM(v_00_u03b1_1310_, v_00_u03b2_1311_, v_m_1312_, v_inst_1313_, v_inst_1314_, v_inst_1315_, v_inst_1316_, v_p_1317_, v_it_1318_);
lean_dec(v_inst_1314_);
return v_res_1319_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_all___redArg(lean_object* v_inst_1320_, lean_object* v_inst_1321_, lean_object* v_p_1322_, lean_object* v_it_1323_){
_start:
{
lean_object* v_toApplicative_1324_; lean_object* v_toPure_1325_; lean_object* v___f_1326_; lean_object* v___x_1327_; 
v_toApplicative_1324_ = lean_ctor_get(v_inst_1320_, 0);
v_toPure_1325_ = lean_ctor_get(v_toApplicative_1324_, 1);
lean_inc(v_toPure_1325_);
v___f_1326_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1326_, 0, v_p_1322_);
lean_closure_set(v___f_1326_, 1, v_toPure_1325_);
v___x_1327_ = l_Std_IterM_allM___redArg(v_inst_1320_, v_inst_1321_, v___f_1326_, v_it_1323_);
return v___x_1327_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_all(lean_object* v_00_u03b1_1328_, lean_object* v_00_u03b2_1329_, lean_object* v_m_1330_, lean_object* v_inst_1331_, lean_object* v_inst_1332_, lean_object* v_inst_1333_, lean_object* v_p_1334_, lean_object* v_it_1335_){
_start:
{
lean_object* v_toApplicative_1336_; lean_object* v_toPure_1337_; lean_object* v___f_1338_; lean_object* v___x_1339_; 
v_toApplicative_1336_ = lean_ctor_get(v_inst_1331_, 0);
v_toPure_1337_ = lean_ctor_get(v_toApplicative_1336_, 1);
lean_inc(v_toPure_1337_);
v___f_1338_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1338_, 0, v_p_1334_);
lean_closure_set(v___f_1338_, 1, v_toPure_1337_);
v___x_1339_ = l_Std_IterM_allM___redArg(v_inst_1331_, v_inst_1333_, v___f_1338_, v_it_1335_);
return v___x_1339_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_all___boxed(lean_object* v_00_u03b1_1340_, lean_object* v_00_u03b2_1341_, lean_object* v_m_1342_, lean_object* v_inst_1343_, lean_object* v_inst_1344_, lean_object* v_inst_1345_, lean_object* v_p_1346_, lean_object* v_it_1347_){
_start:
{
lean_object* v_res_1348_; 
v_res_1348_ = l_Std_IterM_all(v_00_u03b1_1340_, v_00_u03b2_1341_, v_m_1342_, v_inst_1343_, v_inst_1344_, v_inst_1345_, v_p_1346_, v_it_1347_);
lean_dec(v_inst_1344_);
return v_res_1348_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_all___redArg(lean_object* v_inst_1349_, lean_object* v_inst_1350_, lean_object* v_p_1351_, lean_object* v_it_1352_){
_start:
{
lean_object* v_toApplicative_1353_; lean_object* v_toPure_1354_; lean_object* v___f_1355_; lean_object* v___x_1356_; 
v_toApplicative_1353_ = lean_ctor_get(v_inst_1349_, 0);
v_toPure_1354_ = lean_ctor_get(v_toApplicative_1353_, 1);
lean_inc(v_toPure_1354_);
v___f_1355_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1355_, 0, v_p_1351_);
lean_closure_set(v___f_1355_, 1, v_toPure_1354_);
v___x_1356_ = l_Std_IterM_allM___redArg(v_inst_1349_, v_inst_1350_, v___f_1355_, v_it_1352_);
return v___x_1356_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_all(lean_object* v_00_u03b1_1357_, lean_object* v_00_u03b2_1358_, lean_object* v_m_1359_, lean_object* v_inst_1360_, lean_object* v_inst_1361_, lean_object* v_inst_1362_, lean_object* v_p_1363_, lean_object* v_it_1364_){
_start:
{
lean_object* v_toApplicative_1365_; lean_object* v_toPure_1366_; lean_object* v___f_1367_; lean_object* v___x_1368_; 
v_toApplicative_1365_ = lean_ctor_get(v_inst_1360_, 0);
v_toPure_1366_ = lean_ctor_get(v_toApplicative_1365_, 1);
lean_inc(v_toPure_1366_);
v___f_1367_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1367_, 0, v_p_1363_);
lean_closure_set(v___f_1367_, 1, v_toPure_1366_);
v___x_1368_ = l_Std_IterM_allM___redArg(v_inst_1360_, v_inst_1362_, v___f_1367_, v_it_1364_);
return v___x_1368_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_all___boxed(lean_object* v_00_u03b1_1369_, lean_object* v_00_u03b2_1370_, lean_object* v_m_1371_, lean_object* v_inst_1372_, lean_object* v_inst_1373_, lean_object* v_inst_1374_, lean_object* v_p_1375_, lean_object* v_it_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Std_IterM_Partial_all(v_00_u03b1_1369_, v_00_u03b2_1370_, v_m_1371_, v_inst_1372_, v_inst_1373_, v_inst_1374_, v_p_1375_, v_it_1376_);
lean_dec(v_inst_1373_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_all___redArg(lean_object* v_inst_1378_, lean_object* v_inst_1379_, lean_object* v_p_1380_, lean_object* v_it_1381_){
_start:
{
lean_object* v_toApplicative_1382_; lean_object* v_toPure_1383_; lean_object* v___f_1384_; lean_object* v___x_1385_; 
v_toApplicative_1382_ = lean_ctor_get(v_inst_1378_, 0);
v_toPure_1383_ = lean_ctor_get(v_toApplicative_1382_, 1);
lean_inc(v_toPure_1383_);
v___f_1384_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1384_, 0, v_p_1380_);
lean_closure_set(v___f_1384_, 1, v_toPure_1383_);
v___x_1385_ = l_Std_IterM_allM___redArg(v_inst_1378_, v_inst_1379_, v___f_1384_, v_it_1381_);
return v___x_1385_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_all(lean_object* v_00_u03b1_1386_, lean_object* v_00_u03b2_1387_, lean_object* v_m_1388_, lean_object* v_inst_1389_, lean_object* v_inst_1390_, lean_object* v_inst_1391_, lean_object* v_inst_1392_, lean_object* v_p_1393_, lean_object* v_it_1394_){
_start:
{
lean_object* v_toApplicative_1395_; lean_object* v_toPure_1396_; lean_object* v___f_1397_; lean_object* v___x_1398_; 
v_toApplicative_1395_ = lean_ctor_get(v_inst_1389_, 0);
v_toPure_1396_ = lean_ctor_get(v_toApplicative_1395_, 1);
lean_inc(v_toPure_1396_);
v___f_1397_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1397_, 0, v_p_1393_);
lean_closure_set(v___f_1397_, 1, v_toPure_1396_);
v___x_1398_ = l_Std_IterM_allM___redArg(v_inst_1389_, v_inst_1391_, v___f_1397_, v_it_1394_);
return v___x_1398_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_all___boxed(lean_object* v_00_u03b1_1399_, lean_object* v_00_u03b2_1400_, lean_object* v_m_1401_, lean_object* v_inst_1402_, lean_object* v_inst_1403_, lean_object* v_inst_1404_, lean_object* v_inst_1405_, lean_object* v_p_1406_, lean_object* v_it_1407_){
_start:
{
lean_object* v_res_1408_; 
v_res_1408_ = l_Std_IterM_Total_all(v_00_u03b1_1399_, v_00_u03b2_1400_, v_m_1401_, v_inst_1402_, v_inst_1403_, v_inst_1404_, v_inst_1405_, v_p_1406_, v_it_1407_);
lean_dec(v_inst_1403_);
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg___lam__1(lean_object* v_toPure_1409_, lean_object* v_____do__lift_1410_){
_start:
{
lean_object* v___x_1411_; 
v___x_1411_ = lean_apply_2(v_toPure_1409_, lean_box(0), v_____do__lift_1410_);
return v___x_1411_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg___lam__0(lean_object* v___x_1412_, lean_object* v_toPure_1413_, lean_object* v_____do__lift_1414_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1414_))
{
lean_object* v___x_1417_; lean_object* v___x_1418_; 
lean_dec(v___x_1412_);
v___x_1417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1417_, 0, v_____do__lift_1414_);
v___x_1418_ = lean_apply_2(v_toPure_1413_, lean_box(0), v___x_1417_);
return v___x_1418_;
}
else
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1415_, 0, v___x_1412_);
v___x_1416_ = lean_apply_2(v_toPure_1413_, lean_box(0), v___x_1415_);
return v___x_1416_;
}
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg___lam__2(lean_object* v_f_1419_, lean_object* v_toBind_1420_, lean_object* v___f_1421_, lean_object* v___f_1422_, lean_object* v_x1_1423_, lean_object* v_x2_1424_, lean_object* v_x3_1425_){
_start:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1426_ = lean_apply_1(v_f_1419_, v_x1_1423_);
lean_inc(v_toBind_1420_);
v___x_1427_ = lean_apply_4(v_toBind_1420_, lean_box(0), lean_box(0), v___x_1426_, v___f_1421_);
v___x_1428_ = lean_apply_4(v_toBind_1420_, lean_box(0), lean_box(0), v___x_1427_, v___f_1422_);
return v___x_1428_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed(lean_object* v_f_1429_, lean_object* v_toBind_1430_, lean_object* v___f_1431_, lean_object* v___f_1432_, lean_object* v_x1_1433_, lean_object* v_x2_1434_, lean_object* v_x3_1435_){
_start:
{
lean_object* v_res_1436_; 
v_res_1436_ = l_Std_IterM_findSomeM_x3f___redArg___lam__2(v_f_1429_, v_toBind_1430_, v___f_1431_, v___f_1432_, v_x1_1433_, v_x2_1434_, v_x3_1435_);
lean_dec(v_x3_1435_);
return v_res_1436_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg(lean_object* v_inst_1437_, lean_object* v_inst_1438_, lean_object* v_it_1439_, lean_object* v_f_1440_){
_start:
{
lean_object* v_toApplicative_1441_; lean_object* v_toBind_1442_; lean_object* v_toPure_1443_; lean_object* v___f_1444_; lean_object* v___f_1445_; lean_object* v___x_1446_; lean_object* v___f_1447_; lean_object* v___f_1448_; lean_object* v___x_1449_; 
v_toApplicative_1441_ = lean_ctor_get(v_inst_1437_, 0);
lean_inc_ref(v_toApplicative_1441_);
v_toBind_1442_ = lean_ctor_get(v_inst_1437_, 1);
lean_inc_n(v_toBind_1442_, 2);
lean_dec_ref(v_inst_1437_);
v_toPure_1443_ = lean_ctor_get(v_toApplicative_1441_, 1);
lean_inc_n(v_toPure_1443_, 2);
lean_dec_ref(v_toApplicative_1441_);
v___f_1444_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1444_, 0, v_toBind_1442_);
v___f_1445_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1445_, 0, v_toPure_1443_);
v___x_1446_ = lean_box(0);
v___f_1447_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1447_, 0, v___x_1446_);
lean_closure_set(v___f_1447_, 1, v_toPure_1443_);
v___f_1448_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1448_, 0, v_f_1440_);
lean_closure_set(v___f_1448_, 1, v_toBind_1442_);
lean_closure_set(v___f_1448_, 2, v___f_1447_);
lean_closure_set(v___f_1448_, 3, v___f_1445_);
v___x_1449_ = lean_apply_6(v_inst_1438_, v___f_1444_, lean_box(0), lean_box(0), v_it_1439_, v___x_1446_, v___f_1448_);
return v___x_1449_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f(lean_object* v_00_u03b1_1450_, lean_object* v_00_u03b2_1451_, lean_object* v_00_u03b3_1452_, lean_object* v_m_1453_, lean_object* v_inst_1454_, lean_object* v_inst_1455_, lean_object* v_inst_1456_, lean_object* v_it_1457_, lean_object* v_f_1458_){
_start:
{
lean_object* v_toApplicative_1459_; lean_object* v_toBind_1460_; lean_object* v_toPure_1461_; lean_object* v___f_1462_; lean_object* v___f_1463_; lean_object* v___x_1464_; lean_object* v___f_1465_; lean_object* v___f_1466_; lean_object* v___x_1467_; 
v_toApplicative_1459_ = lean_ctor_get(v_inst_1454_, 0);
lean_inc_ref(v_toApplicative_1459_);
v_toBind_1460_ = lean_ctor_get(v_inst_1454_, 1);
lean_inc_n(v_toBind_1460_, 2);
lean_dec_ref(v_inst_1454_);
v_toPure_1461_ = lean_ctor_get(v_toApplicative_1459_, 1);
lean_inc_n(v_toPure_1461_, 2);
lean_dec_ref(v_toApplicative_1459_);
v___f_1462_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1462_, 0, v_toBind_1460_);
v___f_1463_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1463_, 0, v_toPure_1461_);
v___x_1464_ = lean_box(0);
v___f_1465_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1465_, 0, v___x_1464_);
lean_closure_set(v___f_1465_, 1, v_toPure_1461_);
v___f_1466_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1466_, 0, v_f_1458_);
lean_closure_set(v___f_1466_, 1, v_toBind_1460_);
lean_closure_set(v___f_1466_, 2, v___f_1465_);
lean_closure_set(v___f_1466_, 3, v___f_1463_);
v___x_1467_ = lean_apply_6(v_inst_1456_, v___f_1462_, lean_box(0), lean_box(0), v_it_1457_, v___x_1464_, v___f_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___boxed(lean_object* v_00_u03b1_1468_, lean_object* v_00_u03b2_1469_, lean_object* v_00_u03b3_1470_, lean_object* v_m_1471_, lean_object* v_inst_1472_, lean_object* v_inst_1473_, lean_object* v_inst_1474_, lean_object* v_it_1475_, lean_object* v_f_1476_){
_start:
{
lean_object* v_res_1477_; 
v_res_1477_ = l_Std_IterM_findSomeM_x3f(v_00_u03b1_1468_, v_00_u03b2_1469_, v_00_u03b3_1470_, v_m_1471_, v_inst_1472_, v_inst_1473_, v_inst_1474_, v_it_1475_, v_f_1476_);
lean_dec(v_inst_1473_);
return v_res_1477_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSomeM_x3f___redArg(lean_object* v_inst_1478_, lean_object* v_inst_1479_, lean_object* v_it_1480_, lean_object* v_f_1481_){
_start:
{
lean_object* v_toApplicative_1482_; lean_object* v_toBind_1483_; lean_object* v_toPure_1484_; lean_object* v___f_1485_; lean_object* v___f_1486_; lean_object* v___x_1487_; lean_object* v___f_1488_; lean_object* v___f_1489_; lean_object* v___x_1490_; 
v_toApplicative_1482_ = lean_ctor_get(v_inst_1478_, 0);
lean_inc_ref(v_toApplicative_1482_);
v_toBind_1483_ = lean_ctor_get(v_inst_1478_, 1);
lean_inc_n(v_toBind_1483_, 2);
lean_dec_ref(v_inst_1478_);
v_toPure_1484_ = lean_ctor_get(v_toApplicative_1482_, 1);
lean_inc_n(v_toPure_1484_, 2);
lean_dec_ref(v_toApplicative_1482_);
v___f_1485_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1485_, 0, v_toBind_1483_);
v___f_1486_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1486_, 0, v_toPure_1484_);
v___x_1487_ = lean_box(0);
v___f_1488_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1488_, 0, v___x_1487_);
lean_closure_set(v___f_1488_, 1, v_toPure_1484_);
v___f_1489_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1489_, 0, v_f_1481_);
lean_closure_set(v___f_1489_, 1, v_toBind_1483_);
lean_closure_set(v___f_1489_, 2, v___f_1488_);
lean_closure_set(v___f_1489_, 3, v___f_1486_);
v___x_1490_ = lean_apply_6(v_inst_1479_, v___f_1485_, lean_box(0), lean_box(0), v_it_1480_, v___x_1487_, v___f_1489_);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSomeM_x3f(lean_object* v_00_u03b1_1491_, lean_object* v_00_u03b2_1492_, lean_object* v_00_u03b3_1493_, lean_object* v_m_1494_, lean_object* v_inst_1495_, lean_object* v_inst_1496_, lean_object* v_inst_1497_, lean_object* v_it_1498_, lean_object* v_f_1499_){
_start:
{
lean_object* v_toApplicative_1500_; lean_object* v_toBind_1501_; lean_object* v_toPure_1502_; lean_object* v___f_1503_; lean_object* v___f_1504_; lean_object* v___x_1505_; lean_object* v___f_1506_; lean_object* v___f_1507_; lean_object* v___x_1508_; 
v_toApplicative_1500_ = lean_ctor_get(v_inst_1495_, 0);
lean_inc_ref(v_toApplicative_1500_);
v_toBind_1501_ = lean_ctor_get(v_inst_1495_, 1);
lean_inc_n(v_toBind_1501_, 2);
lean_dec_ref(v_inst_1495_);
v_toPure_1502_ = lean_ctor_get(v_toApplicative_1500_, 1);
lean_inc_n(v_toPure_1502_, 2);
lean_dec_ref(v_toApplicative_1500_);
v___f_1503_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1503_, 0, v_toBind_1501_);
v___f_1504_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1504_, 0, v_toPure_1502_);
v___x_1505_ = lean_box(0);
v___f_1506_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1506_, 0, v___x_1505_);
lean_closure_set(v___f_1506_, 1, v_toPure_1502_);
v___f_1507_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1507_, 0, v_f_1499_);
lean_closure_set(v___f_1507_, 1, v_toBind_1501_);
lean_closure_set(v___f_1507_, 2, v___f_1506_);
lean_closure_set(v___f_1507_, 3, v___f_1504_);
v___x_1508_ = lean_apply_6(v_inst_1497_, v___f_1503_, lean_box(0), lean_box(0), v_it_1498_, v___x_1505_, v___f_1507_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSomeM_x3f___boxed(lean_object* v_00_u03b1_1509_, lean_object* v_00_u03b2_1510_, lean_object* v_00_u03b3_1511_, lean_object* v_m_1512_, lean_object* v_inst_1513_, lean_object* v_inst_1514_, lean_object* v_inst_1515_, lean_object* v_it_1516_, lean_object* v_f_1517_){
_start:
{
lean_object* v_res_1518_; 
v_res_1518_ = l_Std_IterM_Partial_findSomeM_x3f(v_00_u03b1_1509_, v_00_u03b2_1510_, v_00_u03b3_1511_, v_m_1512_, v_inst_1513_, v_inst_1514_, v_inst_1515_, v_it_1516_, v_f_1517_);
lean_dec(v_inst_1514_);
return v_res_1518_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSomeM_x3f___redArg(lean_object* v_inst_1519_, lean_object* v_inst_1520_, lean_object* v_it_1521_, lean_object* v_f_1522_){
_start:
{
lean_object* v_toApplicative_1523_; lean_object* v_toBind_1524_; lean_object* v_toPure_1525_; lean_object* v___f_1526_; lean_object* v___f_1527_; lean_object* v___x_1528_; lean_object* v___f_1529_; lean_object* v___f_1530_; lean_object* v___x_1531_; 
v_toApplicative_1523_ = lean_ctor_get(v_inst_1519_, 0);
lean_inc_ref(v_toApplicative_1523_);
v_toBind_1524_ = lean_ctor_get(v_inst_1519_, 1);
lean_inc_n(v_toBind_1524_, 2);
lean_dec_ref(v_inst_1519_);
v_toPure_1525_ = lean_ctor_get(v_toApplicative_1523_, 1);
lean_inc_n(v_toPure_1525_, 2);
lean_dec_ref(v_toApplicative_1523_);
v___f_1526_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1526_, 0, v_toBind_1524_);
v___f_1527_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1527_, 0, v_toPure_1525_);
v___x_1528_ = lean_box(0);
v___f_1529_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1529_, 0, v___x_1528_);
lean_closure_set(v___f_1529_, 1, v_toPure_1525_);
v___f_1530_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1530_, 0, v_f_1522_);
lean_closure_set(v___f_1530_, 1, v_toBind_1524_);
lean_closure_set(v___f_1530_, 2, v___f_1529_);
lean_closure_set(v___f_1530_, 3, v___f_1527_);
v___x_1531_ = lean_apply_6(v_inst_1520_, v___f_1526_, lean_box(0), lean_box(0), v_it_1521_, v___x_1528_, v___f_1530_);
return v___x_1531_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSomeM_x3f(lean_object* v_00_u03b1_1532_, lean_object* v_00_u03b2_1533_, lean_object* v_00_u03b3_1534_, lean_object* v_m_1535_, lean_object* v_inst_1536_, lean_object* v_inst_1537_, lean_object* v_inst_1538_, lean_object* v_inst_1539_, lean_object* v_it_1540_, lean_object* v_f_1541_){
_start:
{
lean_object* v_toApplicative_1542_; lean_object* v_toBind_1543_; lean_object* v_toPure_1544_; lean_object* v___f_1545_; lean_object* v___f_1546_; lean_object* v___x_1547_; lean_object* v___f_1548_; lean_object* v___f_1549_; lean_object* v___x_1550_; 
v_toApplicative_1542_ = lean_ctor_get(v_inst_1536_, 0);
lean_inc_ref(v_toApplicative_1542_);
v_toBind_1543_ = lean_ctor_get(v_inst_1536_, 1);
lean_inc_n(v_toBind_1543_, 2);
lean_dec_ref(v_inst_1536_);
v_toPure_1544_ = lean_ctor_get(v_toApplicative_1542_, 1);
lean_inc_n(v_toPure_1544_, 2);
lean_dec_ref(v_toApplicative_1542_);
v___f_1545_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1545_, 0, v_toBind_1543_);
v___f_1546_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1546_, 0, v_toPure_1544_);
v___x_1547_ = lean_box(0);
v___f_1548_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1548_, 0, v___x_1547_);
lean_closure_set(v___f_1548_, 1, v_toPure_1544_);
v___f_1549_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1549_, 0, v_f_1541_);
lean_closure_set(v___f_1549_, 1, v_toBind_1543_);
lean_closure_set(v___f_1549_, 2, v___f_1548_);
lean_closure_set(v___f_1549_, 3, v___f_1546_);
v___x_1550_ = lean_apply_6(v_inst_1538_, v___f_1545_, lean_box(0), lean_box(0), v_it_1540_, v___x_1547_, v___f_1549_);
return v___x_1550_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSomeM_x3f___boxed(lean_object* v_00_u03b1_1551_, lean_object* v_00_u03b2_1552_, lean_object* v_00_u03b3_1553_, lean_object* v_m_1554_, lean_object* v_inst_1555_, lean_object* v_inst_1556_, lean_object* v_inst_1557_, lean_object* v_inst_1558_, lean_object* v_it_1559_, lean_object* v_f_1560_){
_start:
{
lean_object* v_res_1561_; 
v_res_1561_ = l_Std_IterM_Total_findSomeM_x3f(v_00_u03b1_1551_, v_00_u03b2_1552_, v_00_u03b3_1553_, v_m_1554_, v_inst_1555_, v_inst_1556_, v_inst_1557_, v_inst_1558_, v_it_1559_, v_f_1560_);
lean_dec(v_inst_1556_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f___redArg___lam__3(lean_object* v_f_1562_, lean_object* v_toPure_1563_, lean_object* v_toBind_1564_, lean_object* v___f_1565_, lean_object* v___f_1566_, lean_object* v_x1_1567_, lean_object* v_x2_1568_, lean_object* v_x3_1569_){
_start:
{
lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; 
v___x_1570_ = lean_apply_1(v_f_1562_, v_x1_1567_);
v___x_1571_ = lean_apply_2(v_toPure_1563_, lean_box(0), v___x_1570_);
lean_inc(v_toBind_1564_);
v___x_1572_ = lean_apply_4(v_toBind_1564_, lean_box(0), lean_box(0), v___x_1571_, v___f_1565_);
v___x_1573_ = lean_apply_4(v_toBind_1564_, lean_box(0), lean_box(0), v___x_1572_, v___f_1566_);
return v___x_1573_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f___redArg___lam__3___boxed(lean_object* v_f_1574_, lean_object* v_toPure_1575_, lean_object* v_toBind_1576_, lean_object* v___f_1577_, lean_object* v___f_1578_, lean_object* v_x1_1579_, lean_object* v_x2_1580_, lean_object* v_x3_1581_){
_start:
{
lean_object* v_res_1582_; 
v_res_1582_ = l_Std_IterM_findSome_x3f___redArg___lam__3(v_f_1574_, v_toPure_1575_, v_toBind_1576_, v___f_1577_, v___f_1578_, v_x1_1579_, v_x2_1580_, v_x3_1581_);
lean_dec(v_x3_1581_);
return v_res_1582_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f___redArg(lean_object* v_inst_1583_, lean_object* v_inst_1584_, lean_object* v_it_1585_, lean_object* v_f_1586_){
_start:
{
lean_object* v_toApplicative_1587_; lean_object* v_toBind_1588_; lean_object* v_toPure_1589_; lean_object* v___f_1590_; lean_object* v___f_1591_; lean_object* v___x_1592_; lean_object* v___f_1593_; lean_object* v___f_1594_; lean_object* v___x_1595_; 
v_toApplicative_1587_ = lean_ctor_get(v_inst_1583_, 0);
lean_inc_ref(v_toApplicative_1587_);
v_toBind_1588_ = lean_ctor_get(v_inst_1583_, 1);
lean_inc_n(v_toBind_1588_, 2);
lean_dec_ref(v_inst_1583_);
v_toPure_1589_ = lean_ctor_get(v_toApplicative_1587_, 1);
lean_inc_n(v_toPure_1589_, 3);
lean_dec_ref(v_toApplicative_1587_);
v___f_1590_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1590_, 0, v_toBind_1588_);
v___f_1591_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1591_, 0, v_toPure_1589_);
v___x_1592_ = lean_box(0);
v___f_1593_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1593_, 0, v___x_1592_);
lean_closure_set(v___f_1593_, 1, v_toPure_1589_);
v___f_1594_ = lean_alloc_closure((void*)(l_Std_IterM_findSome_x3f___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1594_, 0, v_f_1586_);
lean_closure_set(v___f_1594_, 1, v_toPure_1589_);
lean_closure_set(v___f_1594_, 2, v_toBind_1588_);
lean_closure_set(v___f_1594_, 3, v___f_1593_);
lean_closure_set(v___f_1594_, 4, v___f_1591_);
v___x_1595_ = lean_apply_6(v_inst_1584_, v___f_1590_, lean_box(0), lean_box(0), v_it_1585_, v___x_1592_, v___f_1594_);
return v___x_1595_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f(lean_object* v_00_u03b1_1596_, lean_object* v_00_u03b2_1597_, lean_object* v_00_u03b3_1598_, lean_object* v_m_1599_, lean_object* v_inst_1600_, lean_object* v_inst_1601_, lean_object* v_inst_1602_, lean_object* v_it_1603_, lean_object* v_f_1604_){
_start:
{
lean_object* v_toApplicative_1605_; lean_object* v_toBind_1606_; lean_object* v_toPure_1607_; lean_object* v___f_1608_; lean_object* v___f_1609_; lean_object* v___x_1610_; lean_object* v___f_1611_; lean_object* v___f_1612_; lean_object* v___x_1613_; 
v_toApplicative_1605_ = lean_ctor_get(v_inst_1600_, 0);
lean_inc_ref(v_toApplicative_1605_);
v_toBind_1606_ = lean_ctor_get(v_inst_1600_, 1);
lean_inc_n(v_toBind_1606_, 2);
lean_dec_ref(v_inst_1600_);
v_toPure_1607_ = lean_ctor_get(v_toApplicative_1605_, 1);
lean_inc_n(v_toPure_1607_, 3);
lean_dec_ref(v_toApplicative_1605_);
v___f_1608_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1608_, 0, v_toBind_1606_);
v___f_1609_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1609_, 0, v_toPure_1607_);
v___x_1610_ = lean_box(0);
v___f_1611_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1611_, 0, v___x_1610_);
lean_closure_set(v___f_1611_, 1, v_toPure_1607_);
v___f_1612_ = lean_alloc_closure((void*)(l_Std_IterM_findSome_x3f___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1612_, 0, v_f_1604_);
lean_closure_set(v___f_1612_, 1, v_toPure_1607_);
lean_closure_set(v___f_1612_, 2, v_toBind_1606_);
lean_closure_set(v___f_1612_, 3, v___f_1611_);
lean_closure_set(v___f_1612_, 4, v___f_1609_);
v___x_1613_ = lean_apply_6(v_inst_1602_, v___f_1608_, lean_box(0), lean_box(0), v_it_1603_, v___x_1610_, v___f_1612_);
return v___x_1613_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f___boxed(lean_object* v_00_u03b1_1614_, lean_object* v_00_u03b2_1615_, lean_object* v_00_u03b3_1616_, lean_object* v_m_1617_, lean_object* v_inst_1618_, lean_object* v_inst_1619_, lean_object* v_inst_1620_, lean_object* v_it_1621_, lean_object* v_f_1622_){
_start:
{
lean_object* v_res_1623_; 
v_res_1623_ = l_Std_IterM_findSome_x3f(v_00_u03b1_1614_, v_00_u03b2_1615_, v_00_u03b3_1616_, v_m_1617_, v_inst_1618_, v_inst_1619_, v_inst_1620_, v_it_1621_, v_f_1622_);
lean_dec(v_inst_1619_);
return v_res_1623_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSome_x3f___redArg(lean_object* v_inst_1624_, lean_object* v_inst_1625_, lean_object* v_it_1626_, lean_object* v_f_1627_){
_start:
{
lean_object* v_toApplicative_1628_; lean_object* v_toBind_1629_; lean_object* v_toPure_1630_; lean_object* v___f_1631_; lean_object* v___f_1632_; lean_object* v___x_1633_; lean_object* v___f_1634_; lean_object* v___f_1635_; lean_object* v___x_1636_; 
v_toApplicative_1628_ = lean_ctor_get(v_inst_1624_, 0);
lean_inc_ref(v_toApplicative_1628_);
v_toBind_1629_ = lean_ctor_get(v_inst_1624_, 1);
lean_inc_n(v_toBind_1629_, 2);
lean_dec_ref(v_inst_1624_);
v_toPure_1630_ = lean_ctor_get(v_toApplicative_1628_, 1);
lean_inc_n(v_toPure_1630_, 3);
lean_dec_ref(v_toApplicative_1628_);
v___f_1631_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1631_, 0, v_toBind_1629_);
v___f_1632_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1632_, 0, v_toPure_1630_);
v___x_1633_ = lean_box(0);
v___f_1634_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1634_, 0, v___x_1633_);
lean_closure_set(v___f_1634_, 1, v_toPure_1630_);
v___f_1635_ = lean_alloc_closure((void*)(l_Std_IterM_findSome_x3f___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1635_, 0, v_f_1627_);
lean_closure_set(v___f_1635_, 1, v_toPure_1630_);
lean_closure_set(v___f_1635_, 2, v_toBind_1629_);
lean_closure_set(v___f_1635_, 3, v___f_1634_);
lean_closure_set(v___f_1635_, 4, v___f_1632_);
v___x_1636_ = lean_apply_6(v_inst_1625_, v___f_1631_, lean_box(0), lean_box(0), v_it_1626_, v___x_1633_, v___f_1635_);
return v___x_1636_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSome_x3f(lean_object* v_00_u03b1_1637_, lean_object* v_00_u03b2_1638_, lean_object* v_00_u03b3_1639_, lean_object* v_m_1640_, lean_object* v_inst_1641_, lean_object* v_inst_1642_, lean_object* v_inst_1643_, lean_object* v_it_1644_, lean_object* v_f_1645_){
_start:
{
lean_object* v_toApplicative_1646_; lean_object* v_toBind_1647_; lean_object* v_toPure_1648_; lean_object* v___f_1649_; lean_object* v___f_1650_; lean_object* v___x_1651_; lean_object* v___f_1652_; lean_object* v___f_1653_; lean_object* v___x_1654_; 
v_toApplicative_1646_ = lean_ctor_get(v_inst_1641_, 0);
lean_inc_ref(v_toApplicative_1646_);
v_toBind_1647_ = lean_ctor_get(v_inst_1641_, 1);
lean_inc_n(v_toBind_1647_, 2);
lean_dec_ref(v_inst_1641_);
v_toPure_1648_ = lean_ctor_get(v_toApplicative_1646_, 1);
lean_inc_n(v_toPure_1648_, 3);
lean_dec_ref(v_toApplicative_1646_);
v___f_1649_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1649_, 0, v_toBind_1647_);
v___f_1650_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1650_, 0, v_toPure_1648_);
v___x_1651_ = lean_box(0);
v___f_1652_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1652_, 0, v___x_1651_);
lean_closure_set(v___f_1652_, 1, v_toPure_1648_);
v___f_1653_ = lean_alloc_closure((void*)(l_Std_IterM_findSome_x3f___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1653_, 0, v_f_1645_);
lean_closure_set(v___f_1653_, 1, v_toPure_1648_);
lean_closure_set(v___f_1653_, 2, v_toBind_1647_);
lean_closure_set(v___f_1653_, 3, v___f_1652_);
lean_closure_set(v___f_1653_, 4, v___f_1650_);
v___x_1654_ = lean_apply_6(v_inst_1643_, v___f_1649_, lean_box(0), lean_box(0), v_it_1644_, v___x_1651_, v___f_1653_);
return v___x_1654_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSome_x3f___boxed(lean_object* v_00_u03b1_1655_, lean_object* v_00_u03b2_1656_, lean_object* v_00_u03b3_1657_, lean_object* v_m_1658_, lean_object* v_inst_1659_, lean_object* v_inst_1660_, lean_object* v_inst_1661_, lean_object* v_it_1662_, lean_object* v_f_1663_){
_start:
{
lean_object* v_res_1664_; 
v_res_1664_ = l_Std_IterM_Partial_findSome_x3f(v_00_u03b1_1655_, v_00_u03b2_1656_, v_00_u03b3_1657_, v_m_1658_, v_inst_1659_, v_inst_1660_, v_inst_1661_, v_it_1662_, v_f_1663_);
lean_dec(v_inst_1660_);
return v_res_1664_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSome_x3f___redArg(lean_object* v_inst_1665_, lean_object* v_inst_1666_, lean_object* v_it_1667_, lean_object* v_f_1668_){
_start:
{
lean_object* v_toApplicative_1669_; lean_object* v_toBind_1670_; lean_object* v_toPure_1671_; lean_object* v___f_1672_; lean_object* v___f_1673_; lean_object* v___x_1674_; lean_object* v___f_1675_; lean_object* v___f_1676_; lean_object* v___x_1677_; 
v_toApplicative_1669_ = lean_ctor_get(v_inst_1665_, 0);
lean_inc_ref(v_toApplicative_1669_);
v_toBind_1670_ = lean_ctor_get(v_inst_1665_, 1);
lean_inc_n(v_toBind_1670_, 2);
lean_dec_ref(v_inst_1665_);
v_toPure_1671_ = lean_ctor_get(v_toApplicative_1669_, 1);
lean_inc_n(v_toPure_1671_, 3);
lean_dec_ref(v_toApplicative_1669_);
v___f_1672_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1672_, 0, v_toBind_1670_);
v___f_1673_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1673_, 0, v_toPure_1671_);
v___x_1674_ = lean_box(0);
v___f_1675_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1675_, 0, v___x_1674_);
lean_closure_set(v___f_1675_, 1, v_toPure_1671_);
v___f_1676_ = lean_alloc_closure((void*)(l_Std_IterM_findSome_x3f___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1676_, 0, v_f_1668_);
lean_closure_set(v___f_1676_, 1, v_toPure_1671_);
lean_closure_set(v___f_1676_, 2, v_toBind_1670_);
lean_closure_set(v___f_1676_, 3, v___f_1675_);
lean_closure_set(v___f_1676_, 4, v___f_1673_);
v___x_1677_ = lean_apply_6(v_inst_1666_, v___f_1672_, lean_box(0), lean_box(0), v_it_1667_, v___x_1674_, v___f_1676_);
return v___x_1677_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSome_x3f(lean_object* v_00_u03b1_1678_, lean_object* v_00_u03b2_1679_, lean_object* v_00_u03b3_1680_, lean_object* v_m_1681_, lean_object* v_inst_1682_, lean_object* v_inst_1683_, lean_object* v_inst_1684_, lean_object* v_inst_1685_, lean_object* v_it_1686_, lean_object* v_f_1687_){
_start:
{
lean_object* v_toApplicative_1688_; lean_object* v_toBind_1689_; lean_object* v_toPure_1690_; lean_object* v___f_1691_; lean_object* v___f_1692_; lean_object* v___x_1693_; lean_object* v___f_1694_; lean_object* v___f_1695_; lean_object* v___x_1696_; 
v_toApplicative_1688_ = lean_ctor_get(v_inst_1682_, 0);
lean_inc_ref(v_toApplicative_1688_);
v_toBind_1689_ = lean_ctor_get(v_inst_1682_, 1);
lean_inc_n(v_toBind_1689_, 2);
lean_dec_ref(v_inst_1682_);
v_toPure_1690_ = lean_ctor_get(v_toApplicative_1688_, 1);
lean_inc_n(v_toPure_1690_, 3);
lean_dec_ref(v_toApplicative_1688_);
v___f_1691_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1691_, 0, v_toBind_1689_);
v___f_1692_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1692_, 0, v_toPure_1690_);
v___x_1693_ = lean_box(0);
v___f_1694_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1694_, 0, v___x_1693_);
lean_closure_set(v___f_1694_, 1, v_toPure_1690_);
v___f_1695_ = lean_alloc_closure((void*)(l_Std_IterM_findSome_x3f___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1695_, 0, v_f_1687_);
lean_closure_set(v___f_1695_, 1, v_toPure_1690_);
lean_closure_set(v___f_1695_, 2, v_toBind_1689_);
lean_closure_set(v___f_1695_, 3, v___f_1694_);
lean_closure_set(v___f_1695_, 4, v___f_1692_);
v___x_1696_ = lean_apply_6(v_inst_1684_, v___f_1691_, lean_box(0), lean_box(0), v_it_1686_, v___x_1693_, v___f_1695_);
return v___x_1696_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSome_x3f___boxed(lean_object* v_00_u03b1_1697_, lean_object* v_00_u03b2_1698_, lean_object* v_00_u03b3_1699_, lean_object* v_m_1700_, lean_object* v_inst_1701_, lean_object* v_inst_1702_, lean_object* v_inst_1703_, lean_object* v_inst_1704_, lean_object* v_it_1705_, lean_object* v_f_1706_){
_start:
{
lean_object* v_res_1707_; 
v_res_1707_ = l_Std_IterM_Total_findSome_x3f(v_00_u03b1_1697_, v_00_u03b2_1698_, v_00_u03b3_1699_, v_m_1700_, v_inst_1701_, v_inst_1702_, v_inst_1703_, v_inst_1704_, v_it_1705_, v_f_1706_);
lean_dec(v_inst_1702_);
return v_res_1707_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg___lam__3(lean_object* v_toPure_1708_, lean_object* v___x_1709_, lean_object* v_x1_1710_, uint8_t v_____do__lift_1711_){
_start:
{
if (v_____do__lift_1711_ == 0)
{
lean_object* v___x_1712_; 
lean_dec(v_x1_1710_);
v___x_1712_ = lean_apply_2(v_toPure_1708_, lean_box(0), v___x_1709_);
return v___x_1712_;
}
else
{
lean_object* v___x_1713_; lean_object* v___x_1714_; 
lean_dec(v___x_1709_);
v___x_1713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1713_, 0, v_x1_1710_);
v___x_1714_ = lean_apply_2(v_toPure_1708_, lean_box(0), v___x_1713_);
return v___x_1714_;
}
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg___lam__3___boxed(lean_object* v_toPure_1715_, lean_object* v___x_1716_, lean_object* v_x1_1717_, lean_object* v_____do__lift_1718_){
_start:
{
uint8_t v_____do__lift_169__boxed_1719_; lean_object* v_res_1720_; 
v_____do__lift_169__boxed_1719_ = lean_unbox(v_____do__lift_1718_);
v_res_1720_ = l_Std_IterM_findM_x3f___redArg___lam__3(v_toPure_1715_, v___x_1716_, v_x1_1717_, v_____do__lift_169__boxed_1719_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg___lam__0(lean_object* v_toPure_1721_, lean_object* v___x_1722_, lean_object* v_f_1723_, lean_object* v_toBind_1724_, lean_object* v___f_1725_, lean_object* v___f_1726_, lean_object* v_x1_1727_, lean_object* v_x2_1728_, lean_object* v_x3_1729_){
_start:
{
lean_object* v___f_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; 
lean_inc(v_x1_1727_);
v___f_1730_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1730_, 0, v_toPure_1721_);
lean_closure_set(v___f_1730_, 1, v___x_1722_);
lean_closure_set(v___f_1730_, 2, v_x1_1727_);
v___x_1731_ = lean_apply_1(v_f_1723_, v_x1_1727_);
lean_inc_n(v_toBind_1724_, 2);
v___x_1732_ = lean_apply_4(v_toBind_1724_, lean_box(0), lean_box(0), v___x_1731_, v___f_1730_);
v___x_1733_ = lean_apply_4(v_toBind_1724_, lean_box(0), lean_box(0), v___x_1732_, v___f_1725_);
v___x_1734_ = lean_apply_4(v_toBind_1724_, lean_box(0), lean_box(0), v___x_1733_, v___f_1726_);
return v___x_1734_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg___lam__0___boxed(lean_object* v_toPure_1735_, lean_object* v___x_1736_, lean_object* v_f_1737_, lean_object* v_toBind_1738_, lean_object* v___f_1739_, lean_object* v___f_1740_, lean_object* v_x1_1741_, lean_object* v_x2_1742_, lean_object* v_x3_1743_){
_start:
{
lean_object* v_res_1744_; 
v_res_1744_ = l_Std_IterM_findM_x3f___redArg___lam__0(v_toPure_1735_, v___x_1736_, v_f_1737_, v_toBind_1738_, v___f_1739_, v___f_1740_, v_x1_1741_, v_x2_1742_, v_x3_1743_);
lean_dec(v_x3_1743_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg(lean_object* v_inst_1745_, lean_object* v_inst_1746_, lean_object* v_it_1747_, lean_object* v_f_1748_){
_start:
{
lean_object* v_toApplicative_1749_; lean_object* v_toBind_1750_; lean_object* v_toPure_1751_; lean_object* v___f_1752_; lean_object* v___f_1753_; lean_object* v___x_1754_; lean_object* v___f_1755_; lean_object* v___f_1756_; lean_object* v___x_1757_; 
v_toApplicative_1749_ = lean_ctor_get(v_inst_1745_, 0);
lean_inc_ref(v_toApplicative_1749_);
v_toBind_1750_ = lean_ctor_get(v_inst_1745_, 1);
lean_inc_n(v_toBind_1750_, 2);
lean_dec_ref(v_inst_1745_);
v_toPure_1751_ = lean_ctor_get(v_toApplicative_1749_, 1);
lean_inc_n(v_toPure_1751_, 3);
lean_dec_ref(v_toApplicative_1749_);
v___f_1752_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1752_, 0, v_toBind_1750_);
v___f_1753_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1753_, 0, v_toPure_1751_);
v___x_1754_ = lean_box(0);
v___f_1755_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1755_, 0, v___x_1754_);
lean_closure_set(v___f_1755_, 1, v_toPure_1751_);
v___f_1756_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__0___boxed), 9, 6);
lean_closure_set(v___f_1756_, 0, v_toPure_1751_);
lean_closure_set(v___f_1756_, 1, v___x_1754_);
lean_closure_set(v___f_1756_, 2, v_f_1748_);
lean_closure_set(v___f_1756_, 3, v_toBind_1750_);
lean_closure_set(v___f_1756_, 4, v___f_1755_);
lean_closure_set(v___f_1756_, 5, v___f_1753_);
v___x_1757_ = lean_apply_6(v_inst_1746_, v___f_1752_, lean_box(0), lean_box(0), v_it_1747_, v___x_1754_, v___f_1756_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f(lean_object* v_00_u03b1_1758_, lean_object* v_00_u03b2_1759_, lean_object* v_m_1760_, lean_object* v_inst_1761_, lean_object* v_inst_1762_, lean_object* v_inst_1763_, lean_object* v_it_1764_, lean_object* v_f_1765_){
_start:
{
lean_object* v_toApplicative_1766_; lean_object* v_toBind_1767_; lean_object* v_toPure_1768_; lean_object* v___f_1769_; lean_object* v___f_1770_; lean_object* v___x_1771_; lean_object* v___f_1772_; lean_object* v___f_1773_; lean_object* v___x_1774_; 
v_toApplicative_1766_ = lean_ctor_get(v_inst_1761_, 0);
lean_inc_ref(v_toApplicative_1766_);
v_toBind_1767_ = lean_ctor_get(v_inst_1761_, 1);
lean_inc_n(v_toBind_1767_, 2);
lean_dec_ref(v_inst_1761_);
v_toPure_1768_ = lean_ctor_get(v_toApplicative_1766_, 1);
lean_inc_n(v_toPure_1768_, 3);
lean_dec_ref(v_toApplicative_1766_);
v___f_1769_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1769_, 0, v_toBind_1767_);
v___f_1770_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1770_, 0, v_toPure_1768_);
v___x_1771_ = lean_box(0);
v___f_1772_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1772_, 0, v___x_1771_);
lean_closure_set(v___f_1772_, 1, v_toPure_1768_);
v___f_1773_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__0___boxed), 9, 6);
lean_closure_set(v___f_1773_, 0, v_toPure_1768_);
lean_closure_set(v___f_1773_, 1, v___x_1771_);
lean_closure_set(v___f_1773_, 2, v_f_1765_);
lean_closure_set(v___f_1773_, 3, v_toBind_1767_);
lean_closure_set(v___f_1773_, 4, v___f_1772_);
lean_closure_set(v___f_1773_, 5, v___f_1770_);
v___x_1774_ = lean_apply_6(v_inst_1763_, v___f_1769_, lean_box(0), lean_box(0), v_it_1764_, v___x_1771_, v___f_1773_);
return v___x_1774_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___boxed(lean_object* v_00_u03b1_1775_, lean_object* v_00_u03b2_1776_, lean_object* v_m_1777_, lean_object* v_inst_1778_, lean_object* v_inst_1779_, lean_object* v_inst_1780_, lean_object* v_it_1781_, lean_object* v_f_1782_){
_start:
{
lean_object* v_res_1783_; 
v_res_1783_ = l_Std_IterM_findM_x3f(v_00_u03b1_1775_, v_00_u03b2_1776_, v_m_1777_, v_inst_1778_, v_inst_1779_, v_inst_1780_, v_it_1781_, v_f_1782_);
lean_dec(v_inst_1779_);
return v_res_1783_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findM_x3f___redArg(lean_object* v_inst_1784_, lean_object* v_inst_1785_, lean_object* v_it_1786_, lean_object* v_f_1787_){
_start:
{
lean_object* v_toApplicative_1788_; lean_object* v_toBind_1789_; lean_object* v_toPure_1790_; lean_object* v___f_1791_; lean_object* v___f_1792_; lean_object* v___x_1793_; lean_object* v___f_1794_; lean_object* v___f_1795_; lean_object* v___x_1796_; 
v_toApplicative_1788_ = lean_ctor_get(v_inst_1784_, 0);
lean_inc_ref(v_toApplicative_1788_);
v_toBind_1789_ = lean_ctor_get(v_inst_1784_, 1);
lean_inc_n(v_toBind_1789_, 2);
lean_dec_ref(v_inst_1784_);
v_toPure_1790_ = lean_ctor_get(v_toApplicative_1788_, 1);
lean_inc_n(v_toPure_1790_, 3);
lean_dec_ref(v_toApplicative_1788_);
v___f_1791_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1791_, 0, v_toBind_1789_);
v___f_1792_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1792_, 0, v_toPure_1790_);
v___x_1793_ = lean_box(0);
v___f_1794_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1794_, 0, v___x_1793_);
lean_closure_set(v___f_1794_, 1, v_toPure_1790_);
v___f_1795_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__0___boxed), 9, 6);
lean_closure_set(v___f_1795_, 0, v_toPure_1790_);
lean_closure_set(v___f_1795_, 1, v___x_1793_);
lean_closure_set(v___f_1795_, 2, v_f_1787_);
lean_closure_set(v___f_1795_, 3, v_toBind_1789_);
lean_closure_set(v___f_1795_, 4, v___f_1794_);
lean_closure_set(v___f_1795_, 5, v___f_1792_);
v___x_1796_ = lean_apply_6(v_inst_1785_, v___f_1791_, lean_box(0), lean_box(0), v_it_1786_, v___x_1793_, v___f_1795_);
return v___x_1796_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findM_x3f(lean_object* v_00_u03b1_1797_, lean_object* v_00_u03b2_1798_, lean_object* v_m_1799_, lean_object* v_inst_1800_, lean_object* v_inst_1801_, lean_object* v_inst_1802_, lean_object* v_it_1803_, lean_object* v_f_1804_){
_start:
{
lean_object* v_toApplicative_1805_; lean_object* v_toBind_1806_; lean_object* v_toPure_1807_; lean_object* v___f_1808_; lean_object* v___f_1809_; lean_object* v___x_1810_; lean_object* v___f_1811_; lean_object* v___f_1812_; lean_object* v___x_1813_; 
v_toApplicative_1805_ = lean_ctor_get(v_inst_1800_, 0);
lean_inc_ref(v_toApplicative_1805_);
v_toBind_1806_ = lean_ctor_get(v_inst_1800_, 1);
lean_inc_n(v_toBind_1806_, 2);
lean_dec_ref(v_inst_1800_);
v_toPure_1807_ = lean_ctor_get(v_toApplicative_1805_, 1);
lean_inc_n(v_toPure_1807_, 3);
lean_dec_ref(v_toApplicative_1805_);
v___f_1808_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1808_, 0, v_toBind_1806_);
v___f_1809_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1809_, 0, v_toPure_1807_);
v___x_1810_ = lean_box(0);
v___f_1811_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1811_, 0, v___x_1810_);
lean_closure_set(v___f_1811_, 1, v_toPure_1807_);
v___f_1812_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__0___boxed), 9, 6);
lean_closure_set(v___f_1812_, 0, v_toPure_1807_);
lean_closure_set(v___f_1812_, 1, v___x_1810_);
lean_closure_set(v___f_1812_, 2, v_f_1804_);
lean_closure_set(v___f_1812_, 3, v_toBind_1806_);
lean_closure_set(v___f_1812_, 4, v___f_1811_);
lean_closure_set(v___f_1812_, 5, v___f_1809_);
v___x_1813_ = lean_apply_6(v_inst_1802_, v___f_1808_, lean_box(0), lean_box(0), v_it_1803_, v___x_1810_, v___f_1812_);
return v___x_1813_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findM_x3f___boxed(lean_object* v_00_u03b1_1814_, lean_object* v_00_u03b2_1815_, lean_object* v_m_1816_, lean_object* v_inst_1817_, lean_object* v_inst_1818_, lean_object* v_inst_1819_, lean_object* v_it_1820_, lean_object* v_f_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = l_Std_IterM_Partial_findM_x3f(v_00_u03b1_1814_, v_00_u03b2_1815_, v_m_1816_, v_inst_1817_, v_inst_1818_, v_inst_1819_, v_it_1820_, v_f_1821_);
lean_dec(v_inst_1818_);
return v_res_1822_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findM_x3f___redArg(lean_object* v_inst_1823_, lean_object* v_inst_1824_, lean_object* v_it_1825_, lean_object* v_f_1826_){
_start:
{
lean_object* v_toApplicative_1827_; lean_object* v_toBind_1828_; lean_object* v_toPure_1829_; lean_object* v___f_1830_; lean_object* v___f_1831_; lean_object* v___x_1832_; lean_object* v___f_1833_; lean_object* v___f_1834_; lean_object* v___x_1835_; 
v_toApplicative_1827_ = lean_ctor_get(v_inst_1823_, 0);
lean_inc_ref(v_toApplicative_1827_);
v_toBind_1828_ = lean_ctor_get(v_inst_1823_, 1);
lean_inc_n(v_toBind_1828_, 2);
lean_dec_ref(v_inst_1823_);
v_toPure_1829_ = lean_ctor_get(v_toApplicative_1827_, 1);
lean_inc_n(v_toPure_1829_, 3);
lean_dec_ref(v_toApplicative_1827_);
v___f_1830_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1830_, 0, v_toBind_1828_);
v___f_1831_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1831_, 0, v_toPure_1829_);
v___x_1832_ = lean_box(0);
v___f_1833_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1833_, 0, v___x_1832_);
lean_closure_set(v___f_1833_, 1, v_toPure_1829_);
v___f_1834_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__0___boxed), 9, 6);
lean_closure_set(v___f_1834_, 0, v_toPure_1829_);
lean_closure_set(v___f_1834_, 1, v___x_1832_);
lean_closure_set(v___f_1834_, 2, v_f_1826_);
lean_closure_set(v___f_1834_, 3, v_toBind_1828_);
lean_closure_set(v___f_1834_, 4, v___f_1833_);
lean_closure_set(v___f_1834_, 5, v___f_1831_);
v___x_1835_ = lean_apply_6(v_inst_1824_, v___f_1830_, lean_box(0), lean_box(0), v_it_1825_, v___x_1832_, v___f_1834_);
return v___x_1835_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findM_x3f(lean_object* v_00_u03b1_1836_, lean_object* v_00_u03b2_1837_, lean_object* v_m_1838_, lean_object* v_inst_1839_, lean_object* v_inst_1840_, lean_object* v_inst_1841_, lean_object* v_inst_1842_, lean_object* v_it_1843_, lean_object* v_f_1844_){
_start:
{
lean_object* v_toApplicative_1845_; lean_object* v_toBind_1846_; lean_object* v_toPure_1847_; lean_object* v___f_1848_; lean_object* v___f_1849_; lean_object* v___x_1850_; lean_object* v___f_1851_; lean_object* v___f_1852_; lean_object* v___x_1853_; 
v_toApplicative_1845_ = lean_ctor_get(v_inst_1839_, 0);
lean_inc_ref(v_toApplicative_1845_);
v_toBind_1846_ = lean_ctor_get(v_inst_1839_, 1);
lean_inc_n(v_toBind_1846_, 2);
lean_dec_ref(v_inst_1839_);
v_toPure_1847_ = lean_ctor_get(v_toApplicative_1845_, 1);
lean_inc_n(v_toPure_1847_, 3);
lean_dec_ref(v_toApplicative_1845_);
v___f_1848_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1848_, 0, v_toBind_1846_);
v___f_1849_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1849_, 0, v_toPure_1847_);
v___x_1850_ = lean_box(0);
v___f_1851_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1851_, 0, v___x_1850_);
lean_closure_set(v___f_1851_, 1, v_toPure_1847_);
v___f_1852_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__0___boxed), 9, 6);
lean_closure_set(v___f_1852_, 0, v_toPure_1847_);
lean_closure_set(v___f_1852_, 1, v___x_1850_);
lean_closure_set(v___f_1852_, 2, v_f_1844_);
lean_closure_set(v___f_1852_, 3, v_toBind_1846_);
lean_closure_set(v___f_1852_, 4, v___f_1851_);
lean_closure_set(v___f_1852_, 5, v___f_1849_);
v___x_1853_ = lean_apply_6(v_inst_1841_, v___f_1848_, lean_box(0), lean_box(0), v_it_1843_, v___x_1850_, v___f_1852_);
return v___x_1853_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findM_x3f___boxed(lean_object* v_00_u03b1_1854_, lean_object* v_00_u03b2_1855_, lean_object* v_m_1856_, lean_object* v_inst_1857_, lean_object* v_inst_1858_, lean_object* v_inst_1859_, lean_object* v_inst_1860_, lean_object* v_it_1861_, lean_object* v_f_1862_){
_start:
{
lean_object* v_res_1863_; 
v_res_1863_ = l_Std_IterM_Total_findM_x3f(v_00_u03b1_1854_, v_00_u03b2_1855_, v_m_1856_, v_inst_1857_, v_inst_1858_, v_inst_1859_, v_inst_1860_, v_it_1861_, v_f_1862_);
lean_dec(v_inst_1858_);
return v_res_1863_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f___redArg___lam__4(lean_object* v_toPure_1864_, lean_object* v___x_1865_, lean_object* v_f_1866_, lean_object* v_toBind_1867_, lean_object* v___f_1868_, lean_object* v___f_1869_, lean_object* v_x1_1870_, lean_object* v_x2_1871_, lean_object* v_x3_1872_){
_start:
{
lean_object* v___f_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
lean_inc(v_x1_1870_);
lean_inc(v_toPure_1864_);
v___f_1873_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1873_, 0, v_toPure_1864_);
lean_closure_set(v___f_1873_, 1, v___x_1865_);
lean_closure_set(v___f_1873_, 2, v_x1_1870_);
v___x_1874_ = lean_apply_1(v_f_1866_, v_x1_1870_);
v___x_1875_ = lean_apply_2(v_toPure_1864_, lean_box(0), v___x_1874_);
lean_inc_n(v_toBind_1867_, 2);
v___x_1876_ = lean_apply_4(v_toBind_1867_, lean_box(0), lean_box(0), v___x_1875_, v___f_1873_);
v___x_1877_ = lean_apply_4(v_toBind_1867_, lean_box(0), lean_box(0), v___x_1876_, v___f_1868_);
v___x_1878_ = lean_apply_4(v_toBind_1867_, lean_box(0), lean_box(0), v___x_1877_, v___f_1869_);
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f___redArg___lam__4___boxed(lean_object* v_toPure_1879_, lean_object* v___x_1880_, lean_object* v_f_1881_, lean_object* v_toBind_1882_, lean_object* v___f_1883_, lean_object* v___f_1884_, lean_object* v_x1_1885_, lean_object* v_x2_1886_, lean_object* v_x3_1887_){
_start:
{
lean_object* v_res_1888_; 
v_res_1888_ = l_Std_IterM_find_x3f___redArg___lam__4(v_toPure_1879_, v___x_1880_, v_f_1881_, v_toBind_1882_, v___f_1883_, v___f_1884_, v_x1_1885_, v_x2_1886_, v_x3_1887_);
lean_dec(v_x3_1887_);
return v_res_1888_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f___redArg(lean_object* v_inst_1889_, lean_object* v_inst_1890_, lean_object* v_it_1891_, lean_object* v_f_1892_){
_start:
{
lean_object* v_toApplicative_1893_; lean_object* v_toBind_1894_; lean_object* v_toPure_1895_; lean_object* v___f_1896_; lean_object* v___f_1897_; lean_object* v___x_1898_; lean_object* v___f_1899_; lean_object* v___f_1900_; lean_object* v___x_1901_; 
v_toApplicative_1893_ = lean_ctor_get(v_inst_1889_, 0);
lean_inc_ref(v_toApplicative_1893_);
v_toBind_1894_ = lean_ctor_get(v_inst_1889_, 1);
lean_inc_n(v_toBind_1894_, 2);
lean_dec_ref(v_inst_1889_);
v_toPure_1895_ = lean_ctor_get(v_toApplicative_1893_, 1);
lean_inc_n(v_toPure_1895_, 3);
lean_dec_ref(v_toApplicative_1893_);
v___f_1896_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1896_, 0, v_toBind_1894_);
v___f_1897_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1897_, 0, v_toPure_1895_);
v___x_1898_ = lean_box(0);
v___f_1899_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1899_, 0, v___x_1898_);
lean_closure_set(v___f_1899_, 1, v_toPure_1895_);
v___f_1900_ = lean_alloc_closure((void*)(l_Std_IterM_find_x3f___redArg___lam__4___boxed), 9, 6);
lean_closure_set(v___f_1900_, 0, v_toPure_1895_);
lean_closure_set(v___f_1900_, 1, v___x_1898_);
lean_closure_set(v___f_1900_, 2, v_f_1892_);
lean_closure_set(v___f_1900_, 3, v_toBind_1894_);
lean_closure_set(v___f_1900_, 4, v___f_1899_);
lean_closure_set(v___f_1900_, 5, v___f_1897_);
v___x_1901_ = lean_apply_6(v_inst_1890_, v___f_1896_, lean_box(0), lean_box(0), v_it_1891_, v___x_1898_, v___f_1900_);
return v___x_1901_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f(lean_object* v_00_u03b1_1902_, lean_object* v_00_u03b2_1903_, lean_object* v_m_1904_, lean_object* v_inst_1905_, lean_object* v_inst_1906_, lean_object* v_inst_1907_, lean_object* v_it_1908_, lean_object* v_f_1909_){
_start:
{
lean_object* v_toApplicative_1910_; lean_object* v_toBind_1911_; lean_object* v_toPure_1912_; lean_object* v___f_1913_; lean_object* v___f_1914_; lean_object* v___x_1915_; lean_object* v___f_1916_; lean_object* v___f_1917_; lean_object* v___x_1918_; 
v_toApplicative_1910_ = lean_ctor_get(v_inst_1905_, 0);
lean_inc_ref(v_toApplicative_1910_);
v_toBind_1911_ = lean_ctor_get(v_inst_1905_, 1);
lean_inc_n(v_toBind_1911_, 2);
lean_dec_ref(v_inst_1905_);
v_toPure_1912_ = lean_ctor_get(v_toApplicative_1910_, 1);
lean_inc_n(v_toPure_1912_, 3);
lean_dec_ref(v_toApplicative_1910_);
v___f_1913_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1913_, 0, v_toBind_1911_);
v___f_1914_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1914_, 0, v_toPure_1912_);
v___x_1915_ = lean_box(0);
v___f_1916_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1916_, 0, v___x_1915_);
lean_closure_set(v___f_1916_, 1, v_toPure_1912_);
v___f_1917_ = lean_alloc_closure((void*)(l_Std_IterM_find_x3f___redArg___lam__4___boxed), 9, 6);
lean_closure_set(v___f_1917_, 0, v_toPure_1912_);
lean_closure_set(v___f_1917_, 1, v___x_1915_);
lean_closure_set(v___f_1917_, 2, v_f_1909_);
lean_closure_set(v___f_1917_, 3, v_toBind_1911_);
lean_closure_set(v___f_1917_, 4, v___f_1916_);
lean_closure_set(v___f_1917_, 5, v___f_1914_);
v___x_1918_ = lean_apply_6(v_inst_1907_, v___f_1913_, lean_box(0), lean_box(0), v_it_1908_, v___x_1915_, v___f_1917_);
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f___boxed(lean_object* v_00_u03b1_1919_, lean_object* v_00_u03b2_1920_, lean_object* v_m_1921_, lean_object* v_inst_1922_, lean_object* v_inst_1923_, lean_object* v_inst_1924_, lean_object* v_it_1925_, lean_object* v_f_1926_){
_start:
{
lean_object* v_res_1927_; 
v_res_1927_ = l_Std_IterM_find_x3f(v_00_u03b1_1919_, v_00_u03b2_1920_, v_m_1921_, v_inst_1922_, v_inst_1923_, v_inst_1924_, v_it_1925_, v_f_1926_);
lean_dec(v_inst_1923_);
return v_res_1927_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_find_x3f___redArg(lean_object* v_inst_1928_, lean_object* v_inst_1929_, lean_object* v_it_1930_, lean_object* v_f_1931_){
_start:
{
lean_object* v_toApplicative_1932_; lean_object* v_toBind_1933_; lean_object* v_toPure_1934_; lean_object* v___f_1935_; lean_object* v___f_1936_; lean_object* v___x_1937_; lean_object* v___f_1938_; lean_object* v___f_1939_; lean_object* v___x_1940_; 
v_toApplicative_1932_ = lean_ctor_get(v_inst_1928_, 0);
lean_inc_ref(v_toApplicative_1932_);
v_toBind_1933_ = lean_ctor_get(v_inst_1928_, 1);
lean_inc_n(v_toBind_1933_, 2);
lean_dec_ref(v_inst_1928_);
v_toPure_1934_ = lean_ctor_get(v_toApplicative_1932_, 1);
lean_inc_n(v_toPure_1934_, 3);
lean_dec_ref(v_toApplicative_1932_);
v___f_1935_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1935_, 0, v_toBind_1933_);
v___f_1936_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1936_, 0, v_toPure_1934_);
v___x_1937_ = lean_box(0);
v___f_1938_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1938_, 0, v___x_1937_);
lean_closure_set(v___f_1938_, 1, v_toPure_1934_);
v___f_1939_ = lean_alloc_closure((void*)(l_Std_IterM_find_x3f___redArg___lam__4___boxed), 9, 6);
lean_closure_set(v___f_1939_, 0, v_toPure_1934_);
lean_closure_set(v___f_1939_, 1, v___x_1937_);
lean_closure_set(v___f_1939_, 2, v_f_1931_);
lean_closure_set(v___f_1939_, 3, v_toBind_1933_);
lean_closure_set(v___f_1939_, 4, v___f_1938_);
lean_closure_set(v___f_1939_, 5, v___f_1936_);
v___x_1940_ = lean_apply_6(v_inst_1929_, v___f_1935_, lean_box(0), lean_box(0), v_it_1930_, v___x_1937_, v___f_1939_);
return v___x_1940_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_find_x3f(lean_object* v_00_u03b1_1941_, lean_object* v_00_u03b2_1942_, lean_object* v_m_1943_, lean_object* v_inst_1944_, lean_object* v_inst_1945_, lean_object* v_inst_1946_, lean_object* v_it_1947_, lean_object* v_f_1948_){
_start:
{
lean_object* v_toApplicative_1949_; lean_object* v_toBind_1950_; lean_object* v_toPure_1951_; lean_object* v___f_1952_; lean_object* v___f_1953_; lean_object* v___x_1954_; lean_object* v___f_1955_; lean_object* v___f_1956_; lean_object* v___x_1957_; 
v_toApplicative_1949_ = lean_ctor_get(v_inst_1944_, 0);
lean_inc_ref(v_toApplicative_1949_);
v_toBind_1950_ = lean_ctor_get(v_inst_1944_, 1);
lean_inc_n(v_toBind_1950_, 2);
lean_dec_ref(v_inst_1944_);
v_toPure_1951_ = lean_ctor_get(v_toApplicative_1949_, 1);
lean_inc_n(v_toPure_1951_, 3);
lean_dec_ref(v_toApplicative_1949_);
v___f_1952_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1952_, 0, v_toBind_1950_);
v___f_1953_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1953_, 0, v_toPure_1951_);
v___x_1954_ = lean_box(0);
v___f_1955_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1955_, 0, v___x_1954_);
lean_closure_set(v___f_1955_, 1, v_toPure_1951_);
v___f_1956_ = lean_alloc_closure((void*)(l_Std_IterM_find_x3f___redArg___lam__4___boxed), 9, 6);
lean_closure_set(v___f_1956_, 0, v_toPure_1951_);
lean_closure_set(v___f_1956_, 1, v___x_1954_);
lean_closure_set(v___f_1956_, 2, v_f_1948_);
lean_closure_set(v___f_1956_, 3, v_toBind_1950_);
lean_closure_set(v___f_1956_, 4, v___f_1955_);
lean_closure_set(v___f_1956_, 5, v___f_1953_);
v___x_1957_ = lean_apply_6(v_inst_1946_, v___f_1952_, lean_box(0), lean_box(0), v_it_1947_, v___x_1954_, v___f_1956_);
return v___x_1957_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_find_x3f___boxed(lean_object* v_00_u03b1_1958_, lean_object* v_00_u03b2_1959_, lean_object* v_m_1960_, lean_object* v_inst_1961_, lean_object* v_inst_1962_, lean_object* v_inst_1963_, lean_object* v_it_1964_, lean_object* v_f_1965_){
_start:
{
lean_object* v_res_1966_; 
v_res_1966_ = l_Std_IterM_Partial_find_x3f(v_00_u03b1_1958_, v_00_u03b2_1959_, v_m_1960_, v_inst_1961_, v_inst_1962_, v_inst_1963_, v_it_1964_, v_f_1965_);
lean_dec(v_inst_1962_);
return v_res_1966_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_find_x3f___redArg(lean_object* v_inst_1967_, lean_object* v_inst_1968_, lean_object* v_it_1969_, lean_object* v_f_1970_){
_start:
{
lean_object* v_toApplicative_1971_; lean_object* v_toBind_1972_; lean_object* v_toPure_1973_; lean_object* v___f_1974_; lean_object* v___f_1975_; lean_object* v___x_1976_; lean_object* v___f_1977_; lean_object* v___f_1978_; lean_object* v___x_1979_; 
v_toApplicative_1971_ = lean_ctor_get(v_inst_1967_, 0);
lean_inc_ref(v_toApplicative_1971_);
v_toBind_1972_ = lean_ctor_get(v_inst_1967_, 1);
lean_inc_n(v_toBind_1972_, 2);
lean_dec_ref(v_inst_1967_);
v_toPure_1973_ = lean_ctor_get(v_toApplicative_1971_, 1);
lean_inc_n(v_toPure_1973_, 3);
lean_dec_ref(v_toApplicative_1971_);
v___f_1974_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1974_, 0, v_toBind_1972_);
v___f_1975_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1975_, 0, v_toPure_1973_);
v___x_1976_ = lean_box(0);
v___f_1977_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1977_, 0, v___x_1976_);
lean_closure_set(v___f_1977_, 1, v_toPure_1973_);
v___f_1978_ = lean_alloc_closure((void*)(l_Std_IterM_find_x3f___redArg___lam__4___boxed), 9, 6);
lean_closure_set(v___f_1978_, 0, v_toPure_1973_);
lean_closure_set(v___f_1978_, 1, v___x_1976_);
lean_closure_set(v___f_1978_, 2, v_f_1970_);
lean_closure_set(v___f_1978_, 3, v_toBind_1972_);
lean_closure_set(v___f_1978_, 4, v___f_1977_);
lean_closure_set(v___f_1978_, 5, v___f_1975_);
v___x_1979_ = lean_apply_6(v_inst_1968_, v___f_1974_, lean_box(0), lean_box(0), v_it_1969_, v___x_1976_, v___f_1978_);
return v___x_1979_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_find_x3f(lean_object* v_00_u03b1_1980_, lean_object* v_00_u03b2_1981_, lean_object* v_m_1982_, lean_object* v_inst_1983_, lean_object* v_inst_1984_, lean_object* v_inst_1985_, lean_object* v_inst_1986_, lean_object* v_it_1987_, lean_object* v_f_1988_){
_start:
{
lean_object* v_toApplicative_1989_; lean_object* v_toBind_1990_; lean_object* v_toPure_1991_; lean_object* v___f_1992_; lean_object* v___f_1993_; lean_object* v___x_1994_; lean_object* v___f_1995_; lean_object* v___f_1996_; lean_object* v___x_1997_; 
v_toApplicative_1989_ = lean_ctor_get(v_inst_1983_, 0);
lean_inc_ref(v_toApplicative_1989_);
v_toBind_1990_ = lean_ctor_get(v_inst_1983_, 1);
lean_inc_n(v_toBind_1990_, 2);
lean_dec_ref(v_inst_1983_);
v_toPure_1991_ = lean_ctor_get(v_toApplicative_1989_, 1);
lean_inc_n(v_toPure_1991_, 3);
lean_dec_ref(v_toApplicative_1989_);
v___f_1992_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1992_, 0, v_toBind_1990_);
v___f_1993_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1993_, 0, v_toPure_1991_);
v___x_1994_ = lean_box(0);
v___f_1995_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1995_, 0, v___x_1994_);
lean_closure_set(v___f_1995_, 1, v_toPure_1991_);
v___f_1996_ = lean_alloc_closure((void*)(l_Std_IterM_find_x3f___redArg___lam__4___boxed), 9, 6);
lean_closure_set(v___f_1996_, 0, v_toPure_1991_);
lean_closure_set(v___f_1996_, 1, v___x_1994_);
lean_closure_set(v___f_1996_, 2, v_f_1988_);
lean_closure_set(v___f_1996_, 3, v_toBind_1990_);
lean_closure_set(v___f_1996_, 4, v___f_1995_);
lean_closure_set(v___f_1996_, 5, v___f_1993_);
v___x_1997_ = lean_apply_6(v_inst_1985_, v___f_1992_, lean_box(0), lean_box(0), v_it_1987_, v___x_1994_, v___f_1996_);
return v___x_1997_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_find_x3f___boxed(lean_object* v_00_u03b1_1998_, lean_object* v_00_u03b2_1999_, lean_object* v_m_2000_, lean_object* v_inst_2001_, lean_object* v_inst_2002_, lean_object* v_inst_2003_, lean_object* v_inst_2004_, lean_object* v_it_2005_, lean_object* v_f_2006_){
_start:
{
lean_object* v_res_2007_; 
v_res_2007_ = l_Std_IterM_Total_find_x3f(v_00_u03b1_1998_, v_00_u03b2_1999_, v_m_2000_, v_inst_2001_, v_inst_2002_, v_inst_2003_, v_inst_2004_, v_it_2005_, v_f_2006_);
lean_dec(v_inst_2002_);
return v_res_2007_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___redArg___lam__0(lean_object* v_toBind_2008_, lean_object* v_x_2009_, lean_object* v_x_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_){
_start:
{
lean_object* v___x_2013_; 
v___x_2013_ = lean_apply_4(v_toBind_2008_, lean_box(0), lean_box(0), v___y_2012_, v___y_2011_);
return v___x_2013_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___redArg___lam__1(lean_object* v_toPure_2014_, lean_object* v_b_2015_, lean_object* v_x_2016_, lean_object* v_x_2017_){
_start:
{
lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
v___x_2018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2018_, 0, v_b_2015_);
v___x_2019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2019_, 0, v___x_2018_);
v___x_2020_ = lean_apply_2(v_toPure_2014_, lean_box(0), v___x_2019_);
return v___x_2020_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___redArg___lam__1___boxed(lean_object* v_toPure_2021_, lean_object* v_b_2022_, lean_object* v_x_2023_, lean_object* v_x_2024_){
_start:
{
lean_object* v_res_2025_; 
v_res_2025_ = l_Std_IterM_first_x3f___redArg___lam__1(v_toPure_2021_, v_b_2022_, v_x_2023_, v_x_2024_);
lean_dec(v_x_2024_);
return v_res_2025_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___redArg(lean_object* v_inst_2026_, lean_object* v_inst_2027_, lean_object* v_it_2028_){
_start:
{
lean_object* v_toApplicative_2029_; lean_object* v_toBind_2030_; lean_object* v_toPure_2031_; lean_object* v___f_2032_; lean_object* v___f_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; 
v_toApplicative_2029_ = lean_ctor_get(v_inst_2026_, 0);
lean_inc_ref(v_toApplicative_2029_);
v_toBind_2030_ = lean_ctor_get(v_inst_2026_, 1);
lean_inc(v_toBind_2030_);
lean_dec_ref(v_inst_2026_);
v_toPure_2031_ = lean_ctor_get(v_toApplicative_2029_, 1);
lean_inc(v_toPure_2031_);
lean_dec_ref(v_toApplicative_2029_);
v___f_2032_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2032_, 0, v_toBind_2030_);
v___f_2033_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2033_, 0, v_toPure_2031_);
v___x_2034_ = lean_box(0);
v___x_2035_ = lean_apply_6(v_inst_2027_, v___f_2032_, lean_box(0), lean_box(0), v_it_2028_, v___x_2034_, v___f_2033_);
return v___x_2035_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f(lean_object* v_00_u03b1_2036_, lean_object* v_00_u03b2_2037_, lean_object* v_m_2038_, lean_object* v_inst_2039_, lean_object* v_inst_2040_, lean_object* v_inst_2041_, lean_object* v_it_2042_){
_start:
{
lean_object* v_toApplicative_2043_; lean_object* v_toBind_2044_; lean_object* v_toPure_2045_; lean_object* v___f_2046_; lean_object* v___f_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; 
v_toApplicative_2043_ = lean_ctor_get(v_inst_2039_, 0);
lean_inc_ref(v_toApplicative_2043_);
v_toBind_2044_ = lean_ctor_get(v_inst_2039_, 1);
lean_inc(v_toBind_2044_);
lean_dec_ref(v_inst_2039_);
v_toPure_2045_ = lean_ctor_get(v_toApplicative_2043_, 1);
lean_inc(v_toPure_2045_);
lean_dec_ref(v_toApplicative_2043_);
v___f_2046_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2046_, 0, v_toBind_2044_);
v___f_2047_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2047_, 0, v_toPure_2045_);
v___x_2048_ = lean_box(0);
v___x_2049_ = lean_apply_6(v_inst_2041_, v___f_2046_, lean_box(0), lean_box(0), v_it_2042_, v___x_2048_, v___f_2047_);
return v___x_2049_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___boxed(lean_object* v_00_u03b1_2050_, lean_object* v_00_u03b2_2051_, lean_object* v_m_2052_, lean_object* v_inst_2053_, lean_object* v_inst_2054_, lean_object* v_inst_2055_, lean_object* v_it_2056_){
_start:
{
lean_object* v_res_2057_; 
v_res_2057_ = l_Std_IterM_first_x3f(v_00_u03b1_2050_, v_00_u03b2_2051_, v_m_2052_, v_inst_2053_, v_inst_2054_, v_inst_2055_, v_it_2056_);
lean_dec(v_inst_2054_);
return v_res_2057_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_first_x3f___redArg(lean_object* v_inst_2058_, lean_object* v_inst_2059_, lean_object* v_it_2060_){
_start:
{
lean_object* v_toApplicative_2061_; lean_object* v_toBind_2062_; lean_object* v_toPure_2063_; lean_object* v___f_2064_; lean_object* v___f_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; 
v_toApplicative_2061_ = lean_ctor_get(v_inst_2058_, 0);
lean_inc_ref(v_toApplicative_2061_);
v_toBind_2062_ = lean_ctor_get(v_inst_2058_, 1);
lean_inc(v_toBind_2062_);
lean_dec_ref(v_inst_2058_);
v_toPure_2063_ = lean_ctor_get(v_toApplicative_2061_, 1);
lean_inc(v_toPure_2063_);
lean_dec_ref(v_toApplicative_2061_);
v___f_2064_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2064_, 0, v_toBind_2062_);
v___f_2065_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2065_, 0, v_toPure_2063_);
v___x_2066_ = lean_box(0);
v___x_2067_ = lean_apply_6(v_inst_2059_, v___f_2064_, lean_box(0), lean_box(0), v_it_2060_, v___x_2066_, v___f_2065_);
return v___x_2067_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_first_x3f(lean_object* v_00_u03b1_2068_, lean_object* v_00_u03b2_2069_, lean_object* v_m_2070_, lean_object* v_inst_2071_, lean_object* v_inst_2072_, lean_object* v_inst_2073_, lean_object* v_inst_2074_, lean_object* v_it_2075_){
_start:
{
lean_object* v_toApplicative_2076_; lean_object* v_toBind_2077_; lean_object* v_toPure_2078_; lean_object* v___f_2079_; lean_object* v___f_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; 
v_toApplicative_2076_ = lean_ctor_get(v_inst_2071_, 0);
lean_inc_ref(v_toApplicative_2076_);
v_toBind_2077_ = lean_ctor_get(v_inst_2071_, 1);
lean_inc(v_toBind_2077_);
lean_dec_ref(v_inst_2071_);
v_toPure_2078_ = lean_ctor_get(v_toApplicative_2076_, 1);
lean_inc(v_toPure_2078_);
lean_dec_ref(v_toApplicative_2076_);
v___f_2079_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2079_, 0, v_toBind_2077_);
v___f_2080_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2080_, 0, v_toPure_2078_);
v___x_2081_ = lean_box(0);
v___x_2082_ = lean_apply_6(v_inst_2073_, v___f_2079_, lean_box(0), lean_box(0), v_it_2075_, v___x_2081_, v___f_2080_);
return v___x_2082_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_first_x3f___boxed(lean_object* v_00_u03b1_2083_, lean_object* v_00_u03b2_2084_, lean_object* v_m_2085_, lean_object* v_inst_2086_, lean_object* v_inst_2087_, lean_object* v_inst_2088_, lean_object* v_inst_2089_, lean_object* v_it_2090_){
_start:
{
lean_object* v_res_2091_; 
v_res_2091_ = l_Std_IterM_Total_first_x3f(v_00_u03b1_2083_, v_00_u03b2_2084_, v_m_2085_, v_inst_2086_, v_inst_2087_, v_inst_2088_, v_inst_2089_, v_it_2090_);
lean_dec(v_inst_2087_);
return v_res_2091_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty___redArg___lam__1(lean_object* v_toPure_2095_, lean_object* v_x_2096_, lean_object* v_x_2097_, uint8_t v_x_2098_){
_start:
{
lean_object* v___x_2099_; lean_object* v___x_2100_; 
v___x_2099_ = ((lean_object*)(l_Std_IterM_isEmpty___redArg___lam__1___closed__0));
v___x_2100_ = lean_apply_2(v_toPure_2095_, lean_box(0), v___x_2099_);
return v___x_2100_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty___redArg___lam__1___boxed(lean_object* v_toPure_2101_, lean_object* v_x_2102_, lean_object* v_x_2103_, lean_object* v_x_2104_){
_start:
{
uint8_t v_x_79__boxed_2105_; lean_object* v_res_2106_; 
v_x_79__boxed_2105_ = lean_unbox(v_x_2104_);
v_res_2106_ = l_Std_IterM_isEmpty___redArg___lam__1(v_toPure_2101_, v_x_2102_, v_x_2103_, v_x_79__boxed_2105_);
lean_dec(v_x_2102_);
return v_res_2106_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty___redArg(lean_object* v_inst_2107_, lean_object* v_inst_2108_, lean_object* v_it_2109_){
_start:
{
lean_object* v_toApplicative_2110_; lean_object* v_toBind_2111_; lean_object* v_toPure_2112_; lean_object* v___f_2113_; lean_object* v___f_2114_; uint8_t v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; 
v_toApplicative_2110_ = lean_ctor_get(v_inst_2107_, 0);
lean_inc_ref(v_toApplicative_2110_);
v_toBind_2111_ = lean_ctor_get(v_inst_2107_, 1);
lean_inc(v_toBind_2111_);
lean_dec_ref(v_inst_2107_);
v_toPure_2112_ = lean_ctor_get(v_toApplicative_2110_, 1);
lean_inc(v_toPure_2112_);
lean_dec_ref(v_toApplicative_2110_);
v___f_2113_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2113_, 0, v_toBind_2111_);
v___f_2114_ = lean_alloc_closure((void*)(l_Std_IterM_isEmpty___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2114_, 0, v_toPure_2112_);
v___x_2115_ = 1;
v___x_2116_ = lean_box(v___x_2115_);
v___x_2117_ = lean_apply_6(v_inst_2108_, v___f_2113_, lean_box(0), lean_box(0), v_it_2109_, v___x_2116_, v___f_2114_);
return v___x_2117_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty(lean_object* v_00_u03b1_2118_, lean_object* v_00_u03b2_2119_, lean_object* v_m_2120_, lean_object* v_inst_2121_, lean_object* v_inst_2122_, lean_object* v_inst_2123_, lean_object* v_it_2124_){
_start:
{
lean_object* v_toApplicative_2125_; lean_object* v_toBind_2126_; lean_object* v_toPure_2127_; lean_object* v___f_2128_; lean_object* v___f_2129_; uint8_t v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; 
v_toApplicative_2125_ = lean_ctor_get(v_inst_2121_, 0);
lean_inc_ref(v_toApplicative_2125_);
v_toBind_2126_ = lean_ctor_get(v_inst_2121_, 1);
lean_inc(v_toBind_2126_);
lean_dec_ref(v_inst_2121_);
v_toPure_2127_ = lean_ctor_get(v_toApplicative_2125_, 1);
lean_inc(v_toPure_2127_);
lean_dec_ref(v_toApplicative_2125_);
v___f_2128_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2128_, 0, v_toBind_2126_);
v___f_2129_ = lean_alloc_closure((void*)(l_Std_IterM_isEmpty___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2129_, 0, v_toPure_2127_);
v___x_2130_ = 1;
v___x_2131_ = lean_box(v___x_2130_);
v___x_2132_ = lean_apply_6(v_inst_2123_, v___f_2128_, lean_box(0), lean_box(0), v_it_2124_, v___x_2131_, v___f_2129_);
return v___x_2132_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty___boxed(lean_object* v_00_u03b1_2133_, lean_object* v_00_u03b2_2134_, lean_object* v_m_2135_, lean_object* v_inst_2136_, lean_object* v_inst_2137_, lean_object* v_inst_2138_, lean_object* v_it_2139_){
_start:
{
lean_object* v_res_2140_; 
v_res_2140_ = l_Std_IterM_isEmpty(v_00_u03b1_2133_, v_00_u03b2_2134_, v_m_2135_, v_inst_2136_, v_inst_2137_, v_inst_2138_, v_it_2139_);
lean_dec(v_inst_2137_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_isEmpty___redArg(lean_object* v_inst_2141_, lean_object* v_inst_2142_, lean_object* v_it_2143_){
_start:
{
lean_object* v_toApplicative_2144_; lean_object* v_toBind_2145_; lean_object* v_toPure_2146_; lean_object* v___f_2147_; lean_object* v___f_2148_; uint8_t v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; 
v_toApplicative_2144_ = lean_ctor_get(v_inst_2141_, 0);
lean_inc_ref(v_toApplicative_2144_);
v_toBind_2145_ = lean_ctor_get(v_inst_2141_, 1);
lean_inc(v_toBind_2145_);
lean_dec_ref(v_inst_2141_);
v_toPure_2146_ = lean_ctor_get(v_toApplicative_2144_, 1);
lean_inc(v_toPure_2146_);
lean_dec_ref(v_toApplicative_2144_);
v___f_2147_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2147_, 0, v_toBind_2145_);
v___f_2148_ = lean_alloc_closure((void*)(l_Std_IterM_isEmpty___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2148_, 0, v_toPure_2146_);
v___x_2149_ = 1;
v___x_2150_ = lean_box(v___x_2149_);
v___x_2151_ = lean_apply_6(v_inst_2142_, v___f_2147_, lean_box(0), lean_box(0), v_it_2143_, v___x_2150_, v___f_2148_);
return v___x_2151_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_isEmpty(lean_object* v_00_u03b1_2152_, lean_object* v_00_u03b2_2153_, lean_object* v_m_2154_, lean_object* v_inst_2155_, lean_object* v_inst_2156_, lean_object* v_inst_2157_, lean_object* v_inst_2158_, lean_object* v_it_2159_){
_start:
{
lean_object* v_toApplicative_2160_; lean_object* v_toBind_2161_; lean_object* v_toPure_2162_; lean_object* v___f_2163_; lean_object* v___f_2164_; uint8_t v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; 
v_toApplicative_2160_ = lean_ctor_get(v_inst_2155_, 0);
lean_inc_ref(v_toApplicative_2160_);
v_toBind_2161_ = lean_ctor_get(v_inst_2155_, 1);
lean_inc(v_toBind_2161_);
lean_dec_ref(v_inst_2155_);
v_toPure_2162_ = lean_ctor_get(v_toApplicative_2160_, 1);
lean_inc(v_toPure_2162_);
lean_dec_ref(v_toApplicative_2160_);
v___f_2163_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2163_, 0, v_toBind_2161_);
v___f_2164_ = lean_alloc_closure((void*)(l_Std_IterM_isEmpty___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2164_, 0, v_toPure_2162_);
v___x_2165_ = 1;
v___x_2166_ = lean_box(v___x_2165_);
v___x_2167_ = lean_apply_6(v_inst_2157_, v___f_2163_, lean_box(0), lean_box(0), v_it_2159_, v___x_2166_, v___f_2164_);
return v___x_2167_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_isEmpty___boxed(lean_object* v_00_u03b1_2168_, lean_object* v_00_u03b2_2169_, lean_object* v_m_2170_, lean_object* v_inst_2171_, lean_object* v_inst_2172_, lean_object* v_inst_2173_, lean_object* v_inst_2174_, lean_object* v_it_2175_){
_start:
{
lean_object* v_res_2176_; 
v_res_2176_ = l_Std_IterM_Total_isEmpty(v_00_u03b1_2168_, v_00_u03b2_2169_, v_m_2170_, v_inst_2171_, v_inst_2172_, v_inst_2173_, v_inst_2174_, v_it_2175_);
lean_dec(v_inst_2172_);
return v_res_2176_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_length___redArg___lam__1(lean_object* v_toPure_2177_, lean_object* v_____do__lift_2178_){
_start:
{
lean_object* v___x_2179_; 
v___x_2179_ = lean_apply_2(v_toPure_2177_, lean_box(0), v_____do__lift_2178_);
return v___x_2179_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_length___redArg___lam__0(lean_object* v_toPure_2180_, lean_object* v_toBind_2181_, lean_object* v___f_2182_, lean_object* v_x1_2183_, lean_object* v_x2_2184_, lean_object* v_x3_2185_){
_start:
{
lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; 
v___x_2186_ = lean_unsigned_to_nat(1u);
v___x_2187_ = lean_nat_add(v_x3_2185_, v___x_2186_);
v___x_2188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2188_, 0, v___x_2187_);
v___x_2189_ = lean_apply_2(v_toPure_2180_, lean_box(0), v___x_2188_);
v___x_2190_ = lean_apply_4(v_toBind_2181_, lean_box(0), lean_box(0), v___x_2189_, v___f_2182_);
return v___x_2190_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_length___redArg___lam__0___boxed(lean_object* v_toPure_2191_, lean_object* v_toBind_2192_, lean_object* v___f_2193_, lean_object* v_x1_2194_, lean_object* v_x2_2195_, lean_object* v_x3_2196_){
_start:
{
lean_object* v_res_2197_; 
v_res_2197_ = l_Std_IterM_length___redArg___lam__0(v_toPure_2191_, v_toBind_2192_, v___f_2193_, v_x1_2194_, v_x2_2195_, v_x3_2196_);
lean_dec(v_x3_2196_);
lean_dec(v_x1_2194_);
return v_res_2197_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_length___redArg(lean_object* v_inst_2198_, lean_object* v_inst_2199_, lean_object* v_it_2200_){
_start:
{
lean_object* v_toApplicative_2201_; lean_object* v_toBind_2202_; lean_object* v_toPure_2203_; lean_object* v___x_2204_; lean_object* v___f_2205_; lean_object* v___f_2206_; lean_object* v___f_2207_; lean_object* v___x_2208_; 
v_toApplicative_2201_ = lean_ctor_get(v_inst_2199_, 0);
lean_inc_ref(v_toApplicative_2201_);
v_toBind_2202_ = lean_ctor_get(v_inst_2199_, 1);
lean_inc_n(v_toBind_2202_, 2);
lean_dec_ref(v_inst_2199_);
v_toPure_2203_ = lean_ctor_get(v_toApplicative_2201_, 1);
lean_inc_n(v_toPure_2203_, 2);
lean_dec_ref(v_toApplicative_2201_);
v___x_2204_ = lean_unsigned_to_nat(0u);
v___f_2205_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2205_, 0, v_toBind_2202_);
v___f_2206_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2206_, 0, v_toPure_2203_);
v___f_2207_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2207_, 0, v_toPure_2203_);
lean_closure_set(v___f_2207_, 1, v_toBind_2202_);
lean_closure_set(v___f_2207_, 2, v___f_2206_);
v___x_2208_ = lean_apply_6(v_inst_2198_, v___f_2205_, lean_box(0), lean_box(0), v_it_2200_, v___x_2204_, v___f_2207_);
return v___x_2208_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_length(lean_object* v_00_u03b1_2209_, lean_object* v_m_2210_, lean_object* v_00_u03b2_2211_, lean_object* v_inst_2212_, lean_object* v_inst_2213_, lean_object* v_inst_2214_, lean_object* v_it_2215_){
_start:
{
lean_object* v_toApplicative_2216_; lean_object* v_toBind_2217_; lean_object* v_toPure_2218_; lean_object* v___x_2219_; lean_object* v___f_2220_; lean_object* v___f_2221_; lean_object* v___f_2222_; lean_object* v___x_2223_; 
v_toApplicative_2216_ = lean_ctor_get(v_inst_2214_, 0);
lean_inc_ref(v_toApplicative_2216_);
v_toBind_2217_ = lean_ctor_get(v_inst_2214_, 1);
lean_inc_n(v_toBind_2217_, 2);
lean_dec_ref(v_inst_2214_);
v_toPure_2218_ = lean_ctor_get(v_toApplicative_2216_, 1);
lean_inc_n(v_toPure_2218_, 2);
lean_dec_ref(v_toApplicative_2216_);
v___x_2219_ = lean_unsigned_to_nat(0u);
v___f_2220_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2220_, 0, v_toBind_2217_);
v___f_2221_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2221_, 0, v_toPure_2218_);
v___f_2222_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2222_, 0, v_toPure_2218_);
lean_closure_set(v___f_2222_, 1, v_toBind_2217_);
lean_closure_set(v___f_2222_, 2, v___f_2221_);
v___x_2223_ = lean_apply_6(v_inst_2213_, v___f_2220_, lean_box(0), lean_box(0), v_it_2215_, v___x_2219_, v___f_2222_);
return v___x_2223_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_length___boxed(lean_object* v_00_u03b1_2224_, lean_object* v_m_2225_, lean_object* v_00_u03b2_2226_, lean_object* v_inst_2227_, lean_object* v_inst_2228_, lean_object* v_inst_2229_, lean_object* v_it_2230_){
_start:
{
lean_object* v_res_2231_; 
v_res_2231_ = l_Std_IterM_length(v_00_u03b1_2224_, v_m_2225_, v_00_u03b2_2226_, v_inst_2227_, v_inst_2228_, v_inst_2229_, v_it_2230_);
lean_dec(v_inst_2227_);
return v_res_2231_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_count___redArg(lean_object* v_inst_2232_, lean_object* v_inst_2233_, lean_object* v_it_2234_){
_start:
{
lean_object* v_toApplicative_2235_; lean_object* v_toBind_2236_; lean_object* v_toPure_2237_; lean_object* v___x_2238_; lean_object* v___f_2239_; lean_object* v___f_2240_; lean_object* v___f_2241_; lean_object* v___x_2242_; 
v_toApplicative_2235_ = lean_ctor_get(v_inst_2233_, 0);
lean_inc_ref(v_toApplicative_2235_);
v_toBind_2236_ = lean_ctor_get(v_inst_2233_, 1);
lean_inc_n(v_toBind_2236_, 2);
lean_dec_ref(v_inst_2233_);
v_toPure_2237_ = lean_ctor_get(v_toApplicative_2235_, 1);
lean_inc_n(v_toPure_2237_, 2);
lean_dec_ref(v_toApplicative_2235_);
v___x_2238_ = lean_unsigned_to_nat(0u);
v___f_2239_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2239_, 0, v_toBind_2236_);
v___f_2240_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2240_, 0, v_toPure_2237_);
v___f_2241_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2241_, 0, v_toPure_2237_);
lean_closure_set(v___f_2241_, 1, v_toBind_2236_);
lean_closure_set(v___f_2241_, 2, v___f_2240_);
v___x_2242_ = lean_apply_6(v_inst_2232_, v___f_2239_, lean_box(0), lean_box(0), v_it_2234_, v___x_2238_, v___f_2241_);
return v___x_2242_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_count(lean_object* v_00_u03b1_2243_, lean_object* v_m_2244_, lean_object* v_00_u03b2_2245_, lean_object* v_inst_2246_, lean_object* v_inst_2247_, lean_object* v_inst_2248_, lean_object* v_it_2249_){
_start:
{
lean_object* v_toApplicative_2250_; lean_object* v_toBind_2251_; lean_object* v_toPure_2252_; lean_object* v___x_2253_; lean_object* v___f_2254_; lean_object* v___f_2255_; lean_object* v___f_2256_; lean_object* v___x_2257_; 
v_toApplicative_2250_ = lean_ctor_get(v_inst_2248_, 0);
lean_inc_ref(v_toApplicative_2250_);
v_toBind_2251_ = lean_ctor_get(v_inst_2248_, 1);
lean_inc_n(v_toBind_2251_, 2);
lean_dec_ref(v_inst_2248_);
v_toPure_2252_ = lean_ctor_get(v_toApplicative_2250_, 1);
lean_inc_n(v_toPure_2252_, 2);
lean_dec_ref(v_toApplicative_2250_);
v___x_2253_ = lean_unsigned_to_nat(0u);
v___f_2254_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2254_, 0, v_toBind_2251_);
v___f_2255_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2255_, 0, v_toPure_2252_);
v___f_2256_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2256_, 0, v_toPure_2252_);
lean_closure_set(v___f_2256_, 1, v_toBind_2251_);
lean_closure_set(v___f_2256_, 2, v___f_2255_);
v___x_2257_ = lean_apply_6(v_inst_2247_, v___f_2254_, lean_box(0), lean_box(0), v_it_2249_, v___x_2253_, v___f_2256_);
return v___x_2257_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_count___boxed(lean_object* v_00_u03b1_2258_, lean_object* v_m_2259_, lean_object* v_00_u03b2_2260_, lean_object* v_inst_2261_, lean_object* v_inst_2262_, lean_object* v_inst_2263_, lean_object* v_it_2264_){
_start:
{
lean_object* v_res_2265_; 
v_res_2265_ = l_Std_IterM_count(v_00_u03b1_2258_, v_m_2259_, v_00_u03b2_2260_, v_inst_2261_, v_inst_2262_, v_inst_2263_, v_it_2264_);
lean_dec(v_inst_2261_);
return v_res_2265_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_size___redArg(lean_object* v_inst_2266_, lean_object* v_inst_2267_, lean_object* v_it_2268_){
_start:
{
lean_object* v_toApplicative_2269_; lean_object* v_toBind_2270_; lean_object* v_toPure_2271_; lean_object* v___x_2272_; lean_object* v___f_2273_; lean_object* v___f_2274_; lean_object* v___f_2275_; lean_object* v___x_2276_; 
v_toApplicative_2269_ = lean_ctor_get(v_inst_2267_, 0);
lean_inc_ref(v_toApplicative_2269_);
v_toBind_2270_ = lean_ctor_get(v_inst_2267_, 1);
lean_inc_n(v_toBind_2270_, 2);
lean_dec_ref(v_inst_2267_);
v_toPure_2271_ = lean_ctor_get(v_toApplicative_2269_, 1);
lean_inc_n(v_toPure_2271_, 2);
lean_dec_ref(v_toApplicative_2269_);
v___x_2272_ = lean_unsigned_to_nat(0u);
v___f_2273_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2273_, 0, v_toBind_2270_);
v___f_2274_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2274_, 0, v_toPure_2271_);
v___f_2275_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2275_, 0, v_toPure_2271_);
lean_closure_set(v___f_2275_, 1, v_toBind_2270_);
lean_closure_set(v___f_2275_, 2, v___f_2274_);
v___x_2276_ = lean_apply_6(v_inst_2266_, v___f_2273_, lean_box(0), lean_box(0), v_it_2268_, v___x_2272_, v___f_2275_);
return v___x_2276_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_size(lean_object* v_00_u03b1_2277_, lean_object* v_m_2278_, lean_object* v_00_u03b2_2279_, lean_object* v_inst_2280_, lean_object* v_inst_2281_, lean_object* v_inst_2282_, lean_object* v_it_2283_){
_start:
{
lean_object* v_toApplicative_2284_; lean_object* v_toBind_2285_; lean_object* v_toPure_2286_; lean_object* v___x_2287_; lean_object* v___f_2288_; lean_object* v___f_2289_; lean_object* v___f_2290_; lean_object* v___x_2291_; 
v_toApplicative_2284_ = lean_ctor_get(v_inst_2282_, 0);
lean_inc_ref(v_toApplicative_2284_);
v_toBind_2285_ = lean_ctor_get(v_inst_2282_, 1);
lean_inc_n(v_toBind_2285_, 2);
lean_dec_ref(v_inst_2282_);
v_toPure_2286_ = lean_ctor_get(v_toApplicative_2284_, 1);
lean_inc_n(v_toPure_2286_, 2);
lean_dec_ref(v_toApplicative_2284_);
v___x_2287_ = lean_unsigned_to_nat(0u);
v___f_2288_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2288_, 0, v_toBind_2285_);
v___f_2289_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2289_, 0, v_toPure_2286_);
v___f_2290_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2290_, 0, v_toPure_2286_);
lean_closure_set(v___f_2290_, 1, v_toBind_2285_);
lean_closure_set(v___f_2290_, 2, v___f_2289_);
v___x_2291_ = lean_apply_6(v_inst_2281_, v___f_2288_, lean_box(0), lean_box(0), v_it_2283_, v___x_2287_, v___f_2290_);
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_size___boxed(lean_object* v_00_u03b1_2292_, lean_object* v_m_2293_, lean_object* v_00_u03b2_2294_, lean_object* v_inst_2295_, lean_object* v_inst_2296_, lean_object* v_inst_2297_, lean_object* v_it_2298_){
_start:
{
lean_object* v_res_2299_; 
v_res_2299_ = l_Std_IterM_size(v_00_u03b1_2292_, v_m_2293_, v_00_u03b2_2294_, v_inst_2295_, v_inst_2296_, v_inst_2297_, v_it_2298_);
lean_dec(v_inst_2295_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_count___redArg(lean_object* v_inst_2300_, lean_object* v_inst_2301_, lean_object* v_it_2302_){
_start:
{
lean_object* v_toApplicative_2303_; lean_object* v_toBind_2304_; lean_object* v_toPure_2305_; lean_object* v___x_2306_; lean_object* v___f_2307_; lean_object* v___f_2308_; lean_object* v___f_2309_; lean_object* v___x_2310_; 
v_toApplicative_2303_ = lean_ctor_get(v_inst_2301_, 0);
lean_inc_ref(v_toApplicative_2303_);
v_toBind_2304_ = lean_ctor_get(v_inst_2301_, 1);
lean_inc_n(v_toBind_2304_, 2);
lean_dec_ref(v_inst_2301_);
v_toPure_2305_ = lean_ctor_get(v_toApplicative_2303_, 1);
lean_inc_n(v_toPure_2305_, 2);
lean_dec_ref(v_toApplicative_2303_);
v___x_2306_ = lean_unsigned_to_nat(0u);
v___f_2307_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2307_, 0, v_toBind_2304_);
v___f_2308_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2308_, 0, v_toPure_2305_);
v___f_2309_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2309_, 0, v_toPure_2305_);
lean_closure_set(v___f_2309_, 1, v_toBind_2304_);
lean_closure_set(v___f_2309_, 2, v___f_2308_);
v___x_2310_ = lean_apply_6(v_inst_2300_, v___f_2307_, lean_box(0), lean_box(0), v_it_2302_, v___x_2306_, v___f_2309_);
return v___x_2310_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_count(lean_object* v_00_u03b1_2311_, lean_object* v_m_2312_, lean_object* v_00_u03b2_2313_, lean_object* v_inst_2314_, lean_object* v_inst_2315_, lean_object* v_inst_2316_, lean_object* v_it_2317_){
_start:
{
lean_object* v_toApplicative_2318_; lean_object* v_toBind_2319_; lean_object* v_toPure_2320_; lean_object* v___x_2321_; lean_object* v___f_2322_; lean_object* v___f_2323_; lean_object* v___f_2324_; lean_object* v___x_2325_; 
v_toApplicative_2318_ = lean_ctor_get(v_inst_2316_, 0);
lean_inc_ref(v_toApplicative_2318_);
v_toBind_2319_ = lean_ctor_get(v_inst_2316_, 1);
lean_inc_n(v_toBind_2319_, 2);
lean_dec_ref(v_inst_2316_);
v_toPure_2320_ = lean_ctor_get(v_toApplicative_2318_, 1);
lean_inc_n(v_toPure_2320_, 2);
lean_dec_ref(v_toApplicative_2318_);
v___x_2321_ = lean_unsigned_to_nat(0u);
v___f_2322_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2322_, 0, v_toBind_2319_);
v___f_2323_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2323_, 0, v_toPure_2320_);
v___f_2324_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2324_, 0, v_toPure_2320_);
lean_closure_set(v___f_2324_, 1, v_toBind_2319_);
lean_closure_set(v___f_2324_, 2, v___f_2323_);
v___x_2325_ = lean_apply_6(v_inst_2315_, v___f_2322_, lean_box(0), lean_box(0), v_it_2317_, v___x_2321_, v___f_2324_);
return v___x_2325_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_count___boxed(lean_object* v_00_u03b1_2326_, lean_object* v_m_2327_, lean_object* v_00_u03b2_2328_, lean_object* v_inst_2329_, lean_object* v_inst_2330_, lean_object* v_inst_2331_, lean_object* v_it_2332_){
_start:
{
lean_object* v_res_2333_; 
v_res_2333_ = l_Std_IterM_Partial_count(v_00_u03b1_2326_, v_m_2327_, v_00_u03b2_2328_, v_inst_2329_, v_inst_2330_, v_inst_2331_, v_it_2332_);
lean_dec(v_inst_2329_);
return v_res_2333_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_size___redArg(lean_object* v_inst_2334_, lean_object* v_inst_2335_, lean_object* v_it_2336_){
_start:
{
lean_object* v_toApplicative_2337_; lean_object* v_toBind_2338_; lean_object* v_toPure_2339_; lean_object* v___x_2340_; lean_object* v___f_2341_; lean_object* v___f_2342_; lean_object* v___f_2343_; lean_object* v___x_2344_; 
v_toApplicative_2337_ = lean_ctor_get(v_inst_2335_, 0);
lean_inc_ref(v_toApplicative_2337_);
v_toBind_2338_ = lean_ctor_get(v_inst_2335_, 1);
lean_inc_n(v_toBind_2338_, 2);
lean_dec_ref(v_inst_2335_);
v_toPure_2339_ = lean_ctor_get(v_toApplicative_2337_, 1);
lean_inc_n(v_toPure_2339_, 2);
lean_dec_ref(v_toApplicative_2337_);
v___x_2340_ = lean_unsigned_to_nat(0u);
v___f_2341_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2341_, 0, v_toBind_2338_);
v___f_2342_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2342_, 0, v_toPure_2339_);
v___f_2343_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2343_, 0, v_toPure_2339_);
lean_closure_set(v___f_2343_, 1, v_toBind_2338_);
lean_closure_set(v___f_2343_, 2, v___f_2342_);
v___x_2344_ = lean_apply_6(v_inst_2334_, v___f_2341_, lean_box(0), lean_box(0), v_it_2336_, v___x_2340_, v___f_2343_);
return v___x_2344_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_size(lean_object* v_00_u03b1_2345_, lean_object* v_m_2346_, lean_object* v_00_u03b2_2347_, lean_object* v_inst_2348_, lean_object* v_inst_2349_, lean_object* v_inst_2350_, lean_object* v_it_2351_){
_start:
{
lean_object* v_toApplicative_2352_; lean_object* v_toBind_2353_; lean_object* v_toPure_2354_; lean_object* v___x_2355_; lean_object* v___f_2356_; lean_object* v___f_2357_; lean_object* v___f_2358_; lean_object* v___x_2359_; 
v_toApplicative_2352_ = lean_ctor_get(v_inst_2350_, 0);
lean_inc_ref(v_toApplicative_2352_);
v_toBind_2353_ = lean_ctor_get(v_inst_2350_, 1);
lean_inc_n(v_toBind_2353_, 2);
lean_dec_ref(v_inst_2350_);
v_toPure_2354_ = lean_ctor_get(v_toApplicative_2352_, 1);
lean_inc_n(v_toPure_2354_, 2);
lean_dec_ref(v_toApplicative_2352_);
v___x_2355_ = lean_unsigned_to_nat(0u);
v___f_2356_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2356_, 0, v_toBind_2353_);
v___f_2357_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2357_, 0, v_toPure_2354_);
v___f_2358_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2358_, 0, v_toPure_2354_);
lean_closure_set(v___f_2358_, 1, v_toBind_2353_);
lean_closure_set(v___f_2358_, 2, v___f_2357_);
v___x_2359_ = lean_apply_6(v_inst_2349_, v___f_2356_, lean_box(0), lean_box(0), v_it_2351_, v___x_2355_, v___f_2358_);
return v___x_2359_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_size___boxed(lean_object* v_00_u03b1_2360_, lean_object* v_m_2361_, lean_object* v_00_u03b2_2362_, lean_object* v_inst_2363_, lean_object* v_inst_2364_, lean_object* v_inst_2365_, lean_object* v_it_2366_){
_start:
{
lean_object* v_res_2367_; 
v_res_2367_ = l_Std_IterM_Partial_size(v_00_u03b1_2360_, v_m_2361_, v_00_u03b2_2362_, v_inst_2363_, v_inst_2364_, v_inst_2365_, v_it_2366_);
lean_dec(v_inst_2363_);
return v_res_2367_;
}
}
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Partial(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Internal_LawfulMonadLiftFunction(uint8_t builtin);
lean_object* runtime_initialize_Init_WFExtrinsicFix(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Total(uint8_t builtin);
lean_object* runtime_initialize_Init_PropLemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Loop(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Partial(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Internal_LawfulMonadLiftFunction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFExtrinsicFix(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Total(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_PropLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Iterators_Consumers_Monadic_Loop(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Iterators_Consumers_Monadic_Partial(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Internal_LawfulMonadLiftFunction(uint8_t builtin);
lean_object* initialize_Init_WFExtrinsicFix(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Monadic_Total(uint8_t builtin);
lean_object* initialize_Init_PropLemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Iterators_Consumers_Monadic_Loop(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Iterators_Consumers_Monadic_Partial(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Internal_LawfulMonadLiftFunction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WFExtrinsicFix(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Monadic_Total(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_PropLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Iterators_Consumers_Monadic_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Iterators_Consumers_Monadic_Loop(builtin);
}
#ifdef __cplusplus
}
#endif
