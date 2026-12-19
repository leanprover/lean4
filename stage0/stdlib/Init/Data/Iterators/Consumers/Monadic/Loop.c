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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_____do__lift_24_) == 0)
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
default: 
{
lean_object* v___x_42_; 
lean_dec(v_toBind_33_);
lean_dec(v_f_31_);
lean_dec(v_recur_30_);
v___x_42_ = lean_apply_2(v_toPure_29_, lean_box(0), v_acc_32_);
return v___x_42_;
}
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
default: 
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
if (lean_obj_tag(v_____do__lift_119_) == 0)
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter___redArg(lean_object* v_x_140_, lean_object* v_h__1_141_, lean_object* v_h__2_142_, lean_object* v_h__3_143_){
_start:
{
switch(lean_obj_tag(v_x_140_))
{
case 0:
{
lean_object* v_it_144_; lean_object* v_out_145_; lean_object* v___x_146_; 
lean_dec(v_h__3_143_);
lean_dec(v_h__2_142_);
v_it_144_ = lean_ctor_get(v_x_140_, 0);
lean_inc(v_it_144_);
v_out_145_ = lean_ctor_get(v_x_140_, 1);
lean_inc(v_out_145_);
lean_dec_ref_known(v_x_140_, 2);
v___x_146_ = lean_apply_3(v_h__1_141_, v_it_144_, v_out_145_, lean_box(0));
return v___x_146_;
}
case 1:
{
lean_object* v_it_147_; lean_object* v___x_148_; 
lean_dec(v_h__3_143_);
lean_dec(v_h__1_141_);
v_it_147_ = lean_ctor_get(v_x_140_, 0);
lean_inc(v_it_147_);
lean_dec_ref_known(v_x_140_, 1);
v___x_148_ = lean_apply_2(v_h__2_142_, v_it_147_, lean_box(0));
return v___x_148_;
}
default: 
{
lean_object* v___x_149_; 
lean_dec(v_h__2_142_);
lean_dec(v_h__1_141_);
v___x_149_ = lean_apply_1(v_h__3_143_, lean_box(0));
return v___x_149_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter(lean_object* v_m_150_, lean_object* v_00_u03b1_151_, lean_object* v_00_u03b2_152_, lean_object* v_inst_153_, lean_object* v_it_154_, lean_object* v_motive_155_, lean_object* v_x_156_, lean_object* v_h__1_157_, lean_object* v_h__2_158_, lean_object* v_h__3_159_){
_start:
{
switch(lean_obj_tag(v_x_156_))
{
case 0:
{
lean_object* v_it_160_; lean_object* v_out_161_; lean_object* v___x_162_; 
lean_dec(v_h__3_159_);
lean_dec(v_h__2_158_);
v_it_160_ = lean_ctor_get(v_x_156_, 0);
lean_inc(v_it_160_);
v_out_161_ = lean_ctor_get(v_x_156_, 1);
lean_inc(v_out_161_);
lean_dec_ref_known(v_x_156_, 2);
v___x_162_ = lean_apply_3(v_h__1_157_, v_it_160_, v_out_161_, lean_box(0));
return v___x_162_;
}
case 1:
{
lean_object* v_it_163_; lean_object* v___x_164_; 
lean_dec(v_h__3_159_);
lean_dec(v_h__1_157_);
v_it_163_ = lean_ctor_get(v_x_156_, 0);
lean_inc(v_it_163_);
lean_dec_ref_known(v_x_156_, 1);
v___x_164_ = lean_apply_2(v_h__2_158_, v_it_163_, lean_box(0));
return v___x_164_;
}
default: 
{
lean_object* v___x_165_; 
lean_dec(v_h__2_158_);
lean_dec(v_h__1_157_);
v___x_165_ = lean_apply_1(v_h__3_159_, lean_box(0));
return v___x_165_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter___boxed(lean_object* v_m_166_, lean_object* v_00_u03b1_167_, lean_object* v_00_u03b2_168_, lean_object* v_inst_169_, lean_object* v_it_170_, lean_object* v_motive_171_, lean_object* v_x_172_, lean_object* v_h__1_173_, lean_object* v_h__2_174_, lean_object* v_h__3_175_){
_start:
{
lean_object* v_res_176_; 
v_res_176_ = l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__3_splitter(v_m_166_, v_00_u03b1_167_, v_00_u03b2_168_, v_inst_169_, v_it_170_, v_motive_171_, v_x_172_, v_h__1_173_, v_h__2_174_, v_h__3_175_);
lean_dec(v_it_170_);
lean_dec(v_inst_169_);
return v_res_176_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter___redArg(lean_object* v_____do__lift_177_, lean_object* v_h__1_178_, lean_object* v_h__2_179_){
_start:
{
if (lean_obj_tag(v_____do__lift_177_) == 0)
{
lean_object* v_a_180_; lean_object* v___x_181_; 
lean_dec(v_h__1_178_);
v_a_180_ = lean_ctor_get(v_____do__lift_177_, 0);
lean_inc(v_a_180_);
lean_dec_ref_known(v_____do__lift_177_, 1);
v___x_181_ = lean_apply_2(v_h__2_179_, v_a_180_, lean_box(0));
return v___x_181_;
}
else
{
lean_object* v_a_182_; lean_object* v___x_183_; 
lean_dec(v_h__2_179_);
v_a_182_ = lean_ctor_get(v_____do__lift_177_, 0);
lean_inc(v_a_182_);
lean_dec_ref_known(v_____do__lift_177_, 1);
v___x_183_ = lean_apply_2(v_h__1_178_, v_a_182_, lean_box(0));
return v___x_183_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter(lean_object* v_00_u03b2_184_, lean_object* v_00_u03b3_185_, lean_object* v_PlausibleForInStep_186_, lean_object* v_acc_187_, lean_object* v_out_188_, lean_object* v_motive_189_, lean_object* v_____do__lift_190_, lean_object* v_h__1_191_, lean_object* v_h__2_192_){
_start:
{
if (lean_obj_tag(v_____do__lift_190_) == 0)
{
lean_object* v_a_193_; lean_object* v___x_194_; 
lean_dec(v_h__1_191_);
v_a_193_ = lean_ctor_get(v_____do__lift_190_, 0);
lean_inc(v_a_193_);
lean_dec_ref_known(v_____do__lift_190_, 1);
v___x_194_ = lean_apply_2(v_h__2_192_, v_a_193_, lean_box(0));
return v___x_194_;
}
else
{
lean_object* v_a_195_; lean_object* v___x_196_; 
lean_dec(v_h__2_192_);
v_a_195_ = lean_ctor_get(v_____do__lift_190_, 0);
lean_inc(v_a_195_);
lean_dec_ref_known(v_____do__lift_190_, 1);
v___x_196_ = lean_apply_2(v_h__1_191_, v_a_195_, lean_box(0));
return v___x_196_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter___boxed(lean_object* v_00_u03b2_197_, lean_object* v_00_u03b3_198_, lean_object* v_PlausibleForInStep_199_, lean_object* v_acc_200_, lean_object* v_out_201_, lean_object* v_motive_202_, lean_object* v_____do__lift_203_, lean_object* v_h__1_204_, lean_object* v_h__2_205_){
_start:
{
lean_object* v_res_206_; 
v_res_206_ = l___private_Init_Data_Iterators_Consumers_Monadic_Loop_0__Std_IterM_DefaultConsumers_forIn_x27_match__1_splitter(v_00_u03b2_197_, v_00_u03b3_198_, v_PlausibleForInStep_199_, v_acc_200_, v_out_201_, v_motive_202_, v_____do__lift_203_, v_h__1_204_, v_h__2_205_);
lean_dec(v_out_201_);
lean_dec(v_acc_200_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wf___redArg(lean_object* v_inst_207_, lean_object* v_inst_208_, lean_object* v_lift_209_, lean_object* v_it_210_, lean_object* v_init_211_, lean_object* v_f_212_){
_start:
{
lean_object* v___x_213_; 
v___x_213_ = l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg(v_inst_207_, v_inst_208_, v_lift_209_, v_it_210_, v_init_211_, v_f_212_);
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_DefaultConsumers_forIn_x27_wf(lean_object* v_m_214_, lean_object* v_00_u03b1_215_, lean_object* v_00_u03b2_216_, lean_object* v_inst_217_, lean_object* v_n_218_, lean_object* v_inst_219_, lean_object* v_lift_220_, lean_object* v_00_u03b3_221_, lean_object* v_PlausibleForInStep_222_, lean_object* v_wf_223_, lean_object* v_it_224_, lean_object* v_init_225_, lean_object* v_P_226_, lean_object* v_hP_227_, lean_object* v_f_228_){
_start:
{
lean_object* v___x_229_; 
v___x_229_ = l_Std_IterM_DefaultConsumers_forIn_x27_wellFounded___redArg(v_inst_217_, v_inst_219_, v_lift_220_, v_it_224_, v_init_225_, v_f_228_);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation___redArg___lam__1(lean_object* v_toPure_230_, lean_object* v_recur_231_, lean_object* v___y_232_, lean_object* v_acc_233_, lean_object* v_toBind_234_, lean_object* v_s_235_){
_start:
{
switch(lean_obj_tag(v_s_235_))
{
case 0:
{
lean_object* v_it_236_; lean_object* v_out_237_; lean_object* v___f_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
v_it_236_ = lean_ctor_get(v_s_235_, 0);
lean_inc(v_it_236_);
v_out_237_ = lean_ctor_get(v_s_235_, 1);
lean_inc(v_out_237_);
lean_dec_ref_known(v_s_235_, 2);
v___f_238_ = lean_alloc_closure((void*)(l_Std_IterM_DefaultConsumers_forIn_x27___redArg___lam__0), 4, 3);
lean_closure_set(v___f_238_, 0, v_toPure_230_);
lean_closure_set(v___f_238_, 1, v_recur_231_);
lean_closure_set(v___f_238_, 2, v_it_236_);
v___x_239_ = lean_apply_3(v___y_232_, v_out_237_, lean_box(0), v_acc_233_);
v___x_240_ = lean_apply_4(v_toBind_234_, lean_box(0), lean_box(0), v___x_239_, v___f_238_);
return v___x_240_;
}
case 1:
{
lean_object* v_it_241_; lean_object* v___x_242_; 
lean_dec(v_toBind_234_);
lean_dec(v___y_232_);
lean_dec(v_toPure_230_);
v_it_241_ = lean_ctor_get(v_s_235_, 0);
lean_inc(v_it_241_);
lean_dec_ref_known(v_s_235_, 1);
v___x_242_ = lean_apply_4(v_recur_231_, v_it_241_, v_acc_233_, lean_box(0), lean_box(0));
return v___x_242_;
}
default: 
{
lean_object* v___x_243_; 
lean_dec(v_toBind_234_);
lean_dec(v___y_232_);
lean_dec(v_recur_231_);
v___x_243_ = lean_apply_2(v_toPure_230_, lean_box(0), v_acc_233_);
return v___x_243_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation___redArg___lam__0(lean_object* v_toPure_244_, lean_object* v___y_245_, lean_object* v_toBind_246_, lean_object* v_inst_247_, lean_object* v_lift_248_, lean_object* v_it_249_, lean_object* v_acc_250_, lean_object* v_hP_251_, lean_object* v_recur_252_){
_start:
{
lean_object* v___f_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v___f_253_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_defaultImplementation___redArg___lam__1), 6, 5);
lean_closure_set(v___f_253_, 0, v_toPure_244_);
lean_closure_set(v___f_253_, 1, v_recur_252_);
lean_closure_set(v___f_253_, 2, v___y_245_);
lean_closure_set(v___f_253_, 3, v_acc_250_);
lean_closure_set(v___f_253_, 4, v_toBind_246_);
v___x_254_ = lean_apply_1(v_inst_247_, v_it_249_);
v___x_255_ = lean_apply_4(v_lift_248_, lean_box(0), lean_box(0), v___f_253_, v___x_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation___redArg___lam__2(lean_object* v_inst_256_, lean_object* v_inst_257_, lean_object* v_lift_258_, lean_object* v_00_u03b3_259_, lean_object* v_Pl_260_, lean_object* v_it_261_, lean_object* v_init_262_, lean_object* v___y_263_){
_start:
{
lean_object* v_toApplicative_264_; lean_object* v_toBind_265_; lean_object* v_toPure_266_; lean_object* v___f_267_; lean_object* v___x_268_; 
v_toApplicative_264_ = lean_ctor_get(v_inst_256_, 0);
lean_inc_ref(v_toApplicative_264_);
v_toBind_265_ = lean_ctor_get(v_inst_256_, 1);
lean_inc(v_toBind_265_);
lean_dec_ref(v_inst_256_);
v_toPure_266_ = lean_ctor_get(v_toApplicative_264_, 1);
lean_inc(v_toPure_266_);
lean_dec_ref(v_toApplicative_264_);
v___f_267_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_defaultImplementation___redArg___lam__0), 9, 5);
lean_closure_set(v___f_267_, 0, v_toPure_266_);
lean_closure_set(v___f_267_, 1, v___y_263_);
lean_closure_set(v___f_267_, 2, v_toBind_265_);
lean_closure_set(v___f_267_, 3, v_inst_257_);
lean_closure_set(v___f_267_, 4, v_lift_258_);
v___x_268_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_267_, v_it_261_, v_init_262_, lean_box(0));
return v___x_268_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation___redArg(lean_object* v_inst_269_, lean_object* v_inst_270_){
_start:
{
lean_object* v___f_271_; 
v___f_271_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_defaultImplementation___redArg___lam__2), 8, 2);
lean_closure_set(v___f_271_, 0, v_inst_269_);
lean_closure_set(v___f_271_, 1, v_inst_270_);
return v___f_271_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_defaultImplementation(lean_object* v_00_u03b2_272_, lean_object* v_00_u03b1_273_, lean_object* v_m_274_, lean_object* v_n_275_, lean_object* v_inst_276_, lean_object* v_inst_277_){
_start:
{
lean_object* v___f_278_; 
v___f_278_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_defaultImplementation___redArg___lam__2), 8, 2);
lean_closure_set(v___f_278_, 0, v_inst_276_);
lean_closure_set(v___f_278_, 1, v_inst_277_);
return v___f_278_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0(lean_object* v_toPure_279_, lean_object* v_____do__lift_280_){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = lean_apply_2(v_toPure_279_, lean_box(0), v_____do__lift_280_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__1(lean_object* v_f_282_, lean_object* v_toBind_283_, lean_object* v___f_284_, lean_object* v_x1_285_, lean_object* v_x2_286_, lean_object* v_x3_287_){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = lean_apply_3(v_f_282_, v_x1_285_, lean_box(0), v_x3_287_);
v___x_289_ = lean_apply_4(v_toBind_283_, lean_box(0), lean_box(0), v___x_288_, v___f_284_);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__2(lean_object* v_toBind_290_, lean_object* v___f_291_, lean_object* v_inst_292_, lean_object* v_lift_293_, lean_object* v_00_u03b3_294_, lean_object* v_it_295_, lean_object* v_init_296_, lean_object* v_f_297_){
_start:
{
lean_object* v___f_298_; lean_object* v___x_299_; 
v___f_298_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__1), 6, 3);
lean_closure_set(v___f_298_, 0, v_f_297_);
lean_closure_set(v___f_298_, 1, v_toBind_290_);
lean_closure_set(v___f_298_, 2, v___f_291_);
v___x_299_ = lean_apply_6(v_inst_292_, v_lift_293_, lean_box(0), lean_box(0), v_it_295_, v_init_296_, v___f_298_);
return v___x_299_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___redArg(lean_object* v_inst_300_, lean_object* v_inst_301_, lean_object* v_lift_302_){
_start:
{
lean_object* v_toApplicative_303_; lean_object* v_toBind_304_; lean_object* v_toPure_305_; lean_object* v___f_306_; lean_object* v___f_307_; 
v_toApplicative_303_ = lean_ctor_get(v_inst_301_, 0);
lean_inc_ref(v_toApplicative_303_);
v_toBind_304_ = lean_ctor_get(v_inst_301_, 1);
lean_inc(v_toBind_304_);
lean_dec_ref(v_inst_301_);
v_toPure_305_ = lean_ctor_get(v_toApplicative_303_, 1);
lean_inc(v_toPure_305_);
lean_dec_ref(v_toApplicative_303_);
v___f_306_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_306_, 0, v_toPure_305_);
v___f_307_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__2), 8, 4);
lean_closure_set(v___f_307_, 0, v_toBind_304_);
lean_closure_set(v___f_307_, 1, v___f_306_);
lean_closure_set(v___f_307_, 2, v_inst_300_);
lean_closure_set(v___f_307_, 3, v_lift_302_);
return v___f_307_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27(lean_object* v_m_308_, lean_object* v_n_309_, lean_object* v_00_u03b1_310_, lean_object* v_00_u03b2_311_, lean_object* v_inst_312_, lean_object* v_inst_313_, lean_object* v_inst_314_, lean_object* v_lift_315_){
_start:
{
lean_object* v_toApplicative_316_; lean_object* v_toBind_317_; lean_object* v_toPure_318_; lean_object* v___f_319_; lean_object* v___f_320_; 
v_toApplicative_316_ = lean_ctor_get(v_inst_314_, 0);
lean_inc_ref(v_toApplicative_316_);
v_toBind_317_ = lean_ctor_get(v_inst_314_, 1);
lean_inc(v_toBind_317_);
lean_dec_ref(v_inst_314_);
v_toPure_318_ = lean_ctor_get(v_toApplicative_316_, 1);
lean_inc(v_toPure_318_);
lean_dec_ref(v_toApplicative_316_);
v___f_319_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_319_, 0, v_toPure_318_);
v___f_320_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__2), 8, 4);
lean_closure_set(v___f_320_, 0, v_toBind_317_);
lean_closure_set(v___f_320_, 1, v___f_319_);
lean_closure_set(v___f_320_, 2, v_inst_313_);
lean_closure_set(v___f_320_, 3, v_lift_315_);
return v___f_320_;
}
}
LEAN_EXPORT lean_object* l_Std_IteratorLoop_finiteForIn_x27___boxed(lean_object* v_m_321_, lean_object* v_n_322_, lean_object* v_00_u03b1_323_, lean_object* v_00_u03b2_324_, lean_object* v_inst_325_, lean_object* v_inst_326_, lean_object* v_inst_327_, lean_object* v_lift_328_){
_start:
{
lean_object* v_res_329_; 
v_res_329_ = l_Std_IteratorLoop_finiteForIn_x27(v_m_321_, v_n_322_, v_00_u03b1_323_, v_00_u03b2_324_, v_inst_325_, v_inst_326_, v_inst_327_, v_lift_328_);
lean_dec(v_inst_325_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27___redArg___lam__0(lean_object* v_inst_330_, lean_object* v_toBind_331_, lean_object* v_x_332_, lean_object* v_x_333_, lean_object* v_f_334_, lean_object* v_x_335_){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; 
v___x_336_ = lean_apply_2(v_inst_330_, lean_box(0), v_x_335_);
v___x_337_ = lean_apply_4(v_toBind_331_, lean_box(0), lean_box(0), v___x_336_, v_f_334_);
return v___x_337_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27___redArg___lam__3(lean_object* v_toBind_338_, lean_object* v___f_339_, lean_object* v_inst_340_, lean_object* v___f_341_, lean_object* v_00_u03b3_342_, lean_object* v_it_343_, lean_object* v_init_344_, lean_object* v_f_345_){
_start:
{
lean_object* v___f_346_; lean_object* v___x_347_; 
v___f_346_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__1), 6, 3);
lean_closure_set(v___f_346_, 0, v_f_345_);
lean_closure_set(v___f_346_, 1, v_toBind_338_);
lean_closure_set(v___f_346_, 2, v___f_339_);
v___x_347_ = lean_apply_6(v_inst_340_, v___f_341_, lean_box(0), lean_box(0), v_it_343_, v_init_344_, v___f_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27___redArg(lean_object* v_inst_348_, lean_object* v_inst_349_, lean_object* v_inst_350_){
_start:
{
lean_object* v_toApplicative_351_; lean_object* v_toBind_352_; lean_object* v_toPure_353_; lean_object* v___f_354_; lean_object* v___f_355_; lean_object* v___f_356_; 
v_toApplicative_351_ = lean_ctor_get(v_inst_349_, 0);
lean_inc_ref(v_toApplicative_351_);
v_toBind_352_ = lean_ctor_get(v_inst_349_, 1);
lean_inc_n(v_toBind_352_, 2);
lean_dec_ref(v_inst_349_);
v_toPure_353_ = lean_ctor_get(v_toApplicative_351_, 1);
lean_inc(v_toPure_353_);
lean_dec_ref(v_toApplicative_351_);
v___f_354_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_354_, 0, v_inst_350_);
lean_closure_set(v___f_354_, 1, v_toBind_352_);
v___f_355_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_355_, 0, v_toPure_353_);
v___f_356_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_356_, 0, v_toBind_352_);
lean_closure_set(v___f_356_, 1, v___f_355_);
lean_closure_set(v___f_356_, 2, v_inst_348_);
lean_closure_set(v___f_356_, 3, v___f_354_);
return v___f_356_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27(lean_object* v_m_357_, lean_object* v_n_358_, lean_object* v_00_u03b1_359_, lean_object* v_00_u03b2_360_, lean_object* v_inst_361_, lean_object* v_inst_362_, lean_object* v_inst_363_, lean_object* v_inst_364_){
_start:
{
lean_object* v_toApplicative_365_; lean_object* v_toBind_366_; lean_object* v_toPure_367_; lean_object* v___f_368_; lean_object* v___f_369_; lean_object* v___f_370_; 
v_toApplicative_365_ = lean_ctor_get(v_inst_363_, 0);
lean_inc_ref(v_toApplicative_365_);
v_toBind_366_ = lean_ctor_get(v_inst_363_, 1);
lean_inc_n(v_toBind_366_, 2);
lean_dec_ref(v_inst_363_);
v_toPure_367_ = lean_ctor_get(v_toApplicative_365_, 1);
lean_inc(v_toPure_367_);
lean_dec_ref(v_toApplicative_365_);
v___f_368_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_368_, 0, v_inst_364_);
lean_closure_set(v___f_368_, 1, v_toBind_366_);
v___f_369_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_369_, 0, v_toPure_367_);
v___f_370_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_370_, 0, v_toBind_366_);
lean_closure_set(v___f_370_, 1, v___f_369_);
lean_closure_set(v___f_370_, 2, v_inst_362_);
lean_closure_set(v___f_370_, 3, v___f_368_);
return v___f_370_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForIn_x27___boxed(lean_object* v_m_371_, lean_object* v_n_372_, lean_object* v_00_u03b1_373_, lean_object* v_00_u03b2_374_, lean_object* v_inst_375_, lean_object* v_inst_376_, lean_object* v_inst_377_, lean_object* v_inst_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l_Std_IterM_instForIn_x27(v_m_371_, v_n_372_, v_00_u03b1_373_, v_00_u03b2_374_, v_inst_375_, v_inst_376_, v_inst_377_, v_inst_378_);
lean_dec(v_inst_375_);
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForInOfIteratorLoop___redArg(lean_object* v_inst_380_, lean_object* v_inst_381_, lean_object* v_inst_382_){
_start:
{
lean_object* v_toApplicative_383_; lean_object* v_toBind_384_; lean_object* v_toPure_385_; lean_object* v___f_386_; lean_object* v___f_387_; lean_object* v___f_388_; lean_object* v___f_389_; 
v_toApplicative_383_ = lean_ctor_get(v_inst_382_, 0);
lean_inc_ref(v_toApplicative_383_);
v_toBind_384_ = lean_ctor_get(v_inst_382_, 1);
lean_inc_n(v_toBind_384_, 2);
lean_dec_ref(v_inst_382_);
v_toPure_385_ = lean_ctor_get(v_toApplicative_383_, 1);
lean_inc(v_toPure_385_);
lean_dec_ref(v_toApplicative_383_);
v___f_386_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_386_, 0, v_inst_381_);
lean_closure_set(v___f_386_, 1, v_toBind_384_);
v___f_387_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_387_, 0, v_toPure_385_);
v___f_388_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_388_, 0, v_toBind_384_);
lean_closure_set(v___f_388_, 1, v___f_387_);
lean_closure_set(v___f_388_, 2, v_inst_380_);
lean_closure_set(v___f_388_, 3, v___f_386_);
v___f_389_ = lean_alloc_closure((void*)(l_instForInOfForIn_x27___redArg___lam__1), 5, 1);
lean_closure_set(v___f_389_, 0, v___f_388_);
return v___f_389_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForInOfIteratorLoop(lean_object* v_m_390_, lean_object* v_n_391_, lean_object* v_00_u03b1_392_, lean_object* v_00_u03b2_393_, lean_object* v_inst_394_, lean_object* v_inst_395_, lean_object* v_inst_396_, lean_object* v_inst_397_){
_start:
{
lean_object* v___x_398_; 
v___x_398_ = l_Std_IterM_instForInOfIteratorLoop___redArg(v_inst_395_, v_inst_396_, v_inst_397_);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForInOfIteratorLoop___boxed(lean_object* v_m_399_, lean_object* v_n_400_, lean_object* v_00_u03b1_401_, lean_object* v_00_u03b2_402_, lean_object* v_inst_403_, lean_object* v_inst_404_, lean_object* v_inst_405_, lean_object* v_inst_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l_Std_IterM_instForInOfIteratorLoop(v_m_399_, v_n_400_, v_00_u03b1_401_, v_00_u03b2_402_, v_inst_403_, v_inst_404_, v_inst_405_, v_inst_406_);
lean_dec(v_inst_403_);
return v_res_407_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForIn_x27___redArg___lam__3(lean_object* v_toBind_408_, lean_object* v___f_409_, lean_object* v_inst_410_, lean_object* v___f_411_, lean_object* v_00_u03b2_412_, lean_object* v_it_413_, lean_object* v_init_414_, lean_object* v_f_415_){
_start:
{
lean_object* v___f_416_; lean_object* v___x_417_; 
v___f_416_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__1), 6, 3);
lean_closure_set(v___f_416_, 0, v_f_415_);
lean_closure_set(v___f_416_, 1, v_toBind_408_);
lean_closure_set(v___f_416_, 2, v___f_409_);
v___x_417_ = lean_apply_6(v_inst_410_, v___f_411_, lean_box(0), lean_box(0), v_it_413_, v_init_414_, v___f_416_);
return v___x_417_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForIn_x27___redArg(lean_object* v_inst_418_, lean_object* v_inst_419_, lean_object* v_inst_420_){
_start:
{
lean_object* v_toApplicative_421_; lean_object* v_toBind_422_; lean_object* v_toPure_423_; lean_object* v___f_424_; lean_object* v___f_425_; lean_object* v___f_426_; 
v_toApplicative_421_ = lean_ctor_get(v_inst_420_, 0);
lean_inc_ref(v_toApplicative_421_);
v_toBind_422_ = lean_ctor_get(v_inst_420_, 1);
lean_inc_n(v_toBind_422_, 2);
lean_dec_ref(v_inst_420_);
v_toPure_423_ = lean_ctor_get(v_toApplicative_421_, 1);
lean_inc(v_toPure_423_);
lean_dec_ref(v_toApplicative_421_);
v___f_424_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_424_, 0, v_inst_419_);
lean_closure_set(v___f_424_, 1, v_toBind_422_);
v___f_425_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_425_, 0, v_toPure_423_);
v___f_426_ = lean_alloc_closure((void*)(l_Std_IterM_Partial_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_426_, 0, v_toBind_422_);
lean_closure_set(v___f_426_, 1, v___f_425_);
lean_closure_set(v___f_426_, 2, v_inst_418_);
lean_closure_set(v___f_426_, 3, v___f_424_);
return v___f_426_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForIn_x27(lean_object* v_m_427_, lean_object* v_n_428_, lean_object* v_00_u03b1_429_, lean_object* v_00_u03b2_430_, lean_object* v_inst_431_, lean_object* v_inst_432_, lean_object* v_inst_433_, lean_object* v_inst_434_){
_start:
{
lean_object* v_toApplicative_435_; lean_object* v_toBind_436_; lean_object* v_toPure_437_; lean_object* v___f_438_; lean_object* v___f_439_; lean_object* v___f_440_; 
v_toApplicative_435_ = lean_ctor_get(v_inst_434_, 0);
lean_inc_ref(v_toApplicative_435_);
v_toBind_436_ = lean_ctor_get(v_inst_434_, 1);
lean_inc_n(v_toBind_436_, 2);
lean_dec_ref(v_inst_434_);
v_toPure_437_ = lean_ctor_get(v_toApplicative_435_, 1);
lean_inc(v_toPure_437_);
lean_dec_ref(v_toApplicative_435_);
v___f_438_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_438_, 0, v_inst_433_);
lean_closure_set(v___f_438_, 1, v_toBind_436_);
v___f_439_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_439_, 0, v_toPure_437_);
v___f_440_ = lean_alloc_closure((void*)(l_Std_IterM_Partial_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_440_, 0, v_toBind_436_);
lean_closure_set(v___f_440_, 1, v___f_439_);
lean_closure_set(v___f_440_, 2, v_inst_432_);
lean_closure_set(v___f_440_, 3, v___f_438_);
return v___f_440_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForIn_x27___boxed(lean_object* v_m_441_, lean_object* v_n_442_, lean_object* v_00_u03b1_443_, lean_object* v_00_u03b2_444_, lean_object* v_inst_445_, lean_object* v_inst_446_, lean_object* v_inst_447_, lean_object* v_inst_448_){
_start:
{
lean_object* v_res_449_; 
v_res_449_ = l_Std_IterM_Partial_instForIn_x27(v_m_441_, v_n_442_, v_00_u03b1_443_, v_00_u03b2_444_, v_inst_445_, v_inst_446_, v_inst_447_, v_inst_448_);
lean_dec(v_inst_445_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_instForIn_x27___redArg(lean_object* v_inst_450_, lean_object* v_inst_451_, lean_object* v_inst_452_){
_start:
{
lean_object* v_toApplicative_453_; lean_object* v_toBind_454_; lean_object* v_toPure_455_; lean_object* v___f_456_; lean_object* v___f_457_; lean_object* v___f_458_; 
v_toApplicative_453_ = lean_ctor_get(v_inst_452_, 0);
lean_inc_ref(v_toApplicative_453_);
v_toBind_454_ = lean_ctor_get(v_inst_452_, 1);
lean_inc_n(v_toBind_454_, 2);
lean_dec_ref(v_inst_452_);
v_toPure_455_ = lean_ctor_get(v_toApplicative_453_, 1);
lean_inc(v_toPure_455_);
lean_dec_ref(v_toApplicative_453_);
v___f_456_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_456_, 0, v_inst_451_);
lean_closure_set(v___f_456_, 1, v_toBind_454_);
v___f_457_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_457_, 0, v_toPure_455_);
v___f_458_ = lean_alloc_closure((void*)(l_Std_IterM_Partial_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_458_, 0, v_toBind_454_);
lean_closure_set(v___f_458_, 1, v___f_457_);
lean_closure_set(v___f_458_, 2, v_inst_450_);
lean_closure_set(v___f_458_, 3, v___f_456_);
return v___f_458_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_instForIn_x27(lean_object* v_m_459_, lean_object* v_n_460_, lean_object* v_00_u03b1_461_, lean_object* v_00_u03b2_462_, lean_object* v_inst_463_, lean_object* v_inst_464_, lean_object* v_inst_465_, lean_object* v_inst_466_, lean_object* v_inst_467_){
_start:
{
lean_object* v_toApplicative_468_; lean_object* v_toBind_469_; lean_object* v_toPure_470_; lean_object* v___f_471_; lean_object* v___f_472_; lean_object* v___f_473_; 
v_toApplicative_468_ = lean_ctor_get(v_inst_466_, 0);
lean_inc_ref(v_toApplicative_468_);
v_toBind_469_ = lean_ctor_get(v_inst_466_, 1);
lean_inc_n(v_toBind_469_, 2);
lean_dec_ref(v_inst_466_);
v_toPure_470_ = lean_ctor_get(v_toApplicative_468_, 1);
lean_inc(v_toPure_470_);
lean_dec_ref(v_toApplicative_468_);
v___f_471_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_471_, 0, v_inst_465_);
lean_closure_set(v___f_471_, 1, v_toBind_469_);
v___f_472_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_472_, 0, v_toPure_470_);
v___f_473_ = lean_alloc_closure((void*)(l_Std_IterM_Partial_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_473_, 0, v_toBind_469_);
lean_closure_set(v___f_473_, 1, v___f_472_);
lean_closure_set(v___f_473_, 2, v_inst_464_);
lean_closure_set(v___f_473_, 3, v___f_471_);
return v___f_473_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_instForIn_x27___boxed(lean_object* v_m_474_, lean_object* v_n_475_, lean_object* v_00_u03b1_476_, lean_object* v_00_u03b2_477_, lean_object* v_inst_478_, lean_object* v_inst_479_, lean_object* v_inst_480_, lean_object* v_inst_481_, lean_object* v_inst_482_){
_start:
{
lean_object* v_res_483_; 
v_res_483_ = l_Std_IterM_Total_instForIn_x27(v_m_474_, v_n_475_, v_00_u03b1_476_, v_00_u03b2_477_, v_inst_478_, v_inst_479_, v_inst_480_, v_inst_481_, v_inst_482_);
lean_dec(v_inst_478_);
return v_res_483_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForInOfIteratorLoop___redArg(lean_object* v_inst_484_, lean_object* v_inst_485_, lean_object* v_inst_486_){
_start:
{
lean_object* v_toApplicative_487_; lean_object* v_toBind_488_; lean_object* v_toPure_489_; lean_object* v___f_490_; lean_object* v___f_491_; lean_object* v___f_492_; lean_object* v___f_493_; 
v_toApplicative_487_ = lean_ctor_get(v_inst_486_, 0);
lean_inc_ref(v_toApplicative_487_);
v_toBind_488_ = lean_ctor_get(v_inst_486_, 1);
lean_inc_n(v_toBind_488_, 2);
lean_dec_ref(v_inst_486_);
v_toPure_489_ = lean_ctor_get(v_toApplicative_487_, 1);
lean_inc(v_toPure_489_);
lean_dec_ref(v_toApplicative_487_);
v___f_490_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_490_, 0, v_inst_485_);
lean_closure_set(v___f_490_, 1, v_toBind_488_);
v___f_491_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_491_, 0, v_toPure_489_);
v___f_492_ = lean_alloc_closure((void*)(l_Std_IterM_Partial_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_492_, 0, v_toBind_488_);
lean_closure_set(v___f_492_, 1, v___f_491_);
lean_closure_set(v___f_492_, 2, v_inst_484_);
lean_closure_set(v___f_492_, 3, v___f_490_);
v___f_493_ = lean_alloc_closure((void*)(l_instForInOfForIn_x27___redArg___lam__1), 5, 1);
lean_closure_set(v___f_493_, 0, v___f_492_);
return v___f_493_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForInOfIteratorLoop(lean_object* v_m_494_, lean_object* v_n_495_, lean_object* v_00_u03b1_496_, lean_object* v_00_u03b2_497_, lean_object* v_inst_498_, lean_object* v_inst_499_, lean_object* v_inst_500_, lean_object* v_inst_501_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l_Std_IterM_Partial_instForInOfIteratorLoop___redArg(v_inst_499_, v_inst_500_, v_inst_501_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForInOfIteratorLoop___boxed(lean_object* v_m_503_, lean_object* v_n_504_, lean_object* v_00_u03b1_505_, lean_object* v_00_u03b2_506_, lean_object* v_inst_507_, lean_object* v_inst_508_, lean_object* v_inst_509_, lean_object* v_inst_510_){
_start:
{
lean_object* v_res_511_; 
v_res_511_ = l_Std_IterM_Partial_instForInOfIteratorLoop(v_m_503_, v_n_504_, v_00_u03b1_505_, v_00_u03b2_506_, v_inst_507_, v_inst_508_, v_inst_509_, v_inst_510_);
lean_dec(v_inst_507_);
return v_res_511_;
}
}
LEAN_EXPORT lean_object* l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite___redArg(lean_object* v_inst_512_, lean_object* v_inst_513_, lean_object* v_inst_514_){
_start:
{
lean_object* v_toApplicative_515_; lean_object* v_toBind_516_; lean_object* v_toPure_517_; lean_object* v___f_518_; lean_object* v___f_519_; lean_object* v___f_520_; lean_object* v___f_521_; 
v_toApplicative_515_ = lean_ctor_get(v_inst_514_, 0);
lean_inc_ref(v_toApplicative_515_);
v_toBind_516_ = lean_ctor_get(v_inst_514_, 1);
lean_inc_n(v_toBind_516_, 2);
lean_dec_ref(v_inst_514_);
v_toPure_517_ = lean_ctor_get(v_toApplicative_515_, 1);
lean_inc(v_toPure_517_);
lean_dec_ref(v_toApplicative_515_);
v___f_518_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_518_, 0, v_inst_513_);
lean_closure_set(v___f_518_, 1, v_toBind_516_);
v___f_519_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_519_, 0, v_toPure_517_);
v___f_520_ = lean_alloc_closure((void*)(l_Std_IterM_Partial_instForIn_x27___redArg___lam__3), 8, 4);
lean_closure_set(v___f_520_, 0, v_toBind_516_);
lean_closure_set(v___f_520_, 1, v___f_519_);
lean_closure_set(v___f_520_, 2, v_inst_512_);
lean_closure_set(v___f_520_, 3, v___f_518_);
v___f_521_ = lean_alloc_closure((void*)(l_instForInOfForIn_x27___redArg___lam__1), 5, 1);
lean_closure_set(v___f_521_, 0, v___f_520_);
return v___f_521_;
}
}
LEAN_EXPORT lean_object* l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite(lean_object* v_m_522_, lean_object* v_n_523_, lean_object* v_00_u03b1_524_, lean_object* v_00_u03b2_525_, lean_object* v_inst_526_, lean_object* v_inst_527_, lean_object* v_inst_528_, lean_object* v_inst_529_, lean_object* v_inst_530_){
_start:
{
lean_object* v___x_531_; 
v___x_531_ = l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite___redArg(v_inst_527_, v_inst_528_, v_inst_529_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite___boxed(lean_object* v_m_532_, lean_object* v_n_533_, lean_object* v_00_u03b1_534_, lean_object* v_00_u03b2_535_, lean_object* v_inst_536_, lean_object* v_inst_537_, lean_object* v_inst_538_, lean_object* v_inst_539_, lean_object* v_inst_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_Std_instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite(v_m_532_, v_n_533_, v_00_u03b1_534_, v_00_u03b2_535_, v_inst_536_, v_inst_537_, v_inst_538_, v_inst_539_, v_inst_540_);
lean_dec(v_inst_536_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1(lean_object* v_toPure_542_, lean_object* v_____do__lift_543_){
_start:
{
lean_object* v___x_544_; 
v___x_544_ = lean_apply_2(v_toPure_542_, lean_box(0), v_____do__lift_543_);
return v___x_544_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg___lam__0(lean_object* v___x_545_, lean_object* v_toPure_546_, lean_object* v_____r_547_){
_start:
{
lean_object* v___x_548_; lean_object* v___x_549_; 
v___x_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_548_, 0, v___x_545_);
v___x_549_ = lean_apply_2(v_toPure_546_, lean_box(0), v___x_548_);
return v___x_549_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg___lam__2(lean_object* v_f_550_, lean_object* v_toBind_551_, lean_object* v___f_552_, lean_object* v___f_553_, lean_object* v_x1_554_, lean_object* v_x2_555_, lean_object* v_x3_556_){
_start:
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_557_ = lean_apply_1(v_f_550_, v_x1_554_);
lean_inc(v_toBind_551_);
v___x_558_ = lean_apply_4(v_toBind_551_, lean_box(0), lean_box(0), v___x_557_, v___f_552_);
v___x_559_ = lean_apply_4(v_toBind_551_, lean_box(0), lean_box(0), v___x_558_, v___f_553_);
return v___x_559_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg___lam__3(lean_object* v_toPure_560_, lean_object* v_toBind_561_, lean_object* v___f_562_, lean_object* v_inst_563_, lean_object* v___f_564_, lean_object* v_it_565_, lean_object* v_f_566_){
_start:
{
lean_object* v___x_567_; lean_object* v___f_568_; lean_object* v___f_569_; lean_object* v___x_570_; 
v___x_567_ = lean_box(0);
v___f_568_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__0), 3, 2);
lean_closure_set(v___f_568_, 0, v___x_567_);
lean_closure_set(v___f_568_, 1, v_toPure_560_);
v___f_569_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__2), 7, 4);
lean_closure_set(v___f_569_, 0, v_f_566_);
lean_closure_set(v___f_569_, 1, v_toBind_561_);
lean_closure_set(v___f_569_, 2, v___f_568_);
lean_closure_set(v___f_569_, 3, v___f_562_);
v___x_570_ = lean_apply_6(v_inst_563_, v___f_564_, lean_box(0), lean_box(0), v_it_565_, v___x_567_, v___f_569_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___redArg(lean_object* v_inst_571_, lean_object* v_inst_572_, lean_object* v_inst_573_){
_start:
{
lean_object* v_toApplicative_574_; lean_object* v_toBind_575_; lean_object* v_toPure_576_; lean_object* v___f_577_; lean_object* v___f_578_; lean_object* v___f_579_; 
v_toApplicative_574_ = lean_ctor_get(v_inst_572_, 0);
lean_inc_ref(v_toApplicative_574_);
v_toBind_575_ = lean_ctor_get(v_inst_572_, 1);
lean_inc_n(v_toBind_575_, 2);
lean_dec_ref(v_inst_572_);
v_toPure_576_ = lean_ctor_get(v_toApplicative_574_, 1);
lean_inc_n(v_toPure_576_, 2);
lean_dec_ref(v_toApplicative_574_);
v___f_577_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_577_, 0, v_inst_573_);
lean_closure_set(v___f_577_, 1, v_toBind_575_);
v___f_578_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_578_, 0, v_toPure_576_);
v___f_579_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__3), 7, 5);
lean_closure_set(v___f_579_, 0, v_toPure_576_);
lean_closure_set(v___f_579_, 1, v_toBind_575_);
lean_closure_set(v___f_579_, 2, v___f_578_);
lean_closure_set(v___f_579_, 3, v_inst_571_);
lean_closure_set(v___f_579_, 4, v___f_577_);
return v___f_579_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop(lean_object* v_m_580_, lean_object* v_n_581_, lean_object* v_00_u03b1_582_, lean_object* v_00_u03b2_583_, lean_object* v_inst_584_, lean_object* v_inst_585_, lean_object* v_inst_586_, lean_object* v_inst_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l_Std_IterM_instForMOfIteratorLoop___redArg(v_inst_585_, v_inst_586_, v_inst_587_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_instForMOfIteratorLoop___boxed(lean_object* v_m_589_, lean_object* v_n_590_, lean_object* v_00_u03b1_591_, lean_object* v_00_u03b2_592_, lean_object* v_inst_593_, lean_object* v_inst_594_, lean_object* v_inst_595_, lean_object* v_inst_596_){
_start:
{
lean_object* v_res_597_; 
v_res_597_ = l_Std_IterM_instForMOfIteratorLoop(v_m_589_, v_n_590_, v_00_u03b1_591_, v_00_u03b2_592_, v_inst_593_, v_inst_594_, v_inst_595_, v_inst_596_);
lean_dec(v_inst_593_);
return v_res_597_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForMOfItreratorLoop___redArg(lean_object* v_inst_598_, lean_object* v_inst_599_, lean_object* v_inst_600_){
_start:
{
lean_object* v_toApplicative_601_; lean_object* v_toBind_602_; lean_object* v_toPure_603_; lean_object* v___f_604_; lean_object* v___f_605_; lean_object* v___f_606_; 
v_toApplicative_601_ = lean_ctor_get(v_inst_598_, 0);
lean_inc_ref(v_toApplicative_601_);
v_toBind_602_ = lean_ctor_get(v_inst_598_, 1);
lean_inc_n(v_toBind_602_, 2);
lean_dec_ref(v_inst_598_);
v_toPure_603_ = lean_ctor_get(v_toApplicative_601_, 1);
lean_inc_n(v_toPure_603_, 2);
lean_dec_ref(v_toApplicative_601_);
v___f_604_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_604_, 0, v_inst_600_);
lean_closure_set(v___f_604_, 1, v_toBind_602_);
v___f_605_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_605_, 0, v_toPure_603_);
v___f_606_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__3), 7, 5);
lean_closure_set(v___f_606_, 0, v_toPure_603_);
lean_closure_set(v___f_606_, 1, v_toBind_602_);
lean_closure_set(v___f_606_, 2, v___f_605_);
lean_closure_set(v___f_606_, 3, v_inst_599_);
lean_closure_set(v___f_606_, 4, v___f_604_);
return v___f_606_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForMOfItreratorLoop(lean_object* v_m_607_, lean_object* v_n_608_, lean_object* v_00_u03b1_609_, lean_object* v_00_u03b2_610_, lean_object* v_inst_611_, lean_object* v_inst_612_, lean_object* v_inst_613_, lean_object* v_inst_614_){
_start:
{
lean_object* v___x_615_; 
v___x_615_ = l_Std_IterM_Partial_instForMOfItreratorLoop___redArg(v_inst_611_, v_inst_613_, v_inst_614_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_instForMOfItreratorLoop___boxed(lean_object* v_m_616_, lean_object* v_n_617_, lean_object* v_00_u03b1_618_, lean_object* v_00_u03b2_619_, lean_object* v_inst_620_, lean_object* v_inst_621_, lean_object* v_inst_622_, lean_object* v_inst_623_){
_start:
{
lean_object* v_res_624_; 
v_res_624_ = l_Std_IterM_Partial_instForMOfItreratorLoop(v_m_616_, v_n_617_, v_00_u03b1_618_, v_00_u03b2_619_, v_inst_620_, v_inst_621_, v_inst_622_, v_inst_623_);
lean_dec(v_inst_621_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite___redArg(lean_object* v_inst_625_, lean_object* v_inst_626_, lean_object* v_inst_627_){
_start:
{
lean_object* v_toApplicative_628_; lean_object* v_toBind_629_; lean_object* v_toPure_630_; lean_object* v___f_631_; lean_object* v___f_632_; lean_object* v___f_633_; 
v_toApplicative_628_ = lean_ctor_get(v_inst_626_, 0);
lean_inc_ref(v_toApplicative_628_);
v_toBind_629_ = lean_ctor_get(v_inst_626_, 1);
lean_inc_n(v_toBind_629_, 2);
lean_dec_ref(v_inst_626_);
v_toPure_630_ = lean_ctor_get(v_toApplicative_628_, 1);
lean_inc_n(v_toPure_630_, 2);
lean_dec_ref(v_toApplicative_628_);
v___f_631_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_631_, 0, v_inst_627_);
lean_closure_set(v___f_631_, 1, v_toBind_629_);
v___f_632_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_632_, 0, v_toPure_630_);
v___f_633_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__3), 7, 5);
lean_closure_set(v___f_633_, 0, v_toPure_630_);
lean_closure_set(v___f_633_, 1, v_toBind_629_);
lean_closure_set(v___f_633_, 2, v___f_632_);
lean_closure_set(v___f_633_, 3, v_inst_625_);
lean_closure_set(v___f_633_, 4, v___f_631_);
return v___f_633_;
}
}
LEAN_EXPORT lean_object* l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite(lean_object* v_m_634_, lean_object* v_n_635_, lean_object* v_00_u03b1_636_, lean_object* v_00_u03b2_637_, lean_object* v_inst_638_, lean_object* v_inst_639_, lean_object* v_inst_640_, lean_object* v_inst_641_, lean_object* v_inst_642_){
_start:
{
lean_object* v___x_643_; 
v___x_643_ = l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite___redArg(v_inst_639_, v_inst_640_, v_inst_641_);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite___boxed(lean_object* v_m_644_, lean_object* v_n_645_, lean_object* v_00_u03b1_646_, lean_object* v_00_u03b2_647_, lean_object* v_inst_648_, lean_object* v_inst_649_, lean_object* v_inst_650_, lean_object* v_inst_651_, lean_object* v_inst_652_){
_start:
{
lean_object* v_res_653_; 
v_res_653_ = l_Std_instForMTotalOfIteratorLoopOfMonadOfMonadLiftTOfFinite(v_m_644_, v_n_645_, v_00_u03b1_646_, v_00_u03b2_647_, v_inst_648_, v_inst_649_, v_inst_650_, v_inst_651_, v_inst_652_);
lean_dec(v_inst_648_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_foldM___redArg___lam__0(lean_object* v_a_654_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_655_, 0, v_a_654_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_foldM___redArg___lam__3(lean_object* v_toFunctor_656_, lean_object* v_f_657_, lean_object* v___f_658_, lean_object* v_toBind_659_, lean_object* v___f_660_, lean_object* v_x1_661_, lean_object* v_x2_662_, lean_object* v_x3_663_){
_start:
{
lean_object* v_map_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; 
v_map_664_ = lean_ctor_get(v_toFunctor_656_, 0);
lean_inc(v_map_664_);
lean_dec_ref(v_toFunctor_656_);
v___x_665_ = lean_apply_2(v_f_657_, v_x3_663_, v_x1_661_);
v___x_666_ = lean_apply_4(v_map_664_, lean_box(0), lean_box(0), v___f_658_, v___x_665_);
v___x_667_ = lean_apply_4(v_toBind_659_, lean_box(0), lean_box(0), v___x_666_, v___f_660_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_foldM___redArg(lean_object* v_inst_669_, lean_object* v_inst_670_, lean_object* v_inst_671_, lean_object* v_f_672_, lean_object* v_init_673_, lean_object* v_it_674_){
_start:
{
lean_object* v_toApplicative_675_; lean_object* v_toBind_676_; lean_object* v_toFunctor_677_; lean_object* v_toPure_678_; lean_object* v___f_679_; lean_object* v___f_680_; lean_object* v___f_681_; lean_object* v___f_682_; lean_object* v___x_683_; 
v_toApplicative_675_ = lean_ctor_get(v_inst_669_, 0);
lean_inc_ref(v_toApplicative_675_);
v_toBind_676_ = lean_ctor_get(v_inst_669_, 1);
lean_inc_n(v_toBind_676_, 2);
lean_dec_ref(v_inst_669_);
v_toFunctor_677_ = lean_ctor_get(v_toApplicative_675_, 0);
lean_inc_ref(v_toFunctor_677_);
v_toPure_678_ = lean_ctor_get(v_toApplicative_675_, 1);
lean_inc(v_toPure_678_);
lean_dec_ref(v_toApplicative_675_);
v___f_679_ = ((lean_object*)(l_Std_IterM_foldM___redArg___closed__0));
v___f_680_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_680_, 0, v_inst_671_);
lean_closure_set(v___f_680_, 1, v_toBind_676_);
v___f_681_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_681_, 0, v_toPure_678_);
v___f_682_ = lean_alloc_closure((void*)(l_Std_IterM_foldM___redArg___lam__3), 8, 5);
lean_closure_set(v___f_682_, 0, v_toFunctor_677_);
lean_closure_set(v___f_682_, 1, v_f_672_);
lean_closure_set(v___f_682_, 2, v___f_679_);
lean_closure_set(v___f_682_, 3, v_toBind_676_);
lean_closure_set(v___f_682_, 4, v___f_681_);
v___x_683_ = lean_apply_6(v_inst_670_, v___f_680_, lean_box(0), lean_box(0), v_it_674_, v_init_673_, v___f_682_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_foldM(lean_object* v_m_684_, lean_object* v_n_685_, lean_object* v_inst_686_, lean_object* v_00_u03b1_687_, lean_object* v_00_u03b2_688_, lean_object* v_00_u03b3_689_, lean_object* v_inst_690_, lean_object* v_inst_691_, lean_object* v_inst_692_, lean_object* v_f_693_, lean_object* v_init_694_, lean_object* v_it_695_){
_start:
{
lean_object* v_toApplicative_696_; lean_object* v_toBind_697_; lean_object* v_toFunctor_698_; lean_object* v_toPure_699_; lean_object* v___f_700_; lean_object* v___f_701_; lean_object* v___f_702_; lean_object* v___f_703_; lean_object* v___x_704_; 
v_toApplicative_696_ = lean_ctor_get(v_inst_686_, 0);
lean_inc_ref(v_toApplicative_696_);
v_toBind_697_ = lean_ctor_get(v_inst_686_, 1);
lean_inc_n(v_toBind_697_, 2);
lean_dec_ref(v_inst_686_);
v_toFunctor_698_ = lean_ctor_get(v_toApplicative_696_, 0);
lean_inc_ref(v_toFunctor_698_);
v_toPure_699_ = lean_ctor_get(v_toApplicative_696_, 1);
lean_inc(v_toPure_699_);
lean_dec_ref(v_toApplicative_696_);
v___f_700_ = ((lean_object*)(l_Std_IterM_foldM___redArg___closed__0));
v___f_701_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_701_, 0, v_inst_692_);
lean_closure_set(v___f_701_, 1, v_toBind_697_);
v___f_702_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_702_, 0, v_toPure_699_);
v___f_703_ = lean_alloc_closure((void*)(l_Std_IterM_foldM___redArg___lam__3), 8, 5);
lean_closure_set(v___f_703_, 0, v_toFunctor_698_);
lean_closure_set(v___f_703_, 1, v_f_693_);
lean_closure_set(v___f_703_, 2, v___f_700_);
lean_closure_set(v___f_703_, 3, v_toBind_697_);
lean_closure_set(v___f_703_, 4, v___f_702_);
v___x_704_ = lean_apply_6(v_inst_691_, v___f_701_, lean_box(0), lean_box(0), v_it_695_, v_init_694_, v___f_703_);
return v___x_704_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_foldM___boxed(lean_object* v_m_705_, lean_object* v_n_706_, lean_object* v_inst_707_, lean_object* v_00_u03b1_708_, lean_object* v_00_u03b2_709_, lean_object* v_00_u03b3_710_, lean_object* v_inst_711_, lean_object* v_inst_712_, lean_object* v_inst_713_, lean_object* v_f_714_, lean_object* v_init_715_, lean_object* v_it_716_){
_start:
{
lean_object* v_res_717_; 
v_res_717_ = l_Std_IterM_foldM(v_m_705_, v_n_706_, v_inst_707_, v_00_u03b1_708_, v_00_u03b2_709_, v_00_u03b3_710_, v_inst_711_, v_inst_712_, v_inst_713_, v_f_714_, v_init_715_, v_it_716_);
lean_dec(v_inst_711_);
return v_res_717_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_foldM___redArg(lean_object* v_inst_718_, lean_object* v_inst_719_, lean_object* v_inst_720_, lean_object* v_f_721_, lean_object* v_init_722_, lean_object* v_it_723_){
_start:
{
lean_object* v_toApplicative_724_; lean_object* v_toBind_725_; lean_object* v_toFunctor_726_; lean_object* v_toPure_727_; lean_object* v___f_728_; lean_object* v___f_729_; lean_object* v___f_730_; lean_object* v___f_731_; lean_object* v___x_732_; 
v_toApplicative_724_ = lean_ctor_get(v_inst_718_, 0);
lean_inc_ref(v_toApplicative_724_);
v_toBind_725_ = lean_ctor_get(v_inst_718_, 1);
lean_inc_n(v_toBind_725_, 2);
lean_dec_ref(v_inst_718_);
v_toFunctor_726_ = lean_ctor_get(v_toApplicative_724_, 0);
lean_inc_ref(v_toFunctor_726_);
v_toPure_727_ = lean_ctor_get(v_toApplicative_724_, 1);
lean_inc(v_toPure_727_);
lean_dec_ref(v_toApplicative_724_);
v___f_728_ = ((lean_object*)(l_Std_IterM_foldM___redArg___closed__0));
v___f_729_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_729_, 0, v_inst_720_);
lean_closure_set(v___f_729_, 1, v_toBind_725_);
v___f_730_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_730_, 0, v_toPure_727_);
v___f_731_ = lean_alloc_closure((void*)(l_Std_IterM_foldM___redArg___lam__3), 8, 5);
lean_closure_set(v___f_731_, 0, v_toFunctor_726_);
lean_closure_set(v___f_731_, 1, v_f_721_);
lean_closure_set(v___f_731_, 2, v___f_728_);
lean_closure_set(v___f_731_, 3, v_toBind_725_);
lean_closure_set(v___f_731_, 4, v___f_730_);
v___x_732_ = lean_apply_6(v_inst_719_, v___f_729_, lean_box(0), lean_box(0), v_it_723_, v_init_722_, v___f_731_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_foldM(lean_object* v_m_733_, lean_object* v_n_734_, lean_object* v_inst_735_, lean_object* v_00_u03b1_736_, lean_object* v_00_u03b2_737_, lean_object* v_00_u03b3_738_, lean_object* v_inst_739_, lean_object* v_inst_740_, lean_object* v_inst_741_, lean_object* v_f_742_, lean_object* v_init_743_, lean_object* v_it_744_){
_start:
{
lean_object* v_toApplicative_745_; lean_object* v_toBind_746_; lean_object* v_toFunctor_747_; lean_object* v_toPure_748_; lean_object* v___f_749_; lean_object* v___f_750_; lean_object* v___f_751_; lean_object* v___f_752_; lean_object* v___x_753_; 
v_toApplicative_745_ = lean_ctor_get(v_inst_735_, 0);
lean_inc_ref(v_toApplicative_745_);
v_toBind_746_ = lean_ctor_get(v_inst_735_, 1);
lean_inc_n(v_toBind_746_, 2);
lean_dec_ref(v_inst_735_);
v_toFunctor_747_ = lean_ctor_get(v_toApplicative_745_, 0);
lean_inc_ref(v_toFunctor_747_);
v_toPure_748_ = lean_ctor_get(v_toApplicative_745_, 1);
lean_inc(v_toPure_748_);
lean_dec_ref(v_toApplicative_745_);
v___f_749_ = ((lean_object*)(l_Std_IterM_foldM___redArg___closed__0));
v___f_750_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_750_, 0, v_inst_741_);
lean_closure_set(v___f_750_, 1, v_toBind_746_);
v___f_751_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_751_, 0, v_toPure_748_);
v___f_752_ = lean_alloc_closure((void*)(l_Std_IterM_foldM___redArg___lam__3), 8, 5);
lean_closure_set(v___f_752_, 0, v_toFunctor_747_);
lean_closure_set(v___f_752_, 1, v_f_742_);
lean_closure_set(v___f_752_, 2, v___f_749_);
lean_closure_set(v___f_752_, 3, v_toBind_746_);
lean_closure_set(v___f_752_, 4, v___f_751_);
v___x_753_ = lean_apply_6(v_inst_740_, v___f_750_, lean_box(0), lean_box(0), v_it_744_, v_init_743_, v___f_752_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_foldM___boxed(lean_object* v_m_754_, lean_object* v_n_755_, lean_object* v_inst_756_, lean_object* v_00_u03b1_757_, lean_object* v_00_u03b2_758_, lean_object* v_00_u03b3_759_, lean_object* v_inst_760_, lean_object* v_inst_761_, lean_object* v_inst_762_, lean_object* v_f_763_, lean_object* v_init_764_, lean_object* v_it_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l_Std_IterM_Partial_foldM(v_m_754_, v_n_755_, v_inst_756_, v_00_u03b1_757_, v_00_u03b2_758_, v_00_u03b3_759_, v_inst_760_, v_inst_761_, v_inst_762_, v_f_763_, v_init_764_, v_it_765_);
lean_dec(v_inst_760_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_foldM___redArg(lean_object* v_inst_767_, lean_object* v_inst_768_, lean_object* v_inst_769_, lean_object* v_f_770_, lean_object* v_init_771_, lean_object* v_it_772_){
_start:
{
lean_object* v_toApplicative_773_; lean_object* v_toBind_774_; lean_object* v_toFunctor_775_; lean_object* v_toPure_776_; lean_object* v___f_777_; lean_object* v___f_778_; lean_object* v___f_779_; lean_object* v___f_780_; lean_object* v___x_781_; 
v_toApplicative_773_ = lean_ctor_get(v_inst_767_, 0);
lean_inc_ref(v_toApplicative_773_);
v_toBind_774_ = lean_ctor_get(v_inst_767_, 1);
lean_inc_n(v_toBind_774_, 2);
lean_dec_ref(v_inst_767_);
v_toFunctor_775_ = lean_ctor_get(v_toApplicative_773_, 0);
lean_inc_ref(v_toFunctor_775_);
v_toPure_776_ = lean_ctor_get(v_toApplicative_773_, 1);
lean_inc(v_toPure_776_);
lean_dec_ref(v_toApplicative_773_);
v___f_777_ = ((lean_object*)(l_Std_IterM_foldM___redArg___closed__0));
v___f_778_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_778_, 0, v_inst_769_);
lean_closure_set(v___f_778_, 1, v_toBind_774_);
v___f_779_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_779_, 0, v_toPure_776_);
v___f_780_ = lean_alloc_closure((void*)(l_Std_IterM_foldM___redArg___lam__3), 8, 5);
lean_closure_set(v___f_780_, 0, v_toFunctor_775_);
lean_closure_set(v___f_780_, 1, v_f_770_);
lean_closure_set(v___f_780_, 2, v___f_777_);
lean_closure_set(v___f_780_, 3, v_toBind_774_);
lean_closure_set(v___f_780_, 4, v___f_779_);
v___x_781_ = lean_apply_6(v_inst_768_, v___f_778_, lean_box(0), lean_box(0), v_it_772_, v_init_771_, v___f_780_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_foldM(lean_object* v_m_782_, lean_object* v_n_783_, lean_object* v_inst_784_, lean_object* v_00_u03b1_785_, lean_object* v_00_u03b2_786_, lean_object* v_00_u03b3_787_, lean_object* v_inst_788_, lean_object* v_inst_789_, lean_object* v_inst_790_, lean_object* v_inst_791_, lean_object* v_f_792_, lean_object* v_init_793_, lean_object* v_it_794_){
_start:
{
lean_object* v_toApplicative_795_; lean_object* v_toBind_796_; lean_object* v_toFunctor_797_; lean_object* v_toPure_798_; lean_object* v___f_799_; lean_object* v___f_800_; lean_object* v___f_801_; lean_object* v___f_802_; lean_object* v___x_803_; 
v_toApplicative_795_ = lean_ctor_get(v_inst_784_, 0);
lean_inc_ref(v_toApplicative_795_);
v_toBind_796_ = lean_ctor_get(v_inst_784_, 1);
lean_inc_n(v_toBind_796_, 2);
lean_dec_ref(v_inst_784_);
v_toFunctor_797_ = lean_ctor_get(v_toApplicative_795_, 0);
lean_inc_ref(v_toFunctor_797_);
v_toPure_798_ = lean_ctor_get(v_toApplicative_795_, 1);
lean_inc(v_toPure_798_);
lean_dec_ref(v_toApplicative_795_);
v___f_799_ = ((lean_object*)(l_Std_IterM_foldM___redArg___closed__0));
v___f_800_ = lean_alloc_closure((void*)(l_Std_IterM_instForIn_x27___redArg___lam__0), 6, 2);
lean_closure_set(v___f_800_, 0, v_inst_790_);
lean_closure_set(v___f_800_, 1, v_toBind_796_);
v___f_801_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_801_, 0, v_toPure_798_);
v___f_802_ = lean_alloc_closure((void*)(l_Std_IterM_foldM___redArg___lam__3), 8, 5);
lean_closure_set(v___f_802_, 0, v_toFunctor_797_);
lean_closure_set(v___f_802_, 1, v_f_792_);
lean_closure_set(v___f_802_, 2, v___f_799_);
lean_closure_set(v___f_802_, 3, v_toBind_796_);
lean_closure_set(v___f_802_, 4, v___f_801_);
v___x_803_ = lean_apply_6(v_inst_789_, v___f_800_, lean_box(0), lean_box(0), v_it_794_, v_init_793_, v___f_802_);
return v___x_803_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_foldM___boxed(lean_object* v_m_804_, lean_object* v_n_805_, lean_object* v_inst_806_, lean_object* v_00_u03b1_807_, lean_object* v_00_u03b2_808_, lean_object* v_00_u03b3_809_, lean_object* v_inst_810_, lean_object* v_inst_811_, lean_object* v_inst_812_, lean_object* v_inst_813_, lean_object* v_f_814_, lean_object* v_init_815_, lean_object* v_it_816_){
_start:
{
lean_object* v_res_817_; 
v_res_817_ = l_Std_IterM_Total_foldM(v_m_804_, v_n_805_, v_inst_806_, v_00_u03b1_807_, v_00_u03b2_808_, v_00_u03b3_809_, v_inst_810_, v_inst_811_, v_inst_812_, v_inst_813_, v_f_814_, v_init_815_, v_it_816_);
lean_dec(v_inst_810_);
return v_res_817_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_fold___redArg___lam__0(lean_object* v_toBind_818_, lean_object* v_x_819_, lean_object* v_x_820_, lean_object* v_f_821_, lean_object* v_x_822_){
_start:
{
lean_object* v___x_823_; 
v___x_823_ = lean_apply_4(v_toBind_818_, lean_box(0), lean_box(0), v_x_822_, v_f_821_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_fold___redArg___lam__2(lean_object* v_f_824_, lean_object* v_toPure_825_, lean_object* v_toBind_826_, lean_object* v___f_827_, lean_object* v_x1_828_, lean_object* v_x2_829_, lean_object* v_x3_830_){
_start:
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; 
v___x_831_ = lean_apply_2(v_f_824_, v_x3_830_, v_x1_828_);
v___x_832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_832_, 0, v___x_831_);
v___x_833_ = lean_apply_2(v_toPure_825_, lean_box(0), v___x_832_);
v___x_834_ = lean_apply_4(v_toBind_826_, lean_box(0), lean_box(0), v___x_833_, v___f_827_);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_fold___redArg(lean_object* v_inst_835_, lean_object* v_inst_836_, lean_object* v_f_837_, lean_object* v_init_838_, lean_object* v_it_839_){
_start:
{
lean_object* v_toApplicative_840_; lean_object* v_toBind_841_; lean_object* v_toPure_842_; lean_object* v___f_843_; lean_object* v___f_844_; lean_object* v___f_845_; lean_object* v___x_846_; 
v_toApplicative_840_ = lean_ctor_get(v_inst_835_, 0);
lean_inc_ref(v_toApplicative_840_);
v_toBind_841_ = lean_ctor_get(v_inst_835_, 1);
lean_inc_n(v_toBind_841_, 2);
lean_dec_ref(v_inst_835_);
v_toPure_842_ = lean_ctor_get(v_toApplicative_840_, 1);
lean_inc_n(v_toPure_842_, 2);
lean_dec_ref(v_toApplicative_840_);
v___f_843_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_843_, 0, v_toBind_841_);
v___f_844_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_844_, 0, v_toPure_842_);
v___f_845_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__2), 7, 4);
lean_closure_set(v___f_845_, 0, v_f_837_);
lean_closure_set(v___f_845_, 1, v_toPure_842_);
lean_closure_set(v___f_845_, 2, v_toBind_841_);
lean_closure_set(v___f_845_, 3, v___f_844_);
v___x_846_ = lean_apply_6(v_inst_836_, v___f_843_, lean_box(0), lean_box(0), v_it_839_, v_init_838_, v___f_845_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_fold(lean_object* v_m_847_, lean_object* v_00_u03b1_848_, lean_object* v_00_u03b2_849_, lean_object* v_00_u03b3_850_, lean_object* v_inst_851_, lean_object* v_inst_852_, lean_object* v_inst_853_, lean_object* v_f_854_, lean_object* v_init_855_, lean_object* v_it_856_){
_start:
{
lean_object* v_toApplicative_857_; lean_object* v_toBind_858_; lean_object* v_toPure_859_; lean_object* v___f_860_; lean_object* v___f_861_; lean_object* v___f_862_; lean_object* v___x_863_; 
v_toApplicative_857_ = lean_ctor_get(v_inst_851_, 0);
lean_inc_ref(v_toApplicative_857_);
v_toBind_858_ = lean_ctor_get(v_inst_851_, 1);
lean_inc_n(v_toBind_858_, 2);
lean_dec_ref(v_inst_851_);
v_toPure_859_ = lean_ctor_get(v_toApplicative_857_, 1);
lean_inc_n(v_toPure_859_, 2);
lean_dec_ref(v_toApplicative_857_);
v___f_860_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_860_, 0, v_toBind_858_);
v___f_861_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_861_, 0, v_toPure_859_);
v___f_862_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__2), 7, 4);
lean_closure_set(v___f_862_, 0, v_f_854_);
lean_closure_set(v___f_862_, 1, v_toPure_859_);
lean_closure_set(v___f_862_, 2, v_toBind_858_);
lean_closure_set(v___f_862_, 3, v___f_861_);
v___x_863_ = lean_apply_6(v_inst_853_, v___f_860_, lean_box(0), lean_box(0), v_it_856_, v_init_855_, v___f_862_);
return v___x_863_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_fold___boxed(lean_object* v_m_864_, lean_object* v_00_u03b1_865_, lean_object* v_00_u03b2_866_, lean_object* v_00_u03b3_867_, lean_object* v_inst_868_, lean_object* v_inst_869_, lean_object* v_inst_870_, lean_object* v_f_871_, lean_object* v_init_872_, lean_object* v_it_873_){
_start:
{
lean_object* v_res_874_; 
v_res_874_ = l_Std_IterM_fold(v_m_864_, v_00_u03b1_865_, v_00_u03b2_866_, v_00_u03b3_867_, v_inst_868_, v_inst_869_, v_inst_870_, v_f_871_, v_init_872_, v_it_873_);
lean_dec(v_inst_869_);
return v_res_874_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_fold___redArg(lean_object* v_inst_875_, lean_object* v_inst_876_, lean_object* v_f_877_, lean_object* v_init_878_, lean_object* v_it_879_){
_start:
{
lean_object* v_toApplicative_880_; lean_object* v_toBind_881_; lean_object* v_toPure_882_; lean_object* v___f_883_; lean_object* v___f_884_; lean_object* v___f_885_; lean_object* v___x_886_; 
v_toApplicative_880_ = lean_ctor_get(v_inst_875_, 0);
lean_inc_ref(v_toApplicative_880_);
v_toBind_881_ = lean_ctor_get(v_inst_875_, 1);
lean_inc_n(v_toBind_881_, 2);
lean_dec_ref(v_inst_875_);
v_toPure_882_ = lean_ctor_get(v_toApplicative_880_, 1);
lean_inc_n(v_toPure_882_, 2);
lean_dec_ref(v_toApplicative_880_);
v___f_883_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_883_, 0, v_toBind_881_);
v___f_884_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_884_, 0, v_toPure_882_);
v___f_885_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__2), 7, 4);
lean_closure_set(v___f_885_, 0, v_f_877_);
lean_closure_set(v___f_885_, 1, v_toPure_882_);
lean_closure_set(v___f_885_, 2, v_toBind_881_);
lean_closure_set(v___f_885_, 3, v___f_884_);
v___x_886_ = lean_apply_6(v_inst_876_, v___f_883_, lean_box(0), lean_box(0), v_it_879_, v_init_878_, v___f_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_fold(lean_object* v_m_887_, lean_object* v_00_u03b1_888_, lean_object* v_00_u03b2_889_, lean_object* v_00_u03b3_890_, lean_object* v_inst_891_, lean_object* v_inst_892_, lean_object* v_inst_893_, lean_object* v_f_894_, lean_object* v_init_895_, lean_object* v_it_896_){
_start:
{
lean_object* v_toApplicative_897_; lean_object* v_toBind_898_; lean_object* v_toPure_899_; lean_object* v___f_900_; lean_object* v___f_901_; lean_object* v___f_902_; lean_object* v___x_903_; 
v_toApplicative_897_ = lean_ctor_get(v_inst_891_, 0);
lean_inc_ref(v_toApplicative_897_);
v_toBind_898_ = lean_ctor_get(v_inst_891_, 1);
lean_inc_n(v_toBind_898_, 2);
lean_dec_ref(v_inst_891_);
v_toPure_899_ = lean_ctor_get(v_toApplicative_897_, 1);
lean_inc_n(v_toPure_899_, 2);
lean_dec_ref(v_toApplicative_897_);
v___f_900_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_900_, 0, v_toBind_898_);
v___f_901_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_901_, 0, v_toPure_899_);
v___f_902_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__2), 7, 4);
lean_closure_set(v___f_902_, 0, v_f_894_);
lean_closure_set(v___f_902_, 1, v_toPure_899_);
lean_closure_set(v___f_902_, 2, v_toBind_898_);
lean_closure_set(v___f_902_, 3, v___f_901_);
v___x_903_ = lean_apply_6(v_inst_893_, v___f_900_, lean_box(0), lean_box(0), v_it_896_, v_init_895_, v___f_902_);
return v___x_903_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_fold___boxed(lean_object* v_m_904_, lean_object* v_00_u03b1_905_, lean_object* v_00_u03b2_906_, lean_object* v_00_u03b3_907_, lean_object* v_inst_908_, lean_object* v_inst_909_, lean_object* v_inst_910_, lean_object* v_f_911_, lean_object* v_init_912_, lean_object* v_it_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l_Std_IterM_Partial_fold(v_m_904_, v_00_u03b1_905_, v_00_u03b2_906_, v_00_u03b3_907_, v_inst_908_, v_inst_909_, v_inst_910_, v_f_911_, v_init_912_, v_it_913_);
lean_dec(v_inst_909_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_fold___redArg(lean_object* v_inst_915_, lean_object* v_inst_916_, lean_object* v_f_917_, lean_object* v_init_918_, lean_object* v_it_919_){
_start:
{
lean_object* v_toApplicative_920_; lean_object* v_toBind_921_; lean_object* v_toPure_922_; lean_object* v___f_923_; lean_object* v___f_924_; lean_object* v___f_925_; lean_object* v___x_926_; 
v_toApplicative_920_ = lean_ctor_get(v_inst_915_, 0);
lean_inc_ref(v_toApplicative_920_);
v_toBind_921_ = lean_ctor_get(v_inst_915_, 1);
lean_inc_n(v_toBind_921_, 2);
lean_dec_ref(v_inst_915_);
v_toPure_922_ = lean_ctor_get(v_toApplicative_920_, 1);
lean_inc_n(v_toPure_922_, 2);
lean_dec_ref(v_toApplicative_920_);
v___f_923_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_923_, 0, v_toBind_921_);
v___f_924_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_924_, 0, v_toPure_922_);
v___f_925_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__2), 7, 4);
lean_closure_set(v___f_925_, 0, v_f_917_);
lean_closure_set(v___f_925_, 1, v_toPure_922_);
lean_closure_set(v___f_925_, 2, v_toBind_921_);
lean_closure_set(v___f_925_, 3, v___f_924_);
v___x_926_ = lean_apply_6(v_inst_916_, v___f_923_, lean_box(0), lean_box(0), v_it_919_, v_init_918_, v___f_925_);
return v___x_926_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_fold(lean_object* v_m_927_, lean_object* v_00_u03b1_928_, lean_object* v_00_u03b2_929_, lean_object* v_00_u03b3_930_, lean_object* v_inst_931_, lean_object* v_inst_932_, lean_object* v_inst_933_, lean_object* v_inst_934_, lean_object* v_f_935_, lean_object* v_init_936_, lean_object* v_it_937_){
_start:
{
lean_object* v_toApplicative_938_; lean_object* v_toBind_939_; lean_object* v_toPure_940_; lean_object* v___f_941_; lean_object* v___f_942_; lean_object* v___f_943_; lean_object* v___x_944_; 
v_toApplicative_938_ = lean_ctor_get(v_inst_931_, 0);
lean_inc_ref(v_toApplicative_938_);
v_toBind_939_ = lean_ctor_get(v_inst_931_, 1);
lean_inc_n(v_toBind_939_, 2);
lean_dec_ref(v_inst_931_);
v_toPure_940_ = lean_ctor_get(v_toApplicative_938_, 1);
lean_inc_n(v_toPure_940_, 2);
lean_dec_ref(v_toApplicative_938_);
v___f_941_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_941_, 0, v_toBind_939_);
v___f_942_ = lean_alloc_closure((void*)(l_Std_IteratorLoop_finiteForIn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_942_, 0, v_toPure_940_);
v___f_943_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__2), 7, 4);
lean_closure_set(v___f_943_, 0, v_f_935_);
lean_closure_set(v___f_943_, 1, v_toPure_940_);
lean_closure_set(v___f_943_, 2, v_toBind_939_);
lean_closure_set(v___f_943_, 3, v___f_942_);
v___x_944_ = lean_apply_6(v_inst_933_, v___f_941_, lean_box(0), lean_box(0), v_it_937_, v_init_936_, v___f_943_);
return v___x_944_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_fold___boxed(lean_object* v_m_945_, lean_object* v_00_u03b1_946_, lean_object* v_00_u03b2_947_, lean_object* v_00_u03b3_948_, lean_object* v_inst_949_, lean_object* v_inst_950_, lean_object* v_inst_951_, lean_object* v_inst_952_, lean_object* v_f_953_, lean_object* v_init_954_, lean_object* v_it_955_){
_start:
{
lean_object* v_res_956_; 
v_res_956_ = l_Std_IterM_Total_fold(v_m_945_, v_00_u03b1_946_, v_00_u03b2_947_, v_00_u03b3_948_, v_inst_949_, v_inst_950_, v_inst_951_, v_inst_952_, v_f_953_, v_init_954_, v_it_955_);
lean_dec(v_inst_950_);
return v_res_956_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_drain___redArg___lam__2(lean_object* v___x_957_, lean_object* v_toPure_958_, lean_object* v_toBind_959_, lean_object* v___f_960_, lean_object* v_x1_961_, lean_object* v_x2_962_, lean_object* v_x3_963_){
_start:
{
lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; 
v___x_964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_964_, 0, v___x_957_);
v___x_965_ = lean_apply_2(v_toPure_958_, lean_box(0), v___x_964_);
v___x_966_ = lean_apply_4(v_toBind_959_, lean_box(0), lean_box(0), v___x_965_, v___f_960_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_drain___redArg___lam__2___boxed(lean_object* v___x_967_, lean_object* v_toPure_968_, lean_object* v_toBind_969_, lean_object* v___f_970_, lean_object* v_x1_971_, lean_object* v_x2_972_, lean_object* v_x3_973_){
_start:
{
lean_object* v_res_974_; 
v_res_974_ = l_Std_IterM_drain___redArg___lam__2(v___x_967_, v_toPure_968_, v_toBind_969_, v___f_970_, v_x1_971_, v_x2_972_, v_x3_973_);
lean_dec(v_x1_971_);
return v_res_974_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_drain___redArg(lean_object* v_inst_975_, lean_object* v_it_976_, lean_object* v_inst_977_){
_start:
{
lean_object* v_toApplicative_978_; lean_object* v_toBind_979_; lean_object* v_toPure_980_; lean_object* v___x_981_; lean_object* v___f_982_; lean_object* v___f_983_; lean_object* v___f_984_; lean_object* v___x_985_; 
v_toApplicative_978_ = lean_ctor_get(v_inst_975_, 0);
lean_inc_ref(v_toApplicative_978_);
v_toBind_979_ = lean_ctor_get(v_inst_975_, 1);
lean_inc_n(v_toBind_979_, 2);
lean_dec_ref(v_inst_975_);
v_toPure_980_ = lean_ctor_get(v_toApplicative_978_, 1);
lean_inc_n(v_toPure_980_, 2);
lean_dec_ref(v_toApplicative_978_);
v___x_981_ = lean_box(0);
v___f_982_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_982_, 0, v_toBind_979_);
v___f_983_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_983_, 0, v_toPure_980_);
v___f_984_ = lean_alloc_closure((void*)(l_Std_IterM_drain___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_984_, 0, v___x_981_);
lean_closure_set(v___f_984_, 1, v_toPure_980_);
lean_closure_set(v___f_984_, 2, v_toBind_979_);
lean_closure_set(v___f_984_, 3, v___f_983_);
v___x_985_ = lean_apply_6(v_inst_977_, v___f_982_, lean_box(0), lean_box(0), v_it_976_, v___x_981_, v___f_984_);
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_drain(lean_object* v_00_u03b1_986_, lean_object* v_m_987_, lean_object* v_inst_988_, lean_object* v_00_u03b2_989_, lean_object* v_inst_990_, lean_object* v_it_991_, lean_object* v_inst_992_){
_start:
{
lean_object* v_toApplicative_993_; lean_object* v_toBind_994_; lean_object* v_toPure_995_; lean_object* v___x_996_; lean_object* v___f_997_; lean_object* v___f_998_; lean_object* v___f_999_; lean_object* v___x_1000_; 
v_toApplicative_993_ = lean_ctor_get(v_inst_988_, 0);
lean_inc_ref(v_toApplicative_993_);
v_toBind_994_ = lean_ctor_get(v_inst_988_, 1);
lean_inc_n(v_toBind_994_, 2);
lean_dec_ref(v_inst_988_);
v_toPure_995_ = lean_ctor_get(v_toApplicative_993_, 1);
lean_inc_n(v_toPure_995_, 2);
lean_dec_ref(v_toApplicative_993_);
v___x_996_ = lean_box(0);
v___f_997_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_997_, 0, v_toBind_994_);
v___f_998_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_998_, 0, v_toPure_995_);
v___f_999_ = lean_alloc_closure((void*)(l_Std_IterM_drain___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_999_, 0, v___x_996_);
lean_closure_set(v___f_999_, 1, v_toPure_995_);
lean_closure_set(v___f_999_, 2, v_toBind_994_);
lean_closure_set(v___f_999_, 3, v___f_998_);
v___x_1000_ = lean_apply_6(v_inst_992_, v___f_997_, lean_box(0), lean_box(0), v_it_991_, v___x_996_, v___f_999_);
return v___x_1000_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_drain___boxed(lean_object* v_00_u03b1_1001_, lean_object* v_m_1002_, lean_object* v_inst_1003_, lean_object* v_00_u03b2_1004_, lean_object* v_inst_1005_, lean_object* v_it_1006_, lean_object* v_inst_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l_Std_IterM_drain(v_00_u03b1_1001_, v_m_1002_, v_inst_1003_, v_00_u03b2_1004_, v_inst_1005_, v_it_1006_, v_inst_1007_);
lean_dec(v_inst_1005_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_drain___redArg(lean_object* v_inst_1009_, lean_object* v_it_1010_, lean_object* v_inst_1011_){
_start:
{
lean_object* v_toApplicative_1012_; lean_object* v_toBind_1013_; lean_object* v_toPure_1014_; lean_object* v___x_1015_; lean_object* v___f_1016_; lean_object* v___f_1017_; lean_object* v___f_1018_; lean_object* v___x_1019_; 
v_toApplicative_1012_ = lean_ctor_get(v_inst_1009_, 0);
lean_inc_ref(v_toApplicative_1012_);
v_toBind_1013_ = lean_ctor_get(v_inst_1009_, 1);
lean_inc_n(v_toBind_1013_, 2);
lean_dec_ref(v_inst_1009_);
v_toPure_1014_ = lean_ctor_get(v_toApplicative_1012_, 1);
lean_inc_n(v_toPure_1014_, 2);
lean_dec_ref(v_toApplicative_1012_);
v___x_1015_ = lean_box(0);
v___f_1016_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1016_, 0, v_toBind_1013_);
v___f_1017_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1017_, 0, v_toPure_1014_);
v___f_1018_ = lean_alloc_closure((void*)(l_Std_IterM_drain___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1018_, 0, v___x_1015_);
lean_closure_set(v___f_1018_, 1, v_toPure_1014_);
lean_closure_set(v___f_1018_, 2, v_toBind_1013_);
lean_closure_set(v___f_1018_, 3, v___f_1017_);
v___x_1019_ = lean_apply_6(v_inst_1011_, v___f_1016_, lean_box(0), lean_box(0), v_it_1010_, v___x_1015_, v___f_1018_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_drain(lean_object* v_00_u03b1_1020_, lean_object* v_m_1021_, lean_object* v_inst_1022_, lean_object* v_00_u03b2_1023_, lean_object* v_inst_1024_, lean_object* v_it_1025_, lean_object* v_inst_1026_){
_start:
{
lean_object* v_toApplicative_1027_; lean_object* v_toBind_1028_; lean_object* v_toPure_1029_; lean_object* v___x_1030_; lean_object* v___f_1031_; lean_object* v___f_1032_; lean_object* v___f_1033_; lean_object* v___x_1034_; 
v_toApplicative_1027_ = lean_ctor_get(v_inst_1022_, 0);
lean_inc_ref(v_toApplicative_1027_);
v_toBind_1028_ = lean_ctor_get(v_inst_1022_, 1);
lean_inc_n(v_toBind_1028_, 2);
lean_dec_ref(v_inst_1022_);
v_toPure_1029_ = lean_ctor_get(v_toApplicative_1027_, 1);
lean_inc_n(v_toPure_1029_, 2);
lean_dec_ref(v_toApplicative_1027_);
v___x_1030_ = lean_box(0);
v___f_1031_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1031_, 0, v_toBind_1028_);
v___f_1032_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1032_, 0, v_toPure_1029_);
v___f_1033_ = lean_alloc_closure((void*)(l_Std_IterM_drain___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1033_, 0, v___x_1030_);
lean_closure_set(v___f_1033_, 1, v_toPure_1029_);
lean_closure_set(v___f_1033_, 2, v_toBind_1028_);
lean_closure_set(v___f_1033_, 3, v___f_1032_);
v___x_1034_ = lean_apply_6(v_inst_1026_, v___f_1031_, lean_box(0), lean_box(0), v_it_1025_, v___x_1030_, v___f_1033_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_drain___boxed(lean_object* v_00_u03b1_1035_, lean_object* v_m_1036_, lean_object* v_inst_1037_, lean_object* v_00_u03b2_1038_, lean_object* v_inst_1039_, lean_object* v_it_1040_, lean_object* v_inst_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l_Std_IterM_Partial_drain(v_00_u03b1_1035_, v_m_1036_, v_inst_1037_, v_00_u03b2_1038_, v_inst_1039_, v_it_1040_, v_inst_1041_);
lean_dec(v_inst_1039_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_drain___redArg(lean_object* v_inst_1043_, lean_object* v_it_1044_, lean_object* v_inst_1045_){
_start:
{
lean_object* v_toApplicative_1046_; lean_object* v_toBind_1047_; lean_object* v_toPure_1048_; lean_object* v___x_1049_; lean_object* v___f_1050_; lean_object* v___f_1051_; lean_object* v___f_1052_; lean_object* v___x_1053_; 
v_toApplicative_1046_ = lean_ctor_get(v_inst_1043_, 0);
lean_inc_ref(v_toApplicative_1046_);
v_toBind_1047_ = lean_ctor_get(v_inst_1043_, 1);
lean_inc_n(v_toBind_1047_, 2);
lean_dec_ref(v_inst_1043_);
v_toPure_1048_ = lean_ctor_get(v_toApplicative_1046_, 1);
lean_inc_n(v_toPure_1048_, 2);
lean_dec_ref(v_toApplicative_1046_);
v___x_1049_ = lean_box(0);
v___f_1050_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1050_, 0, v_toBind_1047_);
v___f_1051_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1051_, 0, v_toPure_1048_);
v___f_1052_ = lean_alloc_closure((void*)(l_Std_IterM_drain___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1052_, 0, v___x_1049_);
lean_closure_set(v___f_1052_, 1, v_toPure_1048_);
lean_closure_set(v___f_1052_, 2, v_toBind_1047_);
lean_closure_set(v___f_1052_, 3, v___f_1051_);
v___x_1053_ = lean_apply_6(v_inst_1045_, v___f_1050_, lean_box(0), lean_box(0), v_it_1044_, v___x_1049_, v___f_1052_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_drain(lean_object* v_00_u03b1_1054_, lean_object* v_m_1055_, lean_object* v_inst_1056_, lean_object* v_00_u03b2_1057_, lean_object* v_inst_1058_, lean_object* v_inst_1059_, lean_object* v_it_1060_, lean_object* v_inst_1061_){
_start:
{
lean_object* v_toApplicative_1062_; lean_object* v_toBind_1063_; lean_object* v_toPure_1064_; lean_object* v___x_1065_; lean_object* v___f_1066_; lean_object* v___f_1067_; lean_object* v___f_1068_; lean_object* v___x_1069_; 
v_toApplicative_1062_ = lean_ctor_get(v_inst_1056_, 0);
lean_inc_ref(v_toApplicative_1062_);
v_toBind_1063_ = lean_ctor_get(v_inst_1056_, 1);
lean_inc_n(v_toBind_1063_, 2);
lean_dec_ref(v_inst_1056_);
v_toPure_1064_ = lean_ctor_get(v_toApplicative_1062_, 1);
lean_inc_n(v_toPure_1064_, 2);
lean_dec_ref(v_toApplicative_1062_);
v___x_1065_ = lean_box(0);
v___f_1066_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1066_, 0, v_toBind_1063_);
v___f_1067_ = lean_alloc_closure((void*)(l_Std_IterM_instForMOfIteratorLoop___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1067_, 0, v_toPure_1064_);
v___f_1068_ = lean_alloc_closure((void*)(l_Std_IterM_drain___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1068_, 0, v___x_1065_);
lean_closure_set(v___f_1068_, 1, v_toPure_1064_);
lean_closure_set(v___f_1068_, 2, v_toBind_1063_);
lean_closure_set(v___f_1068_, 3, v___f_1067_);
v___x_1069_ = lean_apply_6(v_inst_1061_, v___f_1066_, lean_box(0), lean_box(0), v_it_1060_, v___x_1065_, v___f_1068_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_drain___boxed(lean_object* v_00_u03b1_1070_, lean_object* v_m_1071_, lean_object* v_inst_1072_, lean_object* v_00_u03b2_1073_, lean_object* v_inst_1074_, lean_object* v_inst_1075_, lean_object* v_it_1076_, lean_object* v_inst_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Std_IterM_Total_drain(v_00_u03b1_1070_, v_m_1071_, v_inst_1072_, v_00_u03b2_1073_, v_inst_1074_, v_inst_1075_, v_it_1076_, v_inst_1077_);
lean_dec(v_inst_1074_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__1(lean_object* v_toPure_1079_, lean_object* v_____do__lift_1080_){
_start:
{
lean_object* v___x_1081_; 
v___x_1081_ = lean_apply_2(v_toPure_1079_, lean_box(0), v_____do__lift_1080_);
return v___x_1081_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__0(uint8_t v___x_1082_, lean_object* v_toPure_1083_, uint8_t v_____do__lift_1084_){
_start:
{
if (v_____do__lift_1084_ == 0)
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1085_ = lean_box(v___x_1082_);
v___x_1086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1086_, 0, v___x_1085_);
v___x_1087_ = lean_apply_2(v_toPure_1083_, lean_box(0), v___x_1086_);
return v___x_1087_;
}
else
{
lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1088_ = lean_box(v_____do__lift_1084_);
v___x_1089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
v___x_1090_ = lean_apply_2(v_toPure_1083_, lean_box(0), v___x_1089_);
return v___x_1090_;
}
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__0___boxed(lean_object* v___x_1091_, lean_object* v_toPure_1092_, lean_object* v_____do__lift_1093_){
_start:
{
uint8_t v___x_155__boxed_1094_; uint8_t v_____do__lift_156__boxed_1095_; lean_object* v_res_1096_; 
v___x_155__boxed_1094_ = lean_unbox(v___x_1091_);
v_____do__lift_156__boxed_1095_ = lean_unbox(v_____do__lift_1093_);
v_res_1096_ = l_Std_IterM_anyM___redArg___lam__0(v___x_155__boxed_1094_, v_toPure_1092_, v_____do__lift_156__boxed_1095_);
return v_res_1096_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__2(lean_object* v_p_1097_, lean_object* v_toBind_1098_, lean_object* v___f_1099_, lean_object* v___f_1100_, lean_object* v_x1_1101_, lean_object* v_x2_1102_, uint8_t v_x3_1103_){
_start:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; 
v___x_1104_ = lean_apply_1(v_p_1097_, v_x1_1101_);
lean_inc(v_toBind_1098_);
v___x_1105_ = lean_apply_4(v_toBind_1098_, lean_box(0), lean_box(0), v___x_1104_, v___f_1099_);
v___x_1106_ = lean_apply_4(v_toBind_1098_, lean_box(0), lean_box(0), v___x_1105_, v___f_1100_);
return v___x_1106_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg___lam__2___boxed(lean_object* v_p_1107_, lean_object* v_toBind_1108_, lean_object* v___f_1109_, lean_object* v___f_1110_, lean_object* v_x1_1111_, lean_object* v_x2_1112_, lean_object* v_x3_1113_){
_start:
{
uint8_t v_x3_177__boxed_1114_; lean_object* v_res_1115_; 
v_x3_177__boxed_1114_ = lean_unbox(v_x3_1113_);
v_res_1115_ = l_Std_IterM_anyM___redArg___lam__2(v_p_1107_, v_toBind_1108_, v___f_1109_, v___f_1110_, v_x1_1111_, v_x2_1112_, v_x3_177__boxed_1114_);
return v_res_1115_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___redArg(lean_object* v_inst_1116_, lean_object* v_inst_1117_, lean_object* v_p_1118_, lean_object* v_it_1119_){
_start:
{
lean_object* v_toApplicative_1120_; lean_object* v_toBind_1121_; lean_object* v_toPure_1122_; lean_object* v___f_1123_; lean_object* v___f_1124_; uint8_t v___x_1125_; lean_object* v___x_1126_; lean_object* v___f_1127_; lean_object* v___f_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; 
v_toApplicative_1120_ = lean_ctor_get(v_inst_1116_, 0);
lean_inc_ref(v_toApplicative_1120_);
v_toBind_1121_ = lean_ctor_get(v_inst_1116_, 1);
lean_inc_n(v_toBind_1121_, 2);
lean_dec_ref(v_inst_1116_);
v_toPure_1122_ = lean_ctor_get(v_toApplicative_1120_, 1);
lean_inc_n(v_toPure_1122_, 2);
lean_dec_ref(v_toApplicative_1120_);
v___f_1123_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1123_, 0, v_toBind_1121_);
v___f_1124_ = lean_alloc_closure((void*)(l_Std_IterM_anyM___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1124_, 0, v_toPure_1122_);
v___x_1125_ = 0;
v___x_1126_ = lean_box(v___x_1125_);
v___f_1127_ = lean_alloc_closure((void*)(l_Std_IterM_anyM___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1127_, 0, v___x_1126_);
lean_closure_set(v___f_1127_, 1, v_toPure_1122_);
v___f_1128_ = lean_alloc_closure((void*)(l_Std_IterM_anyM___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1128_, 0, v_p_1118_);
lean_closure_set(v___f_1128_, 1, v_toBind_1121_);
lean_closure_set(v___f_1128_, 2, v___f_1127_);
lean_closure_set(v___f_1128_, 3, v___f_1124_);
v___x_1129_ = lean_box(v___x_1125_);
v___x_1130_ = lean_apply_6(v_inst_1117_, v___f_1123_, lean_box(0), lean_box(0), v_it_1119_, v___x_1129_, v___f_1128_);
return v___x_1130_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM(lean_object* v_00_u03b1_1131_, lean_object* v_00_u03b2_1132_, lean_object* v_m_1133_, lean_object* v_inst_1134_, lean_object* v_inst_1135_, lean_object* v_inst_1136_, lean_object* v_p_1137_, lean_object* v_it_1138_){
_start:
{
lean_object* v___x_1139_; 
v___x_1139_ = l_Std_IterM_anyM___redArg(v_inst_1134_, v_inst_1136_, v_p_1137_, v_it_1138_);
return v___x_1139_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_anyM___boxed(lean_object* v_00_u03b1_1140_, lean_object* v_00_u03b2_1141_, lean_object* v_m_1142_, lean_object* v_inst_1143_, lean_object* v_inst_1144_, lean_object* v_inst_1145_, lean_object* v_p_1146_, lean_object* v_it_1147_){
_start:
{
lean_object* v_res_1148_; 
v_res_1148_ = l_Std_IterM_anyM(v_00_u03b1_1140_, v_00_u03b2_1141_, v_m_1142_, v_inst_1143_, v_inst_1144_, v_inst_1145_, v_p_1146_, v_it_1147_);
lean_dec(v_inst_1144_);
return v_res_1148_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_anyM___redArg(lean_object* v_inst_1149_, lean_object* v_inst_1150_, lean_object* v_p_1151_, lean_object* v_it_1152_){
_start:
{
lean_object* v___x_1153_; 
v___x_1153_ = l_Std_IterM_anyM___redArg(v_inst_1149_, v_inst_1150_, v_p_1151_, v_it_1152_);
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_anyM(lean_object* v_00_u03b1_1154_, lean_object* v_00_u03b2_1155_, lean_object* v_m_1156_, lean_object* v_inst_1157_, lean_object* v_inst_1158_, lean_object* v_inst_1159_, lean_object* v_p_1160_, lean_object* v_it_1161_){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = l_Std_IterM_anyM___redArg(v_inst_1157_, v_inst_1159_, v_p_1160_, v_it_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_anyM___boxed(lean_object* v_00_u03b1_1163_, lean_object* v_00_u03b2_1164_, lean_object* v_m_1165_, lean_object* v_inst_1166_, lean_object* v_inst_1167_, lean_object* v_inst_1168_, lean_object* v_p_1169_, lean_object* v_it_1170_){
_start:
{
lean_object* v_res_1171_; 
v_res_1171_ = l_Std_IterM_Partial_anyM(v_00_u03b1_1163_, v_00_u03b2_1164_, v_m_1165_, v_inst_1166_, v_inst_1167_, v_inst_1168_, v_p_1169_, v_it_1170_);
lean_dec(v_inst_1167_);
return v_res_1171_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_anyM___redArg(lean_object* v_inst_1172_, lean_object* v_inst_1173_, lean_object* v_p_1174_, lean_object* v_it_1175_){
_start:
{
lean_object* v___x_1176_; 
v___x_1176_ = l_Std_IterM_anyM___redArg(v_inst_1172_, v_inst_1173_, v_p_1174_, v_it_1175_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_anyM(lean_object* v_00_u03b1_1177_, lean_object* v_00_u03b2_1178_, lean_object* v_m_1179_, lean_object* v_inst_1180_, lean_object* v_inst_1181_, lean_object* v_inst_1182_, lean_object* v_inst_1183_, lean_object* v_p_1184_, lean_object* v_it_1185_){
_start:
{
lean_object* v___x_1186_; 
v___x_1186_ = l_Std_IterM_anyM___redArg(v_inst_1180_, v_inst_1182_, v_p_1184_, v_it_1185_);
return v___x_1186_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_anyM___boxed(lean_object* v_00_u03b1_1187_, lean_object* v_00_u03b2_1188_, lean_object* v_m_1189_, lean_object* v_inst_1190_, lean_object* v_inst_1191_, lean_object* v_inst_1192_, lean_object* v_inst_1193_, lean_object* v_p_1194_, lean_object* v_it_1195_){
_start:
{
lean_object* v_res_1196_; 
v_res_1196_ = l_Std_IterM_Total_anyM(v_00_u03b1_1187_, v_00_u03b2_1188_, v_m_1189_, v_inst_1190_, v_inst_1191_, v_inst_1192_, v_inst_1193_, v_p_1194_, v_it_1195_);
lean_dec(v_inst_1191_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_any___redArg___lam__0(lean_object* v_p_1197_, lean_object* v_toPure_1198_, lean_object* v_x_1199_){
_start:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; 
v___x_1200_ = lean_apply_1(v_p_1197_, v_x_1199_);
v___x_1201_ = lean_apply_2(v_toPure_1198_, lean_box(0), v___x_1200_);
return v___x_1201_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_any___redArg(lean_object* v_inst_1202_, lean_object* v_inst_1203_, lean_object* v_p_1204_, lean_object* v_it_1205_){
_start:
{
lean_object* v_toApplicative_1206_; lean_object* v_toPure_1207_; lean_object* v___f_1208_; lean_object* v___x_1209_; 
v_toApplicative_1206_ = lean_ctor_get(v_inst_1202_, 0);
v_toPure_1207_ = lean_ctor_get(v_toApplicative_1206_, 1);
lean_inc(v_toPure_1207_);
v___f_1208_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1208_, 0, v_p_1204_);
lean_closure_set(v___f_1208_, 1, v_toPure_1207_);
v___x_1209_ = l_Std_IterM_anyM___redArg(v_inst_1202_, v_inst_1203_, v___f_1208_, v_it_1205_);
return v___x_1209_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_any(lean_object* v_00_u03b1_1210_, lean_object* v_00_u03b2_1211_, lean_object* v_m_1212_, lean_object* v_inst_1213_, lean_object* v_inst_1214_, lean_object* v_inst_1215_, lean_object* v_p_1216_, lean_object* v_it_1217_){
_start:
{
lean_object* v_toApplicative_1218_; lean_object* v_toPure_1219_; lean_object* v___f_1220_; lean_object* v___x_1221_; 
v_toApplicative_1218_ = lean_ctor_get(v_inst_1213_, 0);
v_toPure_1219_ = lean_ctor_get(v_toApplicative_1218_, 1);
lean_inc(v_toPure_1219_);
v___f_1220_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1220_, 0, v_p_1216_);
lean_closure_set(v___f_1220_, 1, v_toPure_1219_);
v___x_1221_ = l_Std_IterM_anyM___redArg(v_inst_1213_, v_inst_1215_, v___f_1220_, v_it_1217_);
return v___x_1221_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_any___boxed(lean_object* v_00_u03b1_1222_, lean_object* v_00_u03b2_1223_, lean_object* v_m_1224_, lean_object* v_inst_1225_, lean_object* v_inst_1226_, lean_object* v_inst_1227_, lean_object* v_p_1228_, lean_object* v_it_1229_){
_start:
{
lean_object* v_res_1230_; 
v_res_1230_ = l_Std_IterM_any(v_00_u03b1_1222_, v_00_u03b2_1223_, v_m_1224_, v_inst_1225_, v_inst_1226_, v_inst_1227_, v_p_1228_, v_it_1229_);
lean_dec(v_inst_1226_);
return v_res_1230_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_any___redArg(lean_object* v_inst_1231_, lean_object* v_inst_1232_, lean_object* v_p_1233_, lean_object* v_it_1234_){
_start:
{
lean_object* v_toApplicative_1235_; lean_object* v_toPure_1236_; lean_object* v___f_1237_; lean_object* v___x_1238_; 
v_toApplicative_1235_ = lean_ctor_get(v_inst_1231_, 0);
v_toPure_1236_ = lean_ctor_get(v_toApplicative_1235_, 1);
lean_inc(v_toPure_1236_);
v___f_1237_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1237_, 0, v_p_1233_);
lean_closure_set(v___f_1237_, 1, v_toPure_1236_);
v___x_1238_ = l_Std_IterM_anyM___redArg(v_inst_1231_, v_inst_1232_, v___f_1237_, v_it_1234_);
return v___x_1238_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_any(lean_object* v_00_u03b1_1239_, lean_object* v_00_u03b2_1240_, lean_object* v_m_1241_, lean_object* v_inst_1242_, lean_object* v_inst_1243_, lean_object* v_inst_1244_, lean_object* v_p_1245_, lean_object* v_it_1246_){
_start:
{
lean_object* v_toApplicative_1247_; lean_object* v_toPure_1248_; lean_object* v___f_1249_; lean_object* v___x_1250_; 
v_toApplicative_1247_ = lean_ctor_get(v_inst_1242_, 0);
v_toPure_1248_ = lean_ctor_get(v_toApplicative_1247_, 1);
lean_inc(v_toPure_1248_);
v___f_1249_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1249_, 0, v_p_1245_);
lean_closure_set(v___f_1249_, 1, v_toPure_1248_);
v___x_1250_ = l_Std_IterM_anyM___redArg(v_inst_1242_, v_inst_1244_, v___f_1249_, v_it_1246_);
return v___x_1250_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_any___boxed(lean_object* v_00_u03b1_1251_, lean_object* v_00_u03b2_1252_, lean_object* v_m_1253_, lean_object* v_inst_1254_, lean_object* v_inst_1255_, lean_object* v_inst_1256_, lean_object* v_p_1257_, lean_object* v_it_1258_){
_start:
{
lean_object* v_res_1259_; 
v_res_1259_ = l_Std_IterM_Partial_any(v_00_u03b1_1251_, v_00_u03b2_1252_, v_m_1253_, v_inst_1254_, v_inst_1255_, v_inst_1256_, v_p_1257_, v_it_1258_);
lean_dec(v_inst_1255_);
return v_res_1259_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_any___redArg(lean_object* v_inst_1260_, lean_object* v_inst_1261_, lean_object* v_p_1262_, lean_object* v_it_1263_){
_start:
{
lean_object* v_toApplicative_1264_; lean_object* v_toPure_1265_; lean_object* v___f_1266_; lean_object* v___x_1267_; 
v_toApplicative_1264_ = lean_ctor_get(v_inst_1260_, 0);
v_toPure_1265_ = lean_ctor_get(v_toApplicative_1264_, 1);
lean_inc(v_toPure_1265_);
v___f_1266_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1266_, 0, v_p_1262_);
lean_closure_set(v___f_1266_, 1, v_toPure_1265_);
v___x_1267_ = l_Std_IterM_anyM___redArg(v_inst_1260_, v_inst_1261_, v___f_1266_, v_it_1263_);
return v___x_1267_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_any(lean_object* v_00_u03b1_1268_, lean_object* v_00_u03b2_1269_, lean_object* v_m_1270_, lean_object* v_inst_1271_, lean_object* v_inst_1272_, lean_object* v_inst_1273_, lean_object* v_inst_1274_, lean_object* v_p_1275_, lean_object* v_it_1276_){
_start:
{
lean_object* v_toApplicative_1277_; lean_object* v_toPure_1278_; lean_object* v___f_1279_; lean_object* v___x_1280_; 
v_toApplicative_1277_ = lean_ctor_get(v_inst_1271_, 0);
v_toPure_1278_ = lean_ctor_get(v_toApplicative_1277_, 1);
lean_inc(v_toPure_1278_);
v___f_1279_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1279_, 0, v_p_1275_);
lean_closure_set(v___f_1279_, 1, v_toPure_1278_);
v___x_1280_ = l_Std_IterM_anyM___redArg(v_inst_1271_, v_inst_1273_, v___f_1279_, v_it_1276_);
return v___x_1280_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_any___boxed(lean_object* v_00_u03b1_1281_, lean_object* v_00_u03b2_1282_, lean_object* v_m_1283_, lean_object* v_inst_1284_, lean_object* v_inst_1285_, lean_object* v_inst_1286_, lean_object* v_inst_1287_, lean_object* v_p_1288_, lean_object* v_it_1289_){
_start:
{
lean_object* v_res_1290_; 
v_res_1290_ = l_Std_IterM_Total_any(v_00_u03b1_1281_, v_00_u03b2_1282_, v_m_1283_, v_inst_1284_, v_inst_1285_, v_inst_1286_, v_inst_1287_, v_p_1288_, v_it_1289_);
lean_dec(v_inst_1285_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_allM___redArg___lam__2(lean_object* v_toPure_1291_, uint8_t v___x_1292_, uint8_t v_____do__lift_1293_){
_start:
{
if (v_____do__lift_1293_ == 0)
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; 
v___x_1294_ = lean_box(v_____do__lift_1293_);
v___x_1295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1294_);
v___x_1296_ = lean_apply_2(v_toPure_1291_, lean_box(0), v___x_1295_);
return v___x_1296_;
}
else
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1297_ = lean_box(v___x_1292_);
v___x_1298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1298_, 0, v___x_1297_);
v___x_1299_ = lean_apply_2(v_toPure_1291_, lean_box(0), v___x_1298_);
return v___x_1299_;
}
}
}
LEAN_EXPORT lean_object* l_Std_IterM_allM___redArg___lam__2___boxed(lean_object* v_toPure_1300_, lean_object* v___x_1301_, lean_object* v_____do__lift_1302_){
_start:
{
uint8_t v___x_149__boxed_1303_; uint8_t v_____do__lift_150__boxed_1304_; lean_object* v_res_1305_; 
v___x_149__boxed_1303_ = lean_unbox(v___x_1301_);
v_____do__lift_150__boxed_1304_ = lean_unbox(v_____do__lift_1302_);
v_res_1305_ = l_Std_IterM_allM___redArg___lam__2(v_toPure_1300_, v___x_149__boxed_1303_, v_____do__lift_150__boxed_1304_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_allM___redArg(lean_object* v_inst_1306_, lean_object* v_inst_1307_, lean_object* v_p_1308_, lean_object* v_it_1309_){
_start:
{
lean_object* v_toApplicative_1310_; lean_object* v_toBind_1311_; lean_object* v_toPure_1312_; lean_object* v___f_1313_; lean_object* v___f_1314_; uint8_t v___x_1315_; lean_object* v___x_1316_; lean_object* v___f_1317_; lean_object* v___f_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; 
v_toApplicative_1310_ = lean_ctor_get(v_inst_1306_, 0);
lean_inc_ref(v_toApplicative_1310_);
v_toBind_1311_ = lean_ctor_get(v_inst_1306_, 1);
lean_inc_n(v_toBind_1311_, 2);
lean_dec_ref(v_inst_1306_);
v_toPure_1312_ = lean_ctor_get(v_toApplicative_1310_, 1);
lean_inc_n(v_toPure_1312_, 2);
lean_dec_ref(v_toApplicative_1310_);
v___f_1313_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1313_, 0, v_toBind_1311_);
v___f_1314_ = lean_alloc_closure((void*)(l_Std_IterM_anyM___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1314_, 0, v_toPure_1312_);
v___x_1315_ = 1;
v___x_1316_ = lean_box(v___x_1315_);
v___f_1317_ = lean_alloc_closure((void*)(l_Std_IterM_allM___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_1317_, 0, v_toPure_1312_);
lean_closure_set(v___f_1317_, 1, v___x_1316_);
v___f_1318_ = lean_alloc_closure((void*)(l_Std_IterM_anyM___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1318_, 0, v_p_1308_);
lean_closure_set(v___f_1318_, 1, v_toBind_1311_);
lean_closure_set(v___f_1318_, 2, v___f_1317_);
lean_closure_set(v___f_1318_, 3, v___f_1314_);
v___x_1319_ = lean_box(v___x_1315_);
v___x_1320_ = lean_apply_6(v_inst_1307_, v___f_1313_, lean_box(0), lean_box(0), v_it_1309_, v___x_1319_, v___f_1318_);
return v___x_1320_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_allM(lean_object* v_00_u03b1_1321_, lean_object* v_00_u03b2_1322_, lean_object* v_m_1323_, lean_object* v_inst_1324_, lean_object* v_inst_1325_, lean_object* v_inst_1326_, lean_object* v_p_1327_, lean_object* v_it_1328_){
_start:
{
lean_object* v___x_1329_; 
v___x_1329_ = l_Std_IterM_allM___redArg(v_inst_1324_, v_inst_1326_, v_p_1327_, v_it_1328_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_allM___boxed(lean_object* v_00_u03b1_1330_, lean_object* v_00_u03b2_1331_, lean_object* v_m_1332_, lean_object* v_inst_1333_, lean_object* v_inst_1334_, lean_object* v_inst_1335_, lean_object* v_p_1336_, lean_object* v_it_1337_){
_start:
{
lean_object* v_res_1338_; 
v_res_1338_ = l_Std_IterM_allM(v_00_u03b1_1330_, v_00_u03b2_1331_, v_m_1332_, v_inst_1333_, v_inst_1334_, v_inst_1335_, v_p_1336_, v_it_1337_);
lean_dec(v_inst_1334_);
return v_res_1338_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_allM___redArg(lean_object* v_inst_1339_, lean_object* v_inst_1340_, lean_object* v_p_1341_, lean_object* v_it_1342_){
_start:
{
lean_object* v___x_1343_; 
v___x_1343_ = l_Std_IterM_allM___redArg(v_inst_1339_, v_inst_1340_, v_p_1341_, v_it_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_allM(lean_object* v_00_u03b1_1344_, lean_object* v_00_u03b2_1345_, lean_object* v_m_1346_, lean_object* v_inst_1347_, lean_object* v_inst_1348_, lean_object* v_inst_1349_, lean_object* v_p_1350_, lean_object* v_it_1351_){
_start:
{
lean_object* v___x_1352_; 
v___x_1352_ = l_Std_IterM_allM___redArg(v_inst_1347_, v_inst_1349_, v_p_1350_, v_it_1351_);
return v___x_1352_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_allM___boxed(lean_object* v_00_u03b1_1353_, lean_object* v_00_u03b2_1354_, lean_object* v_m_1355_, lean_object* v_inst_1356_, lean_object* v_inst_1357_, lean_object* v_inst_1358_, lean_object* v_p_1359_, lean_object* v_it_1360_){
_start:
{
lean_object* v_res_1361_; 
v_res_1361_ = l_Std_IterM_Partial_allM(v_00_u03b1_1353_, v_00_u03b2_1354_, v_m_1355_, v_inst_1356_, v_inst_1357_, v_inst_1358_, v_p_1359_, v_it_1360_);
lean_dec(v_inst_1357_);
return v_res_1361_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_allM___redArg(lean_object* v_inst_1362_, lean_object* v_inst_1363_, lean_object* v_p_1364_, lean_object* v_it_1365_){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = l_Std_IterM_allM___redArg(v_inst_1362_, v_inst_1363_, v_p_1364_, v_it_1365_);
return v___x_1366_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_allM(lean_object* v_00_u03b1_1367_, lean_object* v_00_u03b2_1368_, lean_object* v_m_1369_, lean_object* v_inst_1370_, lean_object* v_inst_1371_, lean_object* v_inst_1372_, lean_object* v_inst_1373_, lean_object* v_p_1374_, lean_object* v_it_1375_){
_start:
{
lean_object* v___x_1376_; 
v___x_1376_ = l_Std_IterM_allM___redArg(v_inst_1370_, v_inst_1372_, v_p_1374_, v_it_1375_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_allM___boxed(lean_object* v_00_u03b1_1377_, lean_object* v_00_u03b2_1378_, lean_object* v_m_1379_, lean_object* v_inst_1380_, lean_object* v_inst_1381_, lean_object* v_inst_1382_, lean_object* v_inst_1383_, lean_object* v_p_1384_, lean_object* v_it_1385_){
_start:
{
lean_object* v_res_1386_; 
v_res_1386_ = l_Std_IterM_Total_allM(v_00_u03b1_1377_, v_00_u03b2_1378_, v_m_1379_, v_inst_1380_, v_inst_1381_, v_inst_1382_, v_inst_1383_, v_p_1384_, v_it_1385_);
lean_dec(v_inst_1381_);
return v_res_1386_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_all___redArg(lean_object* v_inst_1387_, lean_object* v_inst_1388_, lean_object* v_p_1389_, lean_object* v_it_1390_){
_start:
{
lean_object* v_toApplicative_1391_; lean_object* v_toPure_1392_; lean_object* v___f_1393_; lean_object* v___x_1394_; 
v_toApplicative_1391_ = lean_ctor_get(v_inst_1387_, 0);
v_toPure_1392_ = lean_ctor_get(v_toApplicative_1391_, 1);
lean_inc(v_toPure_1392_);
v___f_1393_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1393_, 0, v_p_1389_);
lean_closure_set(v___f_1393_, 1, v_toPure_1392_);
v___x_1394_ = l_Std_IterM_allM___redArg(v_inst_1387_, v_inst_1388_, v___f_1393_, v_it_1390_);
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_all(lean_object* v_00_u03b1_1395_, lean_object* v_00_u03b2_1396_, lean_object* v_m_1397_, lean_object* v_inst_1398_, lean_object* v_inst_1399_, lean_object* v_inst_1400_, lean_object* v_p_1401_, lean_object* v_it_1402_){
_start:
{
lean_object* v_toApplicative_1403_; lean_object* v_toPure_1404_; lean_object* v___f_1405_; lean_object* v___x_1406_; 
v_toApplicative_1403_ = lean_ctor_get(v_inst_1398_, 0);
v_toPure_1404_ = lean_ctor_get(v_toApplicative_1403_, 1);
lean_inc(v_toPure_1404_);
v___f_1405_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1405_, 0, v_p_1401_);
lean_closure_set(v___f_1405_, 1, v_toPure_1404_);
v___x_1406_ = l_Std_IterM_allM___redArg(v_inst_1398_, v_inst_1400_, v___f_1405_, v_it_1402_);
return v___x_1406_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_all___boxed(lean_object* v_00_u03b1_1407_, lean_object* v_00_u03b2_1408_, lean_object* v_m_1409_, lean_object* v_inst_1410_, lean_object* v_inst_1411_, lean_object* v_inst_1412_, lean_object* v_p_1413_, lean_object* v_it_1414_){
_start:
{
lean_object* v_res_1415_; 
v_res_1415_ = l_Std_IterM_all(v_00_u03b1_1407_, v_00_u03b2_1408_, v_m_1409_, v_inst_1410_, v_inst_1411_, v_inst_1412_, v_p_1413_, v_it_1414_);
lean_dec(v_inst_1411_);
return v_res_1415_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_all___redArg(lean_object* v_inst_1416_, lean_object* v_inst_1417_, lean_object* v_p_1418_, lean_object* v_it_1419_){
_start:
{
lean_object* v_toApplicative_1420_; lean_object* v_toPure_1421_; lean_object* v___f_1422_; lean_object* v___x_1423_; 
v_toApplicative_1420_ = lean_ctor_get(v_inst_1416_, 0);
v_toPure_1421_ = lean_ctor_get(v_toApplicative_1420_, 1);
lean_inc(v_toPure_1421_);
v___f_1422_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1422_, 0, v_p_1418_);
lean_closure_set(v___f_1422_, 1, v_toPure_1421_);
v___x_1423_ = l_Std_IterM_allM___redArg(v_inst_1416_, v_inst_1417_, v___f_1422_, v_it_1419_);
return v___x_1423_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_all(lean_object* v_00_u03b1_1424_, lean_object* v_00_u03b2_1425_, lean_object* v_m_1426_, lean_object* v_inst_1427_, lean_object* v_inst_1428_, lean_object* v_inst_1429_, lean_object* v_p_1430_, lean_object* v_it_1431_){
_start:
{
lean_object* v_toApplicative_1432_; lean_object* v_toPure_1433_; lean_object* v___f_1434_; lean_object* v___x_1435_; 
v_toApplicative_1432_ = lean_ctor_get(v_inst_1427_, 0);
v_toPure_1433_ = lean_ctor_get(v_toApplicative_1432_, 1);
lean_inc(v_toPure_1433_);
v___f_1434_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1434_, 0, v_p_1430_);
lean_closure_set(v___f_1434_, 1, v_toPure_1433_);
v___x_1435_ = l_Std_IterM_allM___redArg(v_inst_1427_, v_inst_1429_, v___f_1434_, v_it_1431_);
return v___x_1435_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_all___boxed(lean_object* v_00_u03b1_1436_, lean_object* v_00_u03b2_1437_, lean_object* v_m_1438_, lean_object* v_inst_1439_, lean_object* v_inst_1440_, lean_object* v_inst_1441_, lean_object* v_p_1442_, lean_object* v_it_1443_){
_start:
{
lean_object* v_res_1444_; 
v_res_1444_ = l_Std_IterM_Partial_all(v_00_u03b1_1436_, v_00_u03b2_1437_, v_m_1438_, v_inst_1439_, v_inst_1440_, v_inst_1441_, v_p_1442_, v_it_1443_);
lean_dec(v_inst_1440_);
return v_res_1444_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_all___redArg(lean_object* v_inst_1445_, lean_object* v_inst_1446_, lean_object* v_p_1447_, lean_object* v_it_1448_){
_start:
{
lean_object* v_toApplicative_1449_; lean_object* v_toPure_1450_; lean_object* v___f_1451_; lean_object* v___x_1452_; 
v_toApplicative_1449_ = lean_ctor_get(v_inst_1445_, 0);
v_toPure_1450_ = lean_ctor_get(v_toApplicative_1449_, 1);
lean_inc(v_toPure_1450_);
v___f_1451_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1451_, 0, v_p_1447_);
lean_closure_set(v___f_1451_, 1, v_toPure_1450_);
v___x_1452_ = l_Std_IterM_allM___redArg(v_inst_1445_, v_inst_1446_, v___f_1451_, v_it_1448_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_all(lean_object* v_00_u03b1_1453_, lean_object* v_00_u03b2_1454_, lean_object* v_m_1455_, lean_object* v_inst_1456_, lean_object* v_inst_1457_, lean_object* v_inst_1458_, lean_object* v_inst_1459_, lean_object* v_p_1460_, lean_object* v_it_1461_){
_start:
{
lean_object* v_toApplicative_1462_; lean_object* v_toPure_1463_; lean_object* v___f_1464_; lean_object* v___x_1465_; 
v_toApplicative_1462_ = lean_ctor_get(v_inst_1456_, 0);
v_toPure_1463_ = lean_ctor_get(v_toApplicative_1462_, 1);
lean_inc(v_toPure_1463_);
v___f_1464_ = lean_alloc_closure((void*)(l_Std_IterM_any___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1464_, 0, v_p_1460_);
lean_closure_set(v___f_1464_, 1, v_toPure_1463_);
v___x_1465_ = l_Std_IterM_allM___redArg(v_inst_1456_, v_inst_1458_, v___f_1464_, v_it_1461_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_all___boxed(lean_object* v_00_u03b1_1466_, lean_object* v_00_u03b2_1467_, lean_object* v_m_1468_, lean_object* v_inst_1469_, lean_object* v_inst_1470_, lean_object* v_inst_1471_, lean_object* v_inst_1472_, lean_object* v_p_1473_, lean_object* v_it_1474_){
_start:
{
lean_object* v_res_1475_; 
v_res_1475_ = l_Std_IterM_Total_all(v_00_u03b1_1466_, v_00_u03b2_1467_, v_m_1468_, v_inst_1469_, v_inst_1470_, v_inst_1471_, v_inst_1472_, v_p_1473_, v_it_1474_);
lean_dec(v_inst_1470_);
return v_res_1475_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg___lam__1(lean_object* v_toPure_1476_, lean_object* v_____do__lift_1477_){
_start:
{
lean_object* v___x_1478_; 
v___x_1478_ = lean_apply_2(v_toPure_1476_, lean_box(0), v_____do__lift_1477_);
return v___x_1478_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg___lam__0(lean_object* v___x_1479_, lean_object* v_toPure_1480_, lean_object* v_____do__lift_1481_){
_start:
{
if (lean_obj_tag(v_____do__lift_1481_) == 0)
{
lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1479_);
v___x_1483_ = lean_apply_2(v_toPure_1480_, lean_box(0), v___x_1482_);
return v___x_1483_;
}
else
{
lean_object* v___x_1484_; lean_object* v___x_1485_; 
lean_dec(v___x_1479_);
v___x_1484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1484_, 0, v_____do__lift_1481_);
v___x_1485_ = lean_apply_2(v_toPure_1480_, lean_box(0), v___x_1484_);
return v___x_1485_;
}
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg___lam__2(lean_object* v_f_1486_, lean_object* v_toBind_1487_, lean_object* v___f_1488_, lean_object* v___f_1489_, lean_object* v_x1_1490_, lean_object* v_x2_1491_, lean_object* v_x3_1492_){
_start:
{
lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1493_ = lean_apply_1(v_f_1486_, v_x1_1490_);
lean_inc(v_toBind_1487_);
v___x_1494_ = lean_apply_4(v_toBind_1487_, lean_box(0), lean_box(0), v___x_1493_, v___f_1488_);
v___x_1495_ = lean_apply_4(v_toBind_1487_, lean_box(0), lean_box(0), v___x_1494_, v___f_1489_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed(lean_object* v_f_1496_, lean_object* v_toBind_1497_, lean_object* v___f_1498_, lean_object* v___f_1499_, lean_object* v_x1_1500_, lean_object* v_x2_1501_, lean_object* v_x3_1502_){
_start:
{
lean_object* v_res_1503_; 
v_res_1503_ = l_Std_IterM_findSomeM_x3f___redArg___lam__2(v_f_1496_, v_toBind_1497_, v___f_1498_, v___f_1499_, v_x1_1500_, v_x2_1501_, v_x3_1502_);
lean_dec(v_x3_1502_);
return v_res_1503_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___redArg(lean_object* v_inst_1504_, lean_object* v_inst_1505_, lean_object* v_it_1506_, lean_object* v_f_1507_){
_start:
{
lean_object* v_toApplicative_1508_; lean_object* v_toBind_1509_; lean_object* v_toPure_1510_; lean_object* v___f_1511_; lean_object* v___f_1512_; lean_object* v___x_1513_; lean_object* v___f_1514_; lean_object* v___f_1515_; lean_object* v___x_1516_; 
v_toApplicative_1508_ = lean_ctor_get(v_inst_1504_, 0);
lean_inc_ref(v_toApplicative_1508_);
v_toBind_1509_ = lean_ctor_get(v_inst_1504_, 1);
lean_inc_n(v_toBind_1509_, 2);
lean_dec_ref(v_inst_1504_);
v_toPure_1510_ = lean_ctor_get(v_toApplicative_1508_, 1);
lean_inc_n(v_toPure_1510_, 2);
lean_dec_ref(v_toApplicative_1508_);
v___f_1511_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1511_, 0, v_toBind_1509_);
v___f_1512_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1512_, 0, v_toPure_1510_);
v___x_1513_ = lean_box(0);
v___f_1514_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1514_, 0, v___x_1513_);
lean_closure_set(v___f_1514_, 1, v_toPure_1510_);
v___f_1515_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1515_, 0, v_f_1507_);
lean_closure_set(v___f_1515_, 1, v_toBind_1509_);
lean_closure_set(v___f_1515_, 2, v___f_1514_);
lean_closure_set(v___f_1515_, 3, v___f_1512_);
v___x_1516_ = lean_apply_6(v_inst_1505_, v___f_1511_, lean_box(0), lean_box(0), v_it_1506_, v___x_1513_, v___f_1515_);
return v___x_1516_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f(lean_object* v_00_u03b1_1517_, lean_object* v_00_u03b2_1518_, lean_object* v_00_u03b3_1519_, lean_object* v_m_1520_, lean_object* v_inst_1521_, lean_object* v_inst_1522_, lean_object* v_inst_1523_, lean_object* v_it_1524_, lean_object* v_f_1525_){
_start:
{
lean_object* v_toApplicative_1526_; lean_object* v_toBind_1527_; lean_object* v_toPure_1528_; lean_object* v___f_1529_; lean_object* v___f_1530_; lean_object* v___x_1531_; lean_object* v___f_1532_; lean_object* v___f_1533_; lean_object* v___x_1534_; 
v_toApplicative_1526_ = lean_ctor_get(v_inst_1521_, 0);
lean_inc_ref(v_toApplicative_1526_);
v_toBind_1527_ = lean_ctor_get(v_inst_1521_, 1);
lean_inc_n(v_toBind_1527_, 2);
lean_dec_ref(v_inst_1521_);
v_toPure_1528_ = lean_ctor_get(v_toApplicative_1526_, 1);
lean_inc_n(v_toPure_1528_, 2);
lean_dec_ref(v_toApplicative_1526_);
v___f_1529_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1529_, 0, v_toBind_1527_);
v___f_1530_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1530_, 0, v_toPure_1528_);
v___x_1531_ = lean_box(0);
v___f_1532_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1532_, 0, v___x_1531_);
lean_closure_set(v___f_1532_, 1, v_toPure_1528_);
v___f_1533_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1533_, 0, v_f_1525_);
lean_closure_set(v___f_1533_, 1, v_toBind_1527_);
lean_closure_set(v___f_1533_, 2, v___f_1532_);
lean_closure_set(v___f_1533_, 3, v___f_1530_);
v___x_1534_ = lean_apply_6(v_inst_1523_, v___f_1529_, lean_box(0), lean_box(0), v_it_1524_, v___x_1531_, v___f_1533_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSomeM_x3f___boxed(lean_object* v_00_u03b1_1535_, lean_object* v_00_u03b2_1536_, lean_object* v_00_u03b3_1537_, lean_object* v_m_1538_, lean_object* v_inst_1539_, lean_object* v_inst_1540_, lean_object* v_inst_1541_, lean_object* v_it_1542_, lean_object* v_f_1543_){
_start:
{
lean_object* v_res_1544_; 
v_res_1544_ = l_Std_IterM_findSomeM_x3f(v_00_u03b1_1535_, v_00_u03b2_1536_, v_00_u03b3_1537_, v_m_1538_, v_inst_1539_, v_inst_1540_, v_inst_1541_, v_it_1542_, v_f_1543_);
lean_dec(v_inst_1540_);
return v_res_1544_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSomeM_x3f___redArg(lean_object* v_inst_1545_, lean_object* v_inst_1546_, lean_object* v_it_1547_, lean_object* v_f_1548_){
_start:
{
lean_object* v_toApplicative_1549_; lean_object* v_toBind_1550_; lean_object* v_toPure_1551_; lean_object* v___f_1552_; lean_object* v___f_1553_; lean_object* v___x_1554_; lean_object* v___f_1555_; lean_object* v___f_1556_; lean_object* v___x_1557_; 
v_toApplicative_1549_ = lean_ctor_get(v_inst_1545_, 0);
lean_inc_ref(v_toApplicative_1549_);
v_toBind_1550_ = lean_ctor_get(v_inst_1545_, 1);
lean_inc_n(v_toBind_1550_, 2);
lean_dec_ref(v_inst_1545_);
v_toPure_1551_ = lean_ctor_get(v_toApplicative_1549_, 1);
lean_inc_n(v_toPure_1551_, 2);
lean_dec_ref(v_toApplicative_1549_);
v___f_1552_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1552_, 0, v_toBind_1550_);
v___f_1553_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1553_, 0, v_toPure_1551_);
v___x_1554_ = lean_box(0);
v___f_1555_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1555_, 0, v___x_1554_);
lean_closure_set(v___f_1555_, 1, v_toPure_1551_);
v___f_1556_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1556_, 0, v_f_1548_);
lean_closure_set(v___f_1556_, 1, v_toBind_1550_);
lean_closure_set(v___f_1556_, 2, v___f_1555_);
lean_closure_set(v___f_1556_, 3, v___f_1553_);
v___x_1557_ = lean_apply_6(v_inst_1546_, v___f_1552_, lean_box(0), lean_box(0), v_it_1547_, v___x_1554_, v___f_1556_);
return v___x_1557_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSomeM_x3f(lean_object* v_00_u03b1_1558_, lean_object* v_00_u03b2_1559_, lean_object* v_00_u03b3_1560_, lean_object* v_m_1561_, lean_object* v_inst_1562_, lean_object* v_inst_1563_, lean_object* v_inst_1564_, lean_object* v_it_1565_, lean_object* v_f_1566_){
_start:
{
lean_object* v_toApplicative_1567_; lean_object* v_toBind_1568_; lean_object* v_toPure_1569_; lean_object* v___f_1570_; lean_object* v___f_1571_; lean_object* v___x_1572_; lean_object* v___f_1573_; lean_object* v___f_1574_; lean_object* v___x_1575_; 
v_toApplicative_1567_ = lean_ctor_get(v_inst_1562_, 0);
lean_inc_ref(v_toApplicative_1567_);
v_toBind_1568_ = lean_ctor_get(v_inst_1562_, 1);
lean_inc_n(v_toBind_1568_, 2);
lean_dec_ref(v_inst_1562_);
v_toPure_1569_ = lean_ctor_get(v_toApplicative_1567_, 1);
lean_inc_n(v_toPure_1569_, 2);
lean_dec_ref(v_toApplicative_1567_);
v___f_1570_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1570_, 0, v_toBind_1568_);
v___f_1571_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1571_, 0, v_toPure_1569_);
v___x_1572_ = lean_box(0);
v___f_1573_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1573_, 0, v___x_1572_);
lean_closure_set(v___f_1573_, 1, v_toPure_1569_);
v___f_1574_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1574_, 0, v_f_1566_);
lean_closure_set(v___f_1574_, 1, v_toBind_1568_);
lean_closure_set(v___f_1574_, 2, v___f_1573_);
lean_closure_set(v___f_1574_, 3, v___f_1571_);
v___x_1575_ = lean_apply_6(v_inst_1564_, v___f_1570_, lean_box(0), lean_box(0), v_it_1565_, v___x_1572_, v___f_1574_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSomeM_x3f___boxed(lean_object* v_00_u03b1_1576_, lean_object* v_00_u03b2_1577_, lean_object* v_00_u03b3_1578_, lean_object* v_m_1579_, lean_object* v_inst_1580_, lean_object* v_inst_1581_, lean_object* v_inst_1582_, lean_object* v_it_1583_, lean_object* v_f_1584_){
_start:
{
lean_object* v_res_1585_; 
v_res_1585_ = l_Std_IterM_Partial_findSomeM_x3f(v_00_u03b1_1576_, v_00_u03b2_1577_, v_00_u03b3_1578_, v_m_1579_, v_inst_1580_, v_inst_1581_, v_inst_1582_, v_it_1583_, v_f_1584_);
lean_dec(v_inst_1581_);
return v_res_1585_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSomeM_x3f___redArg(lean_object* v_inst_1586_, lean_object* v_inst_1587_, lean_object* v_it_1588_, lean_object* v_f_1589_){
_start:
{
lean_object* v_toApplicative_1590_; lean_object* v_toBind_1591_; lean_object* v_toPure_1592_; lean_object* v___f_1593_; lean_object* v___f_1594_; lean_object* v___x_1595_; lean_object* v___f_1596_; lean_object* v___f_1597_; lean_object* v___x_1598_; 
v_toApplicative_1590_ = lean_ctor_get(v_inst_1586_, 0);
lean_inc_ref(v_toApplicative_1590_);
v_toBind_1591_ = lean_ctor_get(v_inst_1586_, 1);
lean_inc_n(v_toBind_1591_, 2);
lean_dec_ref(v_inst_1586_);
v_toPure_1592_ = lean_ctor_get(v_toApplicative_1590_, 1);
lean_inc_n(v_toPure_1592_, 2);
lean_dec_ref(v_toApplicative_1590_);
v___f_1593_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1593_, 0, v_toBind_1591_);
v___f_1594_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1594_, 0, v_toPure_1592_);
v___x_1595_ = lean_box(0);
v___f_1596_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1596_, 0, v___x_1595_);
lean_closure_set(v___f_1596_, 1, v_toPure_1592_);
v___f_1597_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1597_, 0, v_f_1589_);
lean_closure_set(v___f_1597_, 1, v_toBind_1591_);
lean_closure_set(v___f_1597_, 2, v___f_1596_);
lean_closure_set(v___f_1597_, 3, v___f_1594_);
v___x_1598_ = lean_apply_6(v_inst_1587_, v___f_1593_, lean_box(0), lean_box(0), v_it_1588_, v___x_1595_, v___f_1597_);
return v___x_1598_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSomeM_x3f(lean_object* v_00_u03b1_1599_, lean_object* v_00_u03b2_1600_, lean_object* v_00_u03b3_1601_, lean_object* v_m_1602_, lean_object* v_inst_1603_, lean_object* v_inst_1604_, lean_object* v_inst_1605_, lean_object* v_inst_1606_, lean_object* v_it_1607_, lean_object* v_f_1608_){
_start:
{
lean_object* v_toApplicative_1609_; lean_object* v_toBind_1610_; lean_object* v_toPure_1611_; lean_object* v___f_1612_; lean_object* v___f_1613_; lean_object* v___x_1614_; lean_object* v___f_1615_; lean_object* v___f_1616_; lean_object* v___x_1617_; 
v_toApplicative_1609_ = lean_ctor_get(v_inst_1603_, 0);
lean_inc_ref(v_toApplicative_1609_);
v_toBind_1610_ = lean_ctor_get(v_inst_1603_, 1);
lean_inc_n(v_toBind_1610_, 2);
lean_dec_ref(v_inst_1603_);
v_toPure_1611_ = lean_ctor_get(v_toApplicative_1609_, 1);
lean_inc_n(v_toPure_1611_, 2);
lean_dec_ref(v_toApplicative_1609_);
v___f_1612_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1612_, 0, v_toBind_1610_);
v___f_1613_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1613_, 0, v_toPure_1611_);
v___x_1614_ = lean_box(0);
v___f_1615_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1615_, 0, v___x_1614_);
lean_closure_set(v___f_1615_, 1, v_toPure_1611_);
v___f_1616_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__2___boxed), 7, 4);
lean_closure_set(v___f_1616_, 0, v_f_1608_);
lean_closure_set(v___f_1616_, 1, v_toBind_1610_);
lean_closure_set(v___f_1616_, 2, v___f_1615_);
lean_closure_set(v___f_1616_, 3, v___f_1613_);
v___x_1617_ = lean_apply_6(v_inst_1605_, v___f_1612_, lean_box(0), lean_box(0), v_it_1607_, v___x_1614_, v___f_1616_);
return v___x_1617_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSomeM_x3f___boxed(lean_object* v_00_u03b1_1618_, lean_object* v_00_u03b2_1619_, lean_object* v_00_u03b3_1620_, lean_object* v_m_1621_, lean_object* v_inst_1622_, lean_object* v_inst_1623_, lean_object* v_inst_1624_, lean_object* v_inst_1625_, lean_object* v_it_1626_, lean_object* v_f_1627_){
_start:
{
lean_object* v_res_1628_; 
v_res_1628_ = l_Std_IterM_Total_findSomeM_x3f(v_00_u03b1_1618_, v_00_u03b2_1619_, v_00_u03b3_1620_, v_m_1621_, v_inst_1622_, v_inst_1623_, v_inst_1624_, v_inst_1625_, v_it_1626_, v_f_1627_);
lean_dec(v_inst_1623_);
return v_res_1628_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f___redArg___lam__3(lean_object* v_f_1629_, lean_object* v_toPure_1630_, lean_object* v_toBind_1631_, lean_object* v___f_1632_, lean_object* v___f_1633_, lean_object* v_x1_1634_, lean_object* v_x2_1635_, lean_object* v_x3_1636_){
_start:
{
lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; 
v___x_1637_ = lean_apply_1(v_f_1629_, v_x1_1634_);
v___x_1638_ = lean_apply_2(v_toPure_1630_, lean_box(0), v___x_1637_);
lean_inc(v_toBind_1631_);
v___x_1639_ = lean_apply_4(v_toBind_1631_, lean_box(0), lean_box(0), v___x_1638_, v___f_1632_);
v___x_1640_ = lean_apply_4(v_toBind_1631_, lean_box(0), lean_box(0), v___x_1639_, v___f_1633_);
return v___x_1640_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f___redArg___lam__3___boxed(lean_object* v_f_1641_, lean_object* v_toPure_1642_, lean_object* v_toBind_1643_, lean_object* v___f_1644_, lean_object* v___f_1645_, lean_object* v_x1_1646_, lean_object* v_x2_1647_, lean_object* v_x3_1648_){
_start:
{
lean_object* v_res_1649_; 
v_res_1649_ = l_Std_IterM_findSome_x3f___redArg___lam__3(v_f_1641_, v_toPure_1642_, v_toBind_1643_, v___f_1644_, v___f_1645_, v_x1_1646_, v_x2_1647_, v_x3_1648_);
lean_dec(v_x3_1648_);
return v_res_1649_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f___redArg(lean_object* v_inst_1650_, lean_object* v_inst_1651_, lean_object* v_it_1652_, lean_object* v_f_1653_){
_start:
{
lean_object* v_toApplicative_1654_; lean_object* v_toBind_1655_; lean_object* v_toPure_1656_; lean_object* v___f_1657_; lean_object* v___f_1658_; lean_object* v___x_1659_; lean_object* v___f_1660_; lean_object* v___f_1661_; lean_object* v___x_1662_; 
v_toApplicative_1654_ = lean_ctor_get(v_inst_1650_, 0);
lean_inc_ref(v_toApplicative_1654_);
v_toBind_1655_ = lean_ctor_get(v_inst_1650_, 1);
lean_inc_n(v_toBind_1655_, 2);
lean_dec_ref(v_inst_1650_);
v_toPure_1656_ = lean_ctor_get(v_toApplicative_1654_, 1);
lean_inc_n(v_toPure_1656_, 3);
lean_dec_ref(v_toApplicative_1654_);
v___f_1657_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1657_, 0, v_toBind_1655_);
v___f_1658_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1658_, 0, v_toPure_1656_);
v___x_1659_ = lean_box(0);
v___f_1660_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1660_, 0, v___x_1659_);
lean_closure_set(v___f_1660_, 1, v_toPure_1656_);
v___f_1661_ = lean_alloc_closure((void*)(l_Std_IterM_findSome_x3f___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1661_, 0, v_f_1653_);
lean_closure_set(v___f_1661_, 1, v_toPure_1656_);
lean_closure_set(v___f_1661_, 2, v_toBind_1655_);
lean_closure_set(v___f_1661_, 3, v___f_1660_);
lean_closure_set(v___f_1661_, 4, v___f_1658_);
v___x_1662_ = lean_apply_6(v_inst_1651_, v___f_1657_, lean_box(0), lean_box(0), v_it_1652_, v___x_1659_, v___f_1661_);
return v___x_1662_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f(lean_object* v_00_u03b1_1663_, lean_object* v_00_u03b2_1664_, lean_object* v_00_u03b3_1665_, lean_object* v_m_1666_, lean_object* v_inst_1667_, lean_object* v_inst_1668_, lean_object* v_inst_1669_, lean_object* v_it_1670_, lean_object* v_f_1671_){
_start:
{
lean_object* v_toApplicative_1672_; lean_object* v_toBind_1673_; lean_object* v_toPure_1674_; lean_object* v___f_1675_; lean_object* v___f_1676_; lean_object* v___x_1677_; lean_object* v___f_1678_; lean_object* v___f_1679_; lean_object* v___x_1680_; 
v_toApplicative_1672_ = lean_ctor_get(v_inst_1667_, 0);
lean_inc_ref(v_toApplicative_1672_);
v_toBind_1673_ = lean_ctor_get(v_inst_1667_, 1);
lean_inc_n(v_toBind_1673_, 2);
lean_dec_ref(v_inst_1667_);
v_toPure_1674_ = lean_ctor_get(v_toApplicative_1672_, 1);
lean_inc_n(v_toPure_1674_, 3);
lean_dec_ref(v_toApplicative_1672_);
v___f_1675_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1675_, 0, v_toBind_1673_);
v___f_1676_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1676_, 0, v_toPure_1674_);
v___x_1677_ = lean_box(0);
v___f_1678_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1678_, 0, v___x_1677_);
lean_closure_set(v___f_1678_, 1, v_toPure_1674_);
v___f_1679_ = lean_alloc_closure((void*)(l_Std_IterM_findSome_x3f___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1679_, 0, v_f_1671_);
lean_closure_set(v___f_1679_, 1, v_toPure_1674_);
lean_closure_set(v___f_1679_, 2, v_toBind_1673_);
lean_closure_set(v___f_1679_, 3, v___f_1678_);
lean_closure_set(v___f_1679_, 4, v___f_1676_);
v___x_1680_ = lean_apply_6(v_inst_1669_, v___f_1675_, lean_box(0), lean_box(0), v_it_1670_, v___x_1677_, v___f_1679_);
return v___x_1680_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findSome_x3f___boxed(lean_object* v_00_u03b1_1681_, lean_object* v_00_u03b2_1682_, lean_object* v_00_u03b3_1683_, lean_object* v_m_1684_, lean_object* v_inst_1685_, lean_object* v_inst_1686_, lean_object* v_inst_1687_, lean_object* v_it_1688_, lean_object* v_f_1689_){
_start:
{
lean_object* v_res_1690_; 
v_res_1690_ = l_Std_IterM_findSome_x3f(v_00_u03b1_1681_, v_00_u03b2_1682_, v_00_u03b3_1683_, v_m_1684_, v_inst_1685_, v_inst_1686_, v_inst_1687_, v_it_1688_, v_f_1689_);
lean_dec(v_inst_1686_);
return v_res_1690_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSome_x3f___redArg(lean_object* v_inst_1691_, lean_object* v_inst_1692_, lean_object* v_it_1693_, lean_object* v_f_1694_){
_start:
{
lean_object* v_toApplicative_1695_; lean_object* v_toBind_1696_; lean_object* v_toPure_1697_; lean_object* v___f_1698_; lean_object* v___f_1699_; lean_object* v___x_1700_; lean_object* v___f_1701_; lean_object* v___f_1702_; lean_object* v___x_1703_; 
v_toApplicative_1695_ = lean_ctor_get(v_inst_1691_, 0);
lean_inc_ref(v_toApplicative_1695_);
v_toBind_1696_ = lean_ctor_get(v_inst_1691_, 1);
lean_inc_n(v_toBind_1696_, 2);
lean_dec_ref(v_inst_1691_);
v_toPure_1697_ = lean_ctor_get(v_toApplicative_1695_, 1);
lean_inc_n(v_toPure_1697_, 3);
lean_dec_ref(v_toApplicative_1695_);
v___f_1698_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1698_, 0, v_toBind_1696_);
v___f_1699_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1699_, 0, v_toPure_1697_);
v___x_1700_ = lean_box(0);
v___f_1701_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1701_, 0, v___x_1700_);
lean_closure_set(v___f_1701_, 1, v_toPure_1697_);
v___f_1702_ = lean_alloc_closure((void*)(l_Std_IterM_findSome_x3f___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1702_, 0, v_f_1694_);
lean_closure_set(v___f_1702_, 1, v_toPure_1697_);
lean_closure_set(v___f_1702_, 2, v_toBind_1696_);
lean_closure_set(v___f_1702_, 3, v___f_1701_);
lean_closure_set(v___f_1702_, 4, v___f_1699_);
v___x_1703_ = lean_apply_6(v_inst_1692_, v___f_1698_, lean_box(0), lean_box(0), v_it_1693_, v___x_1700_, v___f_1702_);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSome_x3f(lean_object* v_00_u03b1_1704_, lean_object* v_00_u03b2_1705_, lean_object* v_00_u03b3_1706_, lean_object* v_m_1707_, lean_object* v_inst_1708_, lean_object* v_inst_1709_, lean_object* v_inst_1710_, lean_object* v_it_1711_, lean_object* v_f_1712_){
_start:
{
lean_object* v_toApplicative_1713_; lean_object* v_toBind_1714_; lean_object* v_toPure_1715_; lean_object* v___f_1716_; lean_object* v___f_1717_; lean_object* v___x_1718_; lean_object* v___f_1719_; lean_object* v___f_1720_; lean_object* v___x_1721_; 
v_toApplicative_1713_ = lean_ctor_get(v_inst_1708_, 0);
lean_inc_ref(v_toApplicative_1713_);
v_toBind_1714_ = lean_ctor_get(v_inst_1708_, 1);
lean_inc_n(v_toBind_1714_, 2);
lean_dec_ref(v_inst_1708_);
v_toPure_1715_ = lean_ctor_get(v_toApplicative_1713_, 1);
lean_inc_n(v_toPure_1715_, 3);
lean_dec_ref(v_toApplicative_1713_);
v___f_1716_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1716_, 0, v_toBind_1714_);
v___f_1717_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1717_, 0, v_toPure_1715_);
v___x_1718_ = lean_box(0);
v___f_1719_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1719_, 0, v___x_1718_);
lean_closure_set(v___f_1719_, 1, v_toPure_1715_);
v___f_1720_ = lean_alloc_closure((void*)(l_Std_IterM_findSome_x3f___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1720_, 0, v_f_1712_);
lean_closure_set(v___f_1720_, 1, v_toPure_1715_);
lean_closure_set(v___f_1720_, 2, v_toBind_1714_);
lean_closure_set(v___f_1720_, 3, v___f_1719_);
lean_closure_set(v___f_1720_, 4, v___f_1717_);
v___x_1721_ = lean_apply_6(v_inst_1710_, v___f_1716_, lean_box(0), lean_box(0), v_it_1711_, v___x_1718_, v___f_1720_);
return v___x_1721_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findSome_x3f___boxed(lean_object* v_00_u03b1_1722_, lean_object* v_00_u03b2_1723_, lean_object* v_00_u03b3_1724_, lean_object* v_m_1725_, lean_object* v_inst_1726_, lean_object* v_inst_1727_, lean_object* v_inst_1728_, lean_object* v_it_1729_, lean_object* v_f_1730_){
_start:
{
lean_object* v_res_1731_; 
v_res_1731_ = l_Std_IterM_Partial_findSome_x3f(v_00_u03b1_1722_, v_00_u03b2_1723_, v_00_u03b3_1724_, v_m_1725_, v_inst_1726_, v_inst_1727_, v_inst_1728_, v_it_1729_, v_f_1730_);
lean_dec(v_inst_1727_);
return v_res_1731_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSome_x3f___redArg(lean_object* v_inst_1732_, lean_object* v_inst_1733_, lean_object* v_it_1734_, lean_object* v_f_1735_){
_start:
{
lean_object* v_toApplicative_1736_; lean_object* v_toBind_1737_; lean_object* v_toPure_1738_; lean_object* v___f_1739_; lean_object* v___f_1740_; lean_object* v___x_1741_; lean_object* v___f_1742_; lean_object* v___f_1743_; lean_object* v___x_1744_; 
v_toApplicative_1736_ = lean_ctor_get(v_inst_1732_, 0);
lean_inc_ref(v_toApplicative_1736_);
v_toBind_1737_ = lean_ctor_get(v_inst_1732_, 1);
lean_inc_n(v_toBind_1737_, 2);
lean_dec_ref(v_inst_1732_);
v_toPure_1738_ = lean_ctor_get(v_toApplicative_1736_, 1);
lean_inc_n(v_toPure_1738_, 3);
lean_dec_ref(v_toApplicative_1736_);
v___f_1739_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1739_, 0, v_toBind_1737_);
v___f_1740_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1740_, 0, v_toPure_1738_);
v___x_1741_ = lean_box(0);
v___f_1742_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1742_, 0, v___x_1741_);
lean_closure_set(v___f_1742_, 1, v_toPure_1738_);
v___f_1743_ = lean_alloc_closure((void*)(l_Std_IterM_findSome_x3f___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1743_, 0, v_f_1735_);
lean_closure_set(v___f_1743_, 1, v_toPure_1738_);
lean_closure_set(v___f_1743_, 2, v_toBind_1737_);
lean_closure_set(v___f_1743_, 3, v___f_1742_);
lean_closure_set(v___f_1743_, 4, v___f_1740_);
v___x_1744_ = lean_apply_6(v_inst_1733_, v___f_1739_, lean_box(0), lean_box(0), v_it_1734_, v___x_1741_, v___f_1743_);
return v___x_1744_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSome_x3f(lean_object* v_00_u03b1_1745_, lean_object* v_00_u03b2_1746_, lean_object* v_00_u03b3_1747_, lean_object* v_m_1748_, lean_object* v_inst_1749_, lean_object* v_inst_1750_, lean_object* v_inst_1751_, lean_object* v_inst_1752_, lean_object* v_it_1753_, lean_object* v_f_1754_){
_start:
{
lean_object* v_toApplicative_1755_; lean_object* v_toBind_1756_; lean_object* v_toPure_1757_; lean_object* v___f_1758_; lean_object* v___f_1759_; lean_object* v___x_1760_; lean_object* v___f_1761_; lean_object* v___f_1762_; lean_object* v___x_1763_; 
v_toApplicative_1755_ = lean_ctor_get(v_inst_1749_, 0);
lean_inc_ref(v_toApplicative_1755_);
v_toBind_1756_ = lean_ctor_get(v_inst_1749_, 1);
lean_inc_n(v_toBind_1756_, 2);
lean_dec_ref(v_inst_1749_);
v_toPure_1757_ = lean_ctor_get(v_toApplicative_1755_, 1);
lean_inc_n(v_toPure_1757_, 3);
lean_dec_ref(v_toApplicative_1755_);
v___f_1758_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1758_, 0, v_toBind_1756_);
v___f_1759_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1759_, 0, v_toPure_1757_);
v___x_1760_ = lean_box(0);
v___f_1761_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1761_, 0, v___x_1760_);
lean_closure_set(v___f_1761_, 1, v_toPure_1757_);
v___f_1762_ = lean_alloc_closure((void*)(l_Std_IterM_findSome_x3f___redArg___lam__3___boxed), 8, 5);
lean_closure_set(v___f_1762_, 0, v_f_1754_);
lean_closure_set(v___f_1762_, 1, v_toPure_1757_);
lean_closure_set(v___f_1762_, 2, v_toBind_1756_);
lean_closure_set(v___f_1762_, 3, v___f_1761_);
lean_closure_set(v___f_1762_, 4, v___f_1759_);
v___x_1763_ = lean_apply_6(v_inst_1751_, v___f_1758_, lean_box(0), lean_box(0), v_it_1753_, v___x_1760_, v___f_1762_);
return v___x_1763_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findSome_x3f___boxed(lean_object* v_00_u03b1_1764_, lean_object* v_00_u03b2_1765_, lean_object* v_00_u03b3_1766_, lean_object* v_m_1767_, lean_object* v_inst_1768_, lean_object* v_inst_1769_, lean_object* v_inst_1770_, lean_object* v_inst_1771_, lean_object* v_it_1772_, lean_object* v_f_1773_){
_start:
{
lean_object* v_res_1774_; 
v_res_1774_ = l_Std_IterM_Total_findSome_x3f(v_00_u03b1_1764_, v_00_u03b2_1765_, v_00_u03b3_1766_, v_m_1767_, v_inst_1768_, v_inst_1769_, v_inst_1770_, v_inst_1771_, v_it_1772_, v_f_1773_);
lean_dec(v_inst_1769_);
return v_res_1774_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg___lam__3(lean_object* v_toPure_1775_, lean_object* v___x_1776_, lean_object* v_x1_1777_, uint8_t v_____do__lift_1778_){
_start:
{
if (v_____do__lift_1778_ == 0)
{
lean_object* v___x_1779_; 
lean_dec(v_x1_1777_);
v___x_1779_ = lean_apply_2(v_toPure_1775_, lean_box(0), v___x_1776_);
return v___x_1779_;
}
else
{
lean_object* v___x_1780_; lean_object* v___x_1781_; 
lean_dec(v___x_1776_);
v___x_1780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1780_, 0, v_x1_1777_);
v___x_1781_ = lean_apply_2(v_toPure_1775_, lean_box(0), v___x_1780_);
return v___x_1781_;
}
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg___lam__3___boxed(lean_object* v_toPure_1782_, lean_object* v___x_1783_, lean_object* v_x1_1784_, lean_object* v_____do__lift_1785_){
_start:
{
uint8_t v_____do__lift_169__boxed_1786_; lean_object* v_res_1787_; 
v_____do__lift_169__boxed_1786_ = lean_unbox(v_____do__lift_1785_);
v_res_1787_ = l_Std_IterM_findM_x3f___redArg___lam__3(v_toPure_1782_, v___x_1783_, v_x1_1784_, v_____do__lift_169__boxed_1786_);
return v_res_1787_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg___lam__0(lean_object* v_toPure_1788_, lean_object* v___x_1789_, lean_object* v_f_1790_, lean_object* v_toBind_1791_, lean_object* v___f_1792_, lean_object* v___f_1793_, lean_object* v_x1_1794_, lean_object* v_x2_1795_, lean_object* v_x3_1796_){
_start:
{
lean_object* v___f_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
lean_inc(v_x1_1794_);
v___f_1797_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1797_, 0, v_toPure_1788_);
lean_closure_set(v___f_1797_, 1, v___x_1789_);
lean_closure_set(v___f_1797_, 2, v_x1_1794_);
v___x_1798_ = lean_apply_1(v_f_1790_, v_x1_1794_);
lean_inc_n(v_toBind_1791_, 2);
v___x_1799_ = lean_apply_4(v_toBind_1791_, lean_box(0), lean_box(0), v___x_1798_, v___f_1797_);
v___x_1800_ = lean_apply_4(v_toBind_1791_, lean_box(0), lean_box(0), v___x_1799_, v___f_1792_);
v___x_1801_ = lean_apply_4(v_toBind_1791_, lean_box(0), lean_box(0), v___x_1800_, v___f_1793_);
return v___x_1801_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg___lam__0___boxed(lean_object* v_toPure_1802_, lean_object* v___x_1803_, lean_object* v_f_1804_, lean_object* v_toBind_1805_, lean_object* v___f_1806_, lean_object* v___f_1807_, lean_object* v_x1_1808_, lean_object* v_x2_1809_, lean_object* v_x3_1810_){
_start:
{
lean_object* v_res_1811_; 
v_res_1811_ = l_Std_IterM_findM_x3f___redArg___lam__0(v_toPure_1802_, v___x_1803_, v_f_1804_, v_toBind_1805_, v___f_1806_, v___f_1807_, v_x1_1808_, v_x2_1809_, v_x3_1810_);
lean_dec(v_x3_1810_);
return v_res_1811_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___redArg(lean_object* v_inst_1812_, lean_object* v_inst_1813_, lean_object* v_it_1814_, lean_object* v_f_1815_){
_start:
{
lean_object* v_toApplicative_1816_; lean_object* v_toBind_1817_; lean_object* v_toPure_1818_; lean_object* v___f_1819_; lean_object* v___f_1820_; lean_object* v___x_1821_; lean_object* v___f_1822_; lean_object* v___f_1823_; lean_object* v___x_1824_; 
v_toApplicative_1816_ = lean_ctor_get(v_inst_1812_, 0);
lean_inc_ref(v_toApplicative_1816_);
v_toBind_1817_ = lean_ctor_get(v_inst_1812_, 1);
lean_inc_n(v_toBind_1817_, 2);
lean_dec_ref(v_inst_1812_);
v_toPure_1818_ = lean_ctor_get(v_toApplicative_1816_, 1);
lean_inc_n(v_toPure_1818_, 3);
lean_dec_ref(v_toApplicative_1816_);
v___f_1819_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1819_, 0, v_toBind_1817_);
v___f_1820_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1820_, 0, v_toPure_1818_);
v___x_1821_ = lean_box(0);
v___f_1822_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1822_, 0, v___x_1821_);
lean_closure_set(v___f_1822_, 1, v_toPure_1818_);
v___f_1823_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__0___boxed), 9, 6);
lean_closure_set(v___f_1823_, 0, v_toPure_1818_);
lean_closure_set(v___f_1823_, 1, v___x_1821_);
lean_closure_set(v___f_1823_, 2, v_f_1815_);
lean_closure_set(v___f_1823_, 3, v_toBind_1817_);
lean_closure_set(v___f_1823_, 4, v___f_1822_);
lean_closure_set(v___f_1823_, 5, v___f_1820_);
v___x_1824_ = lean_apply_6(v_inst_1813_, v___f_1819_, lean_box(0), lean_box(0), v_it_1814_, v___x_1821_, v___f_1823_);
return v___x_1824_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f(lean_object* v_00_u03b1_1825_, lean_object* v_00_u03b2_1826_, lean_object* v_m_1827_, lean_object* v_inst_1828_, lean_object* v_inst_1829_, lean_object* v_inst_1830_, lean_object* v_it_1831_, lean_object* v_f_1832_){
_start:
{
lean_object* v_toApplicative_1833_; lean_object* v_toBind_1834_; lean_object* v_toPure_1835_; lean_object* v___f_1836_; lean_object* v___f_1837_; lean_object* v___x_1838_; lean_object* v___f_1839_; lean_object* v___f_1840_; lean_object* v___x_1841_; 
v_toApplicative_1833_ = lean_ctor_get(v_inst_1828_, 0);
lean_inc_ref(v_toApplicative_1833_);
v_toBind_1834_ = lean_ctor_get(v_inst_1828_, 1);
lean_inc_n(v_toBind_1834_, 2);
lean_dec_ref(v_inst_1828_);
v_toPure_1835_ = lean_ctor_get(v_toApplicative_1833_, 1);
lean_inc_n(v_toPure_1835_, 3);
lean_dec_ref(v_toApplicative_1833_);
v___f_1836_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1836_, 0, v_toBind_1834_);
v___f_1837_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1837_, 0, v_toPure_1835_);
v___x_1838_ = lean_box(0);
v___f_1839_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1839_, 0, v___x_1838_);
lean_closure_set(v___f_1839_, 1, v_toPure_1835_);
v___f_1840_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__0___boxed), 9, 6);
lean_closure_set(v___f_1840_, 0, v_toPure_1835_);
lean_closure_set(v___f_1840_, 1, v___x_1838_);
lean_closure_set(v___f_1840_, 2, v_f_1832_);
lean_closure_set(v___f_1840_, 3, v_toBind_1834_);
lean_closure_set(v___f_1840_, 4, v___f_1839_);
lean_closure_set(v___f_1840_, 5, v___f_1837_);
v___x_1841_ = lean_apply_6(v_inst_1830_, v___f_1836_, lean_box(0), lean_box(0), v_it_1831_, v___x_1838_, v___f_1840_);
return v___x_1841_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_findM_x3f___boxed(lean_object* v_00_u03b1_1842_, lean_object* v_00_u03b2_1843_, lean_object* v_m_1844_, lean_object* v_inst_1845_, lean_object* v_inst_1846_, lean_object* v_inst_1847_, lean_object* v_it_1848_, lean_object* v_f_1849_){
_start:
{
lean_object* v_res_1850_; 
v_res_1850_ = l_Std_IterM_findM_x3f(v_00_u03b1_1842_, v_00_u03b2_1843_, v_m_1844_, v_inst_1845_, v_inst_1846_, v_inst_1847_, v_it_1848_, v_f_1849_);
lean_dec(v_inst_1846_);
return v_res_1850_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findM_x3f___redArg(lean_object* v_inst_1851_, lean_object* v_inst_1852_, lean_object* v_it_1853_, lean_object* v_f_1854_){
_start:
{
lean_object* v_toApplicative_1855_; lean_object* v_toBind_1856_; lean_object* v_toPure_1857_; lean_object* v___f_1858_; lean_object* v___f_1859_; lean_object* v___x_1860_; lean_object* v___f_1861_; lean_object* v___f_1862_; lean_object* v___x_1863_; 
v_toApplicative_1855_ = lean_ctor_get(v_inst_1851_, 0);
lean_inc_ref(v_toApplicative_1855_);
v_toBind_1856_ = lean_ctor_get(v_inst_1851_, 1);
lean_inc_n(v_toBind_1856_, 2);
lean_dec_ref(v_inst_1851_);
v_toPure_1857_ = lean_ctor_get(v_toApplicative_1855_, 1);
lean_inc_n(v_toPure_1857_, 3);
lean_dec_ref(v_toApplicative_1855_);
v___f_1858_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1858_, 0, v_toBind_1856_);
v___f_1859_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1859_, 0, v_toPure_1857_);
v___x_1860_ = lean_box(0);
v___f_1861_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1861_, 0, v___x_1860_);
lean_closure_set(v___f_1861_, 1, v_toPure_1857_);
v___f_1862_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__0___boxed), 9, 6);
lean_closure_set(v___f_1862_, 0, v_toPure_1857_);
lean_closure_set(v___f_1862_, 1, v___x_1860_);
lean_closure_set(v___f_1862_, 2, v_f_1854_);
lean_closure_set(v___f_1862_, 3, v_toBind_1856_);
lean_closure_set(v___f_1862_, 4, v___f_1861_);
lean_closure_set(v___f_1862_, 5, v___f_1859_);
v___x_1863_ = lean_apply_6(v_inst_1852_, v___f_1858_, lean_box(0), lean_box(0), v_it_1853_, v___x_1860_, v___f_1862_);
return v___x_1863_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findM_x3f(lean_object* v_00_u03b1_1864_, lean_object* v_00_u03b2_1865_, lean_object* v_m_1866_, lean_object* v_inst_1867_, lean_object* v_inst_1868_, lean_object* v_inst_1869_, lean_object* v_it_1870_, lean_object* v_f_1871_){
_start:
{
lean_object* v_toApplicative_1872_; lean_object* v_toBind_1873_; lean_object* v_toPure_1874_; lean_object* v___f_1875_; lean_object* v___f_1876_; lean_object* v___x_1877_; lean_object* v___f_1878_; lean_object* v___f_1879_; lean_object* v___x_1880_; 
v_toApplicative_1872_ = lean_ctor_get(v_inst_1867_, 0);
lean_inc_ref(v_toApplicative_1872_);
v_toBind_1873_ = lean_ctor_get(v_inst_1867_, 1);
lean_inc_n(v_toBind_1873_, 2);
lean_dec_ref(v_inst_1867_);
v_toPure_1874_ = lean_ctor_get(v_toApplicative_1872_, 1);
lean_inc_n(v_toPure_1874_, 3);
lean_dec_ref(v_toApplicative_1872_);
v___f_1875_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1875_, 0, v_toBind_1873_);
v___f_1876_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1876_, 0, v_toPure_1874_);
v___x_1877_ = lean_box(0);
v___f_1878_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1878_, 0, v___x_1877_);
lean_closure_set(v___f_1878_, 1, v_toPure_1874_);
v___f_1879_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__0___boxed), 9, 6);
lean_closure_set(v___f_1879_, 0, v_toPure_1874_);
lean_closure_set(v___f_1879_, 1, v___x_1877_);
lean_closure_set(v___f_1879_, 2, v_f_1871_);
lean_closure_set(v___f_1879_, 3, v_toBind_1873_);
lean_closure_set(v___f_1879_, 4, v___f_1878_);
lean_closure_set(v___f_1879_, 5, v___f_1876_);
v___x_1880_ = lean_apply_6(v_inst_1869_, v___f_1875_, lean_box(0), lean_box(0), v_it_1870_, v___x_1877_, v___f_1879_);
return v___x_1880_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_findM_x3f___boxed(lean_object* v_00_u03b1_1881_, lean_object* v_00_u03b2_1882_, lean_object* v_m_1883_, lean_object* v_inst_1884_, lean_object* v_inst_1885_, lean_object* v_inst_1886_, lean_object* v_it_1887_, lean_object* v_f_1888_){
_start:
{
lean_object* v_res_1889_; 
v_res_1889_ = l_Std_IterM_Partial_findM_x3f(v_00_u03b1_1881_, v_00_u03b2_1882_, v_m_1883_, v_inst_1884_, v_inst_1885_, v_inst_1886_, v_it_1887_, v_f_1888_);
lean_dec(v_inst_1885_);
return v_res_1889_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findM_x3f___redArg(lean_object* v_inst_1890_, lean_object* v_inst_1891_, lean_object* v_it_1892_, lean_object* v_f_1893_){
_start:
{
lean_object* v_toApplicative_1894_; lean_object* v_toBind_1895_; lean_object* v_toPure_1896_; lean_object* v___f_1897_; lean_object* v___f_1898_; lean_object* v___x_1899_; lean_object* v___f_1900_; lean_object* v___f_1901_; lean_object* v___x_1902_; 
v_toApplicative_1894_ = lean_ctor_get(v_inst_1890_, 0);
lean_inc_ref(v_toApplicative_1894_);
v_toBind_1895_ = lean_ctor_get(v_inst_1890_, 1);
lean_inc_n(v_toBind_1895_, 2);
lean_dec_ref(v_inst_1890_);
v_toPure_1896_ = lean_ctor_get(v_toApplicative_1894_, 1);
lean_inc_n(v_toPure_1896_, 3);
lean_dec_ref(v_toApplicative_1894_);
v___f_1897_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1897_, 0, v_toBind_1895_);
v___f_1898_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1898_, 0, v_toPure_1896_);
v___x_1899_ = lean_box(0);
v___f_1900_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1900_, 0, v___x_1899_);
lean_closure_set(v___f_1900_, 1, v_toPure_1896_);
v___f_1901_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__0___boxed), 9, 6);
lean_closure_set(v___f_1901_, 0, v_toPure_1896_);
lean_closure_set(v___f_1901_, 1, v___x_1899_);
lean_closure_set(v___f_1901_, 2, v_f_1893_);
lean_closure_set(v___f_1901_, 3, v_toBind_1895_);
lean_closure_set(v___f_1901_, 4, v___f_1900_);
lean_closure_set(v___f_1901_, 5, v___f_1898_);
v___x_1902_ = lean_apply_6(v_inst_1891_, v___f_1897_, lean_box(0), lean_box(0), v_it_1892_, v___x_1899_, v___f_1901_);
return v___x_1902_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findM_x3f(lean_object* v_00_u03b1_1903_, lean_object* v_00_u03b2_1904_, lean_object* v_m_1905_, lean_object* v_inst_1906_, lean_object* v_inst_1907_, lean_object* v_inst_1908_, lean_object* v_inst_1909_, lean_object* v_it_1910_, lean_object* v_f_1911_){
_start:
{
lean_object* v_toApplicative_1912_; lean_object* v_toBind_1913_; lean_object* v_toPure_1914_; lean_object* v___f_1915_; lean_object* v___f_1916_; lean_object* v___x_1917_; lean_object* v___f_1918_; lean_object* v___f_1919_; lean_object* v___x_1920_; 
v_toApplicative_1912_ = lean_ctor_get(v_inst_1906_, 0);
lean_inc_ref(v_toApplicative_1912_);
v_toBind_1913_ = lean_ctor_get(v_inst_1906_, 1);
lean_inc_n(v_toBind_1913_, 2);
lean_dec_ref(v_inst_1906_);
v_toPure_1914_ = lean_ctor_get(v_toApplicative_1912_, 1);
lean_inc_n(v_toPure_1914_, 3);
lean_dec_ref(v_toApplicative_1912_);
v___f_1915_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1915_, 0, v_toBind_1913_);
v___f_1916_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1916_, 0, v_toPure_1914_);
v___x_1917_ = lean_box(0);
v___f_1918_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1918_, 0, v___x_1917_);
lean_closure_set(v___f_1918_, 1, v_toPure_1914_);
v___f_1919_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__0___boxed), 9, 6);
lean_closure_set(v___f_1919_, 0, v_toPure_1914_);
lean_closure_set(v___f_1919_, 1, v___x_1917_);
lean_closure_set(v___f_1919_, 2, v_f_1911_);
lean_closure_set(v___f_1919_, 3, v_toBind_1913_);
lean_closure_set(v___f_1919_, 4, v___f_1918_);
lean_closure_set(v___f_1919_, 5, v___f_1916_);
v___x_1920_ = lean_apply_6(v_inst_1908_, v___f_1915_, lean_box(0), lean_box(0), v_it_1910_, v___x_1917_, v___f_1919_);
return v___x_1920_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_findM_x3f___boxed(lean_object* v_00_u03b1_1921_, lean_object* v_00_u03b2_1922_, lean_object* v_m_1923_, lean_object* v_inst_1924_, lean_object* v_inst_1925_, lean_object* v_inst_1926_, lean_object* v_inst_1927_, lean_object* v_it_1928_, lean_object* v_f_1929_){
_start:
{
lean_object* v_res_1930_; 
v_res_1930_ = l_Std_IterM_Total_findM_x3f(v_00_u03b1_1921_, v_00_u03b2_1922_, v_m_1923_, v_inst_1924_, v_inst_1925_, v_inst_1926_, v_inst_1927_, v_it_1928_, v_f_1929_);
lean_dec(v_inst_1925_);
return v_res_1930_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f___redArg___lam__4(lean_object* v_toPure_1931_, lean_object* v___x_1932_, lean_object* v_f_1933_, lean_object* v_toBind_1934_, lean_object* v___f_1935_, lean_object* v___f_1936_, lean_object* v_x1_1937_, lean_object* v_x2_1938_, lean_object* v_x3_1939_){
_start:
{
lean_object* v___f_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; 
lean_inc(v_x1_1937_);
lean_inc(v_toPure_1931_);
v___f_1940_ = lean_alloc_closure((void*)(l_Std_IterM_findM_x3f___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_1940_, 0, v_toPure_1931_);
lean_closure_set(v___f_1940_, 1, v___x_1932_);
lean_closure_set(v___f_1940_, 2, v_x1_1937_);
v___x_1941_ = lean_apply_1(v_f_1933_, v_x1_1937_);
v___x_1942_ = lean_apply_2(v_toPure_1931_, lean_box(0), v___x_1941_);
lean_inc_n(v_toBind_1934_, 2);
v___x_1943_ = lean_apply_4(v_toBind_1934_, lean_box(0), lean_box(0), v___x_1942_, v___f_1940_);
v___x_1944_ = lean_apply_4(v_toBind_1934_, lean_box(0), lean_box(0), v___x_1943_, v___f_1935_);
v___x_1945_ = lean_apply_4(v_toBind_1934_, lean_box(0), lean_box(0), v___x_1944_, v___f_1936_);
return v___x_1945_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f___redArg___lam__4___boxed(lean_object* v_toPure_1946_, lean_object* v___x_1947_, lean_object* v_f_1948_, lean_object* v_toBind_1949_, lean_object* v___f_1950_, lean_object* v___f_1951_, lean_object* v_x1_1952_, lean_object* v_x2_1953_, lean_object* v_x3_1954_){
_start:
{
lean_object* v_res_1955_; 
v_res_1955_ = l_Std_IterM_find_x3f___redArg___lam__4(v_toPure_1946_, v___x_1947_, v_f_1948_, v_toBind_1949_, v___f_1950_, v___f_1951_, v_x1_1952_, v_x2_1953_, v_x3_1954_);
lean_dec(v_x3_1954_);
return v_res_1955_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f___redArg(lean_object* v_inst_1956_, lean_object* v_inst_1957_, lean_object* v_it_1958_, lean_object* v_f_1959_){
_start:
{
lean_object* v_toApplicative_1960_; lean_object* v_toBind_1961_; lean_object* v_toPure_1962_; lean_object* v___f_1963_; lean_object* v___f_1964_; lean_object* v___x_1965_; lean_object* v___f_1966_; lean_object* v___f_1967_; lean_object* v___x_1968_; 
v_toApplicative_1960_ = lean_ctor_get(v_inst_1956_, 0);
lean_inc_ref(v_toApplicative_1960_);
v_toBind_1961_ = lean_ctor_get(v_inst_1956_, 1);
lean_inc_n(v_toBind_1961_, 2);
lean_dec_ref(v_inst_1956_);
v_toPure_1962_ = lean_ctor_get(v_toApplicative_1960_, 1);
lean_inc_n(v_toPure_1962_, 3);
lean_dec_ref(v_toApplicative_1960_);
v___f_1963_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1963_, 0, v_toBind_1961_);
v___f_1964_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1964_, 0, v_toPure_1962_);
v___x_1965_ = lean_box(0);
v___f_1966_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1966_, 0, v___x_1965_);
lean_closure_set(v___f_1966_, 1, v_toPure_1962_);
v___f_1967_ = lean_alloc_closure((void*)(l_Std_IterM_find_x3f___redArg___lam__4___boxed), 9, 6);
lean_closure_set(v___f_1967_, 0, v_toPure_1962_);
lean_closure_set(v___f_1967_, 1, v___x_1965_);
lean_closure_set(v___f_1967_, 2, v_f_1959_);
lean_closure_set(v___f_1967_, 3, v_toBind_1961_);
lean_closure_set(v___f_1967_, 4, v___f_1966_);
lean_closure_set(v___f_1967_, 5, v___f_1964_);
v___x_1968_ = lean_apply_6(v_inst_1957_, v___f_1963_, lean_box(0), lean_box(0), v_it_1958_, v___x_1965_, v___f_1967_);
return v___x_1968_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f(lean_object* v_00_u03b1_1969_, lean_object* v_00_u03b2_1970_, lean_object* v_m_1971_, lean_object* v_inst_1972_, lean_object* v_inst_1973_, lean_object* v_inst_1974_, lean_object* v_it_1975_, lean_object* v_f_1976_){
_start:
{
lean_object* v_toApplicative_1977_; lean_object* v_toBind_1978_; lean_object* v_toPure_1979_; lean_object* v___f_1980_; lean_object* v___f_1981_; lean_object* v___x_1982_; lean_object* v___f_1983_; lean_object* v___f_1984_; lean_object* v___x_1985_; 
v_toApplicative_1977_ = lean_ctor_get(v_inst_1972_, 0);
lean_inc_ref(v_toApplicative_1977_);
v_toBind_1978_ = lean_ctor_get(v_inst_1972_, 1);
lean_inc_n(v_toBind_1978_, 2);
lean_dec_ref(v_inst_1972_);
v_toPure_1979_ = lean_ctor_get(v_toApplicative_1977_, 1);
lean_inc_n(v_toPure_1979_, 3);
lean_dec_ref(v_toApplicative_1977_);
v___f_1980_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_1980_, 0, v_toBind_1978_);
v___f_1981_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_1981_, 0, v_toPure_1979_);
v___x_1982_ = lean_box(0);
v___f_1983_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1983_, 0, v___x_1982_);
lean_closure_set(v___f_1983_, 1, v_toPure_1979_);
v___f_1984_ = lean_alloc_closure((void*)(l_Std_IterM_find_x3f___redArg___lam__4___boxed), 9, 6);
lean_closure_set(v___f_1984_, 0, v_toPure_1979_);
lean_closure_set(v___f_1984_, 1, v___x_1982_);
lean_closure_set(v___f_1984_, 2, v_f_1976_);
lean_closure_set(v___f_1984_, 3, v_toBind_1978_);
lean_closure_set(v___f_1984_, 4, v___f_1983_);
lean_closure_set(v___f_1984_, 5, v___f_1981_);
v___x_1985_ = lean_apply_6(v_inst_1974_, v___f_1980_, lean_box(0), lean_box(0), v_it_1975_, v___x_1982_, v___f_1984_);
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_find_x3f___boxed(lean_object* v_00_u03b1_1986_, lean_object* v_00_u03b2_1987_, lean_object* v_m_1988_, lean_object* v_inst_1989_, lean_object* v_inst_1990_, lean_object* v_inst_1991_, lean_object* v_it_1992_, lean_object* v_f_1993_){
_start:
{
lean_object* v_res_1994_; 
v_res_1994_ = l_Std_IterM_find_x3f(v_00_u03b1_1986_, v_00_u03b2_1987_, v_m_1988_, v_inst_1989_, v_inst_1990_, v_inst_1991_, v_it_1992_, v_f_1993_);
lean_dec(v_inst_1990_);
return v_res_1994_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_find_x3f___redArg(lean_object* v_inst_1995_, lean_object* v_inst_1996_, lean_object* v_it_1997_, lean_object* v_f_1998_){
_start:
{
lean_object* v_toApplicative_1999_; lean_object* v_toBind_2000_; lean_object* v_toPure_2001_; lean_object* v___f_2002_; lean_object* v___f_2003_; lean_object* v___x_2004_; lean_object* v___f_2005_; lean_object* v___f_2006_; lean_object* v___x_2007_; 
v_toApplicative_1999_ = lean_ctor_get(v_inst_1995_, 0);
lean_inc_ref(v_toApplicative_1999_);
v_toBind_2000_ = lean_ctor_get(v_inst_1995_, 1);
lean_inc_n(v_toBind_2000_, 2);
lean_dec_ref(v_inst_1995_);
v_toPure_2001_ = lean_ctor_get(v_toApplicative_1999_, 1);
lean_inc_n(v_toPure_2001_, 3);
lean_dec_ref(v_toApplicative_1999_);
v___f_2002_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2002_, 0, v_toBind_2000_);
v___f_2003_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2003_, 0, v_toPure_2001_);
v___x_2004_ = lean_box(0);
v___f_2005_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2005_, 0, v___x_2004_);
lean_closure_set(v___f_2005_, 1, v_toPure_2001_);
v___f_2006_ = lean_alloc_closure((void*)(l_Std_IterM_find_x3f___redArg___lam__4___boxed), 9, 6);
lean_closure_set(v___f_2006_, 0, v_toPure_2001_);
lean_closure_set(v___f_2006_, 1, v___x_2004_);
lean_closure_set(v___f_2006_, 2, v_f_1998_);
lean_closure_set(v___f_2006_, 3, v_toBind_2000_);
lean_closure_set(v___f_2006_, 4, v___f_2005_);
lean_closure_set(v___f_2006_, 5, v___f_2003_);
v___x_2007_ = lean_apply_6(v_inst_1996_, v___f_2002_, lean_box(0), lean_box(0), v_it_1997_, v___x_2004_, v___f_2006_);
return v___x_2007_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_find_x3f(lean_object* v_00_u03b1_2008_, lean_object* v_00_u03b2_2009_, lean_object* v_m_2010_, lean_object* v_inst_2011_, lean_object* v_inst_2012_, lean_object* v_inst_2013_, lean_object* v_it_2014_, lean_object* v_f_2015_){
_start:
{
lean_object* v_toApplicative_2016_; lean_object* v_toBind_2017_; lean_object* v_toPure_2018_; lean_object* v___f_2019_; lean_object* v___f_2020_; lean_object* v___x_2021_; lean_object* v___f_2022_; lean_object* v___f_2023_; lean_object* v___x_2024_; 
v_toApplicative_2016_ = lean_ctor_get(v_inst_2011_, 0);
lean_inc_ref(v_toApplicative_2016_);
v_toBind_2017_ = lean_ctor_get(v_inst_2011_, 1);
lean_inc_n(v_toBind_2017_, 2);
lean_dec_ref(v_inst_2011_);
v_toPure_2018_ = lean_ctor_get(v_toApplicative_2016_, 1);
lean_inc_n(v_toPure_2018_, 3);
lean_dec_ref(v_toApplicative_2016_);
v___f_2019_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2019_, 0, v_toBind_2017_);
v___f_2020_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2020_, 0, v_toPure_2018_);
v___x_2021_ = lean_box(0);
v___f_2022_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2022_, 0, v___x_2021_);
lean_closure_set(v___f_2022_, 1, v_toPure_2018_);
v___f_2023_ = lean_alloc_closure((void*)(l_Std_IterM_find_x3f___redArg___lam__4___boxed), 9, 6);
lean_closure_set(v___f_2023_, 0, v_toPure_2018_);
lean_closure_set(v___f_2023_, 1, v___x_2021_);
lean_closure_set(v___f_2023_, 2, v_f_2015_);
lean_closure_set(v___f_2023_, 3, v_toBind_2017_);
lean_closure_set(v___f_2023_, 4, v___f_2022_);
lean_closure_set(v___f_2023_, 5, v___f_2020_);
v___x_2024_ = lean_apply_6(v_inst_2013_, v___f_2019_, lean_box(0), lean_box(0), v_it_2014_, v___x_2021_, v___f_2023_);
return v___x_2024_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_find_x3f___boxed(lean_object* v_00_u03b1_2025_, lean_object* v_00_u03b2_2026_, lean_object* v_m_2027_, lean_object* v_inst_2028_, lean_object* v_inst_2029_, lean_object* v_inst_2030_, lean_object* v_it_2031_, lean_object* v_f_2032_){
_start:
{
lean_object* v_res_2033_; 
v_res_2033_ = l_Std_IterM_Partial_find_x3f(v_00_u03b1_2025_, v_00_u03b2_2026_, v_m_2027_, v_inst_2028_, v_inst_2029_, v_inst_2030_, v_it_2031_, v_f_2032_);
lean_dec(v_inst_2029_);
return v_res_2033_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_find_x3f___redArg(lean_object* v_inst_2034_, lean_object* v_inst_2035_, lean_object* v_it_2036_, lean_object* v_f_2037_){
_start:
{
lean_object* v_toApplicative_2038_; lean_object* v_toBind_2039_; lean_object* v_toPure_2040_; lean_object* v___f_2041_; lean_object* v___f_2042_; lean_object* v___x_2043_; lean_object* v___f_2044_; lean_object* v___f_2045_; lean_object* v___x_2046_; 
v_toApplicative_2038_ = lean_ctor_get(v_inst_2034_, 0);
lean_inc_ref(v_toApplicative_2038_);
v_toBind_2039_ = lean_ctor_get(v_inst_2034_, 1);
lean_inc_n(v_toBind_2039_, 2);
lean_dec_ref(v_inst_2034_);
v_toPure_2040_ = lean_ctor_get(v_toApplicative_2038_, 1);
lean_inc_n(v_toPure_2040_, 3);
lean_dec_ref(v_toApplicative_2038_);
v___f_2041_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2041_, 0, v_toBind_2039_);
v___f_2042_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2042_, 0, v_toPure_2040_);
v___x_2043_ = lean_box(0);
v___f_2044_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2044_, 0, v___x_2043_);
lean_closure_set(v___f_2044_, 1, v_toPure_2040_);
v___f_2045_ = lean_alloc_closure((void*)(l_Std_IterM_find_x3f___redArg___lam__4___boxed), 9, 6);
lean_closure_set(v___f_2045_, 0, v_toPure_2040_);
lean_closure_set(v___f_2045_, 1, v___x_2043_);
lean_closure_set(v___f_2045_, 2, v_f_2037_);
lean_closure_set(v___f_2045_, 3, v_toBind_2039_);
lean_closure_set(v___f_2045_, 4, v___f_2044_);
lean_closure_set(v___f_2045_, 5, v___f_2042_);
v___x_2046_ = lean_apply_6(v_inst_2035_, v___f_2041_, lean_box(0), lean_box(0), v_it_2036_, v___x_2043_, v___f_2045_);
return v___x_2046_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_find_x3f(lean_object* v_00_u03b1_2047_, lean_object* v_00_u03b2_2048_, lean_object* v_m_2049_, lean_object* v_inst_2050_, lean_object* v_inst_2051_, lean_object* v_inst_2052_, lean_object* v_inst_2053_, lean_object* v_it_2054_, lean_object* v_f_2055_){
_start:
{
lean_object* v_toApplicative_2056_; lean_object* v_toBind_2057_; lean_object* v_toPure_2058_; lean_object* v___f_2059_; lean_object* v___f_2060_; lean_object* v___x_2061_; lean_object* v___f_2062_; lean_object* v___f_2063_; lean_object* v___x_2064_; 
v_toApplicative_2056_ = lean_ctor_get(v_inst_2050_, 0);
lean_inc_ref(v_toApplicative_2056_);
v_toBind_2057_ = lean_ctor_get(v_inst_2050_, 1);
lean_inc_n(v_toBind_2057_, 2);
lean_dec_ref(v_inst_2050_);
v_toPure_2058_ = lean_ctor_get(v_toApplicative_2056_, 1);
lean_inc_n(v_toPure_2058_, 3);
lean_dec_ref(v_toApplicative_2056_);
v___f_2059_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2059_, 0, v_toBind_2057_);
v___f_2060_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2060_, 0, v_toPure_2058_);
v___x_2061_ = lean_box(0);
v___f_2062_ = lean_alloc_closure((void*)(l_Std_IterM_findSomeM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2062_, 0, v___x_2061_);
lean_closure_set(v___f_2062_, 1, v_toPure_2058_);
v___f_2063_ = lean_alloc_closure((void*)(l_Std_IterM_find_x3f___redArg___lam__4___boxed), 9, 6);
lean_closure_set(v___f_2063_, 0, v_toPure_2058_);
lean_closure_set(v___f_2063_, 1, v___x_2061_);
lean_closure_set(v___f_2063_, 2, v_f_2055_);
lean_closure_set(v___f_2063_, 3, v_toBind_2057_);
lean_closure_set(v___f_2063_, 4, v___f_2062_);
lean_closure_set(v___f_2063_, 5, v___f_2060_);
v___x_2064_ = lean_apply_6(v_inst_2052_, v___f_2059_, lean_box(0), lean_box(0), v_it_2054_, v___x_2061_, v___f_2063_);
return v___x_2064_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_find_x3f___boxed(lean_object* v_00_u03b1_2065_, lean_object* v_00_u03b2_2066_, lean_object* v_m_2067_, lean_object* v_inst_2068_, lean_object* v_inst_2069_, lean_object* v_inst_2070_, lean_object* v_inst_2071_, lean_object* v_it_2072_, lean_object* v_f_2073_){
_start:
{
lean_object* v_res_2074_; 
v_res_2074_ = l_Std_IterM_Total_find_x3f(v_00_u03b1_2065_, v_00_u03b2_2066_, v_m_2067_, v_inst_2068_, v_inst_2069_, v_inst_2070_, v_inst_2071_, v_it_2072_, v_f_2073_);
lean_dec(v_inst_2069_);
return v_res_2074_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___redArg___lam__0(lean_object* v_toBind_2075_, lean_object* v_x_2076_, lean_object* v_x_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_){
_start:
{
lean_object* v___x_2080_; 
v___x_2080_ = lean_apply_4(v_toBind_2075_, lean_box(0), lean_box(0), v___y_2079_, v___y_2078_);
return v___x_2080_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___redArg___lam__1(lean_object* v_toPure_2081_, lean_object* v_b_2082_, lean_object* v_x_2083_, lean_object* v_x_2084_){
_start:
{
lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; 
v___x_2085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2085_, 0, v_b_2082_);
v___x_2086_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2086_, 0, v___x_2085_);
v___x_2087_ = lean_apply_2(v_toPure_2081_, lean_box(0), v___x_2086_);
return v___x_2087_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___redArg___lam__1___boxed(lean_object* v_toPure_2088_, lean_object* v_b_2089_, lean_object* v_x_2090_, lean_object* v_x_2091_){
_start:
{
lean_object* v_res_2092_; 
v_res_2092_ = l_Std_IterM_first_x3f___redArg___lam__1(v_toPure_2088_, v_b_2089_, v_x_2090_, v_x_2091_);
lean_dec(v_x_2091_);
return v_res_2092_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___redArg(lean_object* v_inst_2093_, lean_object* v_inst_2094_, lean_object* v_it_2095_){
_start:
{
lean_object* v_toApplicative_2096_; lean_object* v_toBind_2097_; lean_object* v_toPure_2098_; lean_object* v___f_2099_; lean_object* v___f_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; 
v_toApplicative_2096_ = lean_ctor_get(v_inst_2093_, 0);
lean_inc_ref(v_toApplicative_2096_);
v_toBind_2097_ = lean_ctor_get(v_inst_2093_, 1);
lean_inc(v_toBind_2097_);
lean_dec_ref(v_inst_2093_);
v_toPure_2098_ = lean_ctor_get(v_toApplicative_2096_, 1);
lean_inc(v_toPure_2098_);
lean_dec_ref(v_toApplicative_2096_);
v___f_2099_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2099_, 0, v_toBind_2097_);
v___f_2100_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2100_, 0, v_toPure_2098_);
v___x_2101_ = lean_box(0);
v___x_2102_ = lean_apply_6(v_inst_2094_, v___f_2099_, lean_box(0), lean_box(0), v_it_2095_, v___x_2101_, v___f_2100_);
return v___x_2102_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f(lean_object* v_00_u03b1_2103_, lean_object* v_00_u03b2_2104_, lean_object* v_m_2105_, lean_object* v_inst_2106_, lean_object* v_inst_2107_, lean_object* v_inst_2108_, lean_object* v_it_2109_){
_start:
{
lean_object* v_toApplicative_2110_; lean_object* v_toBind_2111_; lean_object* v_toPure_2112_; lean_object* v___f_2113_; lean_object* v___f_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; 
v_toApplicative_2110_ = lean_ctor_get(v_inst_2106_, 0);
lean_inc_ref(v_toApplicative_2110_);
v_toBind_2111_ = lean_ctor_get(v_inst_2106_, 1);
lean_inc(v_toBind_2111_);
lean_dec_ref(v_inst_2106_);
v_toPure_2112_ = lean_ctor_get(v_toApplicative_2110_, 1);
lean_inc(v_toPure_2112_);
lean_dec_ref(v_toApplicative_2110_);
v___f_2113_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2113_, 0, v_toBind_2111_);
v___f_2114_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2114_, 0, v_toPure_2112_);
v___x_2115_ = lean_box(0);
v___x_2116_ = lean_apply_6(v_inst_2108_, v___f_2113_, lean_box(0), lean_box(0), v_it_2109_, v___x_2115_, v___f_2114_);
return v___x_2116_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_first_x3f___boxed(lean_object* v_00_u03b1_2117_, lean_object* v_00_u03b2_2118_, lean_object* v_m_2119_, lean_object* v_inst_2120_, lean_object* v_inst_2121_, lean_object* v_inst_2122_, lean_object* v_it_2123_){
_start:
{
lean_object* v_res_2124_; 
v_res_2124_ = l_Std_IterM_first_x3f(v_00_u03b1_2117_, v_00_u03b2_2118_, v_m_2119_, v_inst_2120_, v_inst_2121_, v_inst_2122_, v_it_2123_);
lean_dec(v_inst_2121_);
return v_res_2124_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_first_x3f___redArg(lean_object* v_inst_2125_, lean_object* v_inst_2126_, lean_object* v_it_2127_){
_start:
{
lean_object* v_toApplicative_2128_; lean_object* v_toBind_2129_; lean_object* v_toPure_2130_; lean_object* v___f_2131_; lean_object* v___f_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; 
v_toApplicative_2128_ = lean_ctor_get(v_inst_2125_, 0);
lean_inc_ref(v_toApplicative_2128_);
v_toBind_2129_ = lean_ctor_get(v_inst_2125_, 1);
lean_inc(v_toBind_2129_);
lean_dec_ref(v_inst_2125_);
v_toPure_2130_ = lean_ctor_get(v_toApplicative_2128_, 1);
lean_inc(v_toPure_2130_);
lean_dec_ref(v_toApplicative_2128_);
v___f_2131_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2131_, 0, v_toBind_2129_);
v___f_2132_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2132_, 0, v_toPure_2130_);
v___x_2133_ = lean_box(0);
v___x_2134_ = lean_apply_6(v_inst_2126_, v___f_2131_, lean_box(0), lean_box(0), v_it_2127_, v___x_2133_, v___f_2132_);
return v___x_2134_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_first_x3f(lean_object* v_00_u03b1_2135_, lean_object* v_00_u03b2_2136_, lean_object* v_m_2137_, lean_object* v_inst_2138_, lean_object* v_inst_2139_, lean_object* v_inst_2140_, lean_object* v_inst_2141_, lean_object* v_it_2142_){
_start:
{
lean_object* v_toApplicative_2143_; lean_object* v_toBind_2144_; lean_object* v_toPure_2145_; lean_object* v___f_2146_; lean_object* v___f_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; 
v_toApplicative_2143_ = lean_ctor_get(v_inst_2138_, 0);
lean_inc_ref(v_toApplicative_2143_);
v_toBind_2144_ = lean_ctor_get(v_inst_2138_, 1);
lean_inc(v_toBind_2144_);
lean_dec_ref(v_inst_2138_);
v_toPure_2145_ = lean_ctor_get(v_toApplicative_2143_, 1);
lean_inc(v_toPure_2145_);
lean_dec_ref(v_toApplicative_2143_);
v___f_2146_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2146_, 0, v_toBind_2144_);
v___f_2147_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2147_, 0, v_toPure_2145_);
v___x_2148_ = lean_box(0);
v___x_2149_ = lean_apply_6(v_inst_2140_, v___f_2146_, lean_box(0), lean_box(0), v_it_2142_, v___x_2148_, v___f_2147_);
return v___x_2149_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_first_x3f___boxed(lean_object* v_00_u03b1_2150_, lean_object* v_00_u03b2_2151_, lean_object* v_m_2152_, lean_object* v_inst_2153_, lean_object* v_inst_2154_, lean_object* v_inst_2155_, lean_object* v_inst_2156_, lean_object* v_it_2157_){
_start:
{
lean_object* v_res_2158_; 
v_res_2158_ = l_Std_IterM_Total_first_x3f(v_00_u03b1_2150_, v_00_u03b2_2151_, v_m_2152_, v_inst_2153_, v_inst_2154_, v_inst_2155_, v_inst_2156_, v_it_2157_);
lean_dec(v_inst_2154_);
return v_res_2158_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty___redArg___lam__1(lean_object* v_toPure_2162_, lean_object* v_x_2163_, lean_object* v_x_2164_, uint8_t v_x_2165_){
_start:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; 
v___x_2166_ = ((lean_object*)(l_Std_IterM_isEmpty___redArg___lam__1___closed__0));
v___x_2167_ = lean_apply_2(v_toPure_2162_, lean_box(0), v___x_2166_);
return v___x_2167_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty___redArg___lam__1___boxed(lean_object* v_toPure_2168_, lean_object* v_x_2169_, lean_object* v_x_2170_, lean_object* v_x_2171_){
_start:
{
uint8_t v_x_79__boxed_2172_; lean_object* v_res_2173_; 
v_x_79__boxed_2172_ = lean_unbox(v_x_2171_);
v_res_2173_ = l_Std_IterM_isEmpty___redArg___lam__1(v_toPure_2168_, v_x_2169_, v_x_2170_, v_x_79__boxed_2172_);
lean_dec(v_x_2169_);
return v_res_2173_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty___redArg(lean_object* v_inst_2174_, lean_object* v_inst_2175_, lean_object* v_it_2176_){
_start:
{
lean_object* v_toApplicative_2177_; lean_object* v_toBind_2178_; lean_object* v_toPure_2179_; lean_object* v___f_2180_; lean_object* v___f_2181_; uint8_t v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; 
v_toApplicative_2177_ = lean_ctor_get(v_inst_2174_, 0);
lean_inc_ref(v_toApplicative_2177_);
v_toBind_2178_ = lean_ctor_get(v_inst_2174_, 1);
lean_inc(v_toBind_2178_);
lean_dec_ref(v_inst_2174_);
v_toPure_2179_ = lean_ctor_get(v_toApplicative_2177_, 1);
lean_inc(v_toPure_2179_);
lean_dec_ref(v_toApplicative_2177_);
v___f_2180_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2180_, 0, v_toBind_2178_);
v___f_2181_ = lean_alloc_closure((void*)(l_Std_IterM_isEmpty___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2181_, 0, v_toPure_2179_);
v___x_2182_ = 1;
v___x_2183_ = lean_box(v___x_2182_);
v___x_2184_ = lean_apply_6(v_inst_2175_, v___f_2180_, lean_box(0), lean_box(0), v_it_2176_, v___x_2183_, v___f_2181_);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty(lean_object* v_00_u03b1_2185_, lean_object* v_00_u03b2_2186_, lean_object* v_m_2187_, lean_object* v_inst_2188_, lean_object* v_inst_2189_, lean_object* v_inst_2190_, lean_object* v_it_2191_){
_start:
{
lean_object* v_toApplicative_2192_; lean_object* v_toBind_2193_; lean_object* v_toPure_2194_; lean_object* v___f_2195_; lean_object* v___f_2196_; uint8_t v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; 
v_toApplicative_2192_ = lean_ctor_get(v_inst_2188_, 0);
lean_inc_ref(v_toApplicative_2192_);
v_toBind_2193_ = lean_ctor_get(v_inst_2188_, 1);
lean_inc(v_toBind_2193_);
lean_dec_ref(v_inst_2188_);
v_toPure_2194_ = lean_ctor_get(v_toApplicative_2192_, 1);
lean_inc(v_toPure_2194_);
lean_dec_ref(v_toApplicative_2192_);
v___f_2195_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2195_, 0, v_toBind_2193_);
v___f_2196_ = lean_alloc_closure((void*)(l_Std_IterM_isEmpty___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2196_, 0, v_toPure_2194_);
v___x_2197_ = 1;
v___x_2198_ = lean_box(v___x_2197_);
v___x_2199_ = lean_apply_6(v_inst_2190_, v___f_2195_, lean_box(0), lean_box(0), v_it_2191_, v___x_2198_, v___f_2196_);
return v___x_2199_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_isEmpty___boxed(lean_object* v_00_u03b1_2200_, lean_object* v_00_u03b2_2201_, lean_object* v_m_2202_, lean_object* v_inst_2203_, lean_object* v_inst_2204_, lean_object* v_inst_2205_, lean_object* v_it_2206_){
_start:
{
lean_object* v_res_2207_; 
v_res_2207_ = l_Std_IterM_isEmpty(v_00_u03b1_2200_, v_00_u03b2_2201_, v_m_2202_, v_inst_2203_, v_inst_2204_, v_inst_2205_, v_it_2206_);
lean_dec(v_inst_2204_);
return v_res_2207_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_isEmpty___redArg(lean_object* v_inst_2208_, lean_object* v_inst_2209_, lean_object* v_it_2210_){
_start:
{
lean_object* v_toApplicative_2211_; lean_object* v_toBind_2212_; lean_object* v_toPure_2213_; lean_object* v___f_2214_; lean_object* v___f_2215_; uint8_t v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; 
v_toApplicative_2211_ = lean_ctor_get(v_inst_2208_, 0);
lean_inc_ref(v_toApplicative_2211_);
v_toBind_2212_ = lean_ctor_get(v_inst_2208_, 1);
lean_inc(v_toBind_2212_);
lean_dec_ref(v_inst_2208_);
v_toPure_2213_ = lean_ctor_get(v_toApplicative_2211_, 1);
lean_inc(v_toPure_2213_);
lean_dec_ref(v_toApplicative_2211_);
v___f_2214_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2214_, 0, v_toBind_2212_);
v___f_2215_ = lean_alloc_closure((void*)(l_Std_IterM_isEmpty___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2215_, 0, v_toPure_2213_);
v___x_2216_ = 1;
v___x_2217_ = lean_box(v___x_2216_);
v___x_2218_ = lean_apply_6(v_inst_2209_, v___f_2214_, lean_box(0), lean_box(0), v_it_2210_, v___x_2217_, v___f_2215_);
return v___x_2218_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_isEmpty(lean_object* v_00_u03b1_2219_, lean_object* v_00_u03b2_2220_, lean_object* v_m_2221_, lean_object* v_inst_2222_, lean_object* v_inst_2223_, lean_object* v_inst_2224_, lean_object* v_inst_2225_, lean_object* v_it_2226_){
_start:
{
lean_object* v_toApplicative_2227_; lean_object* v_toBind_2228_; lean_object* v_toPure_2229_; lean_object* v___f_2230_; lean_object* v___f_2231_; uint8_t v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; 
v_toApplicative_2227_ = lean_ctor_get(v_inst_2222_, 0);
lean_inc_ref(v_toApplicative_2227_);
v_toBind_2228_ = lean_ctor_get(v_inst_2222_, 1);
lean_inc(v_toBind_2228_);
lean_dec_ref(v_inst_2222_);
v_toPure_2229_ = lean_ctor_get(v_toApplicative_2227_, 1);
lean_inc(v_toPure_2229_);
lean_dec_ref(v_toApplicative_2227_);
v___f_2230_ = lean_alloc_closure((void*)(l_Std_IterM_first_x3f___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2230_, 0, v_toBind_2228_);
v___f_2231_ = lean_alloc_closure((void*)(l_Std_IterM_isEmpty___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2231_, 0, v_toPure_2229_);
v___x_2232_ = 1;
v___x_2233_ = lean_box(v___x_2232_);
v___x_2234_ = lean_apply_6(v_inst_2224_, v___f_2230_, lean_box(0), lean_box(0), v_it_2226_, v___x_2233_, v___f_2231_);
return v___x_2234_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Total_isEmpty___boxed(lean_object* v_00_u03b1_2235_, lean_object* v_00_u03b2_2236_, lean_object* v_m_2237_, lean_object* v_inst_2238_, lean_object* v_inst_2239_, lean_object* v_inst_2240_, lean_object* v_inst_2241_, lean_object* v_it_2242_){
_start:
{
lean_object* v_res_2243_; 
v_res_2243_ = l_Std_IterM_Total_isEmpty(v_00_u03b1_2235_, v_00_u03b2_2236_, v_m_2237_, v_inst_2238_, v_inst_2239_, v_inst_2240_, v_inst_2241_, v_it_2242_);
lean_dec(v_inst_2239_);
return v_res_2243_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_length___redArg___lam__1(lean_object* v_toPure_2244_, lean_object* v_____do__lift_2245_){
_start:
{
lean_object* v___x_2246_; 
v___x_2246_ = lean_apply_2(v_toPure_2244_, lean_box(0), v_____do__lift_2245_);
return v___x_2246_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_length___redArg___lam__0(lean_object* v_toPure_2247_, lean_object* v_toBind_2248_, lean_object* v___f_2249_, lean_object* v_x1_2250_, lean_object* v_x2_2251_, lean_object* v_x3_2252_){
_start:
{
lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; 
v___x_2253_ = lean_unsigned_to_nat(1u);
v___x_2254_ = lean_nat_add(v_x3_2252_, v___x_2253_);
v___x_2255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2255_, 0, v___x_2254_);
v___x_2256_ = lean_apply_2(v_toPure_2247_, lean_box(0), v___x_2255_);
v___x_2257_ = lean_apply_4(v_toBind_2248_, lean_box(0), lean_box(0), v___x_2256_, v___f_2249_);
return v___x_2257_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_length___redArg___lam__0___boxed(lean_object* v_toPure_2258_, lean_object* v_toBind_2259_, lean_object* v___f_2260_, lean_object* v_x1_2261_, lean_object* v_x2_2262_, lean_object* v_x3_2263_){
_start:
{
lean_object* v_res_2264_; 
v_res_2264_ = l_Std_IterM_length___redArg___lam__0(v_toPure_2258_, v_toBind_2259_, v___f_2260_, v_x1_2261_, v_x2_2262_, v_x3_2263_);
lean_dec(v_x3_2263_);
lean_dec(v_x1_2261_);
return v_res_2264_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_length___redArg(lean_object* v_inst_2265_, lean_object* v_inst_2266_, lean_object* v_it_2267_){
_start:
{
lean_object* v_toApplicative_2268_; lean_object* v_toBind_2269_; lean_object* v_toPure_2270_; lean_object* v___x_2271_; lean_object* v___f_2272_; lean_object* v___f_2273_; lean_object* v___f_2274_; lean_object* v___x_2275_; 
v_toApplicative_2268_ = lean_ctor_get(v_inst_2266_, 0);
lean_inc_ref(v_toApplicative_2268_);
v_toBind_2269_ = lean_ctor_get(v_inst_2266_, 1);
lean_inc_n(v_toBind_2269_, 2);
lean_dec_ref(v_inst_2266_);
v_toPure_2270_ = lean_ctor_get(v_toApplicative_2268_, 1);
lean_inc_n(v_toPure_2270_, 2);
lean_dec_ref(v_toApplicative_2268_);
v___x_2271_ = lean_unsigned_to_nat(0u);
v___f_2272_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2272_, 0, v_toBind_2269_);
v___f_2273_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2273_, 0, v_toPure_2270_);
v___f_2274_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2274_, 0, v_toPure_2270_);
lean_closure_set(v___f_2274_, 1, v_toBind_2269_);
lean_closure_set(v___f_2274_, 2, v___f_2273_);
v___x_2275_ = lean_apply_6(v_inst_2265_, v___f_2272_, lean_box(0), lean_box(0), v_it_2267_, v___x_2271_, v___f_2274_);
return v___x_2275_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_length(lean_object* v_00_u03b1_2276_, lean_object* v_m_2277_, lean_object* v_00_u03b2_2278_, lean_object* v_inst_2279_, lean_object* v_inst_2280_, lean_object* v_inst_2281_, lean_object* v_it_2282_){
_start:
{
lean_object* v_toApplicative_2283_; lean_object* v_toBind_2284_; lean_object* v_toPure_2285_; lean_object* v___x_2286_; lean_object* v___f_2287_; lean_object* v___f_2288_; lean_object* v___f_2289_; lean_object* v___x_2290_; 
v_toApplicative_2283_ = lean_ctor_get(v_inst_2281_, 0);
lean_inc_ref(v_toApplicative_2283_);
v_toBind_2284_ = lean_ctor_get(v_inst_2281_, 1);
lean_inc_n(v_toBind_2284_, 2);
lean_dec_ref(v_inst_2281_);
v_toPure_2285_ = lean_ctor_get(v_toApplicative_2283_, 1);
lean_inc_n(v_toPure_2285_, 2);
lean_dec_ref(v_toApplicative_2283_);
v___x_2286_ = lean_unsigned_to_nat(0u);
v___f_2287_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2287_, 0, v_toBind_2284_);
v___f_2288_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2288_, 0, v_toPure_2285_);
v___f_2289_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2289_, 0, v_toPure_2285_);
lean_closure_set(v___f_2289_, 1, v_toBind_2284_);
lean_closure_set(v___f_2289_, 2, v___f_2288_);
v___x_2290_ = lean_apply_6(v_inst_2280_, v___f_2287_, lean_box(0), lean_box(0), v_it_2282_, v___x_2286_, v___f_2289_);
return v___x_2290_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_length___boxed(lean_object* v_00_u03b1_2291_, lean_object* v_m_2292_, lean_object* v_00_u03b2_2293_, lean_object* v_inst_2294_, lean_object* v_inst_2295_, lean_object* v_inst_2296_, lean_object* v_it_2297_){
_start:
{
lean_object* v_res_2298_; 
v_res_2298_ = l_Std_IterM_length(v_00_u03b1_2291_, v_m_2292_, v_00_u03b2_2293_, v_inst_2294_, v_inst_2295_, v_inst_2296_, v_it_2297_);
lean_dec(v_inst_2294_);
return v_res_2298_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_count___redArg(lean_object* v_inst_2299_, lean_object* v_inst_2300_, lean_object* v_it_2301_){
_start:
{
lean_object* v_toApplicative_2302_; lean_object* v_toBind_2303_; lean_object* v_toPure_2304_; lean_object* v___x_2305_; lean_object* v___f_2306_; lean_object* v___f_2307_; lean_object* v___f_2308_; lean_object* v___x_2309_; 
v_toApplicative_2302_ = lean_ctor_get(v_inst_2300_, 0);
lean_inc_ref(v_toApplicative_2302_);
v_toBind_2303_ = lean_ctor_get(v_inst_2300_, 1);
lean_inc_n(v_toBind_2303_, 2);
lean_dec_ref(v_inst_2300_);
v_toPure_2304_ = lean_ctor_get(v_toApplicative_2302_, 1);
lean_inc_n(v_toPure_2304_, 2);
lean_dec_ref(v_toApplicative_2302_);
v___x_2305_ = lean_unsigned_to_nat(0u);
v___f_2306_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2306_, 0, v_toBind_2303_);
v___f_2307_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2307_, 0, v_toPure_2304_);
v___f_2308_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2308_, 0, v_toPure_2304_);
lean_closure_set(v___f_2308_, 1, v_toBind_2303_);
lean_closure_set(v___f_2308_, 2, v___f_2307_);
v___x_2309_ = lean_apply_6(v_inst_2299_, v___f_2306_, lean_box(0), lean_box(0), v_it_2301_, v___x_2305_, v___f_2308_);
return v___x_2309_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_count(lean_object* v_00_u03b1_2310_, lean_object* v_m_2311_, lean_object* v_00_u03b2_2312_, lean_object* v_inst_2313_, lean_object* v_inst_2314_, lean_object* v_inst_2315_, lean_object* v_it_2316_){
_start:
{
lean_object* v_toApplicative_2317_; lean_object* v_toBind_2318_; lean_object* v_toPure_2319_; lean_object* v___x_2320_; lean_object* v___f_2321_; lean_object* v___f_2322_; lean_object* v___f_2323_; lean_object* v___x_2324_; 
v_toApplicative_2317_ = lean_ctor_get(v_inst_2315_, 0);
lean_inc_ref(v_toApplicative_2317_);
v_toBind_2318_ = lean_ctor_get(v_inst_2315_, 1);
lean_inc_n(v_toBind_2318_, 2);
lean_dec_ref(v_inst_2315_);
v_toPure_2319_ = lean_ctor_get(v_toApplicative_2317_, 1);
lean_inc_n(v_toPure_2319_, 2);
lean_dec_ref(v_toApplicative_2317_);
v___x_2320_ = lean_unsigned_to_nat(0u);
v___f_2321_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2321_, 0, v_toBind_2318_);
v___f_2322_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2322_, 0, v_toPure_2319_);
v___f_2323_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2323_, 0, v_toPure_2319_);
lean_closure_set(v___f_2323_, 1, v_toBind_2318_);
lean_closure_set(v___f_2323_, 2, v___f_2322_);
v___x_2324_ = lean_apply_6(v_inst_2314_, v___f_2321_, lean_box(0), lean_box(0), v_it_2316_, v___x_2320_, v___f_2323_);
return v___x_2324_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_count___boxed(lean_object* v_00_u03b1_2325_, lean_object* v_m_2326_, lean_object* v_00_u03b2_2327_, lean_object* v_inst_2328_, lean_object* v_inst_2329_, lean_object* v_inst_2330_, lean_object* v_it_2331_){
_start:
{
lean_object* v_res_2332_; 
v_res_2332_ = l_Std_IterM_count(v_00_u03b1_2325_, v_m_2326_, v_00_u03b2_2327_, v_inst_2328_, v_inst_2329_, v_inst_2330_, v_it_2331_);
lean_dec(v_inst_2328_);
return v_res_2332_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_size___redArg(lean_object* v_inst_2333_, lean_object* v_inst_2334_, lean_object* v_it_2335_){
_start:
{
lean_object* v_toApplicative_2336_; lean_object* v_toBind_2337_; lean_object* v_toPure_2338_; lean_object* v___x_2339_; lean_object* v___f_2340_; lean_object* v___f_2341_; lean_object* v___f_2342_; lean_object* v___x_2343_; 
v_toApplicative_2336_ = lean_ctor_get(v_inst_2334_, 0);
lean_inc_ref(v_toApplicative_2336_);
v_toBind_2337_ = lean_ctor_get(v_inst_2334_, 1);
lean_inc_n(v_toBind_2337_, 2);
lean_dec_ref(v_inst_2334_);
v_toPure_2338_ = lean_ctor_get(v_toApplicative_2336_, 1);
lean_inc_n(v_toPure_2338_, 2);
lean_dec_ref(v_toApplicative_2336_);
v___x_2339_ = lean_unsigned_to_nat(0u);
v___f_2340_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2340_, 0, v_toBind_2337_);
v___f_2341_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2341_, 0, v_toPure_2338_);
v___f_2342_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2342_, 0, v_toPure_2338_);
lean_closure_set(v___f_2342_, 1, v_toBind_2337_);
lean_closure_set(v___f_2342_, 2, v___f_2341_);
v___x_2343_ = lean_apply_6(v_inst_2333_, v___f_2340_, lean_box(0), lean_box(0), v_it_2335_, v___x_2339_, v___f_2342_);
return v___x_2343_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_size(lean_object* v_00_u03b1_2344_, lean_object* v_m_2345_, lean_object* v_00_u03b2_2346_, lean_object* v_inst_2347_, lean_object* v_inst_2348_, lean_object* v_inst_2349_, lean_object* v_it_2350_){
_start:
{
lean_object* v_toApplicative_2351_; lean_object* v_toBind_2352_; lean_object* v_toPure_2353_; lean_object* v___x_2354_; lean_object* v___f_2355_; lean_object* v___f_2356_; lean_object* v___f_2357_; lean_object* v___x_2358_; 
v_toApplicative_2351_ = lean_ctor_get(v_inst_2349_, 0);
lean_inc_ref(v_toApplicative_2351_);
v_toBind_2352_ = lean_ctor_get(v_inst_2349_, 1);
lean_inc_n(v_toBind_2352_, 2);
lean_dec_ref(v_inst_2349_);
v_toPure_2353_ = lean_ctor_get(v_toApplicative_2351_, 1);
lean_inc_n(v_toPure_2353_, 2);
lean_dec_ref(v_toApplicative_2351_);
v___x_2354_ = lean_unsigned_to_nat(0u);
v___f_2355_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2355_, 0, v_toBind_2352_);
v___f_2356_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2356_, 0, v_toPure_2353_);
v___f_2357_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2357_, 0, v_toPure_2353_);
lean_closure_set(v___f_2357_, 1, v_toBind_2352_);
lean_closure_set(v___f_2357_, 2, v___f_2356_);
v___x_2358_ = lean_apply_6(v_inst_2348_, v___f_2355_, lean_box(0), lean_box(0), v_it_2350_, v___x_2354_, v___f_2357_);
return v___x_2358_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_size___boxed(lean_object* v_00_u03b1_2359_, lean_object* v_m_2360_, lean_object* v_00_u03b2_2361_, lean_object* v_inst_2362_, lean_object* v_inst_2363_, lean_object* v_inst_2364_, lean_object* v_it_2365_){
_start:
{
lean_object* v_res_2366_; 
v_res_2366_ = l_Std_IterM_size(v_00_u03b1_2359_, v_m_2360_, v_00_u03b2_2361_, v_inst_2362_, v_inst_2363_, v_inst_2364_, v_it_2365_);
lean_dec(v_inst_2362_);
return v_res_2366_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_count___redArg(lean_object* v_inst_2367_, lean_object* v_inst_2368_, lean_object* v_it_2369_){
_start:
{
lean_object* v_toApplicative_2370_; lean_object* v_toBind_2371_; lean_object* v_toPure_2372_; lean_object* v___x_2373_; lean_object* v___f_2374_; lean_object* v___f_2375_; lean_object* v___f_2376_; lean_object* v___x_2377_; 
v_toApplicative_2370_ = lean_ctor_get(v_inst_2368_, 0);
lean_inc_ref(v_toApplicative_2370_);
v_toBind_2371_ = lean_ctor_get(v_inst_2368_, 1);
lean_inc_n(v_toBind_2371_, 2);
lean_dec_ref(v_inst_2368_);
v_toPure_2372_ = lean_ctor_get(v_toApplicative_2370_, 1);
lean_inc_n(v_toPure_2372_, 2);
lean_dec_ref(v_toApplicative_2370_);
v___x_2373_ = lean_unsigned_to_nat(0u);
v___f_2374_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2374_, 0, v_toBind_2371_);
v___f_2375_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2375_, 0, v_toPure_2372_);
v___f_2376_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2376_, 0, v_toPure_2372_);
lean_closure_set(v___f_2376_, 1, v_toBind_2371_);
lean_closure_set(v___f_2376_, 2, v___f_2375_);
v___x_2377_ = lean_apply_6(v_inst_2367_, v___f_2374_, lean_box(0), lean_box(0), v_it_2369_, v___x_2373_, v___f_2376_);
return v___x_2377_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_count(lean_object* v_00_u03b1_2378_, lean_object* v_m_2379_, lean_object* v_00_u03b2_2380_, lean_object* v_inst_2381_, lean_object* v_inst_2382_, lean_object* v_inst_2383_, lean_object* v_it_2384_){
_start:
{
lean_object* v_toApplicative_2385_; lean_object* v_toBind_2386_; lean_object* v_toPure_2387_; lean_object* v___x_2388_; lean_object* v___f_2389_; lean_object* v___f_2390_; lean_object* v___f_2391_; lean_object* v___x_2392_; 
v_toApplicative_2385_ = lean_ctor_get(v_inst_2383_, 0);
lean_inc_ref(v_toApplicative_2385_);
v_toBind_2386_ = lean_ctor_get(v_inst_2383_, 1);
lean_inc_n(v_toBind_2386_, 2);
lean_dec_ref(v_inst_2383_);
v_toPure_2387_ = lean_ctor_get(v_toApplicative_2385_, 1);
lean_inc_n(v_toPure_2387_, 2);
lean_dec_ref(v_toApplicative_2385_);
v___x_2388_ = lean_unsigned_to_nat(0u);
v___f_2389_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2389_, 0, v_toBind_2386_);
v___f_2390_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2390_, 0, v_toPure_2387_);
v___f_2391_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2391_, 0, v_toPure_2387_);
lean_closure_set(v___f_2391_, 1, v_toBind_2386_);
lean_closure_set(v___f_2391_, 2, v___f_2390_);
v___x_2392_ = lean_apply_6(v_inst_2382_, v___f_2389_, lean_box(0), lean_box(0), v_it_2384_, v___x_2388_, v___f_2391_);
return v___x_2392_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_count___boxed(lean_object* v_00_u03b1_2393_, lean_object* v_m_2394_, lean_object* v_00_u03b2_2395_, lean_object* v_inst_2396_, lean_object* v_inst_2397_, lean_object* v_inst_2398_, lean_object* v_it_2399_){
_start:
{
lean_object* v_res_2400_; 
v_res_2400_ = l_Std_IterM_Partial_count(v_00_u03b1_2393_, v_m_2394_, v_00_u03b2_2395_, v_inst_2396_, v_inst_2397_, v_inst_2398_, v_it_2399_);
lean_dec(v_inst_2396_);
return v_res_2400_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_size___redArg(lean_object* v_inst_2401_, lean_object* v_inst_2402_, lean_object* v_it_2403_){
_start:
{
lean_object* v_toApplicative_2404_; lean_object* v_toBind_2405_; lean_object* v_toPure_2406_; lean_object* v___x_2407_; lean_object* v___f_2408_; lean_object* v___f_2409_; lean_object* v___f_2410_; lean_object* v___x_2411_; 
v_toApplicative_2404_ = lean_ctor_get(v_inst_2402_, 0);
lean_inc_ref(v_toApplicative_2404_);
v_toBind_2405_ = lean_ctor_get(v_inst_2402_, 1);
lean_inc_n(v_toBind_2405_, 2);
lean_dec_ref(v_inst_2402_);
v_toPure_2406_ = lean_ctor_get(v_toApplicative_2404_, 1);
lean_inc_n(v_toPure_2406_, 2);
lean_dec_ref(v_toApplicative_2404_);
v___x_2407_ = lean_unsigned_to_nat(0u);
v___f_2408_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2408_, 0, v_toBind_2405_);
v___f_2409_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2409_, 0, v_toPure_2406_);
v___f_2410_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2410_, 0, v_toPure_2406_);
lean_closure_set(v___f_2410_, 1, v_toBind_2405_);
lean_closure_set(v___f_2410_, 2, v___f_2409_);
v___x_2411_ = lean_apply_6(v_inst_2401_, v___f_2408_, lean_box(0), lean_box(0), v_it_2403_, v___x_2407_, v___f_2410_);
return v___x_2411_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_size(lean_object* v_00_u03b1_2412_, lean_object* v_m_2413_, lean_object* v_00_u03b2_2414_, lean_object* v_inst_2415_, lean_object* v_inst_2416_, lean_object* v_inst_2417_, lean_object* v_it_2418_){
_start:
{
lean_object* v_toApplicative_2419_; lean_object* v_toBind_2420_; lean_object* v_toPure_2421_; lean_object* v___x_2422_; lean_object* v___f_2423_; lean_object* v___f_2424_; lean_object* v___f_2425_; lean_object* v___x_2426_; 
v_toApplicative_2419_ = lean_ctor_get(v_inst_2417_, 0);
lean_inc_ref(v_toApplicative_2419_);
v_toBind_2420_ = lean_ctor_get(v_inst_2417_, 1);
lean_inc_n(v_toBind_2420_, 2);
lean_dec_ref(v_inst_2417_);
v_toPure_2421_ = lean_ctor_get(v_toApplicative_2419_, 1);
lean_inc_n(v_toPure_2421_, 2);
lean_dec_ref(v_toApplicative_2419_);
v___x_2422_ = lean_unsigned_to_nat(0u);
v___f_2423_ = lean_alloc_closure((void*)(l_Std_IterM_fold___redArg___lam__0), 5, 1);
lean_closure_set(v___f_2423_, 0, v_toBind_2420_);
v___f_2424_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2424_, 0, v_toPure_2421_);
v___f_2425_ = lean_alloc_closure((void*)(l_Std_IterM_length___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_2425_, 0, v_toPure_2421_);
lean_closure_set(v___f_2425_, 1, v_toBind_2420_);
lean_closure_set(v___f_2425_, 2, v___f_2424_);
v___x_2426_ = lean_apply_6(v_inst_2416_, v___f_2423_, lean_box(0), lean_box(0), v_it_2418_, v___x_2422_, v___f_2425_);
return v___x_2426_;
}
}
LEAN_EXPORT lean_object* l_Std_IterM_Partial_size___boxed(lean_object* v_00_u03b1_2427_, lean_object* v_m_2428_, lean_object* v_00_u03b2_2429_, lean_object* v_inst_2430_, lean_object* v_inst_2431_, lean_object* v_inst_2432_, lean_object* v_it_2433_){
_start:
{
lean_object* v_res_2434_; 
v_res_2434_ = l_Std_IterM_Partial_size(v_00_u03b1_2427_, v_m_2428_, v_00_u03b2_2429_, v_inst_2430_, v_inst_2431_, v_inst_2432_, v_it_2433_);
lean_dec(v_inst_2430_);
return v_res_2434_;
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
