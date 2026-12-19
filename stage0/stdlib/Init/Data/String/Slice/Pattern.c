// Lean compiler output
// Module: Init.Data.String.Slice.Pattern
// Imports: public import Init.Data.String.Slice.Basic public import Init.Data.String.Pattern public import Init.Data.String.ToSlice public import Init.Data.String.Subslice public import Init.Data.Iterators.Combinators.FilterMap public import Init.Data.String.Iter.Basic import Init.Data.Iterators.Consumers.Collect import Init.Data.Iterators.Consumers.Loop import Init.Data.Option.Lemmas import Init.Data.String.Termination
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
lean_object* l_String_Slice_slice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Char_isWhitespace___boxed(lean_object*);
lean_object* l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_String_Slice_posLE(lean_object*, lean_object*);
lean_object* l_String_Slice_Pattern_CharPred_instBackwardPatternForallCharBool(lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_startsWith___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_startsWith___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_startsWith(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_startsWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorIdx___impl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorIdx___impl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_operating_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_operating_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_operating_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_atEnd_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_atEnd_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_atEnd_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator_default___redArg();
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator_default___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator_default(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator_default___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator___redArg();
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_PlausibleStep_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_PlausibleStep_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorIdSubslice___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorIdSubslice___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorIdSubslice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorIdSubslice___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__5_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__5_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__5_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_split___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_split(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_split___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorIdx___impl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorIdx___impl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_operating_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_operating_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_operating_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_atEnd_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_atEnd_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_atEnd_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator_default___redArg();
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator_default___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator_default(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator_default___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator___redArg();
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorId___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorId___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipPrefix_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipPrefix_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipPrefix_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skip_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skip_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skip_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skip_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_String_Slice_replace___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_Slice_replace___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_String_Slice_replace___redArg___closed__0 = (const lean_object*)&l_String_Slice_replace___redArg___closed__0_value;
static const lean_string_object l_String_Slice_replace___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_String_Slice_replace___redArg___closed__1 = (const lean_object*)&l_String_Slice_replace___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_String_Slice_replace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipPrefixWhile___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipPrefixWhile___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipPrefixWhile(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipPrefixWhile___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropWhile___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropWhile(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropWhile___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_String_Slice_trimAsciiStart___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Char_isWhitespace___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_String_Slice_trimAsciiStart___closed__0 = (const lean_object*)&l_String_Slice_trimAsciiStart___closed__0_value;
static lean_once_cell_t l_String_Slice_trimAsciiStart___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_trimAsciiStart___closed__1;
LEAN_EXPORT lean_object* l_String_Slice_trimAsciiStart(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_takeWhile___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_takeWhile(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_takeWhile___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_find_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_find_x3f___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_String_Slice_find_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_Slice_find_x3f___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_String_Slice_find_x3f___redArg___closed__0 = (const lean_object*)&l_String_Slice_find_x3f___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_find_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_find___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_find(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_find___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_contains___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_String_Slice_contains___redArg___lam__1___closed__0 = (const lean_object*)&l_String_Slice_contains___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_contains___redArg___lam__1(uint8_t, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_String_Slice_contains___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_String_Slice_contains___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_String_Slice_contains___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_String_Slice_contains___redArg___closed__0 = (const lean_object*)&l_String_Slice_contains___redArg___closed__0_value;
LEAN_EXPORT uint8_t l_String_Slice_contains___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_any___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_any___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_all___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_all___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_all(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_endsWith___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_endsWith___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_endsWith(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_endsWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorIdx___impl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorIdx___impl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_operating_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_operating_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_operating_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_atEnd_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_atEnd_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_atEnd_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator_default___redArg();
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator_default___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator_default(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator_default___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator___redArg();
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorOfPure___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorOfPure___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorOfPure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorOfPure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__1_splitter___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_revSplit___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_revSplit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_revSplit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipSuffix_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipSuffix_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipSuffix_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkip_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkip_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkip_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkip_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipSuffixWhile___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipSuffixWhile___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipSuffixWhile(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_skipSuffixWhile___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_revAll___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_revAll___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_revAll(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_revAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropEndWhile___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropEndWhile(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropEndWhile___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_String_Slice_trimAsciiEnd___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_trimAsciiEnd___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_trimAsciiEnd(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_takeEndWhile___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_takeEndWhile(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_takeEndWhile___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00String_Slice_trimAscii_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00String_Slice_trimAscii_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00String_Slice_trimAscii_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00String_Slice_trimAscii_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_trimAscii(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_lines_lineMap(lean_object*);
static const lean_ctor_object l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_lines(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_lines___boxed(lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_startsWith___redArg(lean_object* v_s_1_, lean_object* v_inst_2_){
_start:
{
lean_object* v_startsWith_3_; lean_object* v___x_4_; uint8_t v___x_5_; 
v_startsWith_3_ = lean_ctor_get(v_inst_2_, 2);
lean_inc_ref(v_startsWith_3_);
lean_dec_ref(v_inst_2_);
v___x_4_ = lean_apply_1(v_startsWith_3_, v_s_1_);
v___x_5_ = lean_unbox(v___x_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_startsWith___redArg___boxed(lean_object* v_s_6_, lean_object* v_inst_7_){
_start:
{
uint8_t v_res_8_; lean_object* v_r_9_; 
v_res_8_ = l_String_Slice_startsWith___redArg(v_s_6_, v_inst_7_);
v_r_9_ = lean_box(v_res_8_);
return v_r_9_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_startsWith(lean_object* v_00_u03c1_10_, lean_object* v_s_11_, lean_object* v_pat_12_, lean_object* v_inst_13_){
_start:
{
lean_object* v_startsWith_14_; lean_object* v___x_15_; uint8_t v___x_16_; 
v_startsWith_14_ = lean_ctor_get(v_inst_13_, 2);
lean_inc_ref(v_startsWith_14_);
lean_dec_ref(v_inst_13_);
v___x_15_ = lean_apply_1(v_startsWith_14_, v_s_11_);
v___x_16_ = lean_unbox(v___x_15_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_startsWith___boxed(lean_object* v_00_u03c1_17_, lean_object* v_s_18_, lean_object* v_pat_19_, lean_object* v_inst_20_){
_start:
{
uint8_t v_res_21_; lean_object* v_r_22_; 
v_res_21_ = l_String_Slice_startsWith(v_00_u03c1_17_, v_s_18_, v_pat_19_, v_inst_20_);
lean_dec(v_pat_19_);
v_r_22_ = lean_box(v_res_21_);
return v_r_22_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorIdx___impl___redArg(lean_object* v_x_23_){
_start:
{
lean_object* v___x_24_; 
v___x_24_ = lean_obj_tag_nat(v_x_23_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorIdx___impl___redArg___boxed(lean_object* v_x_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l_String_Slice_SplitIterator_ctorIdx___impl___redArg(v_x_25_);
lean_dec(v_x_25_);
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorIdx___impl(lean_object* v_00_u03c3_27_, lean_object* v_00_u03c1_28_, lean_object* v_pat_29_, lean_object* v_s_30_, lean_object* v_inst_31_, lean_object* v_x_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = lean_obj_tag_nat(v_x_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorIdx___impl___boxed(lean_object* v_00_u03c3_34_, lean_object* v_00_u03c1_35_, lean_object* v_pat_36_, lean_object* v_s_37_, lean_object* v_inst_38_, lean_object* v_x_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_String_Slice_SplitIterator_ctorIdx___impl(v_00_u03c3_34_, v_00_u03c1_35_, v_pat_36_, v_s_37_, v_inst_38_, v_x_39_);
lean_dec(v_x_39_);
lean_dec(v_inst_38_);
lean_dec_ref(v_s_37_);
lean_dec(v_pat_36_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorElim___redArg(lean_object* v_t_41_, lean_object* v_k_42_){
_start:
{
if (lean_obj_tag(v_t_41_) == 0)
{
lean_object* v_currPos_43_; lean_object* v_searcher_44_; lean_object* v___x_45_; 
v_currPos_43_ = lean_ctor_get(v_t_41_, 0);
lean_inc(v_currPos_43_);
v_searcher_44_ = lean_ctor_get(v_t_41_, 1);
lean_inc(v_searcher_44_);
lean_dec_ref_known(v_t_41_, 2);
v___x_45_ = lean_apply_2(v_k_42_, v_currPos_43_, v_searcher_44_);
return v___x_45_;
}
else
{
return v_k_42_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorElim(lean_object* v_00_u03c3_46_, lean_object* v_00_u03c1_47_, lean_object* v_pat_48_, lean_object* v_s_49_, lean_object* v_inst_50_, lean_object* v_motive_51_, lean_object* v_ctorIdx_52_, lean_object* v_t_53_, lean_object* v_h_54_, lean_object* v_k_55_){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_String_Slice_SplitIterator_ctorElim___redArg(v_t_53_, v_k_55_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_ctorElim___boxed(lean_object* v_00_u03c3_57_, lean_object* v_00_u03c1_58_, lean_object* v_pat_59_, lean_object* v_s_60_, lean_object* v_inst_61_, lean_object* v_motive_62_, lean_object* v_ctorIdx_63_, lean_object* v_t_64_, lean_object* v_h_65_, lean_object* v_k_66_){
_start:
{
lean_object* v_res_67_; 
v_res_67_ = l_String_Slice_SplitIterator_ctorElim(v_00_u03c3_57_, v_00_u03c1_58_, v_pat_59_, v_s_60_, v_inst_61_, v_motive_62_, v_ctorIdx_63_, v_t_64_, v_h_65_, v_k_66_);
lean_dec(v_ctorIdx_63_);
lean_dec(v_inst_61_);
lean_dec_ref(v_s_60_);
lean_dec(v_pat_59_);
return v_res_67_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_operating_elim___redArg(lean_object* v_t_68_, lean_object* v_operating_69_){
_start:
{
lean_object* v___x_70_; 
v___x_70_ = l_String_Slice_SplitIterator_ctorElim___redArg(v_t_68_, v_operating_69_);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_operating_elim(lean_object* v_00_u03c3_71_, lean_object* v_00_u03c1_72_, lean_object* v_pat_73_, lean_object* v_s_74_, lean_object* v_inst_75_, lean_object* v_motive_76_, lean_object* v_t_77_, lean_object* v_h_78_, lean_object* v_operating_79_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = l_String_Slice_SplitIterator_ctorElim___redArg(v_t_77_, v_operating_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_operating_elim___boxed(lean_object* v_00_u03c3_81_, lean_object* v_00_u03c1_82_, lean_object* v_pat_83_, lean_object* v_s_84_, lean_object* v_inst_85_, lean_object* v_motive_86_, lean_object* v_t_87_, lean_object* v_h_88_, lean_object* v_operating_89_){
_start:
{
lean_object* v_res_90_; 
v_res_90_ = l_String_Slice_SplitIterator_operating_elim(v_00_u03c3_81_, v_00_u03c1_82_, v_pat_83_, v_s_84_, v_inst_85_, v_motive_86_, v_t_87_, v_h_88_, v_operating_89_);
lean_dec(v_inst_85_);
lean_dec_ref(v_s_84_);
lean_dec(v_pat_83_);
return v_res_90_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_atEnd_elim___redArg(lean_object* v_t_91_, lean_object* v_atEnd_92_){
_start:
{
lean_object* v___x_93_; 
v___x_93_ = l_String_Slice_SplitIterator_ctorElim___redArg(v_t_91_, v_atEnd_92_);
return v___x_93_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_atEnd_elim(lean_object* v_00_u03c3_94_, lean_object* v_00_u03c1_95_, lean_object* v_pat_96_, lean_object* v_s_97_, lean_object* v_inst_98_, lean_object* v_motive_99_, lean_object* v_t_100_, lean_object* v_h_101_, lean_object* v_atEnd_102_){
_start:
{
lean_object* v___x_103_; 
v___x_103_ = l_String_Slice_SplitIterator_ctorElim___redArg(v_t_100_, v_atEnd_102_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_atEnd_elim___boxed(lean_object* v_00_u03c3_104_, lean_object* v_00_u03c1_105_, lean_object* v_pat_106_, lean_object* v_s_107_, lean_object* v_inst_108_, lean_object* v_motive_109_, lean_object* v_t_110_, lean_object* v_h_111_, lean_object* v_atEnd_112_){
_start:
{
lean_object* v_res_113_; 
v_res_113_ = l_String_Slice_SplitIterator_atEnd_elim(v_00_u03c3_104_, v_00_u03c1_105_, v_pat_106_, v_s_107_, v_inst_108_, v_motive_109_, v_t_110_, v_h_111_, v_atEnd_112_);
lean_dec(v_inst_108_);
lean_dec_ref(v_s_107_);
lean_dec(v_pat_106_);
return v_res_113_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator_default___redArg(){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = lean_box(1);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator_default___redArg___boxed(lean_object* v___dummy_116_){
_start:
{
lean_object* v_res_117_; 
v_res_117_ = l_String_Slice_instInhabitedSplitIterator_default___redArg();
return v_res_117_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator_default(lean_object* v_00_u03c3_118_, lean_object* v_00_u03c1_119_, lean_object* v_pat_120_, lean_object* v_s_121_, lean_object* v_inst_122_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = lean_box(1);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator_default___boxed(lean_object* v_00_u03c3_124_, lean_object* v_00_u03c1_125_, lean_object* v_pat_126_, lean_object* v_s_127_, lean_object* v_inst_128_){
_start:
{
lean_object* v_res_129_; 
v_res_129_ = l_String_Slice_instInhabitedSplitIterator_default(v_00_u03c3_124_, v_00_u03c1_125_, v_pat_126_, v_s_127_, v_inst_128_);
lean_dec(v_inst_128_);
lean_dec_ref(v_s_127_);
lean_dec(v_pat_126_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator___redArg(){
_start:
{
lean_object* v___x_131_; 
v___x_131_ = lean_box(1);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator___redArg___boxed(lean_object* v___dummy_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = l_String_Slice_instInhabitedSplitIterator___redArg();
return v_res_133_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator(lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_){
_start:
{
lean_object* v___x_139_; 
v___x_139_ = lean_box(1);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitIterator___boxed(lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = l_String_Slice_instInhabitedSplitIterator(v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_);
lean_dec(v_a_144_);
lean_dec_ref(v_a_143_);
lean_dec(v_a_142_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_PlausibleStep_ctorIdx___impl(uint8_t v_x_146_){
_start:
{
lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_147_ = lean_box(v_x_146_);
v___x_148_ = lean_obj_tag_nat(v___x_147_);
lean_dec(v___x_147_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_PlausibleStep_ctorIdx___impl___boxed(lean_object* v_x_149_){
_start:
{
uint8_t v_x_4__boxed_150_; lean_object* v_res_151_; 
v_x_4__boxed_150_ = lean_unbox(v_x_149_);
v_res_151_ = l_String_Slice_SplitIterator_PlausibleStep_ctorIdx___impl(v_x_4__boxed_150_);
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorIdSubslice___redArg___lam__0(lean_object* v_inst_152_, lean_object* v_s_153_, lean_object* v_x_154_){
_start:
{
if (lean_obj_tag(v_x_154_) == 0)
{
lean_object* v_currPos_155_; lean_object* v_searcher_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_199_; 
v_currPos_155_ = lean_ctor_get(v_x_154_, 0);
v_searcher_156_ = lean_ctor_get(v_x_154_, 1);
v_isSharedCheck_199_ = !lean_is_exclusive(v_x_154_);
if (v_isSharedCheck_199_ == 0)
{
v___x_158_ = v_x_154_;
v_isShared_159_ = v_isSharedCheck_199_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_searcher_156_);
lean_inc(v_currPos_155_);
lean_dec(v_x_154_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_199_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_160_; 
lean_inc_ref(v_s_153_);
v___x_160_ = lean_apply_2(v_inst_152_, v_s_153_, v_searcher_156_);
switch(lean_obj_tag(v___x_160_))
{
case 0:
{
lean_object* v_out_161_; 
v_out_161_ = lean_ctor_get(v___x_160_, 1);
lean_inc(v_out_161_);
if (lean_obj_tag(v_out_161_) == 0)
{
lean_object* v_it_162_; lean_object* v___x_164_; 
lean_dec_ref_known(v_out_161_, 2);
lean_dec_ref(v_s_153_);
v_it_162_ = lean_ctor_get(v___x_160_, 0);
lean_inc(v_it_162_);
lean_dec_ref_known(v___x_160_, 2);
if (v_isShared_159_ == 0)
{
lean_ctor_set(v___x_158_, 1, v_it_162_);
v___x_164_ = v___x_158_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_currPos_155_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v_it_162_);
v___x_164_ = v_reuseFailAlloc_166_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
lean_object* v___x_165_; 
v___x_165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_165_, 0, v___x_164_);
return v___x_165_;
}
}
else
{
lean_object* v_it_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_180_; 
v_it_167_ = lean_ctor_get(v___x_160_, 0);
v_isSharedCheck_180_ = !lean_is_exclusive(v___x_160_);
if (v_isSharedCheck_180_ == 0)
{
lean_object* v_unused_181_; 
v_unused_181_ = lean_ctor_get(v___x_160_, 1);
lean_dec(v_unused_181_);
v___x_169_ = v___x_160_;
v_isShared_170_ = v_isSharedCheck_180_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_it_167_);
lean_dec(v___x_160_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_180_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v_startPos_171_; lean_object* v_endPos_172_; lean_object* v_slice_173_; lean_object* v_nextIt_175_; 
v_startPos_171_ = lean_ctor_get(v_out_161_, 0);
lean_inc(v_startPos_171_);
v_endPos_172_ = lean_ctor_get(v_out_161_, 1);
lean_inc(v_endPos_172_);
lean_dec_ref_known(v_out_161_, 2);
v_slice_173_ = l_String_Slice_subslice_x21(v_s_153_, v_currPos_155_, v_startPos_171_);
lean_dec_ref(v_s_153_);
if (v_isShared_159_ == 0)
{
lean_ctor_set(v___x_158_, 1, v_it_167_);
lean_ctor_set(v___x_158_, 0, v_endPos_172_);
v_nextIt_175_ = v___x_158_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v_endPos_172_);
lean_ctor_set(v_reuseFailAlloc_179_, 1, v_it_167_);
v_nextIt_175_ = v_reuseFailAlloc_179_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
lean_object* v___x_177_; 
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 1, v_slice_173_);
lean_ctor_set(v___x_169_, 0, v_nextIt_175_);
v___x_177_ = v___x_169_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v_nextIt_175_);
lean_ctor_set(v_reuseFailAlloc_178_, 1, v_slice_173_);
v___x_177_ = v_reuseFailAlloc_178_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
return v___x_177_;
}
}
}
}
}
case 1:
{
lean_object* v_it_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_192_; 
lean_dec_ref(v_s_153_);
v_it_182_ = lean_ctor_get(v___x_160_, 0);
v_isSharedCheck_192_ = !lean_is_exclusive(v___x_160_);
if (v_isSharedCheck_192_ == 0)
{
v___x_184_ = v___x_160_;
v_isShared_185_ = v_isSharedCheck_192_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_it_182_);
lean_dec(v___x_160_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_192_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v___x_187_; 
if (v_isShared_159_ == 0)
{
lean_ctor_set(v___x_158_, 1, v_it_182_);
v___x_187_ = v___x_158_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v_currPos_155_);
lean_ctor_set(v_reuseFailAlloc_191_, 1, v_it_182_);
v___x_187_ = v_reuseFailAlloc_191_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
lean_object* v___x_189_; 
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 0, v___x_187_);
v___x_189_ = v___x_184_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v___x_187_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
}
}
default: 
{
lean_object* v_startInclusive_193_; lean_object* v_endExclusive_194_; lean_object* v___x_195_; lean_object* v_slice_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
lean_del_object(v___x_158_);
v_startInclusive_193_ = lean_ctor_get(v_s_153_, 1);
lean_inc(v_startInclusive_193_);
v_endExclusive_194_ = lean_ctor_get(v_s_153_, 2);
lean_inc(v_endExclusive_194_);
lean_dec_ref(v_s_153_);
v___x_195_ = lean_nat_sub(v_endExclusive_194_, v_startInclusive_193_);
lean_dec(v_startInclusive_193_);
lean_dec(v_endExclusive_194_);
v_slice_196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_slice_196_, 0, v_currPos_155_);
lean_ctor_set(v_slice_196_, 1, v___x_195_);
v___x_197_ = lean_box(1);
v___x_198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_198_, 0, v___x_197_);
lean_ctor_set(v___x_198_, 1, v_slice_196_);
return v___x_198_;
}
}
}
}
else
{
lean_object* v___x_200_; 
lean_dec_ref(v_s_153_);
lean_dec(v_inst_152_);
v___x_200_ = lean_box(2);
return v___x_200_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorIdSubslice___redArg(lean_object* v_inst_201_, lean_object* v_s_202_){
_start:
{
lean_object* v___f_203_; 
v___f_203_ = lean_alloc_closure((void*)(l_String_Slice_SplitIterator_instIteratorIdSubslice___redArg___lam__0), 3, 2);
lean_closure_set(v___f_203_, 0, v_inst_201_);
lean_closure_set(v___f_203_, 1, v_s_202_);
return v___f_203_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorIdSubslice(lean_object* v_00_u03c1_204_, lean_object* v_00_u03c3_205_, lean_object* v_inst_206_, lean_object* v_pat_207_, lean_object* v_inst_208_, lean_object* v_s_209_){
_start:
{
lean_object* v___f_210_; 
v___f_210_ = lean_alloc_closure((void*)(l_String_Slice_SplitIterator_instIteratorIdSubslice___redArg___lam__0), 3, 2);
lean_closure_set(v___f_210_, 0, v_inst_206_);
lean_closure_set(v___f_210_, 1, v_s_209_);
return v___f_210_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorIdSubslice___boxed(lean_object* v_00_u03c1_211_, lean_object* v_00_u03c3_212_, lean_object* v_inst_213_, lean_object* v_pat_214_, lean_object* v_inst_215_, lean_object* v_s_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l_String_Slice_SplitIterator_instIteratorIdSubslice(v_00_u03c1_211_, v_00_u03c3_212_, v_inst_213_, v_pat_214_, v_inst_215_, v_s_216_);
lean_dec(v_inst_215_);
lean_dec(v_pat_214_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption___redArg(lean_object* v_x_218_){
_start:
{
if (lean_obj_tag(v_x_218_) == 0)
{
lean_object* v_searcher_219_; lean_object* v___x_220_; 
v_searcher_219_ = lean_ctor_get(v_x_218_, 1);
lean_inc(v_searcher_219_);
v___x_220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_220_, 0, v_searcher_219_);
return v___x_220_;
}
else
{
lean_object* v___x_221_; 
v___x_221_ = lean_box(0);
return v___x_221_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption___redArg___boxed(lean_object* v_x_222_){
_start:
{
lean_object* v_res_223_; 
v_res_223_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption___redArg(v_x_222_);
lean_dec(v_x_222_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption(lean_object* v_00_u03c1_224_, lean_object* v_00_u03c3_225_, lean_object* v_pat_226_, lean_object* v_inst_227_, lean_object* v_s_228_, lean_object* v_x_229_){
_start:
{
lean_object* v___x_230_; 
v___x_230_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption___redArg(v_x_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption___boxed(lean_object* v_00_u03c1_231_, lean_object* v_00_u03c3_232_, lean_object* v_pat_233_, lean_object* v_inst_234_, lean_object* v_s_235_, lean_object* v_x_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption(v_00_u03c1_231_, v_00_u03c3_232_, v_pat_233_, v_inst_234_, v_s_235_, v_x_236_);
lean_dec(v_x_236_);
lean_dec_ref(v_s_235_);
lean_dec(v_inst_234_);
lean_dec(v_pat_233_);
return v_res_237_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__5_splitter___redArg(lean_object* v_x_238_, lean_object* v_h__1_239_, lean_object* v_h__2_240_){
_start:
{
if (lean_obj_tag(v_x_238_) == 0)
{
lean_object* v_currPos_241_; lean_object* v_searcher_242_; lean_object* v___x_243_; 
lean_dec(v_h__2_240_);
v_currPos_241_ = lean_ctor_get(v_x_238_, 0);
lean_inc(v_currPos_241_);
v_searcher_242_ = lean_ctor_get(v_x_238_, 1);
lean_inc(v_searcher_242_);
lean_dec_ref_known(v_x_238_, 2);
v___x_243_ = lean_apply_2(v_h__1_239_, v_currPos_241_, v_searcher_242_);
return v___x_243_;
}
else
{
lean_object* v___x_244_; lean_object* v___x_245_; 
lean_dec(v_h__1_239_);
v___x_244_ = lean_box(0);
v___x_245_ = lean_apply_1(v_h__2_240_, v___x_244_);
return v___x_245_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__5_splitter(lean_object* v_00_u03c1_246_, lean_object* v_00_u03c3_247_, lean_object* v_pat_248_, lean_object* v_inst_249_, lean_object* v_s_250_, lean_object* v_motive_251_, lean_object* v_x_252_, lean_object* v_h__1_253_, lean_object* v_h__2_254_){
_start:
{
if (lean_obj_tag(v_x_252_) == 0)
{
lean_object* v_currPos_255_; lean_object* v_searcher_256_; lean_object* v___x_257_; 
lean_dec(v_h__2_254_);
v_currPos_255_ = lean_ctor_get(v_x_252_, 0);
lean_inc(v_currPos_255_);
v_searcher_256_ = lean_ctor_get(v_x_252_, 1);
lean_inc(v_searcher_256_);
lean_dec_ref_known(v_x_252_, 2);
v___x_257_ = lean_apply_2(v_h__1_253_, v_currPos_255_, v_searcher_256_);
return v___x_257_;
}
else
{
lean_object* v___x_258_; lean_object* v___x_259_; 
lean_dec(v_h__1_253_);
v___x_258_ = lean_box(0);
v___x_259_ = lean_apply_1(v_h__2_254_, v___x_258_);
return v___x_259_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__5_splitter___boxed(lean_object* v_00_u03c1_260_, lean_object* v_00_u03c3_261_, lean_object* v_pat_262_, lean_object* v_inst_263_, lean_object* v_s_264_, lean_object* v_motive_265_, lean_object* v_x_266_, lean_object* v_h__1_267_, lean_object* v_h__2_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__5_splitter(v_00_u03c1_260_, v_00_u03c3_261_, v_pat_262_, v_inst_263_, v_s_264_, v_motive_265_, v_x_266_, v_h__1_267_, v_h__2_268_);
lean_dec_ref(v_s_264_);
lean_dec(v_inst_263_);
lean_dec(v_pat_262_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__3_splitter___redArg(lean_object* v_x_270_, lean_object* v_h__1_271_, lean_object* v_h__2_272_, lean_object* v_h__3_273_, lean_object* v_h__4_274_){
_start:
{
switch(lean_obj_tag(v_x_270_))
{
case 0:
{
lean_object* v_out_275_; 
lean_dec(v_h__4_274_);
lean_dec(v_h__3_273_);
v_out_275_ = lean_ctor_get(v_x_270_, 1);
lean_inc(v_out_275_);
if (lean_obj_tag(v_out_275_) == 0)
{
lean_object* v_it_276_; lean_object* v_startPos_277_; lean_object* v_endPos_278_; lean_object* v___x_279_; 
lean_dec(v_h__1_271_);
v_it_276_ = lean_ctor_get(v_x_270_, 0);
lean_inc(v_it_276_);
lean_dec_ref_known(v_x_270_, 2);
v_startPos_277_ = lean_ctor_get(v_out_275_, 0);
lean_inc(v_startPos_277_);
v_endPos_278_ = lean_ctor_get(v_out_275_, 1);
lean_inc(v_endPos_278_);
lean_dec_ref_known(v_out_275_, 2);
v___x_279_ = lean_apply_5(v_h__2_272_, v_it_276_, v_startPos_277_, v_endPos_278_, lean_box(0), lean_box(0));
return v___x_279_;
}
else
{
lean_object* v_it_280_; lean_object* v_startPos_281_; lean_object* v_endPos_282_; lean_object* v___x_283_; 
lean_dec(v_h__2_272_);
v_it_280_ = lean_ctor_get(v_x_270_, 0);
lean_inc(v_it_280_);
lean_dec_ref_known(v_x_270_, 2);
v_startPos_281_ = lean_ctor_get(v_out_275_, 0);
lean_inc(v_startPos_281_);
v_endPos_282_ = lean_ctor_get(v_out_275_, 1);
lean_inc(v_endPos_282_);
lean_dec_ref_known(v_out_275_, 2);
v___x_283_ = lean_apply_5(v_h__1_271_, v_it_280_, v_startPos_281_, v_endPos_282_, lean_box(0), lean_box(0));
return v___x_283_;
}
}
case 1:
{
lean_object* v_it_284_; lean_object* v___x_285_; 
lean_dec(v_h__4_274_);
lean_dec(v_h__2_272_);
lean_dec(v_h__1_271_);
v_it_284_ = lean_ctor_get(v_x_270_, 0);
lean_inc(v_it_284_);
lean_dec_ref_known(v_x_270_, 1);
v___x_285_ = lean_apply_3(v_h__3_273_, v_it_284_, lean_box(0), lean_box(0));
return v___x_285_;
}
default: 
{
lean_object* v___x_286_; 
lean_dec(v_h__3_273_);
lean_dec(v_h__2_272_);
lean_dec(v_h__1_271_);
v___x_286_ = lean_apply_2(v_h__4_274_, lean_box(0), lean_box(0));
return v___x_286_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__3_splitter(lean_object* v_00_u03c3_287_, lean_object* v_inst_288_, lean_object* v_s_289_, lean_object* v_searcher_290_, lean_object* v_motive_291_, lean_object* v_x_292_, lean_object* v_h__1_293_, lean_object* v_h__2_294_, lean_object* v_h__3_295_, lean_object* v_h__4_296_){
_start:
{
switch(lean_obj_tag(v_x_292_))
{
case 0:
{
lean_object* v_out_297_; 
lean_dec(v_h__4_296_);
lean_dec(v_h__3_295_);
v_out_297_ = lean_ctor_get(v_x_292_, 1);
lean_inc(v_out_297_);
if (lean_obj_tag(v_out_297_) == 0)
{
lean_object* v_it_298_; lean_object* v_startPos_299_; lean_object* v_endPos_300_; lean_object* v___x_301_; 
lean_dec(v_h__1_293_);
v_it_298_ = lean_ctor_get(v_x_292_, 0);
lean_inc(v_it_298_);
lean_dec_ref_known(v_x_292_, 2);
v_startPos_299_ = lean_ctor_get(v_out_297_, 0);
lean_inc(v_startPos_299_);
v_endPos_300_ = lean_ctor_get(v_out_297_, 1);
lean_inc(v_endPos_300_);
lean_dec_ref_known(v_out_297_, 2);
v___x_301_ = lean_apply_5(v_h__2_294_, v_it_298_, v_startPos_299_, v_endPos_300_, lean_box(0), lean_box(0));
return v___x_301_;
}
else
{
lean_object* v_it_302_; lean_object* v_startPos_303_; lean_object* v_endPos_304_; lean_object* v___x_305_; 
lean_dec(v_h__2_294_);
v_it_302_ = lean_ctor_get(v_x_292_, 0);
lean_inc(v_it_302_);
lean_dec_ref_known(v_x_292_, 2);
v_startPos_303_ = lean_ctor_get(v_out_297_, 0);
lean_inc(v_startPos_303_);
v_endPos_304_ = lean_ctor_get(v_out_297_, 1);
lean_inc(v_endPos_304_);
lean_dec_ref_known(v_out_297_, 2);
v___x_305_ = lean_apply_5(v_h__1_293_, v_it_302_, v_startPos_303_, v_endPos_304_, lean_box(0), lean_box(0));
return v___x_305_;
}
}
case 1:
{
lean_object* v_it_306_; lean_object* v___x_307_; 
lean_dec(v_h__4_296_);
lean_dec(v_h__2_294_);
lean_dec(v_h__1_293_);
v_it_306_ = lean_ctor_get(v_x_292_, 0);
lean_inc(v_it_306_);
lean_dec_ref_known(v_x_292_, 1);
v___x_307_ = lean_apply_3(v_h__3_295_, v_it_306_, lean_box(0), lean_box(0));
return v___x_307_;
}
default: 
{
lean_object* v___x_308_; 
lean_dec(v_h__3_295_);
lean_dec(v_h__2_294_);
lean_dec(v_h__1_293_);
v___x_308_ = lean_apply_2(v_h__4_296_, lean_box(0), lean_box(0));
return v___x_308_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__3_splitter___boxed(lean_object* v_00_u03c3_309_, lean_object* v_inst_310_, lean_object* v_s_311_, lean_object* v_searcher_312_, lean_object* v_motive_313_, lean_object* v_x_314_, lean_object* v_h__1_315_, lean_object* v_h__2_316_, lean_object* v_h__3_317_, lean_object* v_h__4_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__3_splitter(v_00_u03c3_309_, v_inst_310_, v_s_311_, v_searcher_312_, v_motive_313_, v_x_314_, v_h__1_315_, v_h__2_316_, v_h__3_317_, v_h__4_318_);
lean_dec(v_searcher_312_);
lean_dec_ref(v_s_311_);
lean_dec(v_inst_310_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__1_splitter___redArg(lean_object* v_x_320_, lean_object* v_x_321_, lean_object* v_h__1_322_, lean_object* v_h__2_323_, lean_object* v_h__3_324_, lean_object* v_h__4_325_, lean_object* v_h__5_326_, lean_object* v_h__6_327_, lean_object* v_h__7_328_, lean_object* v_h__8_329_){
_start:
{
if (lean_obj_tag(v_x_320_) == 0)
{
lean_dec(v_h__8_329_);
lean_dec(v_h__7_328_);
lean_dec(v_h__6_327_);
switch(lean_obj_tag(v_x_321_))
{
case 0:
{
lean_object* v_it_330_; 
lean_dec(v_h__5_326_);
lean_dec(v_h__4_325_);
lean_dec(v_h__3_324_);
v_it_330_ = lean_ctor_get(v_x_321_, 0);
if (lean_obj_tag(v_it_330_) == 0)
{
lean_object* v_currPos_331_; lean_object* v_searcher_332_; lean_object* v_out_333_; lean_object* v_currPos_334_; lean_object* v_searcher_335_; lean_object* v___x_336_; 
lean_inc_ref(v_it_330_);
lean_dec(v_h__2_323_);
v_currPos_331_ = lean_ctor_get(v_x_320_, 0);
lean_inc(v_currPos_331_);
v_searcher_332_ = lean_ctor_get(v_x_320_, 1);
lean_inc(v_searcher_332_);
lean_dec_ref_known(v_x_320_, 2);
v_out_333_ = lean_ctor_get(v_x_321_, 1);
lean_inc(v_out_333_);
lean_dec_ref_known(v_x_321_, 2);
v_currPos_334_ = lean_ctor_get(v_it_330_, 0);
lean_inc(v_currPos_334_);
v_searcher_335_ = lean_ctor_get(v_it_330_, 1);
lean_inc(v_searcher_335_);
lean_dec_ref_known(v_it_330_, 2);
v___x_336_ = lean_apply_5(v_h__1_322_, v_currPos_331_, v_searcher_332_, v_currPos_334_, v_searcher_335_, v_out_333_);
return v___x_336_;
}
else
{
lean_object* v_currPos_337_; lean_object* v_searcher_338_; lean_object* v_out_339_; lean_object* v___x_340_; 
lean_dec(v_h__1_322_);
v_currPos_337_ = lean_ctor_get(v_x_320_, 0);
lean_inc(v_currPos_337_);
v_searcher_338_ = lean_ctor_get(v_x_320_, 1);
lean_inc(v_searcher_338_);
lean_dec_ref_known(v_x_320_, 2);
v_out_339_ = lean_ctor_get(v_x_321_, 1);
lean_inc(v_out_339_);
lean_dec_ref_known(v_x_321_, 2);
v___x_340_ = lean_apply_3(v_h__2_323_, v_currPos_337_, v_searcher_338_, v_out_339_);
return v___x_340_;
}
}
case 1:
{
lean_object* v_it_341_; 
lean_dec(v_h__5_326_);
lean_dec(v_h__2_323_);
lean_dec(v_h__1_322_);
v_it_341_ = lean_ctor_get(v_x_321_, 0);
lean_inc(v_it_341_);
lean_dec_ref_known(v_x_321_, 1);
if (lean_obj_tag(v_it_341_) == 0)
{
lean_object* v_currPos_342_; lean_object* v_searcher_343_; lean_object* v_currPos_344_; lean_object* v_searcher_345_; lean_object* v___x_346_; 
lean_dec(v_h__4_325_);
v_currPos_342_ = lean_ctor_get(v_x_320_, 0);
lean_inc(v_currPos_342_);
v_searcher_343_ = lean_ctor_get(v_x_320_, 1);
lean_inc(v_searcher_343_);
lean_dec_ref_known(v_x_320_, 2);
v_currPos_344_ = lean_ctor_get(v_it_341_, 0);
lean_inc(v_currPos_344_);
v_searcher_345_ = lean_ctor_get(v_it_341_, 1);
lean_inc(v_searcher_345_);
lean_dec_ref_known(v_it_341_, 2);
v___x_346_ = lean_apply_4(v_h__3_324_, v_currPos_342_, v_searcher_343_, v_currPos_344_, v_searcher_345_);
return v___x_346_;
}
else
{
lean_object* v_currPos_347_; lean_object* v_searcher_348_; lean_object* v___x_349_; 
lean_dec(v_h__3_324_);
v_currPos_347_ = lean_ctor_get(v_x_320_, 0);
lean_inc(v_currPos_347_);
v_searcher_348_ = lean_ctor_get(v_x_320_, 1);
lean_inc(v_searcher_348_);
lean_dec_ref_known(v_x_320_, 2);
v___x_349_ = lean_apply_2(v_h__4_325_, v_currPos_347_, v_searcher_348_);
return v___x_349_;
}
}
default: 
{
lean_object* v_currPos_350_; lean_object* v_searcher_351_; lean_object* v___x_352_; 
lean_dec(v_h__4_325_);
lean_dec(v_h__3_324_);
lean_dec(v_h__2_323_);
lean_dec(v_h__1_322_);
v_currPos_350_ = lean_ctor_get(v_x_320_, 0);
lean_inc(v_currPos_350_);
v_searcher_351_ = lean_ctor_get(v_x_320_, 1);
lean_inc(v_searcher_351_);
lean_dec_ref_known(v_x_320_, 2);
v___x_352_ = lean_apply_2(v_h__5_326_, v_currPos_350_, v_searcher_351_);
return v___x_352_;
}
}
}
else
{
lean_dec(v_h__5_326_);
lean_dec(v_h__4_325_);
lean_dec(v_h__3_324_);
lean_dec(v_h__2_323_);
lean_dec(v_h__1_322_);
switch(lean_obj_tag(v_x_321_))
{
case 0:
{
lean_object* v_it_353_; lean_object* v_out_354_; lean_object* v___x_355_; 
lean_dec(v_h__8_329_);
lean_dec(v_h__7_328_);
v_it_353_ = lean_ctor_get(v_x_321_, 0);
lean_inc(v_it_353_);
v_out_354_ = lean_ctor_get(v_x_321_, 1);
lean_inc(v_out_354_);
lean_dec_ref_known(v_x_321_, 2);
v___x_355_ = lean_apply_2(v_h__6_327_, v_it_353_, v_out_354_);
return v___x_355_;
}
case 1:
{
lean_object* v_it_356_; lean_object* v___x_357_; 
lean_dec(v_h__8_329_);
lean_dec(v_h__6_327_);
v_it_356_ = lean_ctor_get(v_x_321_, 0);
lean_inc(v_it_356_);
lean_dec_ref_known(v_x_321_, 1);
v___x_357_ = lean_apply_1(v_h__7_328_, v_it_356_);
return v___x_357_;
}
default: 
{
lean_object* v___x_358_; lean_object* v___x_359_; 
lean_dec(v_h__7_328_);
lean_dec(v_h__6_327_);
v___x_358_ = lean_box(0);
v___x_359_ = lean_apply_1(v_h__8_329_, v___x_358_);
return v___x_359_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__1_splitter(lean_object* v_00_u03c1_360_, lean_object* v_00_u03c3_361_, lean_object* v_pat_362_, lean_object* v_inst_363_, lean_object* v_s_364_, lean_object* v_motive_365_, lean_object* v_x_366_, lean_object* v_x_367_, lean_object* v_h__1_368_, lean_object* v_h__2_369_, lean_object* v_h__3_370_, lean_object* v_h__4_371_, lean_object* v_h__5_372_, lean_object* v_h__6_373_, lean_object* v_h__7_374_, lean_object* v_h__8_375_){
_start:
{
if (lean_obj_tag(v_x_366_) == 0)
{
lean_dec(v_h__8_375_);
lean_dec(v_h__7_374_);
lean_dec(v_h__6_373_);
switch(lean_obj_tag(v_x_367_))
{
case 0:
{
lean_object* v_it_376_; 
lean_dec(v_h__5_372_);
lean_dec(v_h__4_371_);
lean_dec(v_h__3_370_);
v_it_376_ = lean_ctor_get(v_x_367_, 0);
if (lean_obj_tag(v_it_376_) == 0)
{
lean_object* v_currPos_377_; lean_object* v_searcher_378_; lean_object* v_out_379_; lean_object* v_currPos_380_; lean_object* v_searcher_381_; lean_object* v___x_382_; 
lean_inc_ref(v_it_376_);
lean_dec(v_h__2_369_);
v_currPos_377_ = lean_ctor_get(v_x_366_, 0);
lean_inc(v_currPos_377_);
v_searcher_378_ = lean_ctor_get(v_x_366_, 1);
lean_inc(v_searcher_378_);
lean_dec_ref_known(v_x_366_, 2);
v_out_379_ = lean_ctor_get(v_x_367_, 1);
lean_inc(v_out_379_);
lean_dec_ref_known(v_x_367_, 2);
v_currPos_380_ = lean_ctor_get(v_it_376_, 0);
lean_inc(v_currPos_380_);
v_searcher_381_ = lean_ctor_get(v_it_376_, 1);
lean_inc(v_searcher_381_);
lean_dec_ref_known(v_it_376_, 2);
v___x_382_ = lean_apply_5(v_h__1_368_, v_currPos_377_, v_searcher_378_, v_currPos_380_, v_searcher_381_, v_out_379_);
return v___x_382_;
}
else
{
lean_object* v_currPos_383_; lean_object* v_searcher_384_; lean_object* v_out_385_; lean_object* v___x_386_; 
lean_dec(v_h__1_368_);
v_currPos_383_ = lean_ctor_get(v_x_366_, 0);
lean_inc(v_currPos_383_);
v_searcher_384_ = lean_ctor_get(v_x_366_, 1);
lean_inc(v_searcher_384_);
lean_dec_ref_known(v_x_366_, 2);
v_out_385_ = lean_ctor_get(v_x_367_, 1);
lean_inc(v_out_385_);
lean_dec_ref_known(v_x_367_, 2);
v___x_386_ = lean_apply_3(v_h__2_369_, v_currPos_383_, v_searcher_384_, v_out_385_);
return v___x_386_;
}
}
case 1:
{
lean_object* v_it_387_; 
lean_dec(v_h__5_372_);
lean_dec(v_h__2_369_);
lean_dec(v_h__1_368_);
v_it_387_ = lean_ctor_get(v_x_367_, 0);
lean_inc(v_it_387_);
lean_dec_ref_known(v_x_367_, 1);
if (lean_obj_tag(v_it_387_) == 0)
{
lean_object* v_currPos_388_; lean_object* v_searcher_389_; lean_object* v_currPos_390_; lean_object* v_searcher_391_; lean_object* v___x_392_; 
lean_dec(v_h__4_371_);
v_currPos_388_ = lean_ctor_get(v_x_366_, 0);
lean_inc(v_currPos_388_);
v_searcher_389_ = lean_ctor_get(v_x_366_, 1);
lean_inc(v_searcher_389_);
lean_dec_ref_known(v_x_366_, 2);
v_currPos_390_ = lean_ctor_get(v_it_387_, 0);
lean_inc(v_currPos_390_);
v_searcher_391_ = lean_ctor_get(v_it_387_, 1);
lean_inc(v_searcher_391_);
lean_dec_ref_known(v_it_387_, 2);
v___x_392_ = lean_apply_4(v_h__3_370_, v_currPos_388_, v_searcher_389_, v_currPos_390_, v_searcher_391_);
return v___x_392_;
}
else
{
lean_object* v_currPos_393_; lean_object* v_searcher_394_; lean_object* v___x_395_; 
lean_dec(v_h__3_370_);
v_currPos_393_ = lean_ctor_get(v_x_366_, 0);
lean_inc(v_currPos_393_);
v_searcher_394_ = lean_ctor_get(v_x_366_, 1);
lean_inc(v_searcher_394_);
lean_dec_ref_known(v_x_366_, 2);
v___x_395_ = lean_apply_2(v_h__4_371_, v_currPos_393_, v_searcher_394_);
return v___x_395_;
}
}
default: 
{
lean_object* v_currPos_396_; lean_object* v_searcher_397_; lean_object* v___x_398_; 
lean_dec(v_h__4_371_);
lean_dec(v_h__3_370_);
lean_dec(v_h__2_369_);
lean_dec(v_h__1_368_);
v_currPos_396_ = lean_ctor_get(v_x_366_, 0);
lean_inc(v_currPos_396_);
v_searcher_397_ = lean_ctor_get(v_x_366_, 1);
lean_inc(v_searcher_397_);
lean_dec_ref_known(v_x_366_, 2);
v___x_398_ = lean_apply_2(v_h__5_372_, v_currPos_396_, v_searcher_397_);
return v___x_398_;
}
}
}
else
{
lean_dec(v_h__5_372_);
lean_dec(v_h__4_371_);
lean_dec(v_h__3_370_);
lean_dec(v_h__2_369_);
lean_dec(v_h__1_368_);
switch(lean_obj_tag(v_x_367_))
{
case 0:
{
lean_object* v_it_399_; lean_object* v_out_400_; lean_object* v___x_401_; 
lean_dec(v_h__8_375_);
lean_dec(v_h__7_374_);
v_it_399_ = lean_ctor_get(v_x_367_, 0);
lean_inc(v_it_399_);
v_out_400_ = lean_ctor_get(v_x_367_, 1);
lean_inc(v_out_400_);
lean_dec_ref_known(v_x_367_, 2);
v___x_401_ = lean_apply_2(v_h__6_373_, v_it_399_, v_out_400_);
return v___x_401_;
}
case 1:
{
lean_object* v_it_402_; lean_object* v___x_403_; 
lean_dec(v_h__8_375_);
lean_dec(v_h__6_373_);
v_it_402_ = lean_ctor_get(v_x_367_, 0);
lean_inc(v_it_402_);
lean_dec_ref_known(v_x_367_, 1);
v___x_403_ = lean_apply_1(v_h__7_374_, v_it_402_);
return v___x_403_;
}
default: 
{
lean_object* v___x_404_; lean_object* v___x_405_; 
lean_dec(v_h__7_374_);
lean_dec(v_h__6_373_);
v___x_404_ = lean_box(0);
v___x_405_ = lean_apply_1(v_h__8_375_, v___x_404_);
return v___x_405_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__1_splitter___boxed(lean_object* v_00_u03c1_406_, lean_object* v_00_u03c3_407_, lean_object* v_pat_408_, lean_object* v_inst_409_, lean_object* v_s_410_, lean_object* v_motive_411_, lean_object* v_x_412_, lean_object* v_x_413_, lean_object* v_h__1_414_, lean_object* v_h__2_415_, lean_object* v_h__3_416_, lean_object* v_h__4_417_, lean_object* v_h__5_418_, lean_object* v_h__6_419_, lean_object* v_h__7_420_, lean_object* v_h__8_421_){
_start:
{
lean_object* v_res_422_; 
v_res_422_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_instIteratorIdSubslice_match__1_splitter(v_00_u03c1_406_, v_00_u03c3_407_, v_pat_408_, v_inst_409_, v_s_410_, v_motive_411_, v_x_412_, v_x_413_, v_h__1_414_, v_h__2_415_, v_h__3_416_, v_h__4_417_, v_h__5_418_, v_h__6_419_, v_h__7_420_, v_h__8_421_);
lean_dec_ref(v_s_410_);
lean_dec(v_inst_409_);
lean_dec(v_pat_408_);
return v_res_422_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption_match__1_splitter___redArg(lean_object* v_x_423_, lean_object* v_h__1_424_, lean_object* v_h__2_425_){
_start:
{
if (lean_obj_tag(v_x_423_) == 0)
{
lean_object* v_currPos_426_; lean_object* v_searcher_427_; lean_object* v___x_428_; 
lean_dec(v_h__2_425_);
v_currPos_426_ = lean_ctor_get(v_x_423_, 0);
lean_inc(v_currPos_426_);
v_searcher_427_ = lean_ctor_get(v_x_423_, 1);
lean_inc(v_searcher_427_);
lean_dec_ref_known(v_x_423_, 2);
v___x_428_ = lean_apply_2(v_h__1_424_, v_currPos_426_, v_searcher_427_);
return v___x_428_;
}
else
{
lean_object* v___x_429_; lean_object* v___x_430_; 
lean_dec(v_h__1_424_);
v___x_429_ = lean_box(0);
v___x_430_ = lean_apply_1(v_h__2_425_, v___x_429_);
return v___x_430_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption_match__1_splitter(lean_object* v_00_u03c1_431_, lean_object* v_00_u03c3_432_, lean_object* v_pat_433_, lean_object* v_inst_434_, lean_object* v_s_435_, lean_object* v_motive_436_, lean_object* v_x_437_, lean_object* v_h__1_438_, lean_object* v_h__2_439_){
_start:
{
if (lean_obj_tag(v_x_437_) == 0)
{
lean_object* v_currPos_440_; lean_object* v_searcher_441_; lean_object* v___x_442_; 
lean_dec(v_h__2_439_);
v_currPos_440_ = lean_ctor_get(v_x_437_, 0);
lean_inc(v_currPos_440_);
v_searcher_441_ = lean_ctor_get(v_x_437_, 1);
lean_inc(v_searcher_441_);
lean_dec_ref_known(v_x_437_, 2);
v___x_442_ = lean_apply_2(v_h__1_438_, v_currPos_440_, v_searcher_441_);
return v___x_442_;
}
else
{
lean_object* v___x_443_; lean_object* v___x_444_; 
lean_dec(v_h__1_438_);
v___x_443_ = lean_box(0);
v___x_444_ = lean_apply_1(v_h__2_439_, v___x_443_);
return v___x_444_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption_match__1_splitter___boxed(lean_object* v_00_u03c1_445_, lean_object* v_00_u03c3_446_, lean_object* v_pat_447_, lean_object* v_inst_448_, lean_object* v_s_449_, lean_object* v_motive_450_, lean_object* v_x_451_, lean_object* v_h__1_452_, lean_object* v_h__2_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_toOption_match__1_splitter(v_00_u03c1_445_, v_00_u03c3_446_, v_pat_447_, v_inst_448_, v_s_449_, v_motive_450_, v_x_451_, v_h__1_452_, v_h__2_453_);
lean_dec_ref(v_s_449_);
lean_dec(v_inst_448_);
lean_dec(v_pat_447_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation___redArg(){
_start:
{
lean_object* v___x_456_; 
v___x_456_ = lean_box(0);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation___redArg___boxed(lean_object* v___dummy_457_){
_start:
{
lean_object* v_res_458_; 
v_res_458_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation___redArg();
return v_res_458_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation(lean_object* v_00_u03c1_459_, lean_object* v_00_u03c3_460_, lean_object* v_inst_461_, lean_object* v_pat_462_, lean_object* v_inst_463_, lean_object* v_s_464_, lean_object* v_inst_465_){
_start:
{
lean_object* v___x_466_; 
v___x_466_ = lean_box(0);
return v___x_466_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation___boxed(lean_object* v_00_u03c1_467_, lean_object* v_00_u03c3_468_, lean_object* v_inst_469_, lean_object* v_pat_470_, lean_object* v_inst_471_, lean_object* v_s_472_, lean_object* v_inst_473_){
_start:
{
lean_object* v_res_474_; 
v_res_474_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation(v_00_u03c1_467_, v_00_u03c3_468_, v_inst_469_, v_pat_470_, v_inst_471_, v_s_472_, v_inst_473_);
lean_dec_ref(v_s_472_);
lean_dec(v_inst_471_);
lean_dec(v_pat_470_);
lean_dec(v_inst_469_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__0(lean_object* v_toPure_475_, lean_object* v_recur_476_, lean_object* v_it_477_, lean_object* v_____do__lift_478_){
_start:
{
if (lean_obj_tag(v_____do__lift_478_) == 0)
{
lean_object* v_a_479_; lean_object* v___x_480_; 
lean_dec(v_it_477_);
lean_dec(v_recur_476_);
v_a_479_ = lean_ctor_get(v_____do__lift_478_, 0);
lean_inc(v_a_479_);
lean_dec_ref_known(v_____do__lift_478_, 1);
v___x_480_ = lean_apply_2(v_toPure_475_, lean_box(0), v_a_479_);
return v___x_480_;
}
else
{
lean_object* v_a_481_; lean_object* v___x_482_; 
lean_dec(v_toPure_475_);
v_a_481_ = lean_ctor_get(v_____do__lift_478_, 0);
lean_inc(v_a_481_);
lean_dec_ref_known(v_____do__lift_478_, 1);
v___x_482_ = lean_apply_4(v_recur_476_, v_it_477_, v_a_481_, lean_box(0), lean_box(0));
return v___x_482_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__1(lean_object* v_toPure_483_, lean_object* v_recur_484_, lean_object* v___y_485_, lean_object* v_acc_486_, lean_object* v_toBind_487_, lean_object* v_s_488_){
_start:
{
switch(lean_obj_tag(v_s_488_))
{
case 0:
{
lean_object* v_it_489_; lean_object* v_out_490_; lean_object* v___f_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v_it_489_ = lean_ctor_get(v_s_488_, 0);
lean_inc(v_it_489_);
v_out_490_ = lean_ctor_get(v_s_488_, 1);
lean_inc(v_out_490_);
lean_dec_ref_known(v_s_488_, 2);
v___f_491_ = lean_alloc_closure((void*)(l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__0), 4, 3);
lean_closure_set(v___f_491_, 0, v_toPure_483_);
lean_closure_set(v___f_491_, 1, v_recur_484_);
lean_closure_set(v___f_491_, 2, v_it_489_);
v___x_492_ = lean_apply_3(v___y_485_, v_out_490_, lean_box(0), v_acc_486_);
v___x_493_ = lean_apply_4(v_toBind_487_, lean_box(0), lean_box(0), v___x_492_, v___f_491_);
return v___x_493_;
}
case 1:
{
lean_object* v_it_494_; lean_object* v___x_495_; 
lean_dec(v_toBind_487_);
lean_dec(v___y_485_);
lean_dec(v_toPure_483_);
v_it_494_ = lean_ctor_get(v_s_488_, 0);
lean_inc(v_it_494_);
lean_dec_ref_known(v_s_488_, 1);
v___x_495_ = lean_apply_4(v_recur_484_, v_it_494_, v_acc_486_, lean_box(0), lean_box(0));
return v___x_495_;
}
default: 
{
lean_object* v___x_496_; 
lean_dec(v_toBind_487_);
lean_dec(v___y_485_);
lean_dec(v_recur_484_);
v___x_496_ = lean_apply_2(v_toPure_483_, lean_box(0), v_acc_486_);
return v___x_496_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__2(lean_object* v_toPure_497_, lean_object* v___y_498_, lean_object* v_toBind_499_, lean_object* v_inst_500_, lean_object* v_s_501_, lean_object* v_lift_502_, lean_object* v_it_503_, lean_object* v_acc_504_, lean_object* v_hP_505_, lean_object* v_recur_506_){
_start:
{
lean_object* v___f_507_; 
v___f_507_ = lean_alloc_closure((void*)(l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__1), 6, 5);
lean_closure_set(v___f_507_, 0, v_toPure_497_);
lean_closure_set(v___f_507_, 1, v_recur_506_);
lean_closure_set(v___f_507_, 2, v___y_498_);
lean_closure_set(v___f_507_, 3, v_acc_504_);
lean_closure_set(v___f_507_, 4, v_toBind_499_);
if (lean_obj_tag(v_it_503_) == 0)
{
lean_object* v_currPos_508_; lean_object* v_searcher_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_556_; 
v_currPos_508_ = lean_ctor_get(v_it_503_, 0);
v_searcher_509_ = lean_ctor_get(v_it_503_, 1);
v_isSharedCheck_556_ = !lean_is_exclusive(v_it_503_);
if (v_isSharedCheck_556_ == 0)
{
v___x_511_ = v_it_503_;
v_isShared_512_ = v_isSharedCheck_556_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_searcher_509_);
lean_inc(v_currPos_508_);
lean_dec(v_it_503_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_556_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
lean_object* v___x_513_; 
lean_inc_ref(v_s_501_);
v___x_513_ = lean_apply_2(v_inst_500_, v_s_501_, v_searcher_509_);
switch(lean_obj_tag(v___x_513_))
{
case 0:
{
lean_object* v_out_514_; 
v_out_514_ = lean_ctor_get(v___x_513_, 1);
lean_inc(v_out_514_);
if (lean_obj_tag(v_out_514_) == 0)
{
lean_object* v_it_515_; lean_object* v___x_517_; 
lean_dec_ref_known(v_out_514_, 2);
lean_dec_ref(v_s_501_);
v_it_515_ = lean_ctor_get(v___x_513_, 0);
lean_inc(v_it_515_);
lean_dec_ref_known(v___x_513_, 2);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 1, v_it_515_);
v___x_517_ = v___x_511_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_currPos_508_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v_it_515_);
v___x_517_ = v_reuseFailAlloc_520_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_518_, 0, v___x_517_);
v___x_519_ = lean_apply_4(v_lift_502_, lean_box(0), lean_box(0), v___f_507_, v___x_518_);
return v___x_519_;
}
}
else
{
lean_object* v_it_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_535_; 
v_it_521_ = lean_ctor_get(v___x_513_, 0);
v_isSharedCheck_535_ = !lean_is_exclusive(v___x_513_);
if (v_isSharedCheck_535_ == 0)
{
lean_object* v_unused_536_; 
v_unused_536_ = lean_ctor_get(v___x_513_, 1);
lean_dec(v_unused_536_);
v___x_523_ = v___x_513_;
v_isShared_524_ = v_isSharedCheck_535_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_it_521_);
lean_dec(v___x_513_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_535_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v_startPos_525_; lean_object* v_endPos_526_; lean_object* v_slice_527_; lean_object* v_nextIt_529_; 
v_startPos_525_ = lean_ctor_get(v_out_514_, 0);
lean_inc(v_startPos_525_);
v_endPos_526_ = lean_ctor_get(v_out_514_, 1);
lean_inc(v_endPos_526_);
lean_dec_ref_known(v_out_514_, 2);
v_slice_527_ = l_String_Slice_subslice_x21(v_s_501_, v_currPos_508_, v_startPos_525_);
lean_dec_ref(v_s_501_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 1, v_it_521_);
lean_ctor_set(v___x_511_, 0, v_endPos_526_);
v_nextIt_529_ = v___x_511_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v_endPos_526_);
lean_ctor_set(v_reuseFailAlloc_534_, 1, v_it_521_);
v_nextIt_529_ = v_reuseFailAlloc_534_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
lean_object* v___x_531_; 
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 1, v_slice_527_);
lean_ctor_set(v___x_523_, 0, v_nextIt_529_);
v___x_531_ = v___x_523_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v_nextIt_529_);
lean_ctor_set(v_reuseFailAlloc_533_, 1, v_slice_527_);
v___x_531_ = v_reuseFailAlloc_533_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
lean_object* v___x_532_; 
v___x_532_ = lean_apply_4(v_lift_502_, lean_box(0), lean_box(0), v___f_507_, v___x_531_);
return v___x_532_;
}
}
}
}
}
case 1:
{
lean_object* v_it_537_; lean_object* v___x_539_; uint8_t v_isShared_540_; uint8_t v_isSharedCheck_548_; 
lean_dec_ref(v_s_501_);
v_it_537_ = lean_ctor_get(v___x_513_, 0);
v_isSharedCheck_548_ = !lean_is_exclusive(v___x_513_);
if (v_isSharedCheck_548_ == 0)
{
v___x_539_ = v___x_513_;
v_isShared_540_ = v_isSharedCheck_548_;
goto v_resetjp_538_;
}
else
{
lean_inc(v_it_537_);
lean_dec(v___x_513_);
v___x_539_ = lean_box(0);
v_isShared_540_ = v_isSharedCheck_548_;
goto v_resetjp_538_;
}
v_resetjp_538_:
{
lean_object* v___x_542_; 
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 1, v_it_537_);
v___x_542_ = v___x_511_;
goto v_reusejp_541_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_currPos_508_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v_it_537_);
v___x_542_ = v_reuseFailAlloc_547_;
goto v_reusejp_541_;
}
v_reusejp_541_:
{
lean_object* v___x_544_; 
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 0, v___x_542_);
v___x_544_ = v___x_539_;
goto v_reusejp_543_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v___x_542_);
v___x_544_ = v_reuseFailAlloc_546_;
goto v_reusejp_543_;
}
v_reusejp_543_:
{
lean_object* v___x_545_; 
v___x_545_ = lean_apply_4(v_lift_502_, lean_box(0), lean_box(0), v___f_507_, v___x_544_);
return v___x_545_;
}
}
}
}
default: 
{
lean_object* v_startInclusive_549_; lean_object* v_endExclusive_550_; lean_object* v___x_551_; lean_object* v_slice_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
lean_del_object(v___x_511_);
v_startInclusive_549_ = lean_ctor_get(v_s_501_, 1);
lean_inc(v_startInclusive_549_);
v_endExclusive_550_ = lean_ctor_get(v_s_501_, 2);
lean_inc(v_endExclusive_550_);
lean_dec_ref(v_s_501_);
v___x_551_ = lean_nat_sub(v_endExclusive_550_, v_startInclusive_549_);
lean_dec(v_startInclusive_549_);
lean_dec(v_endExclusive_550_);
v_slice_552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_slice_552_, 0, v_currPos_508_);
lean_ctor_set(v_slice_552_, 1, v___x_551_);
v___x_553_ = lean_box(1);
v___x_554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
lean_ctor_set(v___x_554_, 1, v_slice_552_);
v___x_555_ = lean_apply_4(v_lift_502_, lean_box(0), lean_box(0), v___f_507_, v___x_554_);
return v___x_555_;
}
}
}
}
else
{
lean_object* v___x_557_; lean_object* v___x_558_; 
lean_dec_ref(v_s_501_);
lean_dec(v_inst_500_);
v___x_557_ = lean_box(2);
v___x_558_ = lean_apply_4(v_lift_502_, lean_box(0), lean_box(0), v___f_507_, v___x_557_);
return v___x_558_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__3(lean_object* v_inst_559_, lean_object* v_inst_560_, lean_object* v_s_561_, lean_object* v_lift_562_, lean_object* v_00_u03b3_563_, lean_object* v_Pl_564_, lean_object* v_it_565_, lean_object* v_init_566_, lean_object* v___y_567_){
_start:
{
lean_object* v_toApplicative_568_; lean_object* v_toBind_569_; lean_object* v_toPure_570_; lean_object* v___f_571_; lean_object* v___x_572_; 
v_toApplicative_568_ = lean_ctor_get(v_inst_559_, 0);
lean_inc_ref(v_toApplicative_568_);
v_toBind_569_ = lean_ctor_get(v_inst_559_, 1);
lean_inc(v_toBind_569_);
lean_dec_ref(v_inst_559_);
v_toPure_570_ = lean_ctor_get(v_toApplicative_568_, 1);
lean_inc(v_toPure_570_);
lean_dec_ref(v_toApplicative_568_);
v___f_571_ = lean_alloc_closure((void*)(l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__2), 10, 6);
lean_closure_set(v___f_571_, 0, v_toPure_570_);
lean_closure_set(v___f_571_, 1, v___y_567_);
lean_closure_set(v___f_571_, 2, v_toBind_569_);
lean_closure_set(v___f_571_, 3, v_inst_560_);
lean_closure_set(v___f_571_, 4, v_s_561_);
lean_closure_set(v___f_571_, 5, v_lift_562_);
v___x_572_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_571_, v_it_565_, v_init_566_, lean_box(0));
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg(lean_object* v_inst_573_, lean_object* v_s_574_, lean_object* v_inst_575_){
_start:
{
lean_object* v___f_576_; 
v___f_576_ = lean_alloc_closure((void*)(l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__3), 9, 3);
lean_closure_set(v___f_576_, 0, v_inst_575_);
lean_closure_set(v___f_576_, 1, v_inst_573_);
lean_closure_set(v___f_576_, 2, v_s_574_);
return v___f_576_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad(lean_object* v_00_u03c1_577_, lean_object* v_00_u03c3_578_, lean_object* v_inst_579_, lean_object* v_pat_580_, lean_object* v_inst_581_, lean_object* v_n_582_, lean_object* v_s_583_, lean_object* v_inst_584_){
_start:
{
lean_object* v___f_585_; 
v___f_585_ = lean_alloc_closure((void*)(l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__3), 9, 3);
lean_closure_set(v___f_585_, 0, v_inst_584_);
lean_closure_set(v___f_585_, 1, v_inst_579_);
lean_closure_set(v___f_585_, 2, v_s_583_);
return v___f_585_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___boxed(lean_object* v_00_u03c1_586_, lean_object* v_00_u03c3_587_, lean_object* v_inst_588_, lean_object* v_pat_589_, lean_object* v_inst_590_, lean_object* v_n_591_, lean_object* v_s_592_, lean_object* v_inst_593_){
_start:
{
lean_object* v_res_594_; 
v_res_594_ = l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad(v_00_u03c1_586_, v_00_u03c3_587_, v_inst_588_, v_pat_589_, v_inst_590_, v_n_591_, v_s_592_, v_inst_593_);
lean_dec(v_inst_590_);
lean_dec(v_pat_589_);
return v_res_594_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___redArg(lean_object* v_s_595_, lean_object* v_inst_596_){
_start:
{
lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_597_ = lean_unsigned_to_nat(0u);
v___x_598_ = lean_apply_1(v_inst_596_, v_s_595_);
v___x_599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_599_, 0, v___x_597_);
lean_ctor_set(v___x_599_, 1, v___x_598_);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice(lean_object* v_00_u03c1_600_, lean_object* v_00_u03c3_601_, lean_object* v_s_602_, lean_object* v_pat_603_, lean_object* v_inst_604_){
_start:
{
lean_object* v___x_605_; 
v___x_605_ = l_String_Slice_splitToSubslice___redArg(v_s_602_, v_inst_604_);
return v___x_605_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___boxed(lean_object* v_00_u03c1_606_, lean_object* v_00_u03c3_607_, lean_object* v_s_608_, lean_object* v_pat_609_, lean_object* v_inst_610_){
_start:
{
lean_object* v_res_611_; 
v_res_611_ = l_String_Slice_splitToSubslice(v_00_u03c1_606_, v_00_u03c3_607_, v_s_608_, v_pat_609_, v_inst_610_);
lean_dec(v_pat_609_);
return v_res_611_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_split___redArg(lean_object* v_s_612_, lean_object* v_inst_613_){
_start:
{
lean_object* v___x_614_; 
v___x_614_ = l_String_Slice_splitToSubslice___redArg(v_s_612_, v_inst_613_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_split(lean_object* v_00_u03c1_615_, lean_object* v_00_u03c3_616_, lean_object* v_inst_617_, lean_object* v_s_618_, lean_object* v_pat_619_, lean_object* v_inst_620_){
_start:
{
lean_object* v___x_621_; 
v___x_621_ = l_String_Slice_splitToSubslice___redArg(v_s_618_, v_inst_620_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_split___boxed(lean_object* v_00_u03c1_622_, lean_object* v_00_u03c3_623_, lean_object* v_inst_624_, lean_object* v_s_625_, lean_object* v_pat_626_, lean_object* v_inst_627_){
_start:
{
lean_object* v_res_628_; 
v_res_628_ = l_String_Slice_split(v_00_u03c1_622_, v_00_u03c3_623_, v_inst_624_, v_s_625_, v_pat_626_, v_inst_627_);
lean_dec(v_pat_626_);
lean_dec(v_inst_624_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorIdx___impl___redArg(lean_object* v_x_629_){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = lean_obj_tag_nat(v_x_629_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorIdx___impl___redArg___boxed(lean_object* v_x_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_String_Slice_SplitInclusiveIterator_ctorIdx___impl___redArg(v_x_631_);
lean_dec(v_x_631_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorIdx___impl(lean_object* v_00_u03c3_633_, lean_object* v_00_u03c1_634_, lean_object* v_pat_635_, lean_object* v_s_636_, lean_object* v_inst_637_, lean_object* v_x_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = lean_obj_tag_nat(v_x_638_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorIdx___impl___boxed(lean_object* v_00_u03c3_640_, lean_object* v_00_u03c1_641_, lean_object* v_pat_642_, lean_object* v_s_643_, lean_object* v_inst_644_, lean_object* v_x_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l_String_Slice_SplitInclusiveIterator_ctorIdx___impl(v_00_u03c3_640_, v_00_u03c1_641_, v_pat_642_, v_s_643_, v_inst_644_, v_x_645_);
lean_dec(v_x_645_);
lean_dec(v_inst_644_);
lean_dec_ref(v_s_643_);
lean_dec(v_pat_642_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(lean_object* v_t_647_, lean_object* v_k_648_){
_start:
{
if (lean_obj_tag(v_t_647_) == 0)
{
lean_object* v_currPos_649_; lean_object* v_searcher_650_; lean_object* v___x_651_; 
v_currPos_649_ = lean_ctor_get(v_t_647_, 0);
lean_inc(v_currPos_649_);
v_searcher_650_ = lean_ctor_get(v_t_647_, 1);
lean_inc(v_searcher_650_);
lean_dec_ref_known(v_t_647_, 2);
v___x_651_ = lean_apply_2(v_k_648_, v_currPos_649_, v_searcher_650_);
return v___x_651_;
}
else
{
return v_k_648_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorElim(lean_object* v_00_u03c3_652_, lean_object* v_00_u03c1_653_, lean_object* v_pat_654_, lean_object* v_s_655_, lean_object* v_inst_656_, lean_object* v_motive_657_, lean_object* v_ctorIdx_658_, lean_object* v_t_659_, lean_object* v_h_660_, lean_object* v_k_661_){
_start:
{
lean_object* v___x_662_; 
v___x_662_ = l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(v_t_659_, v_k_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorElim___boxed(lean_object* v_00_u03c3_663_, lean_object* v_00_u03c1_664_, lean_object* v_pat_665_, lean_object* v_s_666_, lean_object* v_inst_667_, lean_object* v_motive_668_, lean_object* v_ctorIdx_669_, lean_object* v_t_670_, lean_object* v_h_671_, lean_object* v_k_672_){
_start:
{
lean_object* v_res_673_; 
v_res_673_ = l_String_Slice_SplitInclusiveIterator_ctorElim(v_00_u03c3_663_, v_00_u03c1_664_, v_pat_665_, v_s_666_, v_inst_667_, v_motive_668_, v_ctorIdx_669_, v_t_670_, v_h_671_, v_k_672_);
lean_dec(v_ctorIdx_669_);
lean_dec(v_inst_667_);
lean_dec_ref(v_s_666_);
lean_dec(v_pat_665_);
return v_res_673_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_operating_elim___redArg(lean_object* v_t_674_, lean_object* v_operating_675_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(v_t_674_, v_operating_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_operating_elim(lean_object* v_00_u03c3_677_, lean_object* v_00_u03c1_678_, lean_object* v_pat_679_, lean_object* v_s_680_, lean_object* v_inst_681_, lean_object* v_motive_682_, lean_object* v_t_683_, lean_object* v_h_684_, lean_object* v_operating_685_){
_start:
{
lean_object* v___x_686_; 
v___x_686_ = l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(v_t_683_, v_operating_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_operating_elim___boxed(lean_object* v_00_u03c3_687_, lean_object* v_00_u03c1_688_, lean_object* v_pat_689_, lean_object* v_s_690_, lean_object* v_inst_691_, lean_object* v_motive_692_, lean_object* v_t_693_, lean_object* v_h_694_, lean_object* v_operating_695_){
_start:
{
lean_object* v_res_696_; 
v_res_696_ = l_String_Slice_SplitInclusiveIterator_operating_elim(v_00_u03c3_687_, v_00_u03c1_688_, v_pat_689_, v_s_690_, v_inst_691_, v_motive_692_, v_t_693_, v_h_694_, v_operating_695_);
lean_dec(v_inst_691_);
lean_dec_ref(v_s_690_);
lean_dec(v_pat_689_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_atEnd_elim___redArg(lean_object* v_t_697_, lean_object* v_atEnd_698_){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(v_t_697_, v_atEnd_698_);
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_atEnd_elim(lean_object* v_00_u03c3_700_, lean_object* v_00_u03c1_701_, lean_object* v_pat_702_, lean_object* v_s_703_, lean_object* v_inst_704_, lean_object* v_motive_705_, lean_object* v_t_706_, lean_object* v_h_707_, lean_object* v_atEnd_708_){
_start:
{
lean_object* v___x_709_; 
v___x_709_ = l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(v_t_706_, v_atEnd_708_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_atEnd_elim___boxed(lean_object* v_00_u03c3_710_, lean_object* v_00_u03c1_711_, lean_object* v_pat_712_, lean_object* v_s_713_, lean_object* v_inst_714_, lean_object* v_motive_715_, lean_object* v_t_716_, lean_object* v_h_717_, lean_object* v_atEnd_718_){
_start:
{
lean_object* v_res_719_; 
v_res_719_ = l_String_Slice_SplitInclusiveIterator_atEnd_elim(v_00_u03c3_710_, v_00_u03c1_711_, v_pat_712_, v_s_713_, v_inst_714_, v_motive_715_, v_t_716_, v_h_717_, v_atEnd_718_);
lean_dec(v_inst_714_);
lean_dec_ref(v_s_713_);
lean_dec(v_pat_712_);
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator_default___redArg(){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = lean_box(1);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator_default___redArg___boxed(lean_object* v___dummy_722_){
_start:
{
lean_object* v_res_723_; 
v_res_723_ = l_String_Slice_instInhabitedSplitInclusiveIterator_default___redArg();
return v_res_723_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator_default(lean_object* v_00_u03c3_724_, lean_object* v_00_u03c1_725_, lean_object* v_pat_726_, lean_object* v_s_727_, lean_object* v_inst_728_){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = lean_box(1);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator_default___boxed(lean_object* v_00_u03c3_730_, lean_object* v_00_u03c1_731_, lean_object* v_pat_732_, lean_object* v_s_733_, lean_object* v_inst_734_){
_start:
{
lean_object* v_res_735_; 
v_res_735_ = l_String_Slice_instInhabitedSplitInclusiveIterator_default(v_00_u03c3_730_, v_00_u03c1_731_, v_pat_732_, v_s_733_, v_inst_734_);
lean_dec(v_inst_734_);
lean_dec_ref(v_s_733_);
lean_dec(v_pat_732_);
return v_res_735_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator___redArg(){
_start:
{
lean_object* v___x_737_; 
v___x_737_ = lean_box(1);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator___redArg___boxed(lean_object* v___dummy_738_){
_start:
{
lean_object* v_res_739_; 
v_res_739_ = l_String_Slice_instInhabitedSplitInclusiveIterator___redArg();
return v_res_739_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator(lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_){
_start:
{
lean_object* v___x_745_; 
v___x_745_ = lean_box(1);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator___boxed(lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_){
_start:
{
lean_object* v_res_751_; 
v_res_751_ = l_String_Slice_instInhabitedSplitInclusiveIterator(v_a_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_);
lean_dec(v_a_750_);
lean_dec_ref(v_a_749_);
lean_dec(v_a_748_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorId___redArg___lam__0(lean_object* v_inst_752_, lean_object* v_s_753_, lean_object* v_x_754_){
_start:
{
if (lean_obj_tag(v_x_754_) == 0)
{
lean_object* v_currPos_755_; lean_object* v_searcher_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_808_; 
v_currPos_755_ = lean_ctor_get(v_x_754_, 0);
v_searcher_756_ = lean_ctor_get(v_x_754_, 1);
v_isSharedCheck_808_ = !lean_is_exclusive(v_x_754_);
if (v_isSharedCheck_808_ == 0)
{
v___x_758_ = v_x_754_;
v_isShared_759_ = v_isSharedCheck_808_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_searcher_756_);
lean_inc(v_currPos_755_);
lean_dec(v_x_754_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_808_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_760_; 
lean_inc_ref(v_s_753_);
v___x_760_ = lean_apply_2(v_inst_752_, v_s_753_, v_searcher_756_);
switch(lean_obj_tag(v___x_760_))
{
case 0:
{
lean_object* v_out_761_; 
v_out_761_ = lean_ctor_get(v___x_760_, 1);
lean_inc(v_out_761_);
if (lean_obj_tag(v_out_761_) == 0)
{
lean_object* v_it_762_; lean_object* v___x_764_; 
lean_dec_ref_known(v_out_761_, 2);
lean_dec_ref(v_s_753_);
v_it_762_ = lean_ctor_get(v___x_760_, 0);
lean_inc(v_it_762_);
lean_dec_ref_known(v___x_760_, 2);
if (v_isShared_759_ == 0)
{
lean_ctor_set(v___x_758_, 1, v_it_762_);
v___x_764_ = v___x_758_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v_currPos_755_);
lean_ctor_set(v_reuseFailAlloc_766_, 1, v_it_762_);
v___x_764_ = v_reuseFailAlloc_766_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
lean_object* v___x_765_; 
v___x_765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_765_, 0, v___x_764_);
return v___x_765_;
}
}
else
{
lean_object* v_it_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_779_; 
v_it_767_ = lean_ctor_get(v___x_760_, 0);
v_isSharedCheck_779_ = !lean_is_exclusive(v___x_760_);
if (v_isSharedCheck_779_ == 0)
{
lean_object* v_unused_780_; 
v_unused_780_ = lean_ctor_get(v___x_760_, 1);
lean_dec(v_unused_780_);
v___x_769_ = v___x_760_;
v_isShared_770_ = v_isSharedCheck_779_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_it_767_);
lean_dec(v___x_760_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_779_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v_endPos_771_; lean_object* v_slice_772_; lean_object* v_nextIt_774_; 
v_endPos_771_ = lean_ctor_get(v_out_761_, 1);
lean_inc(v_endPos_771_);
lean_dec_ref_known(v_out_761_, 2);
v_slice_772_ = l_String_Slice_slice_x21(v_s_753_, v_currPos_755_, v_endPos_771_);
lean_dec(v_currPos_755_);
if (v_isShared_759_ == 0)
{
lean_ctor_set(v___x_758_, 1, v_it_767_);
lean_ctor_set(v___x_758_, 0, v_endPos_771_);
v_nextIt_774_ = v___x_758_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v_endPos_771_);
lean_ctor_set(v_reuseFailAlloc_778_, 1, v_it_767_);
v_nextIt_774_ = v_reuseFailAlloc_778_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
lean_object* v___x_776_; 
if (v_isShared_770_ == 0)
{
lean_ctor_set(v___x_769_, 1, v_slice_772_);
lean_ctor_set(v___x_769_, 0, v_nextIt_774_);
v___x_776_ = v___x_769_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v_nextIt_774_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v_slice_772_);
v___x_776_ = v_reuseFailAlloc_777_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
return v___x_776_;
}
}
}
}
}
case 1:
{
lean_object* v_it_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_791_; 
lean_dec_ref(v_s_753_);
v_it_781_ = lean_ctor_get(v___x_760_, 0);
v_isSharedCheck_791_ = !lean_is_exclusive(v___x_760_);
if (v_isSharedCheck_791_ == 0)
{
v___x_783_ = v___x_760_;
v_isShared_784_ = v_isSharedCheck_791_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_it_781_);
lean_dec(v___x_760_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_791_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
lean_object* v___x_786_; 
if (v_isShared_759_ == 0)
{
lean_ctor_set(v___x_758_, 1, v_it_781_);
v___x_786_ = v___x_758_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v_currPos_755_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v_it_781_);
v___x_786_ = v_reuseFailAlloc_790_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
lean_object* v___x_788_; 
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 0, v___x_786_);
v___x_788_ = v___x_783_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v___x_786_);
v___x_788_ = v_reuseFailAlloc_789_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
return v___x_788_;
}
}
}
}
default: 
{
lean_object* v_str_792_; lean_object* v_startInclusive_793_; lean_object* v_endExclusive_794_; lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_807_; 
lean_del_object(v___x_758_);
v_str_792_ = lean_ctor_get(v_s_753_, 0);
v_startInclusive_793_ = lean_ctor_get(v_s_753_, 1);
v_endExclusive_794_ = lean_ctor_get(v_s_753_, 2);
v_isSharedCheck_807_ = !lean_is_exclusive(v_s_753_);
if (v_isSharedCheck_807_ == 0)
{
v___x_796_ = v_s_753_;
v_isShared_797_ = v_isSharedCheck_807_;
goto v_resetjp_795_;
}
else
{
lean_inc(v_endExclusive_794_);
lean_inc(v_startInclusive_793_);
lean_inc(v_str_792_);
lean_dec(v_s_753_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_807_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v___x_798_; uint8_t v_decide_799_; 
v___x_798_ = lean_nat_sub(v_endExclusive_794_, v_startInclusive_793_);
v_decide_799_ = lean_nat_dec_eq(v_currPos_755_, v___x_798_);
lean_dec(v___x_798_);
if (v_decide_799_ == 0)
{
lean_object* v___x_800_; lean_object* v_slice_802_; 
v___x_800_ = lean_nat_add(v_startInclusive_793_, v_currPos_755_);
lean_dec(v_currPos_755_);
lean_dec(v_startInclusive_793_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 1, v___x_800_);
v_slice_802_ = v___x_796_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v_str_792_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v___x_800_);
lean_ctor_set(v_reuseFailAlloc_805_, 2, v_endExclusive_794_);
v_slice_802_ = v_reuseFailAlloc_805_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_803_ = lean_box(1);
v___x_804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_804_, 0, v___x_803_);
lean_ctor_set(v___x_804_, 1, v_slice_802_);
return v___x_804_;
}
}
else
{
lean_object* v___x_806_; 
lean_del_object(v___x_796_);
lean_dec(v_endExclusive_794_);
lean_dec(v_startInclusive_793_);
lean_dec_ref(v_str_792_);
lean_dec(v_currPos_755_);
v___x_806_ = lean_box(2);
return v___x_806_;
}
}
}
}
}
}
else
{
lean_object* v___x_809_; 
lean_dec_ref(v_s_753_);
lean_dec(v_inst_752_);
v___x_809_ = lean_box(2);
return v___x_809_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorId___redArg(lean_object* v_inst_810_, lean_object* v_s_811_){
_start:
{
lean_object* v___f_812_; 
v___f_812_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorId___redArg___lam__0), 3, 2);
lean_closure_set(v___f_812_, 0, v_inst_810_);
lean_closure_set(v___f_812_, 1, v_s_811_);
return v___f_812_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorId(lean_object* v_00_u03c1_813_, lean_object* v_00_u03c3_814_, lean_object* v_inst_815_, lean_object* v_pat_816_, lean_object* v_inst_817_, lean_object* v_s_818_){
_start:
{
lean_object* v___f_819_; 
v___f_819_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorId___redArg___lam__0), 3, 2);
lean_closure_set(v___f_819_, 0, v_inst_815_);
lean_closure_set(v___f_819_, 1, v_s_818_);
return v___f_819_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorId___boxed(lean_object* v_00_u03c1_820_, lean_object* v_00_u03c3_821_, lean_object* v_inst_822_, lean_object* v_pat_823_, lean_object* v_inst_824_, lean_object* v_s_825_){
_start:
{
lean_object* v_res_826_; 
v_res_826_ = l_String_Slice_SplitInclusiveIterator_instIteratorId(v_00_u03c1_820_, v_00_u03c3_821_, v_inst_822_, v_pat_823_, v_inst_824_, v_s_825_);
lean_dec(v_inst_824_);
lean_dec(v_pat_823_);
return v_res_826_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___redArg(lean_object* v_x_827_){
_start:
{
if (lean_obj_tag(v_x_827_) == 0)
{
lean_object* v_searcher_828_; lean_object* v___x_829_; 
v_searcher_828_ = lean_ctor_get(v_x_827_, 1);
lean_inc(v_searcher_828_);
v___x_829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_829_, 0, v_searcher_828_);
return v___x_829_;
}
else
{
lean_object* v___x_830_; 
v___x_830_ = lean_box(0);
return v___x_830_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___redArg___boxed(lean_object* v_x_831_){
_start:
{
lean_object* v_res_832_; 
v_res_832_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___redArg(v_x_831_);
lean_dec(v_x_831_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption(lean_object* v_00_u03c1_833_, lean_object* v_00_u03c3_834_, lean_object* v_pat_835_, lean_object* v_inst_836_, lean_object* v_s_837_, lean_object* v_x_838_){
_start:
{
lean_object* v___x_839_; 
v___x_839_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___redArg(v_x_838_);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___boxed(lean_object* v_00_u03c1_840_, lean_object* v_00_u03c3_841_, lean_object* v_pat_842_, lean_object* v_inst_843_, lean_object* v_s_844_, lean_object* v_x_845_){
_start:
{
lean_object* v_res_846_; 
v_res_846_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption(v_00_u03c1_840_, v_00_u03c3_841_, v_pat_842_, v_inst_843_, v_s_844_, v_x_845_);
lean_dec(v_x_845_);
lean_dec_ref(v_s_844_);
lean_dec(v_inst_843_);
lean_dec(v_pat_842_);
return v_res_846_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__3_splitter___redArg(lean_object* v_x_847_, lean_object* v_h__1_848_, lean_object* v_h__2_849_){
_start:
{
if (lean_obj_tag(v_x_847_) == 0)
{
lean_object* v_currPos_850_; lean_object* v_searcher_851_; lean_object* v___x_852_; 
lean_dec(v_h__2_849_);
v_currPos_850_ = lean_ctor_get(v_x_847_, 0);
lean_inc(v_currPos_850_);
v_searcher_851_ = lean_ctor_get(v_x_847_, 1);
lean_inc(v_searcher_851_);
lean_dec_ref_known(v_x_847_, 2);
v___x_852_ = lean_apply_2(v_h__1_848_, v_currPos_850_, v_searcher_851_);
return v___x_852_;
}
else
{
lean_object* v___x_853_; lean_object* v___x_854_; 
lean_dec(v_h__1_848_);
v___x_853_ = lean_box(0);
v___x_854_ = lean_apply_1(v_h__2_849_, v___x_853_);
return v___x_854_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__3_splitter(lean_object* v_00_u03c1_855_, lean_object* v_00_u03c3_856_, lean_object* v_pat_857_, lean_object* v_inst_858_, lean_object* v_s_859_, lean_object* v_motive_860_, lean_object* v_x_861_, lean_object* v_h__1_862_, lean_object* v_h__2_863_){
_start:
{
if (lean_obj_tag(v_x_861_) == 0)
{
lean_object* v_currPos_864_; lean_object* v_searcher_865_; lean_object* v___x_866_; 
lean_dec(v_h__2_863_);
v_currPos_864_ = lean_ctor_get(v_x_861_, 0);
lean_inc(v_currPos_864_);
v_searcher_865_ = lean_ctor_get(v_x_861_, 1);
lean_inc(v_searcher_865_);
lean_dec_ref_known(v_x_861_, 2);
v___x_866_ = lean_apply_2(v_h__1_862_, v_currPos_864_, v_searcher_865_);
return v___x_866_;
}
else
{
lean_object* v___x_867_; lean_object* v___x_868_; 
lean_dec(v_h__1_862_);
v___x_867_ = lean_box(0);
v___x_868_ = lean_apply_1(v_h__2_863_, v___x_867_);
return v___x_868_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__3_splitter___boxed(lean_object* v_00_u03c1_869_, lean_object* v_00_u03c3_870_, lean_object* v_pat_871_, lean_object* v_inst_872_, lean_object* v_s_873_, lean_object* v_motive_874_, lean_object* v_x_875_, lean_object* v_h__1_876_, lean_object* v_h__2_877_){
_start:
{
lean_object* v_res_878_; 
v_res_878_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__3_splitter(v_00_u03c1_869_, v_00_u03c3_870_, v_pat_871_, v_inst_872_, v_s_873_, v_motive_874_, v_x_875_, v_h__1_876_, v_h__2_877_);
lean_dec_ref(v_s_873_);
lean_dec(v_inst_872_);
lean_dec(v_pat_871_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__1_splitter___redArg(lean_object* v_x_879_, lean_object* v_x_880_, lean_object* v_h__1_881_, lean_object* v_h__2_882_, lean_object* v_h__3_883_, lean_object* v_h__4_884_, lean_object* v_h__5_885_, lean_object* v_h__6_886_, lean_object* v_h__7_887_, lean_object* v_h__8_888_){
_start:
{
if (lean_obj_tag(v_x_879_) == 0)
{
lean_dec(v_h__8_888_);
lean_dec(v_h__7_887_);
lean_dec(v_h__6_886_);
switch(lean_obj_tag(v_x_880_))
{
case 0:
{
lean_object* v_it_889_; 
lean_dec(v_h__5_885_);
lean_dec(v_h__4_884_);
lean_dec(v_h__3_883_);
v_it_889_ = lean_ctor_get(v_x_880_, 0);
if (lean_obj_tag(v_it_889_) == 0)
{
lean_object* v_currPos_890_; lean_object* v_searcher_891_; lean_object* v_out_892_; lean_object* v_currPos_893_; lean_object* v_searcher_894_; lean_object* v___x_895_; 
lean_inc_ref(v_it_889_);
lean_dec(v_h__2_882_);
v_currPos_890_ = lean_ctor_get(v_x_879_, 0);
lean_inc(v_currPos_890_);
v_searcher_891_ = lean_ctor_get(v_x_879_, 1);
lean_inc(v_searcher_891_);
lean_dec_ref_known(v_x_879_, 2);
v_out_892_ = lean_ctor_get(v_x_880_, 1);
lean_inc(v_out_892_);
lean_dec_ref_known(v_x_880_, 2);
v_currPos_893_ = lean_ctor_get(v_it_889_, 0);
lean_inc(v_currPos_893_);
v_searcher_894_ = lean_ctor_get(v_it_889_, 1);
lean_inc(v_searcher_894_);
lean_dec_ref_known(v_it_889_, 2);
v___x_895_ = lean_apply_5(v_h__1_881_, v_currPos_890_, v_searcher_891_, v_currPos_893_, v_searcher_894_, v_out_892_);
return v___x_895_;
}
else
{
lean_object* v_currPos_896_; lean_object* v_searcher_897_; lean_object* v_out_898_; lean_object* v___x_899_; 
lean_dec(v_h__1_881_);
v_currPos_896_ = lean_ctor_get(v_x_879_, 0);
lean_inc(v_currPos_896_);
v_searcher_897_ = lean_ctor_get(v_x_879_, 1);
lean_inc(v_searcher_897_);
lean_dec_ref_known(v_x_879_, 2);
v_out_898_ = lean_ctor_get(v_x_880_, 1);
lean_inc(v_out_898_);
lean_dec_ref_known(v_x_880_, 2);
v___x_899_ = lean_apply_3(v_h__2_882_, v_currPos_896_, v_searcher_897_, v_out_898_);
return v___x_899_;
}
}
case 1:
{
lean_object* v_it_900_; 
lean_dec(v_h__5_885_);
lean_dec(v_h__2_882_);
lean_dec(v_h__1_881_);
v_it_900_ = lean_ctor_get(v_x_880_, 0);
lean_inc(v_it_900_);
lean_dec_ref_known(v_x_880_, 1);
if (lean_obj_tag(v_it_900_) == 0)
{
lean_object* v_currPos_901_; lean_object* v_searcher_902_; lean_object* v_currPos_903_; lean_object* v_searcher_904_; lean_object* v___x_905_; 
lean_dec(v_h__4_884_);
v_currPos_901_ = lean_ctor_get(v_x_879_, 0);
lean_inc(v_currPos_901_);
v_searcher_902_ = lean_ctor_get(v_x_879_, 1);
lean_inc(v_searcher_902_);
lean_dec_ref_known(v_x_879_, 2);
v_currPos_903_ = lean_ctor_get(v_it_900_, 0);
lean_inc(v_currPos_903_);
v_searcher_904_ = lean_ctor_get(v_it_900_, 1);
lean_inc(v_searcher_904_);
lean_dec_ref_known(v_it_900_, 2);
v___x_905_ = lean_apply_4(v_h__3_883_, v_currPos_901_, v_searcher_902_, v_currPos_903_, v_searcher_904_);
return v___x_905_;
}
else
{
lean_object* v_currPos_906_; lean_object* v_searcher_907_; lean_object* v___x_908_; 
lean_dec(v_h__3_883_);
v_currPos_906_ = lean_ctor_get(v_x_879_, 0);
lean_inc(v_currPos_906_);
v_searcher_907_ = lean_ctor_get(v_x_879_, 1);
lean_inc(v_searcher_907_);
lean_dec_ref_known(v_x_879_, 2);
v___x_908_ = lean_apply_2(v_h__4_884_, v_currPos_906_, v_searcher_907_);
return v___x_908_;
}
}
default: 
{
lean_object* v_currPos_909_; lean_object* v_searcher_910_; lean_object* v___x_911_; 
lean_dec(v_h__4_884_);
lean_dec(v_h__3_883_);
lean_dec(v_h__2_882_);
lean_dec(v_h__1_881_);
v_currPos_909_ = lean_ctor_get(v_x_879_, 0);
lean_inc(v_currPos_909_);
v_searcher_910_ = lean_ctor_get(v_x_879_, 1);
lean_inc(v_searcher_910_);
lean_dec_ref_known(v_x_879_, 2);
v___x_911_ = lean_apply_2(v_h__5_885_, v_currPos_909_, v_searcher_910_);
return v___x_911_;
}
}
}
else
{
lean_dec(v_h__5_885_);
lean_dec(v_h__4_884_);
lean_dec(v_h__3_883_);
lean_dec(v_h__2_882_);
lean_dec(v_h__1_881_);
switch(lean_obj_tag(v_x_880_))
{
case 0:
{
lean_object* v_it_912_; lean_object* v_out_913_; lean_object* v___x_914_; 
lean_dec(v_h__8_888_);
lean_dec(v_h__7_887_);
v_it_912_ = lean_ctor_get(v_x_880_, 0);
lean_inc(v_it_912_);
v_out_913_ = lean_ctor_get(v_x_880_, 1);
lean_inc(v_out_913_);
lean_dec_ref_known(v_x_880_, 2);
v___x_914_ = lean_apply_2(v_h__6_886_, v_it_912_, v_out_913_);
return v___x_914_;
}
case 1:
{
lean_object* v_it_915_; lean_object* v___x_916_; 
lean_dec(v_h__8_888_);
lean_dec(v_h__6_886_);
v_it_915_ = lean_ctor_get(v_x_880_, 0);
lean_inc(v_it_915_);
lean_dec_ref_known(v_x_880_, 1);
v___x_916_ = lean_apply_1(v_h__7_887_, v_it_915_);
return v___x_916_;
}
default: 
{
lean_object* v___x_917_; lean_object* v___x_918_; 
lean_dec(v_h__7_887_);
lean_dec(v_h__6_886_);
v___x_917_ = lean_box(0);
v___x_918_ = lean_apply_1(v_h__8_888_, v___x_917_);
return v___x_918_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__1_splitter(lean_object* v_00_u03c1_919_, lean_object* v_00_u03c3_920_, lean_object* v_pat_921_, lean_object* v_inst_922_, lean_object* v_s_923_, lean_object* v_motive_924_, lean_object* v_x_925_, lean_object* v_x_926_, lean_object* v_h__1_927_, lean_object* v_h__2_928_, lean_object* v_h__3_929_, lean_object* v_h__4_930_, lean_object* v_h__5_931_, lean_object* v_h__6_932_, lean_object* v_h__7_933_, lean_object* v_h__8_934_){
_start:
{
if (lean_obj_tag(v_x_925_) == 0)
{
lean_dec(v_h__8_934_);
lean_dec(v_h__7_933_);
lean_dec(v_h__6_932_);
switch(lean_obj_tag(v_x_926_))
{
case 0:
{
lean_object* v_it_935_; 
lean_dec(v_h__5_931_);
lean_dec(v_h__4_930_);
lean_dec(v_h__3_929_);
v_it_935_ = lean_ctor_get(v_x_926_, 0);
if (lean_obj_tag(v_it_935_) == 0)
{
lean_object* v_currPos_936_; lean_object* v_searcher_937_; lean_object* v_out_938_; lean_object* v_currPos_939_; lean_object* v_searcher_940_; lean_object* v___x_941_; 
lean_inc_ref(v_it_935_);
lean_dec(v_h__2_928_);
v_currPos_936_ = lean_ctor_get(v_x_925_, 0);
lean_inc(v_currPos_936_);
v_searcher_937_ = lean_ctor_get(v_x_925_, 1);
lean_inc(v_searcher_937_);
lean_dec_ref_known(v_x_925_, 2);
v_out_938_ = lean_ctor_get(v_x_926_, 1);
lean_inc(v_out_938_);
lean_dec_ref_known(v_x_926_, 2);
v_currPos_939_ = lean_ctor_get(v_it_935_, 0);
lean_inc(v_currPos_939_);
v_searcher_940_ = lean_ctor_get(v_it_935_, 1);
lean_inc(v_searcher_940_);
lean_dec_ref_known(v_it_935_, 2);
v___x_941_ = lean_apply_5(v_h__1_927_, v_currPos_936_, v_searcher_937_, v_currPos_939_, v_searcher_940_, v_out_938_);
return v___x_941_;
}
else
{
lean_object* v_currPos_942_; lean_object* v_searcher_943_; lean_object* v_out_944_; lean_object* v___x_945_; 
lean_dec(v_h__1_927_);
v_currPos_942_ = lean_ctor_get(v_x_925_, 0);
lean_inc(v_currPos_942_);
v_searcher_943_ = lean_ctor_get(v_x_925_, 1);
lean_inc(v_searcher_943_);
lean_dec_ref_known(v_x_925_, 2);
v_out_944_ = lean_ctor_get(v_x_926_, 1);
lean_inc(v_out_944_);
lean_dec_ref_known(v_x_926_, 2);
v___x_945_ = lean_apply_3(v_h__2_928_, v_currPos_942_, v_searcher_943_, v_out_944_);
return v___x_945_;
}
}
case 1:
{
lean_object* v_it_946_; 
lean_dec(v_h__5_931_);
lean_dec(v_h__2_928_);
lean_dec(v_h__1_927_);
v_it_946_ = lean_ctor_get(v_x_926_, 0);
lean_inc(v_it_946_);
lean_dec_ref_known(v_x_926_, 1);
if (lean_obj_tag(v_it_946_) == 0)
{
lean_object* v_currPos_947_; lean_object* v_searcher_948_; lean_object* v_currPos_949_; lean_object* v_searcher_950_; lean_object* v___x_951_; 
lean_dec(v_h__4_930_);
v_currPos_947_ = lean_ctor_get(v_x_925_, 0);
lean_inc(v_currPos_947_);
v_searcher_948_ = lean_ctor_get(v_x_925_, 1);
lean_inc(v_searcher_948_);
lean_dec_ref_known(v_x_925_, 2);
v_currPos_949_ = lean_ctor_get(v_it_946_, 0);
lean_inc(v_currPos_949_);
v_searcher_950_ = lean_ctor_get(v_it_946_, 1);
lean_inc(v_searcher_950_);
lean_dec_ref_known(v_it_946_, 2);
v___x_951_ = lean_apply_4(v_h__3_929_, v_currPos_947_, v_searcher_948_, v_currPos_949_, v_searcher_950_);
return v___x_951_;
}
else
{
lean_object* v_currPos_952_; lean_object* v_searcher_953_; lean_object* v___x_954_; 
lean_dec(v_h__3_929_);
v_currPos_952_ = lean_ctor_get(v_x_925_, 0);
lean_inc(v_currPos_952_);
v_searcher_953_ = lean_ctor_get(v_x_925_, 1);
lean_inc(v_searcher_953_);
lean_dec_ref_known(v_x_925_, 2);
v___x_954_ = lean_apply_2(v_h__4_930_, v_currPos_952_, v_searcher_953_);
return v___x_954_;
}
}
default: 
{
lean_object* v_currPos_955_; lean_object* v_searcher_956_; lean_object* v___x_957_; 
lean_dec(v_h__4_930_);
lean_dec(v_h__3_929_);
lean_dec(v_h__2_928_);
lean_dec(v_h__1_927_);
v_currPos_955_ = lean_ctor_get(v_x_925_, 0);
lean_inc(v_currPos_955_);
v_searcher_956_ = lean_ctor_get(v_x_925_, 1);
lean_inc(v_searcher_956_);
lean_dec_ref_known(v_x_925_, 2);
v___x_957_ = lean_apply_2(v_h__5_931_, v_currPos_955_, v_searcher_956_);
return v___x_957_;
}
}
}
else
{
lean_dec(v_h__5_931_);
lean_dec(v_h__4_930_);
lean_dec(v_h__3_929_);
lean_dec(v_h__2_928_);
lean_dec(v_h__1_927_);
switch(lean_obj_tag(v_x_926_))
{
case 0:
{
lean_object* v_it_958_; lean_object* v_out_959_; lean_object* v___x_960_; 
lean_dec(v_h__8_934_);
lean_dec(v_h__7_933_);
v_it_958_ = lean_ctor_get(v_x_926_, 0);
lean_inc(v_it_958_);
v_out_959_ = lean_ctor_get(v_x_926_, 1);
lean_inc(v_out_959_);
lean_dec_ref_known(v_x_926_, 2);
v___x_960_ = lean_apply_2(v_h__6_932_, v_it_958_, v_out_959_);
return v___x_960_;
}
case 1:
{
lean_object* v_it_961_; lean_object* v___x_962_; 
lean_dec(v_h__8_934_);
lean_dec(v_h__6_932_);
v_it_961_ = lean_ctor_get(v_x_926_, 0);
lean_inc(v_it_961_);
lean_dec_ref_known(v_x_926_, 1);
v___x_962_ = lean_apply_1(v_h__7_933_, v_it_961_);
return v___x_962_;
}
default: 
{
lean_object* v___x_963_; lean_object* v___x_964_; 
lean_dec(v_h__7_933_);
lean_dec(v_h__6_932_);
v___x_963_ = lean_box(0);
v___x_964_ = lean_apply_1(v_h__8_934_, v___x_963_);
return v___x_964_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__1_splitter___boxed(lean_object* v_00_u03c1_965_, lean_object* v_00_u03c3_966_, lean_object* v_pat_967_, lean_object* v_inst_968_, lean_object* v_s_969_, lean_object* v_motive_970_, lean_object* v_x_971_, lean_object* v_x_972_, lean_object* v_h__1_973_, lean_object* v_h__2_974_, lean_object* v_h__3_975_, lean_object* v_h__4_976_, lean_object* v_h__5_977_, lean_object* v_h__6_978_, lean_object* v_h__7_979_, lean_object* v_h__8_980_){
_start:
{
lean_object* v_res_981_; 
v_res_981_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_instIteratorId_match__1_splitter(v_00_u03c1_965_, v_00_u03c3_966_, v_pat_967_, v_inst_968_, v_s_969_, v_motive_970_, v_x_971_, v_x_972_, v_h__1_973_, v_h__2_974_, v_h__3_975_, v_h__4_976_, v_h__5_977_, v_h__6_978_, v_h__7_979_, v_h__8_980_);
lean_dec_ref(v_s_969_);
lean_dec(v_inst_968_);
lean_dec(v_pat_967_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption_match__1_splitter___redArg(lean_object* v_x_982_, lean_object* v_h__1_983_, lean_object* v_h__2_984_){
_start:
{
if (lean_obj_tag(v_x_982_) == 0)
{
lean_object* v_currPos_985_; lean_object* v_searcher_986_; lean_object* v___x_987_; 
lean_dec(v_h__2_984_);
v_currPos_985_ = lean_ctor_get(v_x_982_, 0);
lean_inc(v_currPos_985_);
v_searcher_986_ = lean_ctor_get(v_x_982_, 1);
lean_inc(v_searcher_986_);
lean_dec_ref_known(v_x_982_, 2);
v___x_987_ = lean_apply_2(v_h__1_983_, v_currPos_985_, v_searcher_986_);
return v___x_987_;
}
else
{
lean_object* v___x_988_; lean_object* v___x_989_; 
lean_dec(v_h__1_983_);
v___x_988_ = lean_box(0);
v___x_989_ = lean_apply_1(v_h__2_984_, v___x_988_);
return v___x_989_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption_match__1_splitter(lean_object* v_00_u03c1_990_, lean_object* v_00_u03c3_991_, lean_object* v_pat_992_, lean_object* v_inst_993_, lean_object* v_s_994_, lean_object* v_motive_995_, lean_object* v_x_996_, lean_object* v_h__1_997_, lean_object* v_h__2_998_){
_start:
{
if (lean_obj_tag(v_x_996_) == 0)
{
lean_object* v_currPos_999_; lean_object* v_searcher_1000_; lean_object* v___x_1001_; 
lean_dec(v_h__2_998_);
v_currPos_999_ = lean_ctor_get(v_x_996_, 0);
lean_inc(v_currPos_999_);
v_searcher_1000_ = lean_ctor_get(v_x_996_, 1);
lean_inc(v_searcher_1000_);
lean_dec_ref_known(v_x_996_, 2);
v___x_1001_ = lean_apply_2(v_h__1_997_, v_currPos_999_, v_searcher_1000_);
return v___x_1001_;
}
else
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
lean_dec(v_h__1_997_);
v___x_1002_ = lean_box(0);
v___x_1003_ = lean_apply_1(v_h__2_998_, v___x_1002_);
return v___x_1003_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption_match__1_splitter___boxed(lean_object* v_00_u03c1_1004_, lean_object* v_00_u03c3_1005_, lean_object* v_pat_1006_, lean_object* v_inst_1007_, lean_object* v_s_1008_, lean_object* v_motive_1009_, lean_object* v_x_1010_, lean_object* v_h__1_1011_, lean_object* v_h__2_1012_){
_start:
{
lean_object* v_res_1013_; 
v_res_1013_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption_match__1_splitter(v_00_u03c1_1004_, v_00_u03c3_1005_, v_pat_1006_, v_inst_1007_, v_s_1008_, v_motive_1009_, v_x_1010_, v_h__1_1011_, v_h__2_1012_);
lean_dec_ref(v_s_1008_);
lean_dec(v_inst_1007_);
lean_dec(v_pat_1006_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation___redArg(){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = lean_box(0);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation___redArg___boxed(lean_object* v___dummy_1016_){
_start:
{
lean_object* v_res_1017_; 
v_res_1017_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation___redArg();
return v_res_1017_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation(lean_object* v_00_u03c1_1018_, lean_object* v_00_u03c3_1019_, lean_object* v_inst_1020_, lean_object* v_pat_1021_, lean_object* v_inst_1022_, lean_object* v_s_1023_, lean_object* v_inst_1024_){
_start:
{
lean_object* v___x_1025_; 
v___x_1025_ = lean_box(0);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation___boxed(lean_object* v_00_u03c1_1026_, lean_object* v_00_u03c3_1027_, lean_object* v_inst_1028_, lean_object* v_pat_1029_, lean_object* v_inst_1030_, lean_object* v_s_1031_, lean_object* v_inst_1032_){
_start:
{
lean_object* v_res_1033_; 
v_res_1033_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation(v_00_u03c1_1026_, v_00_u03c3_1027_, v_inst_1028_, v_pat_1029_, v_inst_1030_, v_s_1031_, v_inst_1032_);
lean_dec_ref(v_s_1031_);
lean_dec(v_inst_1030_);
lean_dec(v_pat_1029_);
lean_dec(v_inst_1028_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__0(lean_object* v_toPure_1034_, lean_object* v_recur_1035_, lean_object* v_it_1036_, lean_object* v_____do__lift_1037_){
_start:
{
if (lean_obj_tag(v_____do__lift_1037_) == 0)
{
lean_object* v_a_1038_; lean_object* v___x_1039_; 
lean_dec(v_it_1036_);
lean_dec(v_recur_1035_);
v_a_1038_ = lean_ctor_get(v_____do__lift_1037_, 0);
lean_inc(v_a_1038_);
lean_dec_ref_known(v_____do__lift_1037_, 1);
v___x_1039_ = lean_apply_2(v_toPure_1034_, lean_box(0), v_a_1038_);
return v___x_1039_;
}
else
{
lean_object* v_a_1040_; lean_object* v___x_1041_; 
lean_dec(v_toPure_1034_);
v_a_1040_ = lean_ctor_get(v_____do__lift_1037_, 0);
lean_inc(v_a_1040_);
lean_dec_ref_known(v_____do__lift_1037_, 1);
v___x_1041_ = lean_apply_4(v_recur_1035_, v_it_1036_, v_a_1040_, lean_box(0), lean_box(0));
return v___x_1041_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__1(lean_object* v_toPure_1042_, lean_object* v_recur_1043_, lean_object* v___y_1044_, lean_object* v_acc_1045_, lean_object* v_toBind_1046_, lean_object* v_s_1047_){
_start:
{
switch(lean_obj_tag(v_s_1047_))
{
case 0:
{
lean_object* v_it_1048_; lean_object* v_out_1049_; lean_object* v___f_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; 
v_it_1048_ = lean_ctor_get(v_s_1047_, 0);
lean_inc(v_it_1048_);
v_out_1049_ = lean_ctor_get(v_s_1047_, 1);
lean_inc(v_out_1049_);
lean_dec_ref_known(v_s_1047_, 2);
v___f_1050_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1050_, 0, v_toPure_1042_);
lean_closure_set(v___f_1050_, 1, v_recur_1043_);
lean_closure_set(v___f_1050_, 2, v_it_1048_);
v___x_1051_ = lean_apply_3(v___y_1044_, v_out_1049_, lean_box(0), v_acc_1045_);
v___x_1052_ = lean_apply_4(v_toBind_1046_, lean_box(0), lean_box(0), v___x_1051_, v___f_1050_);
return v___x_1052_;
}
case 1:
{
lean_object* v_it_1053_; lean_object* v___x_1054_; 
lean_dec(v_toBind_1046_);
lean_dec(v___y_1044_);
lean_dec(v_toPure_1042_);
v_it_1053_ = lean_ctor_get(v_s_1047_, 0);
lean_inc(v_it_1053_);
lean_dec_ref_known(v_s_1047_, 1);
v___x_1054_ = lean_apply_4(v_recur_1043_, v_it_1053_, v_acc_1045_, lean_box(0), lean_box(0));
return v___x_1054_;
}
default: 
{
lean_object* v___x_1055_; 
lean_dec(v_toBind_1046_);
lean_dec(v___y_1044_);
lean_dec(v_recur_1043_);
v___x_1055_ = lean_apply_2(v_toPure_1042_, lean_box(0), v_acc_1045_);
return v___x_1055_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__2(lean_object* v_toPure_1056_, lean_object* v___y_1057_, lean_object* v_toBind_1058_, lean_object* v_inst_1059_, lean_object* v_s_1060_, lean_object* v_lift_1061_, lean_object* v_it_1062_, lean_object* v_acc_1063_, lean_object* v_hP_1064_, lean_object* v_recur_1065_){
_start:
{
lean_object* v___f_1066_; 
v___f_1066_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__1), 6, 5);
lean_closure_set(v___f_1066_, 0, v_toPure_1056_);
lean_closure_set(v___f_1066_, 1, v_recur_1065_);
lean_closure_set(v___f_1066_, 2, v___y_1057_);
lean_closure_set(v___f_1066_, 3, v_acc_1063_);
lean_closure_set(v___f_1066_, 4, v_toBind_1058_);
if (lean_obj_tag(v_it_1062_) == 0)
{
lean_object* v_currPos_1067_; lean_object* v_searcher_1068_; lean_object* v___x_1070_; uint8_t v_isShared_1071_; uint8_t v_isSharedCheck_1125_; 
v_currPos_1067_ = lean_ctor_get(v_it_1062_, 0);
v_searcher_1068_ = lean_ctor_get(v_it_1062_, 1);
v_isSharedCheck_1125_ = !lean_is_exclusive(v_it_1062_);
if (v_isSharedCheck_1125_ == 0)
{
v___x_1070_ = v_it_1062_;
v_isShared_1071_ = v_isSharedCheck_1125_;
goto v_resetjp_1069_;
}
else
{
lean_inc(v_searcher_1068_);
lean_inc(v_currPos_1067_);
lean_dec(v_it_1062_);
v___x_1070_ = lean_box(0);
v_isShared_1071_ = v_isSharedCheck_1125_;
goto v_resetjp_1069_;
}
v_resetjp_1069_:
{
lean_object* v___x_1072_; 
lean_inc_ref(v_s_1060_);
v___x_1072_ = lean_apply_2(v_inst_1059_, v_s_1060_, v_searcher_1068_);
switch(lean_obj_tag(v___x_1072_))
{
case 0:
{
lean_object* v_out_1073_; 
v_out_1073_ = lean_ctor_get(v___x_1072_, 1);
lean_inc(v_out_1073_);
if (lean_obj_tag(v_out_1073_) == 0)
{
lean_object* v_it_1074_; lean_object* v___x_1076_; 
lean_dec_ref_known(v_out_1073_, 2);
lean_dec_ref(v_s_1060_);
v_it_1074_ = lean_ctor_get(v___x_1072_, 0);
lean_inc(v_it_1074_);
lean_dec_ref_known(v___x_1072_, 2);
if (v_isShared_1071_ == 0)
{
lean_ctor_set(v___x_1070_, 1, v_it_1074_);
v___x_1076_ = v___x_1070_;
goto v_reusejp_1075_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_currPos_1067_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v_it_1074_);
v___x_1076_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1075_;
}
v_reusejp_1075_:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; 
v___x_1077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
v___x_1078_ = lean_apply_4(v_lift_1061_, lean_box(0), lean_box(0), v___f_1066_, v___x_1077_);
return v___x_1078_;
}
}
else
{
lean_object* v_it_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1093_; 
v_it_1080_ = lean_ctor_get(v___x_1072_, 0);
v_isSharedCheck_1093_ = !lean_is_exclusive(v___x_1072_);
if (v_isSharedCheck_1093_ == 0)
{
lean_object* v_unused_1094_; 
v_unused_1094_ = lean_ctor_get(v___x_1072_, 1);
lean_dec(v_unused_1094_);
v___x_1082_ = v___x_1072_;
v_isShared_1083_ = v_isSharedCheck_1093_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_it_1080_);
lean_dec(v___x_1072_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1093_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v_endPos_1084_; lean_object* v_slice_1085_; lean_object* v_nextIt_1087_; 
v_endPos_1084_ = lean_ctor_get(v_out_1073_, 1);
lean_inc(v_endPos_1084_);
lean_dec_ref_known(v_out_1073_, 2);
v_slice_1085_ = l_String_Slice_slice_x21(v_s_1060_, v_currPos_1067_, v_endPos_1084_);
lean_dec(v_currPos_1067_);
if (v_isShared_1071_ == 0)
{
lean_ctor_set(v___x_1070_, 1, v_it_1080_);
lean_ctor_set(v___x_1070_, 0, v_endPos_1084_);
v_nextIt_1087_ = v___x_1070_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v_endPos_1084_);
lean_ctor_set(v_reuseFailAlloc_1092_, 1, v_it_1080_);
v_nextIt_1087_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
lean_object* v___x_1089_; 
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 1, v_slice_1085_);
lean_ctor_set(v___x_1082_, 0, v_nextIt_1087_);
v___x_1089_ = v___x_1082_;
goto v_reusejp_1088_;
}
else
{
lean_object* v_reuseFailAlloc_1091_; 
v_reuseFailAlloc_1091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1091_, 0, v_nextIt_1087_);
lean_ctor_set(v_reuseFailAlloc_1091_, 1, v_slice_1085_);
v___x_1089_ = v_reuseFailAlloc_1091_;
goto v_reusejp_1088_;
}
v_reusejp_1088_:
{
lean_object* v___x_1090_; 
v___x_1090_ = lean_apply_4(v_lift_1061_, lean_box(0), lean_box(0), v___f_1066_, v___x_1089_);
return v___x_1090_;
}
}
}
}
}
case 1:
{
lean_object* v_it_1095_; lean_object* v___x_1097_; uint8_t v_isShared_1098_; uint8_t v_isSharedCheck_1106_; 
lean_dec_ref(v_s_1060_);
v_it_1095_ = lean_ctor_get(v___x_1072_, 0);
v_isSharedCheck_1106_ = !lean_is_exclusive(v___x_1072_);
if (v_isSharedCheck_1106_ == 0)
{
v___x_1097_ = v___x_1072_;
v_isShared_1098_ = v_isSharedCheck_1106_;
goto v_resetjp_1096_;
}
else
{
lean_inc(v_it_1095_);
lean_dec(v___x_1072_);
v___x_1097_ = lean_box(0);
v_isShared_1098_ = v_isSharedCheck_1106_;
goto v_resetjp_1096_;
}
v_resetjp_1096_:
{
lean_object* v___x_1100_; 
if (v_isShared_1071_ == 0)
{
lean_ctor_set(v___x_1070_, 1, v_it_1095_);
v___x_1100_ = v___x_1070_;
goto v_reusejp_1099_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v_currPos_1067_);
lean_ctor_set(v_reuseFailAlloc_1105_, 1, v_it_1095_);
v___x_1100_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1099_;
}
v_reusejp_1099_:
{
lean_object* v___x_1102_; 
if (v_isShared_1098_ == 0)
{
lean_ctor_set(v___x_1097_, 0, v___x_1100_);
v___x_1102_ = v___x_1097_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v___x_1100_);
v___x_1102_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
lean_object* v___x_1103_; 
v___x_1103_ = lean_apply_4(v_lift_1061_, lean_box(0), lean_box(0), v___f_1066_, v___x_1102_);
return v___x_1103_;
}
}
}
}
default: 
{
lean_object* v_str_1107_; lean_object* v_startInclusive_1108_; lean_object* v_endExclusive_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1124_; 
lean_del_object(v___x_1070_);
v_str_1107_ = lean_ctor_get(v_s_1060_, 0);
v_startInclusive_1108_ = lean_ctor_get(v_s_1060_, 1);
v_endExclusive_1109_ = lean_ctor_get(v_s_1060_, 2);
v_isSharedCheck_1124_ = !lean_is_exclusive(v_s_1060_);
if (v_isSharedCheck_1124_ == 0)
{
v___x_1111_ = v_s_1060_;
v_isShared_1112_ = v_isSharedCheck_1124_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_endExclusive_1109_);
lean_inc(v_startInclusive_1108_);
lean_inc(v_str_1107_);
lean_dec(v_s_1060_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1124_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
lean_object* v___x_1113_; uint8_t v_decide_1114_; 
v___x_1113_ = lean_nat_sub(v_endExclusive_1109_, v_startInclusive_1108_);
v_decide_1114_ = lean_nat_dec_eq(v_currPos_1067_, v___x_1113_);
lean_dec(v___x_1113_);
if (v_decide_1114_ == 0)
{
lean_object* v___x_1115_; lean_object* v_slice_1117_; 
v___x_1115_ = lean_nat_add(v_startInclusive_1108_, v_currPos_1067_);
lean_dec(v_currPos_1067_);
lean_dec(v_startInclusive_1108_);
if (v_isShared_1112_ == 0)
{
lean_ctor_set(v___x_1111_, 1, v___x_1115_);
v_slice_1117_ = v___x_1111_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v_str_1107_);
lean_ctor_set(v_reuseFailAlloc_1121_, 1, v___x_1115_);
lean_ctor_set(v_reuseFailAlloc_1121_, 2, v_endExclusive_1109_);
v_slice_1117_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1116_;
}
v_reusejp_1116_:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1118_ = lean_box(1);
v___x_1119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1118_);
lean_ctor_set(v___x_1119_, 1, v_slice_1117_);
v___x_1120_ = lean_apply_4(v_lift_1061_, lean_box(0), lean_box(0), v___f_1066_, v___x_1119_);
return v___x_1120_;
}
}
else
{
lean_object* v___x_1122_; lean_object* v___x_1123_; 
lean_del_object(v___x_1111_);
lean_dec(v_endExclusive_1109_);
lean_dec(v_startInclusive_1108_);
lean_dec_ref(v_str_1107_);
lean_dec(v_currPos_1067_);
v___x_1122_ = lean_box(2);
v___x_1123_ = lean_apply_4(v_lift_1061_, lean_box(0), lean_box(0), v___f_1066_, v___x_1122_);
return v___x_1123_;
}
}
}
}
}
}
else
{
lean_object* v___x_1126_; lean_object* v___x_1127_; 
lean_dec_ref(v_s_1060_);
lean_dec(v_inst_1059_);
v___x_1126_ = lean_box(2);
v___x_1127_ = lean_apply_4(v_lift_1061_, lean_box(0), lean_box(0), v___f_1066_, v___x_1126_);
return v___x_1127_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__3(lean_object* v_inst_1128_, lean_object* v_inst_1129_, lean_object* v_s_1130_, lean_object* v_lift_1131_, lean_object* v_00_u03b3_1132_, lean_object* v_Pl_1133_, lean_object* v_it_1134_, lean_object* v_init_1135_, lean_object* v___y_1136_){
_start:
{
lean_object* v_toApplicative_1137_; lean_object* v_toBind_1138_; lean_object* v_toPure_1139_; lean_object* v___f_1140_; lean_object* v___x_1141_; 
v_toApplicative_1137_ = lean_ctor_get(v_inst_1128_, 0);
lean_inc_ref(v_toApplicative_1137_);
v_toBind_1138_ = lean_ctor_get(v_inst_1128_, 1);
lean_inc(v_toBind_1138_);
lean_dec_ref(v_inst_1128_);
v_toPure_1139_ = lean_ctor_get(v_toApplicative_1137_, 1);
lean_inc(v_toPure_1139_);
lean_dec_ref(v_toApplicative_1137_);
v___f_1140_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__2), 10, 6);
lean_closure_set(v___f_1140_, 0, v_toPure_1139_);
lean_closure_set(v___f_1140_, 1, v___y_1136_);
lean_closure_set(v___f_1140_, 2, v_toBind_1138_);
lean_closure_set(v___f_1140_, 3, v_inst_1129_);
lean_closure_set(v___f_1140_, 4, v_s_1130_);
lean_closure_set(v___f_1140_, 5, v_lift_1131_);
v___x_1141_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_1140_, v_it_1134_, v_init_1135_, lean_box(0));
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg(lean_object* v_inst_1142_, lean_object* v_inst_1143_, lean_object* v_s_1144_){
_start:
{
lean_object* v___f_1145_; 
v___f_1145_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__3), 9, 3);
lean_closure_set(v___f_1145_, 0, v_inst_1143_);
lean_closure_set(v___f_1145_, 1, v_inst_1142_);
lean_closure_set(v___f_1145_, 2, v_s_1144_);
return v___f_1145_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad(lean_object* v_00_u03c1_1146_, lean_object* v_00_u03c3_1147_, lean_object* v_inst_1148_, lean_object* v_pat_1149_, lean_object* v_inst_1150_, lean_object* v_n_1151_, lean_object* v_inst_1152_, lean_object* v_s_1153_){
_start:
{
lean_object* v___f_1154_; 
v___f_1154_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__3), 9, 3);
lean_closure_set(v___f_1154_, 0, v_inst_1152_);
lean_closure_set(v___f_1154_, 1, v_inst_1148_);
lean_closure_set(v___f_1154_, 2, v_s_1153_);
return v___f_1154_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___boxed(lean_object* v_00_u03c1_1155_, lean_object* v_00_u03c3_1156_, lean_object* v_inst_1157_, lean_object* v_pat_1158_, lean_object* v_inst_1159_, lean_object* v_n_1160_, lean_object* v_inst_1161_, lean_object* v_s_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad(v_00_u03c1_1155_, v_00_u03c3_1156_, v_inst_1157_, v_pat_1158_, v_inst_1159_, v_n_1160_, v_inst_1161_, v_s_1162_);
lean_dec(v_inst_1159_);
lean_dec(v_pat_1158_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___redArg(lean_object* v_s_1164_, lean_object* v_inst_1165_){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
v___x_1166_ = lean_unsigned_to_nat(0u);
v___x_1167_ = lean_apply_1(v_inst_1165_, v_s_1164_);
v___x_1168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1166_);
lean_ctor_set(v___x_1168_, 1, v___x_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive(lean_object* v_00_u03c1_1169_, lean_object* v_00_u03c3_1170_, lean_object* v_s_1171_, lean_object* v_pat_1172_, lean_object* v_inst_1173_){
_start:
{
lean_object* v___x_1174_; 
v___x_1174_ = l_String_Slice_splitInclusive___redArg(v_s_1171_, v_inst_1173_);
return v___x_1174_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___boxed(lean_object* v_00_u03c1_1175_, lean_object* v_00_u03c3_1176_, lean_object* v_s_1177_, lean_object* v_pat_1178_, lean_object* v_inst_1179_){
_start:
{
lean_object* v_res_1180_; 
v_res_1180_ = l_String_Slice_splitInclusive(v_00_u03c1_1175_, v_00_u03c3_1176_, v_s_1177_, v_pat_1178_, v_inst_1179_);
lean_dec(v_pat_1178_);
return v_res_1180_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefix_x3f___redArg(lean_object* v_s_1181_, lean_object* v_inst_1182_){
_start:
{
lean_object* v_skipPrefix_x3f_1183_; lean_object* v___x_1184_; 
v_skipPrefix_x3f_1183_ = lean_ctor_get(v_inst_1182_, 0);
lean_inc_ref(v_skipPrefix_x3f_1183_);
lean_dec_ref(v_inst_1182_);
v___x_1184_ = lean_apply_1(v_skipPrefix_x3f_1183_, v_s_1181_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefix_x3f(lean_object* v_00_u03c1_1185_, lean_object* v_s_1186_, lean_object* v_pat_1187_, lean_object* v_inst_1188_){
_start:
{
lean_object* v_skipPrefix_x3f_1189_; lean_object* v___x_1190_; 
v_skipPrefix_x3f_1189_ = lean_ctor_get(v_inst_1188_, 0);
lean_inc_ref(v_skipPrefix_x3f_1189_);
lean_dec_ref(v_inst_1188_);
v___x_1190_ = lean_apply_1(v_skipPrefix_x3f_1189_, v_s_1186_);
return v___x_1190_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefix_x3f___boxed(lean_object* v_00_u03c1_1191_, lean_object* v_s_1192_, lean_object* v_pat_1193_, lean_object* v_inst_1194_){
_start:
{
lean_object* v_res_1195_; 
v_res_1195_ = l_String_Slice_skipPrefix_x3f(v_00_u03c1_1191_, v_s_1192_, v_pat_1193_, v_inst_1194_);
lean_dec(v_pat_1193_);
return v_res_1195_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skip_x3f___redArg(lean_object* v_s_1196_, lean_object* v_pos_1197_, lean_object* v_inst_1198_){
_start:
{
lean_object* v_str_1199_; lean_object* v_startInclusive_1200_; lean_object* v_endExclusive_1201_; lean_object* v___x_1203_; uint8_t v_isShared_1204_; uint8_t v_isSharedCheck_1220_; 
v_str_1199_ = lean_ctor_get(v_s_1196_, 0);
v_startInclusive_1200_ = lean_ctor_get(v_s_1196_, 1);
v_endExclusive_1201_ = lean_ctor_get(v_s_1196_, 2);
v_isSharedCheck_1220_ = !lean_is_exclusive(v_s_1196_);
if (v_isSharedCheck_1220_ == 0)
{
v___x_1203_ = v_s_1196_;
v_isShared_1204_ = v_isSharedCheck_1220_;
goto v_resetjp_1202_;
}
else
{
lean_inc(v_endExclusive_1201_);
lean_inc(v_startInclusive_1200_);
lean_inc(v_str_1199_);
lean_dec(v_s_1196_);
v___x_1203_ = lean_box(0);
v_isShared_1204_ = v_isSharedCheck_1220_;
goto v_resetjp_1202_;
}
v_resetjp_1202_:
{
lean_object* v_skipPrefix_x3f_1205_; lean_object* v___x_1206_; lean_object* v___x_1208_; 
v_skipPrefix_x3f_1205_ = lean_ctor_get(v_inst_1198_, 0);
lean_inc_ref(v_skipPrefix_x3f_1205_);
lean_dec_ref(v_inst_1198_);
v___x_1206_ = lean_nat_add(v_startInclusive_1200_, v_pos_1197_);
lean_dec(v_startInclusive_1200_);
if (v_isShared_1204_ == 0)
{
lean_ctor_set(v___x_1203_, 1, v___x_1206_);
v___x_1208_ = v___x_1203_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1219_; 
v_reuseFailAlloc_1219_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1219_, 0, v_str_1199_);
lean_ctor_set(v_reuseFailAlloc_1219_, 1, v___x_1206_);
lean_ctor_set(v_reuseFailAlloc_1219_, 2, v_endExclusive_1201_);
v___x_1208_ = v_reuseFailAlloc_1219_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
lean_object* v___x_1209_; 
v___x_1209_ = lean_apply_1(v_skipPrefix_x3f_1205_, v___x_1208_);
if (lean_obj_tag(v___x_1209_) == 0)
{
return v___x_1209_;
}
else
{
lean_object* v_val_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1218_; 
v_val_1210_ = lean_ctor_get(v___x_1209_, 0);
v_isSharedCheck_1218_ = !lean_is_exclusive(v___x_1209_);
if (v_isSharedCheck_1218_ == 0)
{
v___x_1212_ = v___x_1209_;
v_isShared_1213_ = v_isSharedCheck_1218_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_val_1210_);
lean_dec(v___x_1209_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1218_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v___x_1214_; lean_object* v___x_1216_; 
v___x_1214_ = lean_nat_add(v_pos_1197_, v_val_1210_);
lean_dec(v_val_1210_);
if (v_isShared_1213_ == 0)
{
lean_ctor_set(v___x_1212_, 0, v___x_1214_);
v___x_1216_ = v___x_1212_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1217_; 
v_reuseFailAlloc_1217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1217_, 0, v___x_1214_);
v___x_1216_ = v_reuseFailAlloc_1217_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
return v___x_1216_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skip_x3f___redArg___boxed(lean_object* v_s_1221_, lean_object* v_pos_1222_, lean_object* v_inst_1223_){
_start:
{
lean_object* v_res_1224_; 
v_res_1224_ = l_String_Slice_Pos_skip_x3f___redArg(v_s_1221_, v_pos_1222_, v_inst_1223_);
lean_dec(v_pos_1222_);
return v_res_1224_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skip_x3f(lean_object* v_00_u03c1_1225_, lean_object* v_s_1226_, lean_object* v_pos_1227_, lean_object* v_pat_1228_, lean_object* v_inst_1229_){
_start:
{
lean_object* v_str_1230_; lean_object* v_startInclusive_1231_; lean_object* v_endExclusive_1232_; lean_object* v___x_1234_; uint8_t v_isShared_1235_; uint8_t v_isSharedCheck_1251_; 
v_str_1230_ = lean_ctor_get(v_s_1226_, 0);
v_startInclusive_1231_ = lean_ctor_get(v_s_1226_, 1);
v_endExclusive_1232_ = lean_ctor_get(v_s_1226_, 2);
v_isSharedCheck_1251_ = !lean_is_exclusive(v_s_1226_);
if (v_isSharedCheck_1251_ == 0)
{
v___x_1234_ = v_s_1226_;
v_isShared_1235_ = v_isSharedCheck_1251_;
goto v_resetjp_1233_;
}
else
{
lean_inc(v_endExclusive_1232_);
lean_inc(v_startInclusive_1231_);
lean_inc(v_str_1230_);
lean_dec(v_s_1226_);
v___x_1234_ = lean_box(0);
v_isShared_1235_ = v_isSharedCheck_1251_;
goto v_resetjp_1233_;
}
v_resetjp_1233_:
{
lean_object* v_skipPrefix_x3f_1236_; lean_object* v___x_1237_; lean_object* v___x_1239_; 
v_skipPrefix_x3f_1236_ = lean_ctor_get(v_inst_1229_, 0);
lean_inc_ref(v_skipPrefix_x3f_1236_);
lean_dec_ref(v_inst_1229_);
v___x_1237_ = lean_nat_add(v_startInclusive_1231_, v_pos_1227_);
lean_dec(v_startInclusive_1231_);
if (v_isShared_1235_ == 0)
{
lean_ctor_set(v___x_1234_, 1, v___x_1237_);
v___x_1239_ = v___x_1234_;
goto v_reusejp_1238_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v_str_1230_);
lean_ctor_set(v_reuseFailAlloc_1250_, 1, v___x_1237_);
lean_ctor_set(v_reuseFailAlloc_1250_, 2, v_endExclusive_1232_);
v___x_1239_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1238_;
}
v_reusejp_1238_:
{
lean_object* v___x_1240_; 
v___x_1240_ = lean_apply_1(v_skipPrefix_x3f_1236_, v___x_1239_);
if (lean_obj_tag(v___x_1240_) == 0)
{
return v___x_1240_;
}
else
{
lean_object* v_val_1241_; lean_object* v___x_1243_; uint8_t v_isShared_1244_; uint8_t v_isSharedCheck_1249_; 
v_val_1241_ = lean_ctor_get(v___x_1240_, 0);
v_isSharedCheck_1249_ = !lean_is_exclusive(v___x_1240_);
if (v_isSharedCheck_1249_ == 0)
{
v___x_1243_ = v___x_1240_;
v_isShared_1244_ = v_isSharedCheck_1249_;
goto v_resetjp_1242_;
}
else
{
lean_inc(v_val_1241_);
lean_dec(v___x_1240_);
v___x_1243_ = lean_box(0);
v_isShared_1244_ = v_isSharedCheck_1249_;
goto v_resetjp_1242_;
}
v_resetjp_1242_:
{
lean_object* v___x_1245_; lean_object* v___x_1247_; 
v___x_1245_ = lean_nat_add(v_pos_1227_, v_val_1241_);
lean_dec(v_val_1241_);
if (v_isShared_1244_ == 0)
{
lean_ctor_set(v___x_1243_, 0, v___x_1245_);
v___x_1247_ = v___x_1243_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v___x_1245_);
v___x_1247_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
return v___x_1247_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skip_x3f___boxed(lean_object* v_00_u03c1_1252_, lean_object* v_s_1253_, lean_object* v_pos_1254_, lean_object* v_pat_1255_, lean_object* v_inst_1256_){
_start:
{
lean_object* v_res_1257_; 
v_res_1257_ = l_String_Slice_Pos_skip_x3f(v_00_u03c1_1252_, v_s_1253_, v_pos_1254_, v_pat_1255_, v_inst_1256_);
lean_dec(v_pat_1255_);
lean_dec(v_pos_1254_);
return v_res_1257_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix_x3f___redArg(lean_object* v_s_1258_, lean_object* v_inst_1259_){
_start:
{
lean_object* v_skipPrefix_x3f_1260_; lean_object* v___x_1261_; 
v_skipPrefix_x3f_1260_ = lean_ctor_get(v_inst_1259_, 0);
lean_inc_ref(v_skipPrefix_x3f_1260_);
lean_dec_ref(v_inst_1259_);
lean_inc_ref(v_s_1258_);
v___x_1261_ = lean_apply_1(v_skipPrefix_x3f_1260_, v_s_1258_);
if (lean_obj_tag(v___x_1261_) == 0)
{
lean_object* v___x_1262_; 
lean_dec_ref(v_s_1258_);
v___x_1262_ = lean_box(0);
return v___x_1262_;
}
else
{
lean_object* v_val_1263_; lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1281_; 
v_val_1263_ = lean_ctor_get(v___x_1261_, 0);
v_isSharedCheck_1281_ = !lean_is_exclusive(v___x_1261_);
if (v_isSharedCheck_1281_ == 0)
{
v___x_1265_ = v___x_1261_;
v_isShared_1266_ = v_isSharedCheck_1281_;
goto v_resetjp_1264_;
}
else
{
lean_inc(v_val_1263_);
lean_dec(v___x_1261_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1281_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v_str_1267_; lean_object* v_startInclusive_1268_; lean_object* v_endExclusive_1269_; lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1280_; 
v_str_1267_ = lean_ctor_get(v_s_1258_, 0);
v_startInclusive_1268_ = lean_ctor_get(v_s_1258_, 1);
v_endExclusive_1269_ = lean_ctor_get(v_s_1258_, 2);
v_isSharedCheck_1280_ = !lean_is_exclusive(v_s_1258_);
if (v_isSharedCheck_1280_ == 0)
{
v___x_1271_ = v_s_1258_;
v_isShared_1272_ = v_isSharedCheck_1280_;
goto v_resetjp_1270_;
}
else
{
lean_inc(v_endExclusive_1269_);
lean_inc(v_startInclusive_1268_);
lean_inc(v_str_1267_);
lean_dec(v_s_1258_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1280_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
lean_object* v___x_1273_; lean_object* v___x_1275_; 
v___x_1273_ = lean_nat_add(v_startInclusive_1268_, v_val_1263_);
lean_dec(v_val_1263_);
lean_dec(v_startInclusive_1268_);
if (v_isShared_1272_ == 0)
{
lean_ctor_set(v___x_1271_, 1, v___x_1273_);
v___x_1275_ = v___x_1271_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1279_; 
v_reuseFailAlloc_1279_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1279_, 0, v_str_1267_);
lean_ctor_set(v_reuseFailAlloc_1279_, 1, v___x_1273_);
lean_ctor_set(v_reuseFailAlloc_1279_, 2, v_endExclusive_1269_);
v___x_1275_ = v_reuseFailAlloc_1279_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
lean_object* v___x_1277_; 
if (v_isShared_1266_ == 0)
{
lean_ctor_set(v___x_1265_, 0, v___x_1275_);
v___x_1277_ = v___x_1265_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v___x_1275_);
v___x_1277_ = v_reuseFailAlloc_1278_;
goto v_reusejp_1276_;
}
v_reusejp_1276_:
{
return v___x_1277_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix_x3f(lean_object* v_00_u03c1_1282_, lean_object* v_s_1283_, lean_object* v_pat_1284_, lean_object* v_inst_1285_){
_start:
{
lean_object* v_skipPrefix_x3f_1286_; lean_object* v___x_1287_; 
v_skipPrefix_x3f_1286_ = lean_ctor_get(v_inst_1285_, 0);
lean_inc_ref(v_skipPrefix_x3f_1286_);
lean_dec_ref(v_inst_1285_);
lean_inc_ref(v_s_1283_);
v___x_1287_ = lean_apply_1(v_skipPrefix_x3f_1286_, v_s_1283_);
if (lean_obj_tag(v___x_1287_) == 0)
{
lean_object* v___x_1288_; 
lean_dec_ref(v_s_1283_);
v___x_1288_ = lean_box(0);
return v___x_1288_;
}
else
{
lean_object* v_val_1289_; lean_object* v___x_1291_; uint8_t v_isShared_1292_; uint8_t v_isSharedCheck_1307_; 
v_val_1289_ = lean_ctor_get(v___x_1287_, 0);
v_isSharedCheck_1307_ = !lean_is_exclusive(v___x_1287_);
if (v_isSharedCheck_1307_ == 0)
{
v___x_1291_ = v___x_1287_;
v_isShared_1292_ = v_isSharedCheck_1307_;
goto v_resetjp_1290_;
}
else
{
lean_inc(v_val_1289_);
lean_dec(v___x_1287_);
v___x_1291_ = lean_box(0);
v_isShared_1292_ = v_isSharedCheck_1307_;
goto v_resetjp_1290_;
}
v_resetjp_1290_:
{
lean_object* v_str_1293_; lean_object* v_startInclusive_1294_; lean_object* v_endExclusive_1295_; lean_object* v___x_1297_; uint8_t v_isShared_1298_; uint8_t v_isSharedCheck_1306_; 
v_str_1293_ = lean_ctor_get(v_s_1283_, 0);
v_startInclusive_1294_ = lean_ctor_get(v_s_1283_, 1);
v_endExclusive_1295_ = lean_ctor_get(v_s_1283_, 2);
v_isSharedCheck_1306_ = !lean_is_exclusive(v_s_1283_);
if (v_isSharedCheck_1306_ == 0)
{
v___x_1297_ = v_s_1283_;
v_isShared_1298_ = v_isSharedCheck_1306_;
goto v_resetjp_1296_;
}
else
{
lean_inc(v_endExclusive_1295_);
lean_inc(v_startInclusive_1294_);
lean_inc(v_str_1293_);
lean_dec(v_s_1283_);
v___x_1297_ = lean_box(0);
v_isShared_1298_ = v_isSharedCheck_1306_;
goto v_resetjp_1296_;
}
v_resetjp_1296_:
{
lean_object* v___x_1299_; lean_object* v___x_1301_; 
v___x_1299_ = lean_nat_add(v_startInclusive_1294_, v_val_1289_);
lean_dec(v_val_1289_);
lean_dec(v_startInclusive_1294_);
if (v_isShared_1298_ == 0)
{
lean_ctor_set(v___x_1297_, 1, v___x_1299_);
v___x_1301_ = v___x_1297_;
goto v_reusejp_1300_;
}
else
{
lean_object* v_reuseFailAlloc_1305_; 
v_reuseFailAlloc_1305_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1305_, 0, v_str_1293_);
lean_ctor_set(v_reuseFailAlloc_1305_, 1, v___x_1299_);
lean_ctor_set(v_reuseFailAlloc_1305_, 2, v_endExclusive_1295_);
v___x_1301_ = v_reuseFailAlloc_1305_;
goto v_reusejp_1300_;
}
v_reusejp_1300_:
{
lean_object* v___x_1303_; 
if (v_isShared_1292_ == 0)
{
lean_ctor_set(v___x_1291_, 0, v___x_1301_);
v___x_1303_ = v___x_1291_;
goto v_reusejp_1302_;
}
else
{
lean_object* v_reuseFailAlloc_1304_; 
v_reuseFailAlloc_1304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1304_, 0, v___x_1301_);
v___x_1303_ = v_reuseFailAlloc_1304_;
goto v_reusejp_1302_;
}
v_reusejp_1302_:
{
return v___x_1303_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix_x3f___boxed(lean_object* v_00_u03c1_1308_, lean_object* v_s_1309_, lean_object* v_pat_1310_, lean_object* v_inst_1311_){
_start:
{
lean_object* v_res_1312_; 
v_res_1312_ = l_String_Slice_dropPrefix_x3f(v_00_u03c1_1308_, v_s_1309_, v_pat_1310_, v_inst_1311_);
lean_dec(v_pat_1310_);
return v_res_1312_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix___redArg(lean_object* v_s_1313_, lean_object* v_inst_1314_){
_start:
{
lean_object* v_skipPrefix_x3f_1315_; lean_object* v___x_1316_; 
v_skipPrefix_x3f_1315_ = lean_ctor_get(v_inst_1314_, 0);
lean_inc_ref(v_skipPrefix_x3f_1315_);
lean_dec_ref(v_inst_1314_);
lean_inc_ref(v_s_1313_);
v___x_1316_ = lean_apply_1(v_skipPrefix_x3f_1315_, v_s_1313_);
if (lean_obj_tag(v___x_1316_) == 0)
{
return v_s_1313_;
}
else
{
lean_object* v_val_1317_; lean_object* v_str_1318_; lean_object* v_startInclusive_1319_; lean_object* v_endExclusive_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1328_; 
v_val_1317_ = lean_ctor_get(v___x_1316_, 0);
lean_inc(v_val_1317_);
lean_dec_ref_known(v___x_1316_, 1);
v_str_1318_ = lean_ctor_get(v_s_1313_, 0);
v_startInclusive_1319_ = lean_ctor_get(v_s_1313_, 1);
v_endExclusive_1320_ = lean_ctor_get(v_s_1313_, 2);
v_isSharedCheck_1328_ = !lean_is_exclusive(v_s_1313_);
if (v_isSharedCheck_1328_ == 0)
{
v___x_1322_ = v_s_1313_;
v_isShared_1323_ = v_isSharedCheck_1328_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_endExclusive_1320_);
lean_inc(v_startInclusive_1319_);
lean_inc(v_str_1318_);
lean_dec(v_s_1313_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1328_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1324_; lean_object* v___x_1326_; 
v___x_1324_ = lean_nat_add(v_startInclusive_1319_, v_val_1317_);
lean_dec(v_val_1317_);
lean_dec(v_startInclusive_1319_);
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 1, v___x_1324_);
v___x_1326_ = v___x_1322_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v_str_1318_);
lean_ctor_set(v_reuseFailAlloc_1327_, 1, v___x_1324_);
lean_ctor_set(v_reuseFailAlloc_1327_, 2, v_endExclusive_1320_);
v___x_1326_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
return v___x_1326_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix(lean_object* v_00_u03c1_1329_, lean_object* v_s_1330_, lean_object* v_pat_1331_, lean_object* v_inst_1332_){
_start:
{
lean_object* v___x_1333_; 
v___x_1333_ = l_String_Slice_dropPrefix___redArg(v_s_1330_, v_inst_1332_);
return v___x_1333_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix___boxed(lean_object* v_00_u03c1_1334_, lean_object* v_s_1335_, lean_object* v_pat_1336_, lean_object* v_inst_1337_){
_start:
{
lean_object* v_res_1338_; 
v_res_1338_ = l_String_Slice_dropPrefix(v_00_u03c1_1334_, v_s_1335_, v_pat_1336_, v_inst_1337_);
lean_dec(v_pat_1336_);
return v_res_1338_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___redArg___lam__0(lean_object* v_x_1339_, lean_object* v_x_1340_, lean_object* v_f_1341_, lean_object* v_c_1342_){
_start:
{
lean_object* v___x_1343_; 
v___x_1343_ = lean_apply_1(v_f_1341_, v_c_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___redArg___lam__1(lean_object* v_s_1344_, lean_object* v_inst_1345_, lean_object* v_replacement_1346_, lean_object* v_x1_1347_, lean_object* v_x2_1348_, lean_object* v_x3_1349_){
_start:
{
if (lean_obj_tag(v_x1_1347_) == 0)
{
lean_object* v_startPos_1350_; lean_object* v_endPos_1351_; lean_object* v___x_1352_; lean_object* v_str_1353_; lean_object* v_startInclusive_1354_; lean_object* v_endExclusive_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; 
lean_dec(v_replacement_1346_);
lean_dec_ref(v_inst_1345_);
v_startPos_1350_ = lean_ctor_get(v_x1_1347_, 0);
v_endPos_1351_ = lean_ctor_get(v_x1_1347_, 1);
v___x_1352_ = l_String_Slice_slice_x21(v_s_1344_, v_startPos_1350_, v_endPos_1351_);
v_str_1353_ = lean_ctor_get(v___x_1352_, 0);
lean_inc_ref(v_str_1353_);
v_startInclusive_1354_ = lean_ctor_get(v___x_1352_, 1);
lean_inc(v_startInclusive_1354_);
v_endExclusive_1355_ = lean_ctor_get(v___x_1352_, 2);
lean_inc(v_endExclusive_1355_);
lean_dec_ref(v___x_1352_);
v___x_1356_ = lean_string_utf8_extract_fast(v_str_1353_, v_startInclusive_1354_, v_endExclusive_1355_);
lean_dec(v_endExclusive_1355_);
lean_dec(v_startInclusive_1354_);
lean_dec_ref(v_str_1353_);
v___x_1357_ = lean_string_append(v_x3_1349_, v___x_1356_);
lean_dec_ref(v___x_1356_);
v___x_1358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1358_, 0, v___x_1357_);
return v___x_1358_;
}
else
{
lean_object* v___x_1359_; lean_object* v_str_1360_; lean_object* v_startInclusive_1361_; lean_object* v_endExclusive_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; 
lean_dec_ref(v_s_1344_);
v___x_1359_ = lean_apply_1(v_inst_1345_, v_replacement_1346_);
v_str_1360_ = lean_ctor_get(v___x_1359_, 0);
lean_inc_ref(v_str_1360_);
v_startInclusive_1361_ = lean_ctor_get(v___x_1359_, 1);
lean_inc(v_startInclusive_1361_);
v_endExclusive_1362_ = lean_ctor_get(v___x_1359_, 2);
lean_inc(v_endExclusive_1362_);
lean_dec_ref(v___x_1359_);
v___x_1363_ = lean_string_utf8_extract_fast(v_str_1360_, v_startInclusive_1361_, v_endExclusive_1362_);
lean_dec(v_endExclusive_1362_);
lean_dec(v_startInclusive_1361_);
lean_dec_ref(v_str_1360_);
v___x_1364_ = lean_string_append(v_x3_1349_, v___x_1363_);
lean_dec_ref(v___x_1363_);
v___x_1365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1365_, 0, v___x_1364_);
return v___x_1365_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___redArg___lam__1___boxed(lean_object* v_s_1366_, lean_object* v_inst_1367_, lean_object* v_replacement_1368_, lean_object* v_x1_1369_, lean_object* v_x2_1370_, lean_object* v_x3_1371_){
_start:
{
lean_object* v_res_1372_; 
v_res_1372_ = l_String_Slice_replace___redArg___lam__1(v_s_1366_, v_inst_1367_, v_replacement_1368_, v_x1_1369_, v_x2_1370_, v_x3_1371_);
lean_dec_ref(v_x1_1369_);
return v_res_1372_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___redArg(lean_object* v_inst_1375_, lean_object* v_inst_1376_, lean_object* v_s_1377_, lean_object* v_inst_1378_, lean_object* v_replacement_1379_){
_start:
{
lean_object* v___f_1380_; lean_object* v___f_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; 
v___f_1380_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref_n(v_s_1377_, 2);
v___f_1381_ = lean_alloc_closure((void*)(l_String_Slice_replace___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_1381_, 0, v_s_1377_);
lean_closure_set(v___f_1381_, 1, v_inst_1376_);
lean_closure_set(v___f_1381_, 2, v_replacement_1379_);
v___x_1382_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__1));
v___x_1383_ = lean_apply_1(v_inst_1378_, v_s_1377_);
v___x_1384_ = lean_apply_7(v_inst_1375_, v_s_1377_, v___f_1380_, lean_box(0), lean_box(0), v___x_1383_, v___x_1382_, v___f_1381_);
return v___x_1384_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace(lean_object* v_00_u03c1_1385_, lean_object* v_00_u03c3_1386_, lean_object* v_inst_1387_, lean_object* v_inst_1388_, lean_object* v_00_u03b1_1389_, lean_object* v_inst_1390_, lean_object* v_s_1391_, lean_object* v_pattern_1392_, lean_object* v_inst_1393_, lean_object* v_replacement_1394_){
_start:
{
lean_object* v___x_1395_; 
v___x_1395_ = l_String_Slice_replace___redArg(v_inst_1388_, v_inst_1390_, v_s_1391_, v_inst_1393_, v_replacement_1394_);
return v___x_1395_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___boxed(lean_object* v_00_u03c1_1396_, lean_object* v_00_u03c3_1397_, lean_object* v_inst_1398_, lean_object* v_inst_1399_, lean_object* v_00_u03b1_1400_, lean_object* v_inst_1401_, lean_object* v_s_1402_, lean_object* v_pattern_1403_, lean_object* v_inst_1404_, lean_object* v_replacement_1405_){
_start:
{
lean_object* v_res_1406_; 
v_res_1406_ = l_String_Slice_replace(v_00_u03c1_1396_, v_00_u03c3_1397_, v_inst_1398_, v_inst_1399_, v_00_u03b1_1400_, v_inst_1401_, v_s_1402_, v_pattern_1403_, v_inst_1404_, v_replacement_1405_);
lean_dec(v_pattern_1403_);
lean_dec(v_inst_1398_);
return v_res_1406_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___redArg(lean_object* v_s_1407_, lean_object* v_pos_1408_, lean_object* v_inst_1409_){
_start:
{
lean_object* v_str_1410_; lean_object* v_startInclusive_1411_; lean_object* v_endExclusive_1412_; lean_object* v_skipPrefix_x3f_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; 
v_str_1410_ = lean_ctor_get(v_s_1407_, 0);
v_startInclusive_1411_ = lean_ctor_get(v_s_1407_, 1);
v_endExclusive_1412_ = lean_ctor_get(v_s_1407_, 2);
v_skipPrefix_x3f_1413_ = lean_ctor_get(v_inst_1409_, 0);
v___x_1414_ = lean_nat_add(v_startInclusive_1411_, v_pos_1408_);
lean_inc(v_endExclusive_1412_);
lean_inc_ref(v_str_1410_);
v___x_1415_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1415_, 0, v_str_1410_);
lean_ctor_set(v___x_1415_, 1, v___x_1414_);
lean_ctor_set(v___x_1415_, 2, v_endExclusive_1412_);
lean_inc_ref(v_skipPrefix_x3f_1413_);
v___x_1416_ = lean_apply_1(v_skipPrefix_x3f_1413_, v___x_1415_);
if (lean_obj_tag(v___x_1416_) == 0)
{
lean_dec_ref(v_inst_1409_);
return v_pos_1408_;
}
else
{
lean_object* v_val_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; uint8_t v___x_1421_; 
v_val_1417_ = lean_ctor_get(v___x_1416_, 0);
lean_inc(v_val_1417_);
lean_dec_ref_known(v___x_1416_, 1);
v___x_1418_ = lean_nat_add(v_pos_1408_, v_val_1417_);
lean_dec(v_val_1417_);
v___x_1419_ = lean_unsigned_to_nat(1u);
v___x_1420_ = lean_nat_add(v_pos_1408_, v___x_1419_);
v___x_1421_ = lean_nat_dec_le(v___x_1420_, v___x_1418_);
lean_dec(v___x_1420_);
if (v___x_1421_ == 0)
{
lean_dec(v___x_1418_);
lean_dec_ref(v_inst_1409_);
return v_pos_1408_;
}
else
{
lean_dec(v_pos_1408_);
v_pos_1408_ = v___x_1418_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___redArg___boxed(lean_object* v_s_1423_, lean_object* v_pos_1424_, lean_object* v_inst_1425_){
_start:
{
lean_object* v_res_1426_; 
v_res_1426_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1423_, v_pos_1424_, v_inst_1425_);
lean_dec_ref(v_s_1423_);
return v_res_1426_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile(lean_object* v_00_u03c1_1427_, lean_object* v_s_1428_, lean_object* v_pos_1429_, lean_object* v_pat_1430_, lean_object* v_inst_1431_){
_start:
{
lean_object* v___x_1432_; 
v___x_1432_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1428_, v_pos_1429_, v_inst_1431_);
return v___x_1432_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___boxed(lean_object* v_00_u03c1_1433_, lean_object* v_s_1434_, lean_object* v_pos_1435_, lean_object* v_pat_1436_, lean_object* v_inst_1437_){
_start:
{
lean_object* v_res_1438_; 
v_res_1438_ = l_String_Slice_Pos_skipWhile(v_00_u03c1_1433_, v_s_1434_, v_pos_1435_, v_pat_1436_, v_inst_1437_);
lean_dec(v_pat_1436_);
lean_dec_ref(v_s_1434_);
return v_res_1438_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefixWhile___redArg(lean_object* v_s_1439_, lean_object* v_inst_1440_){
_start:
{
lean_object* v___x_1441_; lean_object* v___x_1442_; 
v___x_1441_ = lean_unsigned_to_nat(0u);
v___x_1442_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1439_, v___x_1441_, v_inst_1440_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefixWhile___redArg___boxed(lean_object* v_s_1443_, lean_object* v_inst_1444_){
_start:
{
lean_object* v_res_1445_; 
v_res_1445_ = l_String_Slice_skipPrefixWhile___redArg(v_s_1443_, v_inst_1444_);
lean_dec_ref(v_s_1443_);
return v_res_1445_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefixWhile(lean_object* v_00_u03c1_1446_, lean_object* v_s_1447_, lean_object* v_pat_1448_, lean_object* v_inst_1449_){
_start:
{
lean_object* v___x_1450_; lean_object* v___x_1451_; 
v___x_1450_ = lean_unsigned_to_nat(0u);
v___x_1451_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1447_, v___x_1450_, v_inst_1449_);
return v___x_1451_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefixWhile___boxed(lean_object* v_00_u03c1_1452_, lean_object* v_s_1453_, lean_object* v_pat_1454_, lean_object* v_inst_1455_){
_start:
{
lean_object* v_res_1456_; 
v_res_1456_ = l_String_Slice_skipPrefixWhile(v_00_u03c1_1452_, v_s_1453_, v_pat_1454_, v_inst_1455_);
lean_dec(v_pat_1454_);
lean_dec_ref(v_s_1453_);
return v_res_1456_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropWhile___redArg(lean_object* v_s_1457_, lean_object* v_inst_1458_){
_start:
{
lean_object* v_str_1459_; lean_object* v_startInclusive_1460_; lean_object* v_endExclusive_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1465_; uint8_t v_isShared_1466_; uint8_t v_isSharedCheck_1471_; 
v_str_1459_ = lean_ctor_get(v_s_1457_, 0);
lean_inc_ref(v_str_1459_);
v_startInclusive_1460_ = lean_ctor_get(v_s_1457_, 1);
lean_inc(v_startInclusive_1460_);
v_endExclusive_1461_ = lean_ctor_get(v_s_1457_, 2);
lean_inc(v_endExclusive_1461_);
v___x_1462_ = lean_unsigned_to_nat(0u);
v___x_1463_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1457_, v___x_1462_, v_inst_1458_);
v_isSharedCheck_1471_ = !lean_is_exclusive(v_s_1457_);
if (v_isSharedCheck_1471_ == 0)
{
lean_object* v_unused_1472_; lean_object* v_unused_1473_; lean_object* v_unused_1474_; 
v_unused_1472_ = lean_ctor_get(v_s_1457_, 2);
lean_dec(v_unused_1472_);
v_unused_1473_ = lean_ctor_get(v_s_1457_, 1);
lean_dec(v_unused_1473_);
v_unused_1474_ = lean_ctor_get(v_s_1457_, 0);
lean_dec(v_unused_1474_);
v___x_1465_ = v_s_1457_;
v_isShared_1466_ = v_isSharedCheck_1471_;
goto v_resetjp_1464_;
}
else
{
lean_dec(v_s_1457_);
v___x_1465_ = lean_box(0);
v_isShared_1466_ = v_isSharedCheck_1471_;
goto v_resetjp_1464_;
}
v_resetjp_1464_:
{
lean_object* v___x_1467_; lean_object* v___x_1469_; 
v___x_1467_ = lean_nat_add(v_startInclusive_1460_, v___x_1463_);
lean_dec(v___x_1463_);
lean_dec(v_startInclusive_1460_);
if (v_isShared_1466_ == 0)
{
lean_ctor_set(v___x_1465_, 1, v___x_1467_);
v___x_1469_ = v___x_1465_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v_str_1459_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v___x_1467_);
lean_ctor_set(v_reuseFailAlloc_1470_, 2, v_endExclusive_1461_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropWhile(lean_object* v_00_u03c1_1475_, lean_object* v_s_1476_, lean_object* v_pat_1477_, lean_object* v_inst_1478_){
_start:
{
lean_object* v_str_1479_; lean_object* v_startInclusive_1480_; lean_object* v_endExclusive_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1491_; 
v_str_1479_ = lean_ctor_get(v_s_1476_, 0);
lean_inc_ref(v_str_1479_);
v_startInclusive_1480_ = lean_ctor_get(v_s_1476_, 1);
lean_inc(v_startInclusive_1480_);
v_endExclusive_1481_ = lean_ctor_get(v_s_1476_, 2);
lean_inc(v_endExclusive_1481_);
v___x_1482_ = lean_unsigned_to_nat(0u);
v___x_1483_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1476_, v___x_1482_, v_inst_1478_);
v_isSharedCheck_1491_ = !lean_is_exclusive(v_s_1476_);
if (v_isSharedCheck_1491_ == 0)
{
lean_object* v_unused_1492_; lean_object* v_unused_1493_; lean_object* v_unused_1494_; 
v_unused_1492_ = lean_ctor_get(v_s_1476_, 2);
lean_dec(v_unused_1492_);
v_unused_1493_ = lean_ctor_get(v_s_1476_, 1);
lean_dec(v_unused_1493_);
v_unused_1494_ = lean_ctor_get(v_s_1476_, 0);
lean_dec(v_unused_1494_);
v___x_1485_ = v_s_1476_;
v_isShared_1486_ = v_isSharedCheck_1491_;
goto v_resetjp_1484_;
}
else
{
lean_dec(v_s_1476_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1491_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
lean_object* v___x_1487_; lean_object* v___x_1489_; 
v___x_1487_ = lean_nat_add(v_startInclusive_1480_, v___x_1483_);
lean_dec(v___x_1483_);
lean_dec(v_startInclusive_1480_);
if (v_isShared_1486_ == 0)
{
lean_ctor_set(v___x_1485_, 1, v___x_1487_);
v___x_1489_ = v___x_1485_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1490_; 
v_reuseFailAlloc_1490_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1490_, 0, v_str_1479_);
lean_ctor_set(v_reuseFailAlloc_1490_, 1, v___x_1487_);
lean_ctor_set(v_reuseFailAlloc_1490_, 2, v_endExclusive_1481_);
v___x_1489_ = v_reuseFailAlloc_1490_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
return v___x_1489_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropWhile___boxed(lean_object* v_00_u03c1_1495_, lean_object* v_s_1496_, lean_object* v_pat_1497_, lean_object* v_inst_1498_){
_start:
{
lean_object* v_res_1499_; 
v_res_1499_ = l_String_Slice_dropWhile(v_00_u03c1_1495_, v_s_1496_, v_pat_1497_, v_inst_1498_);
lean_dec(v_pat_1497_);
return v_res_1499_;
}
}
static lean_object* _init_l_String_Slice_trimAsciiStart___closed__1(void){
_start:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1501_ = ((lean_object*)(l_String_Slice_trimAsciiStart___closed__0));
v___x_1502_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v___x_1501_);
return v___x_1502_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_trimAsciiStart(lean_object* v_s_1503_){
_start:
{
lean_object* v___x_1504_; lean_object* v_str_1505_; lean_object* v_startInclusive_1506_; lean_object* v_endExclusive_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1517_; 
v___x_1504_ = lean_obj_once(&l_String_Slice_trimAsciiStart___closed__1, &l_String_Slice_trimAsciiStart___closed__1_once, _init_l_String_Slice_trimAsciiStart___closed__1);
v_str_1505_ = lean_ctor_get(v_s_1503_, 0);
lean_inc_ref(v_str_1505_);
v_startInclusive_1506_ = lean_ctor_get(v_s_1503_, 1);
lean_inc(v_startInclusive_1506_);
v_endExclusive_1507_ = lean_ctor_get(v_s_1503_, 2);
lean_inc(v_endExclusive_1507_);
v___x_1508_ = lean_unsigned_to_nat(0u);
v___x_1509_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1503_, v___x_1508_, v___x_1504_);
v_isSharedCheck_1517_ = !lean_is_exclusive(v_s_1503_);
if (v_isSharedCheck_1517_ == 0)
{
lean_object* v_unused_1518_; lean_object* v_unused_1519_; lean_object* v_unused_1520_; 
v_unused_1518_ = lean_ctor_get(v_s_1503_, 2);
lean_dec(v_unused_1518_);
v_unused_1519_ = lean_ctor_get(v_s_1503_, 1);
lean_dec(v_unused_1519_);
v_unused_1520_ = lean_ctor_get(v_s_1503_, 0);
lean_dec(v_unused_1520_);
v___x_1511_ = v_s_1503_;
v_isShared_1512_ = v_isSharedCheck_1517_;
goto v_resetjp_1510_;
}
else
{
lean_dec(v_s_1503_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1517_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v___x_1513_; lean_object* v___x_1515_; 
v___x_1513_ = lean_nat_add(v_startInclusive_1506_, v___x_1509_);
lean_dec(v___x_1509_);
lean_dec(v_startInclusive_1506_);
if (v_isShared_1512_ == 0)
{
lean_ctor_set(v___x_1511_, 1, v___x_1513_);
v___x_1515_ = v___x_1511_;
goto v_reusejp_1514_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v_str_1505_);
lean_ctor_set(v_reuseFailAlloc_1516_, 1, v___x_1513_);
lean_ctor_set(v_reuseFailAlloc_1516_, 2, v_endExclusive_1507_);
v___x_1515_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1514_;
}
v_reusejp_1514_:
{
return v___x_1515_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_takeWhile___redArg(lean_object* v_s_1521_, lean_object* v_inst_1522_){
_start:
{
lean_object* v_str_1523_; lean_object* v_startInclusive_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1528_; uint8_t v_isShared_1529_; uint8_t v_isSharedCheck_1534_; 
v_str_1523_ = lean_ctor_get(v_s_1521_, 0);
lean_inc_ref(v_str_1523_);
v_startInclusive_1524_ = lean_ctor_get(v_s_1521_, 1);
lean_inc(v_startInclusive_1524_);
v___x_1525_ = lean_unsigned_to_nat(0u);
v___x_1526_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1521_, v___x_1525_, v_inst_1522_);
v_isSharedCheck_1534_ = !lean_is_exclusive(v_s_1521_);
if (v_isSharedCheck_1534_ == 0)
{
lean_object* v_unused_1535_; lean_object* v_unused_1536_; lean_object* v_unused_1537_; 
v_unused_1535_ = lean_ctor_get(v_s_1521_, 2);
lean_dec(v_unused_1535_);
v_unused_1536_ = lean_ctor_get(v_s_1521_, 1);
lean_dec(v_unused_1536_);
v_unused_1537_ = lean_ctor_get(v_s_1521_, 0);
lean_dec(v_unused_1537_);
v___x_1528_ = v_s_1521_;
v_isShared_1529_ = v_isSharedCheck_1534_;
goto v_resetjp_1527_;
}
else
{
lean_dec(v_s_1521_);
v___x_1528_ = lean_box(0);
v_isShared_1529_ = v_isSharedCheck_1534_;
goto v_resetjp_1527_;
}
v_resetjp_1527_:
{
lean_object* v___x_1530_; lean_object* v___x_1532_; 
v___x_1530_ = lean_nat_add(v_startInclusive_1524_, v___x_1526_);
lean_dec(v___x_1526_);
if (v_isShared_1529_ == 0)
{
lean_ctor_set(v___x_1528_, 2, v___x_1530_);
v___x_1532_ = v___x_1528_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v_str_1523_);
lean_ctor_set(v_reuseFailAlloc_1533_, 1, v_startInclusive_1524_);
lean_ctor_set(v_reuseFailAlloc_1533_, 2, v___x_1530_);
v___x_1532_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
return v___x_1532_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_takeWhile(lean_object* v_00_u03c1_1538_, lean_object* v_s_1539_, lean_object* v_pat_1540_, lean_object* v_inst_1541_){
_start:
{
lean_object* v_str_1542_; lean_object* v_startInclusive_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1553_; 
v_str_1542_ = lean_ctor_get(v_s_1539_, 0);
lean_inc_ref(v_str_1542_);
v_startInclusive_1543_ = lean_ctor_get(v_s_1539_, 1);
lean_inc(v_startInclusive_1543_);
v___x_1544_ = lean_unsigned_to_nat(0u);
v___x_1545_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1539_, v___x_1544_, v_inst_1541_);
v_isSharedCheck_1553_ = !lean_is_exclusive(v_s_1539_);
if (v_isSharedCheck_1553_ == 0)
{
lean_object* v_unused_1554_; lean_object* v_unused_1555_; lean_object* v_unused_1556_; 
v_unused_1554_ = lean_ctor_get(v_s_1539_, 2);
lean_dec(v_unused_1554_);
v_unused_1555_ = lean_ctor_get(v_s_1539_, 1);
lean_dec(v_unused_1555_);
v_unused_1556_ = lean_ctor_get(v_s_1539_, 0);
lean_dec(v_unused_1556_);
v___x_1547_ = v_s_1539_;
v_isShared_1548_ = v_isSharedCheck_1553_;
goto v_resetjp_1546_;
}
else
{
lean_dec(v_s_1539_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1553_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1549_; lean_object* v___x_1551_; 
v___x_1549_ = lean_nat_add(v_startInclusive_1543_, v___x_1545_);
lean_dec(v___x_1545_);
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 2, v___x_1549_);
v___x_1551_ = v___x_1547_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v_str_1542_);
lean_ctor_set(v_reuseFailAlloc_1552_, 1, v_startInclusive_1543_);
lean_ctor_set(v_reuseFailAlloc_1552_, 2, v___x_1549_);
v___x_1551_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
return v___x_1551_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_takeWhile___boxed(lean_object* v_00_u03c1_1557_, lean_object* v_s_1558_, lean_object* v_pat_1559_, lean_object* v_inst_1560_){
_start:
{
lean_object* v_res_1561_; 
v_res_1561_ = l_String_Slice_takeWhile(v_00_u03c1_1557_, v_s_1558_, v_pat_1559_, v_inst_1560_);
lean_dec(v_pat_1559_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_find_x3f___redArg___lam__1(lean_object* v___x_1562_, lean_object* v_x1_1563_, lean_object* v_x2_1564_, lean_object* v_x3_1565_){
_start:
{
if (lean_obj_tag(v_x1_1563_) == 0)
{
lean_object* v___x_1566_; 
v___x_1566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1566_, 0, v___x_1562_);
return v___x_1566_;
}
else
{
lean_object* v_startPos_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; 
lean_dec(v___x_1562_);
v_startPos_1567_ = lean_ctor_get(v_x1_1563_, 0);
lean_inc(v_startPos_1567_);
v___x_1568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1568_, 0, v_startPos_1567_);
v___x_1569_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1569_, 0, v___x_1568_);
return v___x_1569_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_find_x3f___redArg___lam__1___boxed(lean_object* v___x_1570_, lean_object* v_x1_1571_, lean_object* v_x2_1572_, lean_object* v_x3_1573_){
_start:
{
lean_object* v_res_1574_; 
v_res_1574_ = l_String_Slice_find_x3f___redArg___lam__1(v___x_1570_, v_x1_1571_, v_x2_1572_, v_x3_1573_);
lean_dec(v_x3_1573_);
lean_dec_ref(v_x1_1571_);
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_find_x3f___redArg(lean_object* v_inst_1577_, lean_object* v_s_1578_, lean_object* v_inst_1579_){
_start:
{
lean_object* v___f_1580_; lean_object* v_searcher_1581_; lean_object* v___x_1582_; lean_object* v___f_1583_; lean_object* v___x_1584_; 
v___f_1580_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref(v_s_1578_);
v_searcher_1581_ = lean_apply_1(v_inst_1579_, v_s_1578_);
v___x_1582_ = lean_box(0);
v___f_1583_ = ((lean_object*)(l_String_Slice_find_x3f___redArg___closed__0));
v___x_1584_ = lean_apply_7(v_inst_1577_, v_s_1578_, v___f_1580_, lean_box(0), lean_box(0), v_searcher_1581_, v___x_1582_, v___f_1583_);
return v___x_1584_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_find_x3f(lean_object* v_00_u03c1_1585_, lean_object* v_00_u03c3_1586_, lean_object* v_inst_1587_, lean_object* v_inst_1588_, lean_object* v_s_1589_, lean_object* v_pat_1590_, lean_object* v_inst_1591_){
_start:
{
lean_object* v___f_1592_; lean_object* v_searcher_1593_; lean_object* v___x_1594_; lean_object* v___f_1595_; lean_object* v___x_1596_; 
v___f_1592_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref(v_s_1589_);
v_searcher_1593_ = lean_apply_1(v_inst_1591_, v_s_1589_);
v___x_1594_ = lean_box(0);
v___f_1595_ = ((lean_object*)(l_String_Slice_find_x3f___redArg___closed__0));
v___x_1596_ = lean_apply_7(v_inst_1588_, v_s_1589_, v___f_1592_, lean_box(0), lean_box(0), v_searcher_1593_, v___x_1594_, v___f_1595_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_find_x3f___boxed(lean_object* v_00_u03c1_1597_, lean_object* v_00_u03c3_1598_, lean_object* v_inst_1599_, lean_object* v_inst_1600_, lean_object* v_s_1601_, lean_object* v_pat_1602_, lean_object* v_inst_1603_){
_start:
{
lean_object* v_res_1604_; 
v_res_1604_ = l_String_Slice_find_x3f(v_00_u03c1_1597_, v_00_u03c3_1598_, v_inst_1599_, v_inst_1600_, v_s_1601_, v_pat_1602_, v_inst_1603_);
lean_dec(v_pat_1602_);
lean_dec(v_inst_1599_);
return v_res_1604_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_find___redArg(lean_object* v_inst_1605_, lean_object* v_s_1606_, lean_object* v_inst_1607_){
_start:
{
lean_object* v___f_1608_; lean_object* v_searcher_1609_; lean_object* v___x_1610_; lean_object* v___f_1611_; lean_object* v___x_1612_; 
v___f_1608_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref_n(v_s_1606_, 2);
v_searcher_1609_ = lean_apply_1(v_inst_1607_, v_s_1606_);
v___x_1610_ = lean_box(0);
v___f_1611_ = ((lean_object*)(l_String_Slice_find_x3f___redArg___closed__0));
v___x_1612_ = lean_apply_7(v_inst_1605_, v_s_1606_, v___f_1608_, lean_box(0), lean_box(0), v_searcher_1609_, v___x_1610_, v___f_1611_);
if (lean_obj_tag(v___x_1612_) == 0)
{
lean_object* v_startInclusive_1613_; lean_object* v_endExclusive_1614_; lean_object* v___x_1615_; 
v_startInclusive_1613_ = lean_ctor_get(v_s_1606_, 1);
lean_inc(v_startInclusive_1613_);
v_endExclusive_1614_ = lean_ctor_get(v_s_1606_, 2);
lean_inc(v_endExclusive_1614_);
lean_dec_ref(v_s_1606_);
v___x_1615_ = lean_nat_sub(v_endExclusive_1614_, v_startInclusive_1613_);
lean_dec(v_startInclusive_1613_);
lean_dec(v_endExclusive_1614_);
return v___x_1615_;
}
else
{
lean_object* v_val_1616_; 
lean_dec_ref(v_s_1606_);
v_val_1616_ = lean_ctor_get(v___x_1612_, 0);
lean_inc(v_val_1616_);
lean_dec_ref_known(v___x_1612_, 1);
return v_val_1616_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_find(lean_object* v_00_u03c1_1617_, lean_object* v_00_u03c3_1618_, lean_object* v_inst_1619_, lean_object* v_inst_1620_, lean_object* v_s_1621_, lean_object* v_pat_1622_, lean_object* v_inst_1623_){
_start:
{
lean_object* v___f_1624_; lean_object* v_searcher_1625_; lean_object* v___x_1626_; lean_object* v___f_1627_; lean_object* v___x_1628_; 
v___f_1624_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref_n(v_s_1621_, 2);
v_searcher_1625_ = lean_apply_1(v_inst_1623_, v_s_1621_);
v___x_1626_ = lean_box(0);
v___f_1627_ = ((lean_object*)(l_String_Slice_find_x3f___redArg___closed__0));
v___x_1628_ = lean_apply_7(v_inst_1620_, v_s_1621_, v___f_1624_, lean_box(0), lean_box(0), v_searcher_1625_, v___x_1626_, v___f_1627_);
if (lean_obj_tag(v___x_1628_) == 0)
{
lean_object* v_startInclusive_1629_; lean_object* v_endExclusive_1630_; lean_object* v___x_1631_; 
v_startInclusive_1629_ = lean_ctor_get(v_s_1621_, 1);
lean_inc(v_startInclusive_1629_);
v_endExclusive_1630_ = lean_ctor_get(v_s_1621_, 2);
lean_inc(v_endExclusive_1630_);
lean_dec_ref(v_s_1621_);
v___x_1631_ = lean_nat_sub(v_endExclusive_1630_, v_startInclusive_1629_);
lean_dec(v_startInclusive_1629_);
lean_dec(v_endExclusive_1630_);
return v___x_1631_;
}
else
{
lean_object* v_val_1632_; 
lean_dec_ref(v_s_1621_);
v_val_1632_ = lean_ctor_get(v___x_1628_, 0);
lean_inc(v_val_1632_);
lean_dec_ref_known(v___x_1628_, 1);
return v_val_1632_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_find___boxed(lean_object* v_00_u03c1_1633_, lean_object* v_00_u03c3_1634_, lean_object* v_inst_1635_, lean_object* v_inst_1636_, lean_object* v_s_1637_, lean_object* v_pat_1638_, lean_object* v_inst_1639_){
_start:
{
lean_object* v_res_1640_; 
v_res_1640_ = l_String_Slice_find(v_00_u03c1_1633_, v_00_u03c3_1634_, v_inst_1635_, v_inst_1636_, v_s_1637_, v_pat_1638_, v_inst_1639_);
lean_dec(v_pat_1638_);
lean_dec(v_inst_1635_);
return v_res_1640_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___redArg___lam__1(uint8_t v___x_1644_, lean_object* v_x1_1645_, lean_object* v_x2_1646_, uint8_t v_x3_1647_){
_start:
{
if (lean_obj_tag(v_x1_1645_) == 0)
{
lean_object* v___x_1648_; lean_object* v___x_1649_; 
v___x_1648_ = lean_box(v___x_1644_);
v___x_1649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1648_);
return v___x_1649_;
}
else
{
lean_object* v___x_1650_; 
v___x_1650_ = ((lean_object*)(l_String_Slice_contains___redArg___lam__1___closed__0));
return v___x_1650_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___redArg___lam__1___boxed(lean_object* v___x_1651_, lean_object* v_x1_1652_, lean_object* v_x2_1653_, lean_object* v_x3_1654_){
_start:
{
uint8_t v___x_89__boxed_1655_; uint8_t v_x3_92__boxed_1656_; lean_object* v_res_1657_; 
v___x_89__boxed_1655_ = lean_unbox(v___x_1651_);
v_x3_92__boxed_1656_ = lean_unbox(v_x3_1654_);
v_res_1657_ = l_String_Slice_contains___redArg___lam__1(v___x_89__boxed_1655_, v_x1_1652_, v_x2_1653_, v_x3_92__boxed_1656_);
lean_dec_ref(v_x1_1652_);
return v_res_1657_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___redArg(lean_object* v_inst_1661_, lean_object* v_s_1662_, lean_object* v_inst_1663_){
_start:
{
lean_object* v___f_1664_; lean_object* v_searcher_1665_; uint8_t v___x_1666_; lean_object* v___f_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; uint8_t v___x_1670_; 
v___f_1664_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref(v_s_1662_);
v_searcher_1665_ = lean_apply_1(v_inst_1663_, v_s_1662_);
v___x_1666_ = 0;
v___f_1667_ = ((lean_object*)(l_String_Slice_contains___redArg___closed__0));
v___x_1668_ = lean_box(v___x_1666_);
v___x_1669_ = lean_apply_7(v_inst_1661_, v_s_1662_, v___f_1664_, lean_box(0), lean_box(0), v_searcher_1665_, v___x_1668_, v___f_1667_);
v___x_1670_ = lean_unbox(v___x_1669_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___redArg___boxed(lean_object* v_inst_1671_, lean_object* v_s_1672_, lean_object* v_inst_1673_){
_start:
{
uint8_t v_res_1674_; lean_object* v_r_1675_; 
v_res_1674_ = l_String_Slice_contains___redArg(v_inst_1671_, v_s_1672_, v_inst_1673_);
v_r_1675_ = lean_box(v_res_1674_);
return v_r_1675_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains(lean_object* v_00_u03c1_1676_, lean_object* v_00_u03c3_1677_, lean_object* v_inst_1678_, lean_object* v_inst_1679_, lean_object* v_s_1680_, lean_object* v_pat_1681_, lean_object* v_inst_1682_){
_start:
{
uint8_t v___x_1683_; 
v___x_1683_ = l_String_Slice_contains___redArg(v_inst_1679_, v_s_1680_, v_inst_1682_);
return v___x_1683_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___boxed(lean_object* v_00_u03c1_1684_, lean_object* v_00_u03c3_1685_, lean_object* v_inst_1686_, lean_object* v_inst_1687_, lean_object* v_s_1688_, lean_object* v_pat_1689_, lean_object* v_inst_1690_){
_start:
{
uint8_t v_res_1691_; lean_object* v_r_1692_; 
v_res_1691_ = l_String_Slice_contains(v_00_u03c1_1684_, v_00_u03c3_1685_, v_inst_1686_, v_inst_1687_, v_s_1688_, v_pat_1689_, v_inst_1690_);
lean_dec(v_pat_1689_);
lean_dec(v_inst_1686_);
v_r_1692_ = lean_box(v_res_1691_);
return v_r_1692_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_any___redArg(lean_object* v_inst_1693_, lean_object* v_s_1694_, lean_object* v_inst_1695_){
_start:
{
uint8_t v___x_1696_; 
v___x_1696_ = l_String_Slice_contains___redArg(v_inst_1693_, v_s_1694_, v_inst_1695_);
return v___x_1696_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_any___redArg___boxed(lean_object* v_inst_1697_, lean_object* v_s_1698_, lean_object* v_inst_1699_){
_start:
{
uint8_t v_res_1700_; lean_object* v_r_1701_; 
v_res_1700_ = l_String_Slice_any___redArg(v_inst_1697_, v_s_1698_, v_inst_1699_);
v_r_1701_ = lean_box(v_res_1700_);
return v_r_1701_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_any(lean_object* v_00_u03c1_1702_, lean_object* v_00_u03c3_1703_, lean_object* v_inst_1704_, lean_object* v_inst_1705_, lean_object* v_s_1706_, lean_object* v_pat_1707_, lean_object* v_inst_1708_){
_start:
{
uint8_t v___x_1709_; 
v___x_1709_ = l_String_Slice_contains___redArg(v_inst_1705_, v_s_1706_, v_inst_1708_);
return v___x_1709_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_any___boxed(lean_object* v_00_u03c1_1710_, lean_object* v_00_u03c3_1711_, lean_object* v_inst_1712_, lean_object* v_inst_1713_, lean_object* v_s_1714_, lean_object* v_pat_1715_, lean_object* v_inst_1716_){
_start:
{
uint8_t v_res_1717_; lean_object* v_r_1718_; 
v_res_1717_ = l_String_Slice_any(v_00_u03c1_1710_, v_00_u03c3_1711_, v_inst_1712_, v_inst_1713_, v_s_1714_, v_pat_1715_, v_inst_1716_);
lean_dec(v_pat_1715_);
lean_dec(v_inst_1712_);
v_r_1718_ = lean_box(v_res_1717_);
return v_r_1718_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_all___redArg(lean_object* v_s_1719_, lean_object* v_inst_1720_){
_start:
{
lean_object* v_startInclusive_1721_; lean_object* v_endExclusive_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; uint8_t v_decide_1726_; 
v_startInclusive_1721_ = lean_ctor_get(v_s_1719_, 1);
v_endExclusive_1722_ = lean_ctor_get(v_s_1719_, 2);
v___x_1723_ = lean_unsigned_to_nat(0u);
v___x_1724_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1719_, v___x_1723_, v_inst_1720_);
v___x_1725_ = lean_nat_sub(v_endExclusive_1722_, v_startInclusive_1721_);
v_decide_1726_ = lean_nat_dec_eq(v___x_1724_, v___x_1725_);
lean_dec(v___x_1725_);
lean_dec(v___x_1724_);
return v_decide_1726_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_all___redArg___boxed(lean_object* v_s_1727_, lean_object* v_inst_1728_){
_start:
{
uint8_t v_res_1729_; lean_object* v_r_1730_; 
v_res_1729_ = l_String_Slice_all___redArg(v_s_1727_, v_inst_1728_);
lean_dec_ref(v_s_1727_);
v_r_1730_ = lean_box(v_res_1729_);
return v_r_1730_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_all(lean_object* v_00_u03c1_1731_, lean_object* v_s_1732_, lean_object* v_pat_1733_, lean_object* v_inst_1734_){
_start:
{
lean_object* v_startInclusive_1735_; lean_object* v_endExclusive_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; uint8_t v_decide_1740_; 
v_startInclusive_1735_ = lean_ctor_get(v_s_1732_, 1);
v_endExclusive_1736_ = lean_ctor_get(v_s_1732_, 2);
v___x_1737_ = lean_unsigned_to_nat(0u);
v___x_1738_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1732_, v___x_1737_, v_inst_1734_);
v___x_1739_ = lean_nat_sub(v_endExclusive_1736_, v_startInclusive_1735_);
v_decide_1740_ = lean_nat_dec_eq(v___x_1738_, v___x_1739_);
lean_dec(v___x_1739_);
lean_dec(v___x_1738_);
return v_decide_1740_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_all___boxed(lean_object* v_00_u03c1_1741_, lean_object* v_s_1742_, lean_object* v_pat_1743_, lean_object* v_inst_1744_){
_start:
{
uint8_t v_res_1745_; lean_object* v_r_1746_; 
v_res_1745_ = l_String_Slice_all(v_00_u03c1_1741_, v_s_1742_, v_pat_1743_, v_inst_1744_);
lean_dec(v_pat_1743_);
lean_dec_ref(v_s_1742_);
v_r_1746_ = lean_box(v_res_1745_);
return v_r_1746_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_endsWith___redArg(lean_object* v_s_1747_, lean_object* v_inst_1748_){
_start:
{
lean_object* v_endsWith_1749_; lean_object* v___x_1750_; uint8_t v___x_1751_; 
v_endsWith_1749_ = lean_ctor_get(v_inst_1748_, 2);
lean_inc_ref(v_endsWith_1749_);
lean_dec_ref(v_inst_1748_);
v___x_1750_ = lean_apply_1(v_endsWith_1749_, v_s_1747_);
v___x_1751_ = lean_unbox(v___x_1750_);
return v___x_1751_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_endsWith___redArg___boxed(lean_object* v_s_1752_, lean_object* v_inst_1753_){
_start:
{
uint8_t v_res_1754_; lean_object* v_r_1755_; 
v_res_1754_ = l_String_Slice_endsWith___redArg(v_s_1752_, v_inst_1753_);
v_r_1755_ = lean_box(v_res_1754_);
return v_r_1755_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_endsWith(lean_object* v_00_u03c1_1756_, lean_object* v_s_1757_, lean_object* v_pat_1758_, lean_object* v_inst_1759_){
_start:
{
lean_object* v_endsWith_1760_; lean_object* v___x_1761_; uint8_t v___x_1762_; 
v_endsWith_1760_ = lean_ctor_get(v_inst_1759_, 2);
lean_inc_ref(v_endsWith_1760_);
lean_dec_ref(v_inst_1759_);
v___x_1761_ = lean_apply_1(v_endsWith_1760_, v_s_1757_);
v___x_1762_ = lean_unbox(v___x_1761_);
return v___x_1762_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_endsWith___boxed(lean_object* v_00_u03c1_1763_, lean_object* v_s_1764_, lean_object* v_pat_1765_, lean_object* v_inst_1766_){
_start:
{
uint8_t v_res_1767_; lean_object* v_r_1768_; 
v_res_1767_ = l_String_Slice_endsWith(v_00_u03c1_1763_, v_s_1764_, v_pat_1765_, v_inst_1766_);
lean_dec(v_pat_1765_);
v_r_1768_ = lean_box(v_res_1767_);
return v_r_1768_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorIdx___impl___redArg(lean_object* v_x_1769_){
_start:
{
lean_object* v___x_1770_; 
v___x_1770_ = lean_obj_tag_nat(v_x_1769_);
return v___x_1770_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorIdx___impl___redArg___boxed(lean_object* v_x_1771_){
_start:
{
lean_object* v_res_1772_; 
v_res_1772_ = l_String_Slice_RevSplitIterator_ctorIdx___impl___redArg(v_x_1771_);
lean_dec(v_x_1771_);
return v_res_1772_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorIdx___impl(lean_object* v_00_u03c3_1773_, lean_object* v_00_u03c1_1774_, lean_object* v_pat_1775_, lean_object* v_s_1776_, lean_object* v_inst_1777_, lean_object* v_x_1778_){
_start:
{
lean_object* v___x_1779_; 
v___x_1779_ = lean_obj_tag_nat(v_x_1778_);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorIdx___impl___boxed(lean_object* v_00_u03c3_1780_, lean_object* v_00_u03c1_1781_, lean_object* v_pat_1782_, lean_object* v_s_1783_, lean_object* v_inst_1784_, lean_object* v_x_1785_){
_start:
{
lean_object* v_res_1786_; 
v_res_1786_ = l_String_Slice_RevSplitIterator_ctorIdx___impl(v_00_u03c3_1780_, v_00_u03c1_1781_, v_pat_1782_, v_s_1783_, v_inst_1784_, v_x_1785_);
lean_dec(v_x_1785_);
lean_dec(v_inst_1784_);
lean_dec_ref(v_s_1783_);
lean_dec(v_pat_1782_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorElim___redArg(lean_object* v_t_1787_, lean_object* v_k_1788_){
_start:
{
if (lean_obj_tag(v_t_1787_) == 0)
{
lean_object* v_currPos_1789_; lean_object* v_searcher_1790_; lean_object* v___x_1791_; 
v_currPos_1789_ = lean_ctor_get(v_t_1787_, 0);
lean_inc(v_currPos_1789_);
v_searcher_1790_ = lean_ctor_get(v_t_1787_, 1);
lean_inc(v_searcher_1790_);
lean_dec_ref_known(v_t_1787_, 2);
v___x_1791_ = lean_apply_2(v_k_1788_, v_currPos_1789_, v_searcher_1790_);
return v___x_1791_;
}
else
{
return v_k_1788_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorElim(lean_object* v_00_u03c3_1792_, lean_object* v_00_u03c1_1793_, lean_object* v_pat_1794_, lean_object* v_s_1795_, lean_object* v_inst_1796_, lean_object* v_motive_1797_, lean_object* v_ctorIdx_1798_, lean_object* v_t_1799_, lean_object* v_h_1800_, lean_object* v_k_1801_){
_start:
{
lean_object* v___x_1802_; 
v___x_1802_ = l_String_Slice_RevSplitIterator_ctorElim___redArg(v_t_1799_, v_k_1801_);
return v___x_1802_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorElim___boxed(lean_object* v_00_u03c3_1803_, lean_object* v_00_u03c1_1804_, lean_object* v_pat_1805_, lean_object* v_s_1806_, lean_object* v_inst_1807_, lean_object* v_motive_1808_, lean_object* v_ctorIdx_1809_, lean_object* v_t_1810_, lean_object* v_h_1811_, lean_object* v_k_1812_){
_start:
{
lean_object* v_res_1813_; 
v_res_1813_ = l_String_Slice_RevSplitIterator_ctorElim(v_00_u03c3_1803_, v_00_u03c1_1804_, v_pat_1805_, v_s_1806_, v_inst_1807_, v_motive_1808_, v_ctorIdx_1809_, v_t_1810_, v_h_1811_, v_k_1812_);
lean_dec(v_ctorIdx_1809_);
lean_dec(v_inst_1807_);
lean_dec_ref(v_s_1806_);
lean_dec(v_pat_1805_);
return v_res_1813_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_operating_elim___redArg(lean_object* v_t_1814_, lean_object* v_operating_1815_){
_start:
{
lean_object* v___x_1816_; 
v___x_1816_ = l_String_Slice_RevSplitIterator_ctorElim___redArg(v_t_1814_, v_operating_1815_);
return v___x_1816_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_operating_elim(lean_object* v_00_u03c3_1817_, lean_object* v_00_u03c1_1818_, lean_object* v_pat_1819_, lean_object* v_s_1820_, lean_object* v_inst_1821_, lean_object* v_motive_1822_, lean_object* v_t_1823_, lean_object* v_h_1824_, lean_object* v_operating_1825_){
_start:
{
lean_object* v___x_1826_; 
v___x_1826_ = l_String_Slice_RevSplitIterator_ctorElim___redArg(v_t_1823_, v_operating_1825_);
return v___x_1826_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_operating_elim___boxed(lean_object* v_00_u03c3_1827_, lean_object* v_00_u03c1_1828_, lean_object* v_pat_1829_, lean_object* v_s_1830_, lean_object* v_inst_1831_, lean_object* v_motive_1832_, lean_object* v_t_1833_, lean_object* v_h_1834_, lean_object* v_operating_1835_){
_start:
{
lean_object* v_res_1836_; 
v_res_1836_ = l_String_Slice_RevSplitIterator_operating_elim(v_00_u03c3_1827_, v_00_u03c1_1828_, v_pat_1829_, v_s_1830_, v_inst_1831_, v_motive_1832_, v_t_1833_, v_h_1834_, v_operating_1835_);
lean_dec(v_inst_1831_);
lean_dec_ref(v_s_1830_);
lean_dec(v_pat_1829_);
return v_res_1836_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_atEnd_elim___redArg(lean_object* v_t_1837_, lean_object* v_atEnd_1838_){
_start:
{
lean_object* v___x_1839_; 
v___x_1839_ = l_String_Slice_RevSplitIterator_ctorElim___redArg(v_t_1837_, v_atEnd_1838_);
return v___x_1839_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_atEnd_elim(lean_object* v_00_u03c3_1840_, lean_object* v_00_u03c1_1841_, lean_object* v_pat_1842_, lean_object* v_s_1843_, lean_object* v_inst_1844_, lean_object* v_motive_1845_, lean_object* v_t_1846_, lean_object* v_h_1847_, lean_object* v_atEnd_1848_){
_start:
{
lean_object* v___x_1849_; 
v___x_1849_ = l_String_Slice_RevSplitIterator_ctorElim___redArg(v_t_1846_, v_atEnd_1848_);
return v___x_1849_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_atEnd_elim___boxed(lean_object* v_00_u03c3_1850_, lean_object* v_00_u03c1_1851_, lean_object* v_pat_1852_, lean_object* v_s_1853_, lean_object* v_inst_1854_, lean_object* v_motive_1855_, lean_object* v_t_1856_, lean_object* v_h_1857_, lean_object* v_atEnd_1858_){
_start:
{
lean_object* v_res_1859_; 
v_res_1859_ = l_String_Slice_RevSplitIterator_atEnd_elim(v_00_u03c3_1850_, v_00_u03c1_1851_, v_pat_1852_, v_s_1853_, v_inst_1854_, v_motive_1855_, v_t_1856_, v_h_1857_, v_atEnd_1858_);
lean_dec(v_inst_1854_);
lean_dec_ref(v_s_1853_);
lean_dec(v_pat_1852_);
return v_res_1859_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator_default___redArg(){
_start:
{
lean_object* v___x_1861_; 
v___x_1861_ = lean_box(1);
return v___x_1861_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator_default___redArg___boxed(lean_object* v___dummy_1862_){
_start:
{
lean_object* v_res_1863_; 
v_res_1863_ = l_String_Slice_instInhabitedRevSplitIterator_default___redArg();
return v_res_1863_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator_default(lean_object* v_00_u03c3_1864_, lean_object* v_00_u03c1_1865_, lean_object* v_pat_1866_, lean_object* v_s_1867_, lean_object* v_inst_1868_){
_start:
{
lean_object* v___x_1869_; 
v___x_1869_ = lean_box(1);
return v___x_1869_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator_default___boxed(lean_object* v_00_u03c3_1870_, lean_object* v_00_u03c1_1871_, lean_object* v_pat_1872_, lean_object* v_s_1873_, lean_object* v_inst_1874_){
_start:
{
lean_object* v_res_1875_; 
v_res_1875_ = l_String_Slice_instInhabitedRevSplitIterator_default(v_00_u03c3_1870_, v_00_u03c1_1871_, v_pat_1872_, v_s_1873_, v_inst_1874_);
lean_dec(v_inst_1874_);
lean_dec_ref(v_s_1873_);
lean_dec(v_pat_1872_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator___redArg(){
_start:
{
lean_object* v___x_1877_; 
v___x_1877_ = lean_box(1);
return v___x_1877_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator___redArg___boxed(lean_object* v___dummy_1878_){
_start:
{
lean_object* v_res_1879_; 
v_res_1879_ = l_String_Slice_instInhabitedRevSplitIterator___redArg();
return v_res_1879_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator(lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_){
_start:
{
lean_object* v___x_1885_; 
v___x_1885_ = lean_box(1);
return v___x_1885_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator___boxed(lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_){
_start:
{
lean_object* v_res_1891_; 
v_res_1891_ = l_String_Slice_instInhabitedRevSplitIterator(v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_);
lean_dec(v_a_1890_);
lean_dec_ref(v_a_1889_);
lean_dec(v_a_1888_);
return v_res_1891_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorOfPure___redArg___lam__0(lean_object* v_inst_1892_, lean_object* v_s_1893_, lean_object* v_inst_1894_, lean_object* v_x_1895_){
_start:
{
if (lean_obj_tag(v_x_1895_) == 0)
{
lean_object* v_currPos_1896_; lean_object* v_searcher_1897_; lean_object* v___x_1899_; uint8_t v_isShared_1900_; uint8_t v_isSharedCheck_1955_; 
v_currPos_1896_ = lean_ctor_get(v_x_1895_, 0);
v_searcher_1897_ = lean_ctor_get(v_x_1895_, 1);
v_isSharedCheck_1955_ = !lean_is_exclusive(v_x_1895_);
if (v_isSharedCheck_1955_ == 0)
{
v___x_1899_ = v_x_1895_;
v_isShared_1900_ = v_isSharedCheck_1955_;
goto v_resetjp_1898_;
}
else
{
lean_inc(v_searcher_1897_);
lean_inc(v_currPos_1896_);
lean_dec(v_x_1895_);
v___x_1899_ = lean_box(0);
v_isShared_1900_ = v_isSharedCheck_1955_;
goto v_resetjp_1898_;
}
v_resetjp_1898_:
{
lean_object* v___x_1901_; 
lean_inc_ref(v_s_1893_);
v___x_1901_ = lean_apply_2(v_inst_1892_, v_s_1893_, v_searcher_1897_);
switch(lean_obj_tag(v___x_1901_))
{
case 0:
{
lean_object* v_out_1902_; 
v_out_1902_ = lean_ctor_get(v___x_1901_, 1);
lean_inc(v_out_1902_);
if (lean_obj_tag(v_out_1902_) == 0)
{
lean_object* v_it_1903_; lean_object* v___x_1905_; 
lean_dec_ref_known(v_out_1902_, 2);
lean_dec_ref(v_s_1893_);
v_it_1903_ = lean_ctor_get(v___x_1901_, 0);
lean_inc(v_it_1903_);
lean_dec_ref_known(v___x_1901_, 2);
if (v_isShared_1900_ == 0)
{
lean_ctor_set(v___x_1899_, 1, v_it_1903_);
v___x_1905_ = v___x_1899_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v_currPos_1896_);
lean_ctor_set(v_reuseFailAlloc_1908_, 1, v_it_1903_);
v___x_1905_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1905_);
v___x_1907_ = lean_apply_2(v_inst_1894_, lean_box(0), v___x_1906_);
return v___x_1907_;
}
}
else
{
lean_object* v_it_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1923_; 
v_it_1909_ = lean_ctor_get(v___x_1901_, 0);
v_isSharedCheck_1923_ = !lean_is_exclusive(v___x_1901_);
if (v_isSharedCheck_1923_ == 0)
{
lean_object* v_unused_1924_; 
v_unused_1924_ = lean_ctor_get(v___x_1901_, 1);
lean_dec(v_unused_1924_);
v___x_1911_ = v___x_1901_;
v_isShared_1912_ = v_isSharedCheck_1923_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_it_1909_);
lean_dec(v___x_1901_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1923_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v_startPos_1913_; lean_object* v_endPos_1914_; lean_object* v_slice_1915_; lean_object* v_nextIt_1917_; 
v_startPos_1913_ = lean_ctor_get(v_out_1902_, 0);
lean_inc(v_startPos_1913_);
v_endPos_1914_ = lean_ctor_get(v_out_1902_, 1);
lean_inc(v_endPos_1914_);
lean_dec_ref_known(v_out_1902_, 2);
v_slice_1915_ = l_String_Slice_slice_x21(v_s_1893_, v_endPos_1914_, v_currPos_1896_);
lean_dec(v_currPos_1896_);
lean_dec(v_endPos_1914_);
if (v_isShared_1900_ == 0)
{
lean_ctor_set(v___x_1899_, 1, v_it_1909_);
lean_ctor_set(v___x_1899_, 0, v_startPos_1913_);
v_nextIt_1917_ = v___x_1899_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_startPos_1913_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v_it_1909_);
v_nextIt_1917_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
lean_object* v___x_1919_; 
if (v_isShared_1912_ == 0)
{
lean_ctor_set(v___x_1911_, 1, v_slice_1915_);
lean_ctor_set(v___x_1911_, 0, v_nextIt_1917_);
v___x_1919_ = v___x_1911_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v_nextIt_1917_);
lean_ctor_set(v_reuseFailAlloc_1921_, 1, v_slice_1915_);
v___x_1919_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
lean_object* v___x_1920_; 
v___x_1920_ = lean_apply_2(v_inst_1894_, lean_box(0), v___x_1919_);
return v___x_1920_;
}
}
}
}
}
case 1:
{
lean_object* v_it_1925_; lean_object* v___x_1927_; uint8_t v_isShared_1928_; uint8_t v_isSharedCheck_1936_; 
lean_dec_ref(v_s_1893_);
v_it_1925_ = lean_ctor_get(v___x_1901_, 0);
v_isSharedCheck_1936_ = !lean_is_exclusive(v___x_1901_);
if (v_isSharedCheck_1936_ == 0)
{
v___x_1927_ = v___x_1901_;
v_isShared_1928_ = v_isSharedCheck_1936_;
goto v_resetjp_1926_;
}
else
{
lean_inc(v_it_1925_);
lean_dec(v___x_1901_);
v___x_1927_ = lean_box(0);
v_isShared_1928_ = v_isSharedCheck_1936_;
goto v_resetjp_1926_;
}
v_resetjp_1926_:
{
lean_object* v___x_1930_; 
if (v_isShared_1900_ == 0)
{
lean_ctor_set(v___x_1899_, 1, v_it_1925_);
v___x_1930_ = v___x_1899_;
goto v_reusejp_1929_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v_currPos_1896_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v_it_1925_);
v___x_1930_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1929_;
}
v_reusejp_1929_:
{
lean_object* v___x_1932_; 
if (v_isShared_1928_ == 0)
{
lean_ctor_set(v___x_1927_, 0, v___x_1930_);
v___x_1932_ = v___x_1927_;
goto v_reusejp_1931_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v___x_1930_);
v___x_1932_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1931_;
}
v_reusejp_1931_:
{
lean_object* v___x_1933_; 
v___x_1933_ = lean_apply_2(v_inst_1894_, lean_box(0), v___x_1932_);
return v___x_1933_;
}
}
}
}
default: 
{
lean_object* v___x_1937_; uint8_t v_decide_1938_; 
lean_del_object(v___x_1899_);
v___x_1937_ = lean_unsigned_to_nat(0u);
v_decide_1938_ = lean_nat_dec_eq(v_currPos_1896_, v___x_1937_);
if (v_decide_1938_ == 0)
{
lean_object* v_str_1939_; lean_object* v_startInclusive_1940_; lean_object* v___x_1942_; uint8_t v_isShared_1943_; uint8_t v_isSharedCheck_1951_; 
v_str_1939_ = lean_ctor_get(v_s_1893_, 0);
v_startInclusive_1940_ = lean_ctor_get(v_s_1893_, 1);
v_isSharedCheck_1951_ = !lean_is_exclusive(v_s_1893_);
if (v_isSharedCheck_1951_ == 0)
{
lean_object* v_unused_1952_; 
v_unused_1952_ = lean_ctor_get(v_s_1893_, 2);
lean_dec(v_unused_1952_);
v___x_1942_ = v_s_1893_;
v_isShared_1943_ = v_isSharedCheck_1951_;
goto v_resetjp_1941_;
}
else
{
lean_inc(v_startInclusive_1940_);
lean_inc(v_str_1939_);
lean_dec(v_s_1893_);
v___x_1942_ = lean_box(0);
v_isShared_1943_ = v_isSharedCheck_1951_;
goto v_resetjp_1941_;
}
v_resetjp_1941_:
{
lean_object* v___x_1944_; lean_object* v_slice_1946_; 
v___x_1944_ = lean_nat_add(v_startInclusive_1940_, v_currPos_1896_);
lean_dec(v_currPos_1896_);
if (v_isShared_1943_ == 0)
{
lean_ctor_set(v___x_1942_, 2, v___x_1944_);
v_slice_1946_ = v___x_1942_;
goto v_reusejp_1945_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v_str_1939_);
lean_ctor_set(v_reuseFailAlloc_1950_, 1, v_startInclusive_1940_);
lean_ctor_set(v_reuseFailAlloc_1950_, 2, v___x_1944_);
v_slice_1946_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1945_;
}
v_reusejp_1945_:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; 
v___x_1947_ = lean_box(1);
v___x_1948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1948_, 0, v___x_1947_);
lean_ctor_set(v___x_1948_, 1, v_slice_1946_);
v___x_1949_ = lean_apply_2(v_inst_1894_, lean_box(0), v___x_1948_);
return v___x_1949_;
}
}
}
else
{
lean_object* v___x_1953_; lean_object* v___x_1954_; 
lean_dec(v_currPos_1896_);
lean_dec_ref(v_s_1893_);
v___x_1953_ = lean_box(2);
v___x_1954_ = lean_apply_2(v_inst_1894_, lean_box(0), v___x_1953_);
return v___x_1954_;
}
}
}
}
}
else
{
lean_object* v___x_1956_; lean_object* v___x_1957_; 
lean_dec_ref(v_s_1893_);
lean_dec(v_inst_1892_);
v___x_1956_ = lean_box(2);
v___x_1957_ = lean_apply_2(v_inst_1894_, lean_box(0), v___x_1956_);
return v___x_1957_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorOfPure___redArg(lean_object* v_inst_1958_, lean_object* v_s_1959_, lean_object* v_inst_1960_){
_start:
{
lean_object* v___f_1961_; 
v___f_1961_ = lean_alloc_closure((void*)(l_String_Slice_RevSplitIterator_instIteratorOfPure___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1961_, 0, v_inst_1958_);
lean_closure_set(v___f_1961_, 1, v_s_1959_);
lean_closure_set(v___f_1961_, 2, v_inst_1960_);
return v___f_1961_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorOfPure(lean_object* v_00_u03c1_1962_, lean_object* v_00_u03c1_1963_, lean_object* v_00_u03c3_1964_, lean_object* v_inst_1965_, lean_object* v_inst_1966_, lean_object* v_m_1967_, lean_object* v_s_1968_, lean_object* v_inst_1969_){
_start:
{
lean_object* v___f_1970_; 
v___f_1970_ = lean_alloc_closure((void*)(l_String_Slice_RevSplitIterator_instIteratorOfPure___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1970_, 0, v_inst_1965_);
lean_closure_set(v___f_1970_, 1, v_s_1968_);
lean_closure_set(v___f_1970_, 2, v_inst_1969_);
return v___f_1970_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorOfPure___boxed(lean_object* v_00_u03c1_1971_, lean_object* v_00_u03c1_1972_, lean_object* v_00_u03c3_1973_, lean_object* v_inst_1974_, lean_object* v_inst_1975_, lean_object* v_m_1976_, lean_object* v_s_1977_, lean_object* v_inst_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l_String_Slice_RevSplitIterator_instIteratorOfPure(v_00_u03c1_1971_, v_00_u03c1_1972_, v_00_u03c3_1973_, v_inst_1974_, v_inst_1975_, v_m_1976_, v_s_1977_, v_inst_1978_);
lean_dec(v_inst_1975_);
lean_dec(v_00_u03c1_1972_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___redArg(lean_object* v_x_1980_){
_start:
{
if (lean_obj_tag(v_x_1980_) == 0)
{
lean_object* v_searcher_1981_; lean_object* v___x_1982_; 
v_searcher_1981_ = lean_ctor_get(v_x_1980_, 1);
lean_inc(v_searcher_1981_);
v___x_1982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1982_, 0, v_searcher_1981_);
return v___x_1982_;
}
else
{
lean_object* v___x_1983_; 
v___x_1983_ = lean_box(0);
return v___x_1983_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___redArg___boxed(lean_object* v_x_1984_){
_start:
{
lean_object* v_res_1985_; 
v_res_1985_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___redArg(v_x_1984_);
lean_dec(v_x_1984_);
return v_res_1985_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption(lean_object* v_00_u03c1_1986_, lean_object* v_00_u03c1_1987_, lean_object* v_00_u03c3_1988_, lean_object* v_inst_1989_, lean_object* v_s_1990_, lean_object* v_x_1991_){
_start:
{
lean_object* v___x_1992_; 
v___x_1992_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___redArg(v_x_1991_);
return v___x_1992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___boxed(lean_object* v_00_u03c1_1993_, lean_object* v_00_u03c1_1994_, lean_object* v_00_u03c3_1995_, lean_object* v_inst_1996_, lean_object* v_s_1997_, lean_object* v_x_1998_){
_start:
{
lean_object* v_res_1999_; 
v_res_1999_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption(v_00_u03c1_1993_, v_00_u03c1_1994_, v_00_u03c3_1995_, v_inst_1996_, v_s_1997_, v_x_1998_);
lean_dec(v_x_1998_);
lean_dec_ref(v_s_1997_);
lean_dec(v_inst_1996_);
lean_dec(v_00_u03c1_1994_);
return v_res_1999_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__3_splitter___redArg(lean_object* v_x_2000_, lean_object* v_h__1_2001_, lean_object* v_h__2_2002_){
_start:
{
if (lean_obj_tag(v_x_2000_) == 0)
{
lean_object* v_currPos_2003_; lean_object* v_searcher_2004_; lean_object* v___x_2005_; 
lean_dec(v_h__2_2002_);
v_currPos_2003_ = lean_ctor_get(v_x_2000_, 0);
lean_inc(v_currPos_2003_);
v_searcher_2004_ = lean_ctor_get(v_x_2000_, 1);
lean_inc(v_searcher_2004_);
lean_dec_ref_known(v_x_2000_, 2);
v___x_2005_ = lean_apply_2(v_h__1_2001_, v_currPos_2003_, v_searcher_2004_);
return v___x_2005_;
}
else
{
lean_object* v___x_2006_; lean_object* v___x_2007_; 
lean_dec(v_h__1_2001_);
v___x_2006_ = lean_box(0);
v___x_2007_ = lean_apply_1(v_h__2_2002_, v___x_2006_);
return v___x_2007_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__3_splitter(lean_object* v_00_u03c1_2008_, lean_object* v_00_u03c1_2009_, lean_object* v_00_u03c3_2010_, lean_object* v_inst_2011_, lean_object* v_m_2012_, lean_object* v_s_2013_, lean_object* v_motive_2014_, lean_object* v_x_2015_, lean_object* v_h__1_2016_, lean_object* v_h__2_2017_){
_start:
{
if (lean_obj_tag(v_x_2015_) == 0)
{
lean_object* v_currPos_2018_; lean_object* v_searcher_2019_; lean_object* v___x_2020_; 
lean_dec(v_h__2_2017_);
v_currPos_2018_ = lean_ctor_get(v_x_2015_, 0);
lean_inc(v_currPos_2018_);
v_searcher_2019_ = lean_ctor_get(v_x_2015_, 1);
lean_inc(v_searcher_2019_);
lean_dec_ref_known(v_x_2015_, 2);
v___x_2020_ = lean_apply_2(v_h__1_2016_, v_currPos_2018_, v_searcher_2019_);
return v___x_2020_;
}
else
{
lean_object* v___x_2021_; lean_object* v___x_2022_; 
lean_dec(v_h__1_2016_);
v___x_2021_ = lean_box(0);
v___x_2022_ = lean_apply_1(v_h__2_2017_, v___x_2021_);
return v___x_2022_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__3_splitter___boxed(lean_object* v_00_u03c1_2023_, lean_object* v_00_u03c1_2024_, lean_object* v_00_u03c3_2025_, lean_object* v_inst_2026_, lean_object* v_m_2027_, lean_object* v_s_2028_, lean_object* v_motive_2029_, lean_object* v_x_2030_, lean_object* v_h__1_2031_, lean_object* v_h__2_2032_){
_start:
{
lean_object* v_res_2033_; 
v_res_2033_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__3_splitter(v_00_u03c1_2023_, v_00_u03c1_2024_, v_00_u03c3_2025_, v_inst_2026_, v_m_2027_, v_s_2028_, v_motive_2029_, v_x_2030_, v_h__1_2031_, v_h__2_2032_);
lean_dec_ref(v_s_2028_);
lean_dec(v_inst_2026_);
lean_dec(v_00_u03c1_2024_);
return v_res_2033_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__1_splitter___redArg(lean_object* v_x_2034_, lean_object* v_x_2035_, lean_object* v_h__1_2036_, lean_object* v_h__2_2037_, lean_object* v_h__3_2038_, lean_object* v_h__4_2039_, lean_object* v_h__5_2040_, lean_object* v_h__6_2041_, lean_object* v_h__7_2042_, lean_object* v_h__8_2043_){
_start:
{
if (lean_obj_tag(v_x_2034_) == 0)
{
lean_dec(v_h__8_2043_);
lean_dec(v_h__7_2042_);
lean_dec(v_h__6_2041_);
switch(lean_obj_tag(v_x_2035_))
{
case 0:
{
lean_object* v_it_2044_; 
lean_dec(v_h__5_2040_);
lean_dec(v_h__4_2039_);
lean_dec(v_h__3_2038_);
v_it_2044_ = lean_ctor_get(v_x_2035_, 0);
if (lean_obj_tag(v_it_2044_) == 0)
{
lean_object* v_currPos_2045_; lean_object* v_searcher_2046_; lean_object* v_out_2047_; lean_object* v_currPos_2048_; lean_object* v_searcher_2049_; lean_object* v___x_2050_; 
lean_inc_ref(v_it_2044_);
lean_dec(v_h__2_2037_);
v_currPos_2045_ = lean_ctor_get(v_x_2034_, 0);
lean_inc(v_currPos_2045_);
v_searcher_2046_ = lean_ctor_get(v_x_2034_, 1);
lean_inc(v_searcher_2046_);
lean_dec_ref_known(v_x_2034_, 2);
v_out_2047_ = lean_ctor_get(v_x_2035_, 1);
lean_inc(v_out_2047_);
lean_dec_ref_known(v_x_2035_, 2);
v_currPos_2048_ = lean_ctor_get(v_it_2044_, 0);
lean_inc(v_currPos_2048_);
v_searcher_2049_ = lean_ctor_get(v_it_2044_, 1);
lean_inc(v_searcher_2049_);
lean_dec_ref_known(v_it_2044_, 2);
v___x_2050_ = lean_apply_5(v_h__1_2036_, v_currPos_2045_, v_searcher_2046_, v_currPos_2048_, v_searcher_2049_, v_out_2047_);
return v___x_2050_;
}
else
{
lean_object* v_currPos_2051_; lean_object* v_searcher_2052_; lean_object* v_out_2053_; lean_object* v___x_2054_; 
lean_dec(v_h__1_2036_);
v_currPos_2051_ = lean_ctor_get(v_x_2034_, 0);
lean_inc(v_currPos_2051_);
v_searcher_2052_ = lean_ctor_get(v_x_2034_, 1);
lean_inc(v_searcher_2052_);
lean_dec_ref_known(v_x_2034_, 2);
v_out_2053_ = lean_ctor_get(v_x_2035_, 1);
lean_inc(v_out_2053_);
lean_dec_ref_known(v_x_2035_, 2);
v___x_2054_ = lean_apply_3(v_h__2_2037_, v_currPos_2051_, v_searcher_2052_, v_out_2053_);
return v___x_2054_;
}
}
case 1:
{
lean_object* v_it_2055_; 
lean_dec(v_h__5_2040_);
lean_dec(v_h__2_2037_);
lean_dec(v_h__1_2036_);
v_it_2055_ = lean_ctor_get(v_x_2035_, 0);
lean_inc(v_it_2055_);
lean_dec_ref_known(v_x_2035_, 1);
if (lean_obj_tag(v_it_2055_) == 0)
{
lean_object* v_currPos_2056_; lean_object* v_searcher_2057_; lean_object* v_currPos_2058_; lean_object* v_searcher_2059_; lean_object* v___x_2060_; 
lean_dec(v_h__4_2039_);
v_currPos_2056_ = lean_ctor_get(v_x_2034_, 0);
lean_inc(v_currPos_2056_);
v_searcher_2057_ = lean_ctor_get(v_x_2034_, 1);
lean_inc(v_searcher_2057_);
lean_dec_ref_known(v_x_2034_, 2);
v_currPos_2058_ = lean_ctor_get(v_it_2055_, 0);
lean_inc(v_currPos_2058_);
v_searcher_2059_ = lean_ctor_get(v_it_2055_, 1);
lean_inc(v_searcher_2059_);
lean_dec_ref_known(v_it_2055_, 2);
v___x_2060_ = lean_apply_4(v_h__3_2038_, v_currPos_2056_, v_searcher_2057_, v_currPos_2058_, v_searcher_2059_);
return v___x_2060_;
}
else
{
lean_object* v_currPos_2061_; lean_object* v_searcher_2062_; lean_object* v___x_2063_; 
lean_dec(v_h__3_2038_);
v_currPos_2061_ = lean_ctor_get(v_x_2034_, 0);
lean_inc(v_currPos_2061_);
v_searcher_2062_ = lean_ctor_get(v_x_2034_, 1);
lean_inc(v_searcher_2062_);
lean_dec_ref_known(v_x_2034_, 2);
v___x_2063_ = lean_apply_2(v_h__4_2039_, v_currPos_2061_, v_searcher_2062_);
return v___x_2063_;
}
}
default: 
{
lean_object* v_currPos_2064_; lean_object* v_searcher_2065_; lean_object* v___x_2066_; 
lean_dec(v_h__4_2039_);
lean_dec(v_h__3_2038_);
lean_dec(v_h__2_2037_);
lean_dec(v_h__1_2036_);
v_currPos_2064_ = lean_ctor_get(v_x_2034_, 0);
lean_inc(v_currPos_2064_);
v_searcher_2065_ = lean_ctor_get(v_x_2034_, 1);
lean_inc(v_searcher_2065_);
lean_dec_ref_known(v_x_2034_, 2);
v___x_2066_ = lean_apply_2(v_h__5_2040_, v_currPos_2064_, v_searcher_2065_);
return v___x_2066_;
}
}
}
else
{
lean_dec(v_h__5_2040_);
lean_dec(v_h__4_2039_);
lean_dec(v_h__3_2038_);
lean_dec(v_h__2_2037_);
lean_dec(v_h__1_2036_);
switch(lean_obj_tag(v_x_2035_))
{
case 0:
{
lean_object* v_it_2067_; lean_object* v_out_2068_; lean_object* v___x_2069_; 
lean_dec(v_h__8_2043_);
lean_dec(v_h__7_2042_);
v_it_2067_ = lean_ctor_get(v_x_2035_, 0);
lean_inc(v_it_2067_);
v_out_2068_ = lean_ctor_get(v_x_2035_, 1);
lean_inc(v_out_2068_);
lean_dec_ref_known(v_x_2035_, 2);
v___x_2069_ = lean_apply_2(v_h__6_2041_, v_it_2067_, v_out_2068_);
return v___x_2069_;
}
case 1:
{
lean_object* v_it_2070_; lean_object* v___x_2071_; 
lean_dec(v_h__8_2043_);
lean_dec(v_h__6_2041_);
v_it_2070_ = lean_ctor_get(v_x_2035_, 0);
lean_inc(v_it_2070_);
lean_dec_ref_known(v_x_2035_, 1);
v___x_2071_ = lean_apply_1(v_h__7_2042_, v_it_2070_);
return v___x_2071_;
}
default: 
{
lean_object* v___x_2072_; lean_object* v___x_2073_; 
lean_dec(v_h__7_2042_);
lean_dec(v_h__6_2041_);
v___x_2072_ = lean_box(0);
v___x_2073_ = lean_apply_1(v_h__8_2043_, v___x_2072_);
return v___x_2073_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__1_splitter(lean_object* v_00_u03c1_2074_, lean_object* v_00_u03c1_2075_, lean_object* v_00_u03c3_2076_, lean_object* v_inst_2077_, lean_object* v_m_2078_, lean_object* v_s_2079_, lean_object* v_motive_2080_, lean_object* v_x_2081_, lean_object* v_x_2082_, lean_object* v_h__1_2083_, lean_object* v_h__2_2084_, lean_object* v_h__3_2085_, lean_object* v_h__4_2086_, lean_object* v_h__5_2087_, lean_object* v_h__6_2088_, lean_object* v_h__7_2089_, lean_object* v_h__8_2090_){
_start:
{
if (lean_obj_tag(v_x_2081_) == 0)
{
lean_dec(v_h__8_2090_);
lean_dec(v_h__7_2089_);
lean_dec(v_h__6_2088_);
switch(lean_obj_tag(v_x_2082_))
{
case 0:
{
lean_object* v_it_2091_; 
lean_dec(v_h__5_2087_);
lean_dec(v_h__4_2086_);
lean_dec(v_h__3_2085_);
v_it_2091_ = lean_ctor_get(v_x_2082_, 0);
if (lean_obj_tag(v_it_2091_) == 0)
{
lean_object* v_currPos_2092_; lean_object* v_searcher_2093_; lean_object* v_out_2094_; lean_object* v_currPos_2095_; lean_object* v_searcher_2096_; lean_object* v___x_2097_; 
lean_inc_ref(v_it_2091_);
lean_dec(v_h__2_2084_);
v_currPos_2092_ = lean_ctor_get(v_x_2081_, 0);
lean_inc(v_currPos_2092_);
v_searcher_2093_ = lean_ctor_get(v_x_2081_, 1);
lean_inc(v_searcher_2093_);
lean_dec_ref_known(v_x_2081_, 2);
v_out_2094_ = lean_ctor_get(v_x_2082_, 1);
lean_inc(v_out_2094_);
lean_dec_ref_known(v_x_2082_, 2);
v_currPos_2095_ = lean_ctor_get(v_it_2091_, 0);
lean_inc(v_currPos_2095_);
v_searcher_2096_ = lean_ctor_get(v_it_2091_, 1);
lean_inc(v_searcher_2096_);
lean_dec_ref_known(v_it_2091_, 2);
v___x_2097_ = lean_apply_5(v_h__1_2083_, v_currPos_2092_, v_searcher_2093_, v_currPos_2095_, v_searcher_2096_, v_out_2094_);
return v___x_2097_;
}
else
{
lean_object* v_currPos_2098_; lean_object* v_searcher_2099_; lean_object* v_out_2100_; lean_object* v___x_2101_; 
lean_dec(v_h__1_2083_);
v_currPos_2098_ = lean_ctor_get(v_x_2081_, 0);
lean_inc(v_currPos_2098_);
v_searcher_2099_ = lean_ctor_get(v_x_2081_, 1);
lean_inc(v_searcher_2099_);
lean_dec_ref_known(v_x_2081_, 2);
v_out_2100_ = lean_ctor_get(v_x_2082_, 1);
lean_inc(v_out_2100_);
lean_dec_ref_known(v_x_2082_, 2);
v___x_2101_ = lean_apply_3(v_h__2_2084_, v_currPos_2098_, v_searcher_2099_, v_out_2100_);
return v___x_2101_;
}
}
case 1:
{
lean_object* v_it_2102_; 
lean_dec(v_h__5_2087_);
lean_dec(v_h__2_2084_);
lean_dec(v_h__1_2083_);
v_it_2102_ = lean_ctor_get(v_x_2082_, 0);
lean_inc(v_it_2102_);
lean_dec_ref_known(v_x_2082_, 1);
if (lean_obj_tag(v_it_2102_) == 0)
{
lean_object* v_currPos_2103_; lean_object* v_searcher_2104_; lean_object* v_currPos_2105_; lean_object* v_searcher_2106_; lean_object* v___x_2107_; 
lean_dec(v_h__4_2086_);
v_currPos_2103_ = lean_ctor_get(v_x_2081_, 0);
lean_inc(v_currPos_2103_);
v_searcher_2104_ = lean_ctor_get(v_x_2081_, 1);
lean_inc(v_searcher_2104_);
lean_dec_ref_known(v_x_2081_, 2);
v_currPos_2105_ = lean_ctor_get(v_it_2102_, 0);
lean_inc(v_currPos_2105_);
v_searcher_2106_ = lean_ctor_get(v_it_2102_, 1);
lean_inc(v_searcher_2106_);
lean_dec_ref_known(v_it_2102_, 2);
v___x_2107_ = lean_apply_4(v_h__3_2085_, v_currPos_2103_, v_searcher_2104_, v_currPos_2105_, v_searcher_2106_);
return v___x_2107_;
}
else
{
lean_object* v_currPos_2108_; lean_object* v_searcher_2109_; lean_object* v___x_2110_; 
lean_dec(v_h__3_2085_);
v_currPos_2108_ = lean_ctor_get(v_x_2081_, 0);
lean_inc(v_currPos_2108_);
v_searcher_2109_ = lean_ctor_get(v_x_2081_, 1);
lean_inc(v_searcher_2109_);
lean_dec_ref_known(v_x_2081_, 2);
v___x_2110_ = lean_apply_2(v_h__4_2086_, v_currPos_2108_, v_searcher_2109_);
return v___x_2110_;
}
}
default: 
{
lean_object* v_currPos_2111_; lean_object* v_searcher_2112_; lean_object* v___x_2113_; 
lean_dec(v_h__4_2086_);
lean_dec(v_h__3_2085_);
lean_dec(v_h__2_2084_);
lean_dec(v_h__1_2083_);
v_currPos_2111_ = lean_ctor_get(v_x_2081_, 0);
lean_inc(v_currPos_2111_);
v_searcher_2112_ = lean_ctor_get(v_x_2081_, 1);
lean_inc(v_searcher_2112_);
lean_dec_ref_known(v_x_2081_, 2);
v___x_2113_ = lean_apply_2(v_h__5_2087_, v_currPos_2111_, v_searcher_2112_);
return v___x_2113_;
}
}
}
else
{
lean_dec(v_h__5_2087_);
lean_dec(v_h__4_2086_);
lean_dec(v_h__3_2085_);
lean_dec(v_h__2_2084_);
lean_dec(v_h__1_2083_);
switch(lean_obj_tag(v_x_2082_))
{
case 0:
{
lean_object* v_it_2114_; lean_object* v_out_2115_; lean_object* v___x_2116_; 
lean_dec(v_h__8_2090_);
lean_dec(v_h__7_2089_);
v_it_2114_ = lean_ctor_get(v_x_2082_, 0);
lean_inc(v_it_2114_);
v_out_2115_ = lean_ctor_get(v_x_2082_, 1);
lean_inc(v_out_2115_);
lean_dec_ref_known(v_x_2082_, 2);
v___x_2116_ = lean_apply_2(v_h__6_2088_, v_it_2114_, v_out_2115_);
return v___x_2116_;
}
case 1:
{
lean_object* v_it_2117_; lean_object* v___x_2118_; 
lean_dec(v_h__8_2090_);
lean_dec(v_h__6_2088_);
v_it_2117_ = lean_ctor_get(v_x_2082_, 0);
lean_inc(v_it_2117_);
lean_dec_ref_known(v_x_2082_, 1);
v___x_2118_ = lean_apply_1(v_h__7_2089_, v_it_2117_);
return v___x_2118_;
}
default: 
{
lean_object* v___x_2119_; lean_object* v___x_2120_; 
lean_dec(v_h__7_2089_);
lean_dec(v_h__6_2088_);
v___x_2119_ = lean_box(0);
v___x_2120_ = lean_apply_1(v_h__8_2090_, v___x_2119_);
return v___x_2120_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__1_splitter___boxed(lean_object** _args){
lean_object* v_00_u03c1_2121_ = _args[0];
lean_object* v_00_u03c1_2122_ = _args[1];
lean_object* v_00_u03c3_2123_ = _args[2];
lean_object* v_inst_2124_ = _args[3];
lean_object* v_m_2125_ = _args[4];
lean_object* v_s_2126_ = _args[5];
lean_object* v_motive_2127_ = _args[6];
lean_object* v_x_2128_ = _args[7];
lean_object* v_x_2129_ = _args[8];
lean_object* v_h__1_2130_ = _args[9];
lean_object* v_h__2_2131_ = _args[10];
lean_object* v_h__3_2132_ = _args[11];
lean_object* v_h__4_2133_ = _args[12];
lean_object* v_h__5_2134_ = _args[13];
lean_object* v_h__6_2135_ = _args[14];
lean_object* v_h__7_2136_ = _args[15];
lean_object* v_h__8_2137_ = _args[16];
_start:
{
lean_object* v_res_2138_; 
v_res_2138_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_instIteratorOfPure_match__1_splitter(v_00_u03c1_2121_, v_00_u03c1_2122_, v_00_u03c3_2123_, v_inst_2124_, v_m_2125_, v_s_2126_, v_motive_2127_, v_x_2128_, v_x_2129_, v_h__1_2130_, v_h__2_2131_, v_h__3_2132_, v_h__4_2133_, v_h__5_2134_, v_h__6_2135_, v_h__7_2136_, v_h__8_2137_);
lean_dec_ref(v_s_2126_);
lean_dec(v_inst_2124_);
lean_dec(v_00_u03c1_2122_);
return v_res_2138_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption_match__1_splitter___redArg(lean_object* v_x_2139_, lean_object* v_h__1_2140_, lean_object* v_h__2_2141_){
_start:
{
if (lean_obj_tag(v_x_2139_) == 0)
{
lean_object* v_currPos_2142_; lean_object* v_searcher_2143_; lean_object* v___x_2144_; 
lean_dec(v_h__2_2141_);
v_currPos_2142_ = lean_ctor_get(v_x_2139_, 0);
lean_inc(v_currPos_2142_);
v_searcher_2143_ = lean_ctor_get(v_x_2139_, 1);
lean_inc(v_searcher_2143_);
lean_dec_ref_known(v_x_2139_, 2);
v___x_2144_ = lean_apply_2(v_h__1_2140_, v_currPos_2142_, v_searcher_2143_);
return v___x_2144_;
}
else
{
lean_object* v___x_2145_; lean_object* v___x_2146_; 
lean_dec(v_h__1_2140_);
v___x_2145_ = lean_box(0);
v___x_2146_ = lean_apply_1(v_h__2_2141_, v___x_2145_);
return v___x_2146_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption_match__1_splitter(lean_object* v_00_u03c1_2147_, lean_object* v_00_u03c1_2148_, lean_object* v_00_u03c3_2149_, lean_object* v_inst_2150_, lean_object* v_s_2151_, lean_object* v_motive_2152_, lean_object* v_x_2153_, lean_object* v_h__1_2154_, lean_object* v_h__2_2155_){
_start:
{
if (lean_obj_tag(v_x_2153_) == 0)
{
lean_object* v_currPos_2156_; lean_object* v_searcher_2157_; lean_object* v___x_2158_; 
lean_dec(v_h__2_2155_);
v_currPos_2156_ = lean_ctor_get(v_x_2153_, 0);
lean_inc(v_currPos_2156_);
v_searcher_2157_ = lean_ctor_get(v_x_2153_, 1);
lean_inc(v_searcher_2157_);
lean_dec_ref_known(v_x_2153_, 2);
v___x_2158_ = lean_apply_2(v_h__1_2154_, v_currPos_2156_, v_searcher_2157_);
return v___x_2158_;
}
else
{
lean_object* v___x_2159_; lean_object* v___x_2160_; 
lean_dec(v_h__1_2154_);
v___x_2159_ = lean_box(0);
v___x_2160_ = lean_apply_1(v_h__2_2155_, v___x_2159_);
return v___x_2160_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption_match__1_splitter___boxed(lean_object* v_00_u03c1_2161_, lean_object* v_00_u03c1_2162_, lean_object* v_00_u03c3_2163_, lean_object* v_inst_2164_, lean_object* v_s_2165_, lean_object* v_motive_2166_, lean_object* v_x_2167_, lean_object* v_h__1_2168_, lean_object* v_h__2_2169_){
_start:
{
lean_object* v_res_2170_; 
v_res_2170_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption_match__1_splitter(v_00_u03c1_2161_, v_00_u03c1_2162_, v_00_u03c3_2163_, v_inst_2164_, v_s_2165_, v_motive_2166_, v_x_2167_, v_h__1_2168_, v_h__2_2169_);
lean_dec_ref(v_s_2165_);
lean_dec(v_inst_2164_);
lean_dec(v_00_u03c1_2162_);
return v_res_2170_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation___redArg(){
_start:
{
lean_object* v___x_2172_; 
v___x_2172_ = lean_box(0);
return v___x_2172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation___redArg___boxed(lean_object* v___dummy_2173_){
_start:
{
lean_object* v_res_2174_; 
v_res_2174_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation___redArg();
return v_res_2174_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation(lean_object* v_00_u03c1_2175_, lean_object* v_00_u03c1_2176_, lean_object* v_00_u03c3_2177_, lean_object* v_inst_2178_, lean_object* v_inst_2179_, lean_object* v_s_2180_, lean_object* v_inst_2181_){
_start:
{
lean_object* v___x_2182_; 
v___x_2182_ = lean_box(0);
return v___x_2182_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation___boxed(lean_object* v_00_u03c1_2183_, lean_object* v_00_u03c1_2184_, lean_object* v_00_u03c3_2185_, lean_object* v_inst_2186_, lean_object* v_inst_2187_, lean_object* v_s_2188_, lean_object* v_inst_2189_){
_start:
{
lean_object* v_res_2190_; 
v_res_2190_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation(v_00_u03c1_2183_, v_00_u03c1_2184_, v_00_u03c3_2185_, v_inst_2186_, v_inst_2187_, v_s_2188_, v_inst_2189_);
lean_dec_ref(v_s_2188_);
lean_dec(v_inst_2187_);
lean_dec(v_inst_2186_);
lean_dec(v_00_u03c1_2184_);
return v_res_2190_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__0(lean_object* v_toPure_2191_, lean_object* v_recur_2192_, lean_object* v_it_2193_, lean_object* v_____do__lift_2194_){
_start:
{
if (lean_obj_tag(v_____do__lift_2194_) == 0)
{
lean_object* v_a_2195_; lean_object* v___x_2196_; 
lean_dec(v_it_2193_);
lean_dec(v_recur_2192_);
v_a_2195_ = lean_ctor_get(v_____do__lift_2194_, 0);
lean_inc(v_a_2195_);
lean_dec_ref_known(v_____do__lift_2194_, 1);
v___x_2196_ = lean_apply_2(v_toPure_2191_, lean_box(0), v_a_2195_);
return v___x_2196_;
}
else
{
lean_object* v_a_2197_; lean_object* v___x_2198_; 
lean_dec(v_toPure_2191_);
v_a_2197_ = lean_ctor_get(v_____do__lift_2194_, 0);
lean_inc(v_a_2197_);
lean_dec_ref_known(v_____do__lift_2194_, 1);
v___x_2198_ = lean_apply_4(v_recur_2192_, v_it_2193_, v_a_2197_, lean_box(0), lean_box(0));
return v___x_2198_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__1(lean_object* v_toPure_2199_, lean_object* v_recur_2200_, lean_object* v___y_2201_, lean_object* v_acc_2202_, lean_object* v_toBind_2203_, lean_object* v_s_2204_){
_start:
{
switch(lean_obj_tag(v_s_2204_))
{
case 0:
{
lean_object* v_it_2205_; lean_object* v_out_2206_; lean_object* v___f_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; 
v_it_2205_ = lean_ctor_get(v_s_2204_, 0);
lean_inc(v_it_2205_);
v_out_2206_ = lean_ctor_get(v_s_2204_, 1);
lean_inc(v_out_2206_);
lean_dec_ref_known(v_s_2204_, 2);
v___f_2207_ = lean_alloc_closure((void*)(l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2207_, 0, v_toPure_2199_);
lean_closure_set(v___f_2207_, 1, v_recur_2200_);
lean_closure_set(v___f_2207_, 2, v_it_2205_);
v___x_2208_ = lean_apply_3(v___y_2201_, v_out_2206_, lean_box(0), v_acc_2202_);
v___x_2209_ = lean_apply_4(v_toBind_2203_, lean_box(0), lean_box(0), v___x_2208_, v___f_2207_);
return v___x_2209_;
}
case 1:
{
lean_object* v_it_2210_; lean_object* v___x_2211_; 
lean_dec(v_toBind_2203_);
lean_dec(v___y_2201_);
lean_dec(v_toPure_2199_);
v_it_2210_ = lean_ctor_get(v_s_2204_, 0);
lean_inc(v_it_2210_);
lean_dec_ref_known(v_s_2204_, 1);
v___x_2211_ = lean_apply_4(v_recur_2200_, v_it_2210_, v_acc_2202_, lean_box(0), lean_box(0));
return v___x_2211_;
}
default: 
{
lean_object* v___x_2212_; 
lean_dec(v_toBind_2203_);
lean_dec(v___y_2201_);
lean_dec(v_recur_2200_);
v___x_2212_ = lean_apply_2(v_toPure_2199_, lean_box(0), v_acc_2202_);
return v___x_2212_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__2(lean_object* v_toPure_2213_, lean_object* v___y_2214_, lean_object* v_toBind_2215_, lean_object* v_inst_2216_, lean_object* v_s_2217_, lean_object* v_toPure_2218_, lean_object* v_lift_2219_, lean_object* v_it_2220_, lean_object* v_acc_2221_, lean_object* v_hP_2222_, lean_object* v_recur_2223_){
_start:
{
lean_object* v___f_2224_; 
v___f_2224_ = lean_alloc_closure((void*)(l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__1), 6, 5);
lean_closure_set(v___f_2224_, 0, v_toPure_2213_);
lean_closure_set(v___f_2224_, 1, v_recur_2223_);
lean_closure_set(v___f_2224_, 2, v___y_2214_);
lean_closure_set(v___f_2224_, 3, v_acc_2221_);
lean_closure_set(v___f_2224_, 4, v_toBind_2215_);
if (lean_obj_tag(v_it_2220_) == 0)
{
lean_object* v_currPos_2225_; lean_object* v_searcher_2226_; lean_object* v___x_2228_; uint8_t v_isShared_2229_; uint8_t v_isSharedCheck_2289_; 
v_currPos_2225_ = lean_ctor_get(v_it_2220_, 0);
v_searcher_2226_ = lean_ctor_get(v_it_2220_, 1);
v_isSharedCheck_2289_ = !lean_is_exclusive(v_it_2220_);
if (v_isSharedCheck_2289_ == 0)
{
v___x_2228_ = v_it_2220_;
v_isShared_2229_ = v_isSharedCheck_2289_;
goto v_resetjp_2227_;
}
else
{
lean_inc(v_searcher_2226_);
lean_inc(v_currPos_2225_);
lean_dec(v_it_2220_);
v___x_2228_ = lean_box(0);
v_isShared_2229_ = v_isSharedCheck_2289_;
goto v_resetjp_2227_;
}
v_resetjp_2227_:
{
lean_object* v___x_2230_; 
lean_inc_ref(v_s_2217_);
v___x_2230_ = lean_apply_2(v_inst_2216_, v_s_2217_, v_searcher_2226_);
switch(lean_obj_tag(v___x_2230_))
{
case 0:
{
lean_object* v_out_2231_; 
v_out_2231_ = lean_ctor_get(v___x_2230_, 1);
lean_inc(v_out_2231_);
if (lean_obj_tag(v_out_2231_) == 0)
{
lean_object* v_it_2232_; lean_object* v___x_2234_; 
lean_dec_ref_known(v_out_2231_, 2);
lean_dec_ref(v_s_2217_);
v_it_2232_ = lean_ctor_get(v___x_2230_, 0);
lean_inc(v_it_2232_);
lean_dec_ref_known(v___x_2230_, 2);
if (v_isShared_2229_ == 0)
{
lean_ctor_set(v___x_2228_, 1, v_it_2232_);
v___x_2234_ = v___x_2228_;
goto v_reusejp_2233_;
}
else
{
lean_object* v_reuseFailAlloc_2238_; 
v_reuseFailAlloc_2238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2238_, 0, v_currPos_2225_);
lean_ctor_set(v_reuseFailAlloc_2238_, 1, v_it_2232_);
v___x_2234_ = v_reuseFailAlloc_2238_;
goto v_reusejp_2233_;
}
v_reusejp_2233_:
{
lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; 
v___x_2235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2235_, 0, v___x_2234_);
v___x_2236_ = lean_apply_2(v_toPure_2218_, lean_box(0), v___x_2235_);
v___x_2237_ = lean_apply_4(v_lift_2219_, lean_box(0), lean_box(0), v___f_2224_, v___x_2236_);
return v___x_2237_;
}
}
else
{
lean_object* v_it_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2254_; 
v_it_2239_ = lean_ctor_get(v___x_2230_, 0);
v_isSharedCheck_2254_ = !lean_is_exclusive(v___x_2230_);
if (v_isSharedCheck_2254_ == 0)
{
lean_object* v_unused_2255_; 
v_unused_2255_ = lean_ctor_get(v___x_2230_, 1);
lean_dec(v_unused_2255_);
v___x_2241_ = v___x_2230_;
v_isShared_2242_ = v_isSharedCheck_2254_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_it_2239_);
lean_dec(v___x_2230_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2254_;
goto v_resetjp_2240_;
}
v_resetjp_2240_:
{
lean_object* v_startPos_2243_; lean_object* v_endPos_2244_; lean_object* v_slice_2245_; lean_object* v_nextIt_2247_; 
v_startPos_2243_ = lean_ctor_get(v_out_2231_, 0);
lean_inc(v_startPos_2243_);
v_endPos_2244_ = lean_ctor_get(v_out_2231_, 1);
lean_inc(v_endPos_2244_);
lean_dec_ref_known(v_out_2231_, 2);
v_slice_2245_ = l_String_Slice_slice_x21(v_s_2217_, v_endPos_2244_, v_currPos_2225_);
lean_dec(v_currPos_2225_);
lean_dec(v_endPos_2244_);
if (v_isShared_2229_ == 0)
{
lean_ctor_set(v___x_2228_, 1, v_it_2239_);
lean_ctor_set(v___x_2228_, 0, v_startPos_2243_);
v_nextIt_2247_ = v___x_2228_;
goto v_reusejp_2246_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v_startPos_2243_);
lean_ctor_set(v_reuseFailAlloc_2253_, 1, v_it_2239_);
v_nextIt_2247_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2246_;
}
v_reusejp_2246_:
{
lean_object* v___x_2249_; 
if (v_isShared_2242_ == 0)
{
lean_ctor_set(v___x_2241_, 1, v_slice_2245_);
lean_ctor_set(v___x_2241_, 0, v_nextIt_2247_);
v___x_2249_ = v___x_2241_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2252_; 
v_reuseFailAlloc_2252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2252_, 0, v_nextIt_2247_);
lean_ctor_set(v_reuseFailAlloc_2252_, 1, v_slice_2245_);
v___x_2249_ = v_reuseFailAlloc_2252_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
lean_object* v___x_2250_; lean_object* v___x_2251_; 
v___x_2250_ = lean_apply_2(v_toPure_2218_, lean_box(0), v___x_2249_);
v___x_2251_ = lean_apply_4(v_lift_2219_, lean_box(0), lean_box(0), v___f_2224_, v___x_2250_);
return v___x_2251_;
}
}
}
}
}
case 1:
{
lean_object* v_it_2256_; lean_object* v___x_2258_; uint8_t v_isShared_2259_; uint8_t v_isSharedCheck_2268_; 
lean_dec_ref(v_s_2217_);
v_it_2256_ = lean_ctor_get(v___x_2230_, 0);
v_isSharedCheck_2268_ = !lean_is_exclusive(v___x_2230_);
if (v_isSharedCheck_2268_ == 0)
{
v___x_2258_ = v___x_2230_;
v_isShared_2259_ = v_isSharedCheck_2268_;
goto v_resetjp_2257_;
}
else
{
lean_inc(v_it_2256_);
lean_dec(v___x_2230_);
v___x_2258_ = lean_box(0);
v_isShared_2259_ = v_isSharedCheck_2268_;
goto v_resetjp_2257_;
}
v_resetjp_2257_:
{
lean_object* v___x_2261_; 
if (v_isShared_2229_ == 0)
{
lean_ctor_set(v___x_2228_, 1, v_it_2256_);
v___x_2261_ = v___x_2228_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2267_; 
v_reuseFailAlloc_2267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2267_, 0, v_currPos_2225_);
lean_ctor_set(v_reuseFailAlloc_2267_, 1, v_it_2256_);
v___x_2261_ = v_reuseFailAlloc_2267_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
lean_object* v___x_2263_; 
if (v_isShared_2259_ == 0)
{
lean_ctor_set(v___x_2258_, 0, v___x_2261_);
v___x_2263_ = v___x_2258_;
goto v_reusejp_2262_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v___x_2261_);
v___x_2263_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2262_;
}
v_reusejp_2262_:
{
lean_object* v___x_2264_; lean_object* v___x_2265_; 
v___x_2264_ = lean_apply_2(v_toPure_2218_, lean_box(0), v___x_2263_);
v___x_2265_ = lean_apply_4(v_lift_2219_, lean_box(0), lean_box(0), v___f_2224_, v___x_2264_);
return v___x_2265_;
}
}
}
}
default: 
{
lean_object* v___x_2269_; uint8_t v_decide_2270_; 
lean_del_object(v___x_2228_);
v___x_2269_ = lean_unsigned_to_nat(0u);
v_decide_2270_ = lean_nat_dec_eq(v_currPos_2225_, v___x_2269_);
if (v_decide_2270_ == 0)
{
lean_object* v_str_2271_; lean_object* v_startInclusive_2272_; lean_object* v___x_2274_; uint8_t v_isShared_2275_; uint8_t v_isSharedCheck_2284_; 
v_str_2271_ = lean_ctor_get(v_s_2217_, 0);
v_startInclusive_2272_ = lean_ctor_get(v_s_2217_, 1);
v_isSharedCheck_2284_ = !lean_is_exclusive(v_s_2217_);
if (v_isSharedCheck_2284_ == 0)
{
lean_object* v_unused_2285_; 
v_unused_2285_ = lean_ctor_get(v_s_2217_, 2);
lean_dec(v_unused_2285_);
v___x_2274_ = v_s_2217_;
v_isShared_2275_ = v_isSharedCheck_2284_;
goto v_resetjp_2273_;
}
else
{
lean_inc(v_startInclusive_2272_);
lean_inc(v_str_2271_);
lean_dec(v_s_2217_);
v___x_2274_ = lean_box(0);
v_isShared_2275_ = v_isSharedCheck_2284_;
goto v_resetjp_2273_;
}
v_resetjp_2273_:
{
lean_object* v___x_2276_; lean_object* v_slice_2278_; 
v___x_2276_ = lean_nat_add(v_startInclusive_2272_, v_currPos_2225_);
lean_dec(v_currPos_2225_);
if (v_isShared_2275_ == 0)
{
lean_ctor_set(v___x_2274_, 2, v___x_2276_);
v_slice_2278_ = v___x_2274_;
goto v_reusejp_2277_;
}
else
{
lean_object* v_reuseFailAlloc_2283_; 
v_reuseFailAlloc_2283_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2283_, 0, v_str_2271_);
lean_ctor_set(v_reuseFailAlloc_2283_, 1, v_startInclusive_2272_);
lean_ctor_set(v_reuseFailAlloc_2283_, 2, v___x_2276_);
v_slice_2278_ = v_reuseFailAlloc_2283_;
goto v_reusejp_2277_;
}
v_reusejp_2277_:
{
lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v___x_2279_ = lean_box(1);
v___x_2280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2280_, 0, v___x_2279_);
lean_ctor_set(v___x_2280_, 1, v_slice_2278_);
v___x_2281_ = lean_apply_2(v_toPure_2218_, lean_box(0), v___x_2280_);
v___x_2282_ = lean_apply_4(v_lift_2219_, lean_box(0), lean_box(0), v___f_2224_, v___x_2281_);
return v___x_2282_;
}
}
}
else
{
lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; 
lean_dec(v_currPos_2225_);
lean_dec_ref(v_s_2217_);
v___x_2286_ = lean_box(2);
v___x_2287_ = lean_apply_2(v_toPure_2218_, lean_box(0), v___x_2286_);
v___x_2288_ = lean_apply_4(v_lift_2219_, lean_box(0), lean_box(0), v___f_2224_, v___x_2287_);
return v___x_2288_;
}
}
}
}
}
else
{
lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; 
lean_dec_ref(v_s_2217_);
lean_dec(v_inst_2216_);
v___x_2290_ = lean_box(2);
v___x_2291_ = lean_apply_2(v_toPure_2218_, lean_box(0), v___x_2290_);
v___x_2292_ = lean_apply_4(v_lift_2219_, lean_box(0), lean_box(0), v___f_2224_, v___x_2291_);
return v___x_2292_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__3(lean_object* v_inst_2293_, lean_object* v_inst_2294_, lean_object* v_s_2295_, lean_object* v_toPure_2296_, lean_object* v_lift_2297_, lean_object* v_00_u03b3_2298_, lean_object* v_Pl_2299_, lean_object* v_it_2300_, lean_object* v_init_2301_, lean_object* v___y_2302_){
_start:
{
lean_object* v_toApplicative_2303_; lean_object* v_toBind_2304_; lean_object* v_toPure_2305_; lean_object* v___f_2306_; lean_object* v___x_2307_; 
v_toApplicative_2303_ = lean_ctor_get(v_inst_2293_, 0);
lean_inc_ref(v_toApplicative_2303_);
v_toBind_2304_ = lean_ctor_get(v_inst_2293_, 1);
lean_inc(v_toBind_2304_);
lean_dec_ref(v_inst_2293_);
v_toPure_2305_ = lean_ctor_get(v_toApplicative_2303_, 1);
lean_inc(v_toPure_2305_);
lean_dec_ref(v_toApplicative_2303_);
v___f_2306_ = lean_alloc_closure((void*)(l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__2), 11, 7);
lean_closure_set(v___f_2306_, 0, v_toPure_2305_);
lean_closure_set(v___f_2306_, 1, v___y_2302_);
lean_closure_set(v___f_2306_, 2, v_toBind_2304_);
lean_closure_set(v___f_2306_, 3, v_inst_2294_);
lean_closure_set(v___f_2306_, 4, v_s_2295_);
lean_closure_set(v___f_2306_, 5, v_toPure_2296_);
lean_closure_set(v___f_2306_, 6, v_lift_2297_);
v___x_2307_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2306_, v_it_2300_, v_init_2301_, lean_box(0));
return v___x_2307_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg(lean_object* v_inst_2308_, lean_object* v_s_2309_, lean_object* v_inst_2310_, lean_object* v_inst_2311_){
_start:
{
lean_object* v_toApplicative_2312_; lean_object* v_toPure_2313_; lean_object* v___f_2314_; 
v_toApplicative_2312_ = lean_ctor_get(v_inst_2310_, 0);
lean_inc_ref(v_toApplicative_2312_);
lean_dec_ref(v_inst_2310_);
v_toPure_2313_ = lean_ctor_get(v_toApplicative_2312_, 1);
lean_inc(v_toPure_2313_);
lean_dec_ref(v_toApplicative_2312_);
v___f_2314_ = lean_alloc_closure((void*)(l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__3), 10, 4);
lean_closure_set(v___f_2314_, 0, v_inst_2311_);
lean_closure_set(v___f_2314_, 1, v_inst_2308_);
lean_closure_set(v___f_2314_, 2, v_s_2309_);
lean_closure_set(v___f_2314_, 3, v_toPure_2313_);
return v___f_2314_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad(lean_object* v_00_u03c1_2315_, lean_object* v_00_u03c1_2316_, lean_object* v_00_u03c3_2317_, lean_object* v_inst_2318_, lean_object* v_inst_2319_, lean_object* v_m_2320_, lean_object* v_n_2321_, lean_object* v_s_2322_, lean_object* v_inst_2323_, lean_object* v_inst_2324_){
_start:
{
lean_object* v___x_2325_; 
v___x_2325_ = l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg(v_inst_2318_, v_s_2322_, v_inst_2323_, v_inst_2324_);
return v___x_2325_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___boxed(lean_object* v_00_u03c1_2326_, lean_object* v_00_u03c1_2327_, lean_object* v_00_u03c3_2328_, lean_object* v_inst_2329_, lean_object* v_inst_2330_, lean_object* v_m_2331_, lean_object* v_n_2332_, lean_object* v_s_2333_, lean_object* v_inst_2334_, lean_object* v_inst_2335_){
_start:
{
lean_object* v_res_2336_; 
v_res_2336_ = l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad(v_00_u03c1_2326_, v_00_u03c1_2327_, v_00_u03c3_2328_, v_inst_2329_, v_inst_2330_, v_m_2331_, v_n_2332_, v_s_2333_, v_inst_2334_, v_inst_2335_);
lean_dec(v_inst_2330_);
lean_dec(v_00_u03c1_2327_);
return v_res_2336_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revSplit___redArg(lean_object* v_s_2337_, lean_object* v_inst_2338_){
_start:
{
lean_object* v_startInclusive_2339_; lean_object* v_endExclusive_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; 
v_startInclusive_2339_ = lean_ctor_get(v_s_2337_, 1);
v_endExclusive_2340_ = lean_ctor_get(v_s_2337_, 2);
v___x_2341_ = lean_nat_sub(v_endExclusive_2340_, v_startInclusive_2339_);
v___x_2342_ = lean_apply_1(v_inst_2338_, v_s_2337_);
v___x_2343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2343_, 0, v___x_2341_);
lean_ctor_set(v___x_2343_, 1, v___x_2342_);
return v___x_2343_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revSplit(lean_object* v_00_u03c3_2344_, lean_object* v_00_u03c1_2345_, lean_object* v_s_2346_, lean_object* v_pat_2347_, lean_object* v_inst_2348_){
_start:
{
lean_object* v___x_2349_; 
v___x_2349_ = l_String_Slice_revSplit___redArg(v_s_2346_, v_inst_2348_);
return v___x_2349_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revSplit___boxed(lean_object* v_00_u03c3_2350_, lean_object* v_00_u03c1_2351_, lean_object* v_s_2352_, lean_object* v_pat_2353_, lean_object* v_inst_2354_){
_start:
{
lean_object* v_res_2355_; 
v_res_2355_ = l_String_Slice_revSplit(v_00_u03c3_2350_, v_00_u03c1_2351_, v_s_2352_, v_pat_2353_, v_inst_2354_);
lean_dec(v_pat_2353_);
return v_res_2355_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffix_x3f___redArg(lean_object* v_s_2356_, lean_object* v_inst_2357_){
_start:
{
lean_object* v_skipSuffix_x3f_2358_; lean_object* v___x_2359_; 
v_skipSuffix_x3f_2358_ = lean_ctor_get(v_inst_2357_, 0);
lean_inc_ref(v_skipSuffix_x3f_2358_);
lean_dec_ref(v_inst_2357_);
v___x_2359_ = lean_apply_1(v_skipSuffix_x3f_2358_, v_s_2356_);
return v___x_2359_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffix_x3f(lean_object* v_00_u03c1_2360_, lean_object* v_s_2361_, lean_object* v_pat_2362_, lean_object* v_inst_2363_){
_start:
{
lean_object* v_skipSuffix_x3f_2364_; lean_object* v___x_2365_; 
v_skipSuffix_x3f_2364_ = lean_ctor_get(v_inst_2363_, 0);
lean_inc_ref(v_skipSuffix_x3f_2364_);
lean_dec_ref(v_inst_2363_);
v___x_2365_ = lean_apply_1(v_skipSuffix_x3f_2364_, v_s_2361_);
return v___x_2365_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffix_x3f___boxed(lean_object* v_00_u03c1_2366_, lean_object* v_s_2367_, lean_object* v_pat_2368_, lean_object* v_inst_2369_){
_start:
{
lean_object* v_res_2370_; 
v_res_2370_ = l_String_Slice_skipSuffix_x3f(v_00_u03c1_2366_, v_s_2367_, v_pat_2368_, v_inst_2369_);
lean_dec(v_pat_2368_);
return v_res_2370_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkip_x3f___redArg(lean_object* v_s_2371_, lean_object* v_pos_2372_, lean_object* v_inst_2373_){
_start:
{
lean_object* v_str_2374_; lean_object* v_startInclusive_2375_; lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2393_; 
v_str_2374_ = lean_ctor_get(v_s_2371_, 0);
v_startInclusive_2375_ = lean_ctor_get(v_s_2371_, 1);
v_isSharedCheck_2393_ = !lean_is_exclusive(v_s_2371_);
if (v_isSharedCheck_2393_ == 0)
{
lean_object* v_unused_2394_; 
v_unused_2394_ = lean_ctor_get(v_s_2371_, 2);
lean_dec(v_unused_2394_);
v___x_2377_ = v_s_2371_;
v_isShared_2378_ = v_isSharedCheck_2393_;
goto v_resetjp_2376_;
}
else
{
lean_inc(v_startInclusive_2375_);
lean_inc(v_str_2374_);
lean_dec(v_s_2371_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2393_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
lean_object* v_skipSuffix_x3f_2379_; lean_object* v___x_2380_; lean_object* v___x_2382_; 
v_skipSuffix_x3f_2379_ = lean_ctor_get(v_inst_2373_, 0);
lean_inc_ref(v_skipSuffix_x3f_2379_);
lean_dec_ref(v_inst_2373_);
v___x_2380_ = lean_nat_add(v_startInclusive_2375_, v_pos_2372_);
if (v_isShared_2378_ == 0)
{
lean_ctor_set(v___x_2377_, 2, v___x_2380_);
v___x_2382_ = v___x_2377_;
goto v_reusejp_2381_;
}
else
{
lean_object* v_reuseFailAlloc_2392_; 
v_reuseFailAlloc_2392_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2392_, 0, v_str_2374_);
lean_ctor_set(v_reuseFailAlloc_2392_, 1, v_startInclusive_2375_);
lean_ctor_set(v_reuseFailAlloc_2392_, 2, v___x_2380_);
v___x_2382_ = v_reuseFailAlloc_2392_;
goto v_reusejp_2381_;
}
v_reusejp_2381_:
{
lean_object* v___x_2383_; 
v___x_2383_ = lean_apply_1(v_skipSuffix_x3f_2379_, v___x_2382_);
if (lean_obj_tag(v___x_2383_) == 0)
{
return v___x_2383_;
}
else
{
lean_object* v_val_2384_; lean_object* v___x_2386_; uint8_t v_isShared_2387_; uint8_t v_isSharedCheck_2391_; 
v_val_2384_ = lean_ctor_get(v___x_2383_, 0);
v_isSharedCheck_2391_ = !lean_is_exclusive(v___x_2383_);
if (v_isSharedCheck_2391_ == 0)
{
v___x_2386_ = v___x_2383_;
v_isShared_2387_ = v_isSharedCheck_2391_;
goto v_resetjp_2385_;
}
else
{
lean_inc(v_val_2384_);
lean_dec(v___x_2383_);
v___x_2386_ = lean_box(0);
v_isShared_2387_ = v_isSharedCheck_2391_;
goto v_resetjp_2385_;
}
v_resetjp_2385_:
{
lean_object* v___x_2389_; 
if (v_isShared_2387_ == 0)
{
v___x_2389_ = v___x_2386_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v_val_2384_);
v___x_2389_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2388_;
}
v_reusejp_2388_:
{
return v___x_2389_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkip_x3f___redArg___boxed(lean_object* v_s_2395_, lean_object* v_pos_2396_, lean_object* v_inst_2397_){
_start:
{
lean_object* v_res_2398_; 
v_res_2398_ = l_String_Slice_Pos_revSkip_x3f___redArg(v_s_2395_, v_pos_2396_, v_inst_2397_);
lean_dec(v_pos_2396_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkip_x3f(lean_object* v_00_u03c1_2399_, lean_object* v_s_2400_, lean_object* v_pos_2401_, lean_object* v_pat_2402_, lean_object* v_inst_2403_){
_start:
{
lean_object* v_str_2404_; lean_object* v_startInclusive_2405_; lean_object* v___x_2407_; uint8_t v_isShared_2408_; uint8_t v_isSharedCheck_2423_; 
v_str_2404_ = lean_ctor_get(v_s_2400_, 0);
v_startInclusive_2405_ = lean_ctor_get(v_s_2400_, 1);
v_isSharedCheck_2423_ = !lean_is_exclusive(v_s_2400_);
if (v_isSharedCheck_2423_ == 0)
{
lean_object* v_unused_2424_; 
v_unused_2424_ = lean_ctor_get(v_s_2400_, 2);
lean_dec(v_unused_2424_);
v___x_2407_ = v_s_2400_;
v_isShared_2408_ = v_isSharedCheck_2423_;
goto v_resetjp_2406_;
}
else
{
lean_inc(v_startInclusive_2405_);
lean_inc(v_str_2404_);
lean_dec(v_s_2400_);
v___x_2407_ = lean_box(0);
v_isShared_2408_ = v_isSharedCheck_2423_;
goto v_resetjp_2406_;
}
v_resetjp_2406_:
{
lean_object* v_skipSuffix_x3f_2409_; lean_object* v___x_2410_; lean_object* v___x_2412_; 
v_skipSuffix_x3f_2409_ = lean_ctor_get(v_inst_2403_, 0);
lean_inc_ref(v_skipSuffix_x3f_2409_);
lean_dec_ref(v_inst_2403_);
v___x_2410_ = lean_nat_add(v_startInclusive_2405_, v_pos_2401_);
if (v_isShared_2408_ == 0)
{
lean_ctor_set(v___x_2407_, 2, v___x_2410_);
v___x_2412_ = v___x_2407_;
goto v_reusejp_2411_;
}
else
{
lean_object* v_reuseFailAlloc_2422_; 
v_reuseFailAlloc_2422_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2422_, 0, v_str_2404_);
lean_ctor_set(v_reuseFailAlloc_2422_, 1, v_startInclusive_2405_);
lean_ctor_set(v_reuseFailAlloc_2422_, 2, v___x_2410_);
v___x_2412_ = v_reuseFailAlloc_2422_;
goto v_reusejp_2411_;
}
v_reusejp_2411_:
{
lean_object* v___x_2413_; 
v___x_2413_ = lean_apply_1(v_skipSuffix_x3f_2409_, v___x_2412_);
if (lean_obj_tag(v___x_2413_) == 0)
{
return v___x_2413_;
}
else
{
lean_object* v_val_2414_; lean_object* v___x_2416_; uint8_t v_isShared_2417_; uint8_t v_isSharedCheck_2421_; 
v_val_2414_ = lean_ctor_get(v___x_2413_, 0);
v_isSharedCheck_2421_ = !lean_is_exclusive(v___x_2413_);
if (v_isSharedCheck_2421_ == 0)
{
v___x_2416_ = v___x_2413_;
v_isShared_2417_ = v_isSharedCheck_2421_;
goto v_resetjp_2415_;
}
else
{
lean_inc(v_val_2414_);
lean_dec(v___x_2413_);
v___x_2416_ = lean_box(0);
v_isShared_2417_ = v_isSharedCheck_2421_;
goto v_resetjp_2415_;
}
v_resetjp_2415_:
{
lean_object* v___x_2419_; 
if (v_isShared_2417_ == 0)
{
v___x_2419_ = v___x_2416_;
goto v_reusejp_2418_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v_val_2414_);
v___x_2419_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2418_;
}
v_reusejp_2418_:
{
return v___x_2419_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkip_x3f___boxed(lean_object* v_00_u03c1_2425_, lean_object* v_s_2426_, lean_object* v_pos_2427_, lean_object* v_pat_2428_, lean_object* v_inst_2429_){
_start:
{
lean_object* v_res_2430_; 
v_res_2430_ = l_String_Slice_Pos_revSkip_x3f(v_00_u03c1_2425_, v_s_2426_, v_pos_2427_, v_pat_2428_, v_inst_2429_);
lean_dec(v_pat_2428_);
lean_dec(v_pos_2427_);
return v_res_2430_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix_x3f___redArg(lean_object* v_s_2431_, lean_object* v_inst_2432_){
_start:
{
lean_object* v_skipSuffix_x3f_2433_; lean_object* v___x_2434_; 
v_skipSuffix_x3f_2433_ = lean_ctor_get(v_inst_2432_, 0);
lean_inc_ref(v_skipSuffix_x3f_2433_);
lean_dec_ref(v_inst_2432_);
lean_inc_ref(v_s_2431_);
v___x_2434_ = lean_apply_1(v_skipSuffix_x3f_2433_, v_s_2431_);
if (lean_obj_tag(v___x_2434_) == 0)
{
lean_object* v___x_2435_; 
lean_dec_ref(v_s_2431_);
v___x_2435_ = lean_box(0);
return v___x_2435_;
}
else
{
lean_object* v_val_2436_; lean_object* v___x_2438_; uint8_t v_isShared_2439_; uint8_t v_isSharedCheck_2454_; 
v_val_2436_ = lean_ctor_get(v___x_2434_, 0);
v_isSharedCheck_2454_ = !lean_is_exclusive(v___x_2434_);
if (v_isSharedCheck_2454_ == 0)
{
v___x_2438_ = v___x_2434_;
v_isShared_2439_ = v_isSharedCheck_2454_;
goto v_resetjp_2437_;
}
else
{
lean_inc(v_val_2436_);
lean_dec(v___x_2434_);
v___x_2438_ = lean_box(0);
v_isShared_2439_ = v_isSharedCheck_2454_;
goto v_resetjp_2437_;
}
v_resetjp_2437_:
{
lean_object* v_str_2440_; lean_object* v_startInclusive_2441_; lean_object* v___x_2443_; uint8_t v_isShared_2444_; uint8_t v_isSharedCheck_2452_; 
v_str_2440_ = lean_ctor_get(v_s_2431_, 0);
v_startInclusive_2441_ = lean_ctor_get(v_s_2431_, 1);
v_isSharedCheck_2452_ = !lean_is_exclusive(v_s_2431_);
if (v_isSharedCheck_2452_ == 0)
{
lean_object* v_unused_2453_; 
v_unused_2453_ = lean_ctor_get(v_s_2431_, 2);
lean_dec(v_unused_2453_);
v___x_2443_ = v_s_2431_;
v_isShared_2444_ = v_isSharedCheck_2452_;
goto v_resetjp_2442_;
}
else
{
lean_inc(v_startInclusive_2441_);
lean_inc(v_str_2440_);
lean_dec(v_s_2431_);
v___x_2443_ = lean_box(0);
v_isShared_2444_ = v_isSharedCheck_2452_;
goto v_resetjp_2442_;
}
v_resetjp_2442_:
{
lean_object* v___x_2445_; lean_object* v___x_2447_; 
v___x_2445_ = lean_nat_add(v_startInclusive_2441_, v_val_2436_);
lean_dec(v_val_2436_);
if (v_isShared_2444_ == 0)
{
lean_ctor_set(v___x_2443_, 2, v___x_2445_);
v___x_2447_ = v___x_2443_;
goto v_reusejp_2446_;
}
else
{
lean_object* v_reuseFailAlloc_2451_; 
v_reuseFailAlloc_2451_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2451_, 0, v_str_2440_);
lean_ctor_set(v_reuseFailAlloc_2451_, 1, v_startInclusive_2441_);
lean_ctor_set(v_reuseFailAlloc_2451_, 2, v___x_2445_);
v___x_2447_ = v_reuseFailAlloc_2451_;
goto v_reusejp_2446_;
}
v_reusejp_2446_:
{
lean_object* v___x_2449_; 
if (v_isShared_2439_ == 0)
{
lean_ctor_set(v___x_2438_, 0, v___x_2447_);
v___x_2449_ = v___x_2438_;
goto v_reusejp_2448_;
}
else
{
lean_object* v_reuseFailAlloc_2450_; 
v_reuseFailAlloc_2450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2450_, 0, v___x_2447_);
v___x_2449_ = v_reuseFailAlloc_2450_;
goto v_reusejp_2448_;
}
v_reusejp_2448_:
{
return v___x_2449_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix_x3f(lean_object* v_00_u03c1_2455_, lean_object* v_s_2456_, lean_object* v_pat_2457_, lean_object* v_inst_2458_){
_start:
{
lean_object* v_skipSuffix_x3f_2459_; lean_object* v___x_2460_; 
v_skipSuffix_x3f_2459_ = lean_ctor_get(v_inst_2458_, 0);
lean_inc_ref(v_skipSuffix_x3f_2459_);
lean_dec_ref(v_inst_2458_);
lean_inc_ref(v_s_2456_);
v___x_2460_ = lean_apply_1(v_skipSuffix_x3f_2459_, v_s_2456_);
if (lean_obj_tag(v___x_2460_) == 0)
{
lean_object* v___x_2461_; 
lean_dec_ref(v_s_2456_);
v___x_2461_ = lean_box(0);
return v___x_2461_;
}
else
{
lean_object* v_val_2462_; lean_object* v___x_2464_; uint8_t v_isShared_2465_; uint8_t v_isSharedCheck_2480_; 
v_val_2462_ = lean_ctor_get(v___x_2460_, 0);
v_isSharedCheck_2480_ = !lean_is_exclusive(v___x_2460_);
if (v_isSharedCheck_2480_ == 0)
{
v___x_2464_ = v___x_2460_;
v_isShared_2465_ = v_isSharedCheck_2480_;
goto v_resetjp_2463_;
}
else
{
lean_inc(v_val_2462_);
lean_dec(v___x_2460_);
v___x_2464_ = lean_box(0);
v_isShared_2465_ = v_isSharedCheck_2480_;
goto v_resetjp_2463_;
}
v_resetjp_2463_:
{
lean_object* v_str_2466_; lean_object* v_startInclusive_2467_; lean_object* v___x_2469_; uint8_t v_isShared_2470_; uint8_t v_isSharedCheck_2478_; 
v_str_2466_ = lean_ctor_get(v_s_2456_, 0);
v_startInclusive_2467_ = lean_ctor_get(v_s_2456_, 1);
v_isSharedCheck_2478_ = !lean_is_exclusive(v_s_2456_);
if (v_isSharedCheck_2478_ == 0)
{
lean_object* v_unused_2479_; 
v_unused_2479_ = lean_ctor_get(v_s_2456_, 2);
lean_dec(v_unused_2479_);
v___x_2469_ = v_s_2456_;
v_isShared_2470_ = v_isSharedCheck_2478_;
goto v_resetjp_2468_;
}
else
{
lean_inc(v_startInclusive_2467_);
lean_inc(v_str_2466_);
lean_dec(v_s_2456_);
v___x_2469_ = lean_box(0);
v_isShared_2470_ = v_isSharedCheck_2478_;
goto v_resetjp_2468_;
}
v_resetjp_2468_:
{
lean_object* v___x_2471_; lean_object* v___x_2473_; 
v___x_2471_ = lean_nat_add(v_startInclusive_2467_, v_val_2462_);
lean_dec(v_val_2462_);
if (v_isShared_2470_ == 0)
{
lean_ctor_set(v___x_2469_, 2, v___x_2471_);
v___x_2473_ = v___x_2469_;
goto v_reusejp_2472_;
}
else
{
lean_object* v_reuseFailAlloc_2477_; 
v_reuseFailAlloc_2477_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2477_, 0, v_str_2466_);
lean_ctor_set(v_reuseFailAlloc_2477_, 1, v_startInclusive_2467_);
lean_ctor_set(v_reuseFailAlloc_2477_, 2, v___x_2471_);
v___x_2473_ = v_reuseFailAlloc_2477_;
goto v_reusejp_2472_;
}
v_reusejp_2472_:
{
lean_object* v___x_2475_; 
if (v_isShared_2465_ == 0)
{
lean_ctor_set(v___x_2464_, 0, v___x_2473_);
v___x_2475_ = v___x_2464_;
goto v_reusejp_2474_;
}
else
{
lean_object* v_reuseFailAlloc_2476_; 
v_reuseFailAlloc_2476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2476_, 0, v___x_2473_);
v___x_2475_ = v_reuseFailAlloc_2476_;
goto v_reusejp_2474_;
}
v_reusejp_2474_:
{
return v___x_2475_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix_x3f___boxed(lean_object* v_00_u03c1_2481_, lean_object* v_s_2482_, lean_object* v_pat_2483_, lean_object* v_inst_2484_){
_start:
{
lean_object* v_res_2485_; 
v_res_2485_ = l_String_Slice_dropSuffix_x3f(v_00_u03c1_2481_, v_s_2482_, v_pat_2483_, v_inst_2484_);
lean_dec(v_pat_2483_);
return v_res_2485_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___redArg(lean_object* v_s_2486_, lean_object* v_inst_2487_){
_start:
{
lean_object* v_skipSuffix_x3f_2488_; lean_object* v___x_2489_; 
v_skipSuffix_x3f_2488_ = lean_ctor_get(v_inst_2487_, 0);
lean_inc_ref(v_skipSuffix_x3f_2488_);
lean_dec_ref(v_inst_2487_);
lean_inc_ref(v_s_2486_);
v___x_2489_ = lean_apply_1(v_skipSuffix_x3f_2488_, v_s_2486_);
if (lean_obj_tag(v___x_2489_) == 0)
{
return v_s_2486_;
}
else
{
lean_object* v_val_2490_; lean_object* v_str_2491_; lean_object* v_startInclusive_2492_; lean_object* v___x_2494_; uint8_t v_isShared_2495_; uint8_t v_isSharedCheck_2500_; 
v_val_2490_ = lean_ctor_get(v___x_2489_, 0);
lean_inc(v_val_2490_);
lean_dec_ref_known(v___x_2489_, 1);
v_str_2491_ = lean_ctor_get(v_s_2486_, 0);
v_startInclusive_2492_ = lean_ctor_get(v_s_2486_, 1);
v_isSharedCheck_2500_ = !lean_is_exclusive(v_s_2486_);
if (v_isSharedCheck_2500_ == 0)
{
lean_object* v_unused_2501_; 
v_unused_2501_ = lean_ctor_get(v_s_2486_, 2);
lean_dec(v_unused_2501_);
v___x_2494_ = v_s_2486_;
v_isShared_2495_ = v_isSharedCheck_2500_;
goto v_resetjp_2493_;
}
else
{
lean_inc(v_startInclusive_2492_);
lean_inc(v_str_2491_);
lean_dec(v_s_2486_);
v___x_2494_ = lean_box(0);
v_isShared_2495_ = v_isSharedCheck_2500_;
goto v_resetjp_2493_;
}
v_resetjp_2493_:
{
lean_object* v___x_2496_; lean_object* v___x_2498_; 
v___x_2496_ = lean_nat_add(v_startInclusive_2492_, v_val_2490_);
lean_dec(v_val_2490_);
if (v_isShared_2495_ == 0)
{
lean_ctor_set(v___x_2494_, 2, v___x_2496_);
v___x_2498_ = v___x_2494_;
goto v_reusejp_2497_;
}
else
{
lean_object* v_reuseFailAlloc_2499_; 
v_reuseFailAlloc_2499_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2499_, 0, v_str_2491_);
lean_ctor_set(v_reuseFailAlloc_2499_, 1, v_startInclusive_2492_);
lean_ctor_set(v_reuseFailAlloc_2499_, 2, v___x_2496_);
v___x_2498_ = v_reuseFailAlloc_2499_;
goto v_reusejp_2497_;
}
v_reusejp_2497_:
{
return v___x_2498_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix(lean_object* v_00_u03c1_2502_, lean_object* v_s_2503_, lean_object* v_pat_2504_, lean_object* v_inst_2505_){
_start:
{
lean_object* v___x_2506_; 
v___x_2506_ = l_String_Slice_dropSuffix___redArg(v_s_2503_, v_inst_2505_);
return v___x_2506_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___boxed(lean_object* v_00_u03c1_2507_, lean_object* v_s_2508_, lean_object* v_pat_2509_, lean_object* v_inst_2510_){
_start:
{
lean_object* v_res_2511_; 
v_res_2511_ = l_String_Slice_dropSuffix(v_00_u03c1_2507_, v_s_2508_, v_pat_2509_, v_inst_2510_);
lean_dec(v_pat_2509_);
return v_res_2511_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___redArg(lean_object* v_s_2512_, lean_object* v_pos_2513_, lean_object* v_inst_2514_){
_start:
{
lean_object* v_str_2515_; lean_object* v_startInclusive_2516_; lean_object* v_skipSuffix_x3f_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; 
v_str_2515_ = lean_ctor_get(v_s_2512_, 0);
v_startInclusive_2516_ = lean_ctor_get(v_s_2512_, 1);
v_skipSuffix_x3f_2517_ = lean_ctor_get(v_inst_2514_, 0);
v___x_2518_ = lean_nat_add(v_startInclusive_2516_, v_pos_2513_);
lean_inc(v_startInclusive_2516_);
lean_inc_ref(v_str_2515_);
v___x_2519_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2519_, 0, v_str_2515_);
lean_ctor_set(v___x_2519_, 1, v_startInclusive_2516_);
lean_ctor_set(v___x_2519_, 2, v___x_2518_);
lean_inc_ref(v_skipSuffix_x3f_2517_);
v___x_2520_ = lean_apply_1(v_skipSuffix_x3f_2517_, v___x_2519_);
if (lean_obj_tag(v___x_2520_) == 0)
{
lean_dec_ref(v_inst_2514_);
return v_pos_2513_;
}
else
{
lean_object* v_val_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; uint8_t v___x_2524_; 
v_val_2521_ = lean_ctor_get(v___x_2520_, 0);
lean_inc(v_val_2521_);
lean_dec_ref_known(v___x_2520_, 1);
v___x_2522_ = lean_unsigned_to_nat(1u);
v___x_2523_ = lean_nat_add(v_val_2521_, v___x_2522_);
v___x_2524_ = lean_nat_dec_le(v___x_2523_, v_pos_2513_);
lean_dec(v___x_2523_);
if (v___x_2524_ == 0)
{
lean_dec(v_val_2521_);
lean_dec_ref(v_inst_2514_);
return v_pos_2513_;
}
else
{
lean_dec(v_pos_2513_);
v_pos_2513_ = v_val_2521_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___redArg___boxed(lean_object* v_s_2526_, lean_object* v_pos_2527_, lean_object* v_inst_2528_){
_start:
{
lean_object* v_res_2529_; 
v_res_2529_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2526_, v_pos_2527_, v_inst_2528_);
lean_dec_ref(v_s_2526_);
return v_res_2529_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile(lean_object* v_00_u03c1_2530_, lean_object* v_s_2531_, lean_object* v_pos_2532_, lean_object* v_pat_2533_, lean_object* v_inst_2534_){
_start:
{
lean_object* v___x_2535_; 
v___x_2535_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2531_, v_pos_2532_, v_inst_2534_);
return v___x_2535_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___boxed(lean_object* v_00_u03c1_2536_, lean_object* v_s_2537_, lean_object* v_pos_2538_, lean_object* v_pat_2539_, lean_object* v_inst_2540_){
_start:
{
lean_object* v_res_2541_; 
v_res_2541_ = l_String_Slice_Pos_revSkipWhile(v_00_u03c1_2536_, v_s_2537_, v_pos_2538_, v_pat_2539_, v_inst_2540_);
lean_dec(v_pat_2539_);
lean_dec_ref(v_s_2537_);
return v_res_2541_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffixWhile___redArg(lean_object* v_s_2542_, lean_object* v_inst_2543_){
_start:
{
lean_object* v_startInclusive_2544_; lean_object* v_endExclusive_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; 
v_startInclusive_2544_ = lean_ctor_get(v_s_2542_, 1);
v_endExclusive_2545_ = lean_ctor_get(v_s_2542_, 2);
v___x_2546_ = lean_nat_sub(v_endExclusive_2545_, v_startInclusive_2544_);
v___x_2547_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2542_, v___x_2546_, v_inst_2543_);
return v___x_2547_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffixWhile___redArg___boxed(lean_object* v_s_2548_, lean_object* v_inst_2549_){
_start:
{
lean_object* v_res_2550_; 
v_res_2550_ = l_String_Slice_skipSuffixWhile___redArg(v_s_2548_, v_inst_2549_);
lean_dec_ref(v_s_2548_);
return v_res_2550_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffixWhile(lean_object* v_00_u03c1_2551_, lean_object* v_s_2552_, lean_object* v_pat_2553_, lean_object* v_inst_2554_){
_start:
{
lean_object* v_startInclusive_2555_; lean_object* v_endExclusive_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; 
v_startInclusive_2555_ = lean_ctor_get(v_s_2552_, 1);
v_endExclusive_2556_ = lean_ctor_get(v_s_2552_, 2);
v___x_2557_ = lean_nat_sub(v_endExclusive_2556_, v_startInclusive_2555_);
v___x_2558_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2552_, v___x_2557_, v_inst_2554_);
return v___x_2558_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffixWhile___boxed(lean_object* v_00_u03c1_2559_, lean_object* v_s_2560_, lean_object* v_pat_2561_, lean_object* v_inst_2562_){
_start:
{
lean_object* v_res_2563_; 
v_res_2563_ = l_String_Slice_skipSuffixWhile(v_00_u03c1_2559_, v_s_2560_, v_pat_2561_, v_inst_2562_);
lean_dec(v_pat_2561_);
lean_dec_ref(v_s_2560_);
return v_res_2563_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_revAll___redArg(lean_object* v_s_2564_, lean_object* v_inst_2565_){
_start:
{
lean_object* v_startInclusive_2566_; lean_object* v_endExclusive_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; uint8_t v_decide_2571_; 
v_startInclusive_2566_ = lean_ctor_get(v_s_2564_, 1);
v_endExclusive_2567_ = lean_ctor_get(v_s_2564_, 2);
v___x_2568_ = lean_nat_sub(v_endExclusive_2567_, v_startInclusive_2566_);
v___x_2569_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2564_, v___x_2568_, v_inst_2565_);
v___x_2570_ = lean_unsigned_to_nat(0u);
v_decide_2571_ = lean_nat_dec_eq(v___x_2569_, v___x_2570_);
lean_dec(v___x_2569_);
return v_decide_2571_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revAll___redArg___boxed(lean_object* v_s_2572_, lean_object* v_inst_2573_){
_start:
{
uint8_t v_res_2574_; lean_object* v_r_2575_; 
v_res_2574_ = l_String_Slice_revAll___redArg(v_s_2572_, v_inst_2573_);
lean_dec_ref(v_s_2572_);
v_r_2575_ = lean_box(v_res_2574_);
return v_r_2575_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_revAll(lean_object* v_00_u03c1_2576_, lean_object* v_s_2577_, lean_object* v_pat_2578_, lean_object* v_inst_2579_){
_start:
{
lean_object* v_startInclusive_2580_; lean_object* v_endExclusive_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; uint8_t v_decide_2585_; 
v_startInclusive_2580_ = lean_ctor_get(v_s_2577_, 1);
v_endExclusive_2581_ = lean_ctor_get(v_s_2577_, 2);
v___x_2582_ = lean_nat_sub(v_endExclusive_2581_, v_startInclusive_2580_);
v___x_2583_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2577_, v___x_2582_, v_inst_2579_);
v___x_2584_ = lean_unsigned_to_nat(0u);
v_decide_2585_ = lean_nat_dec_eq(v___x_2583_, v___x_2584_);
lean_dec(v___x_2583_);
return v_decide_2585_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revAll___boxed(lean_object* v_00_u03c1_2586_, lean_object* v_s_2587_, lean_object* v_pat_2588_, lean_object* v_inst_2589_){
_start:
{
uint8_t v_res_2590_; lean_object* v_r_2591_; 
v_res_2590_ = l_String_Slice_revAll(v_00_u03c1_2586_, v_s_2587_, v_pat_2588_, v_inst_2589_);
lean_dec(v_pat_2588_);
lean_dec_ref(v_s_2587_);
v_r_2591_ = lean_box(v_res_2590_);
return v_r_2591_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropEndWhile___redArg(lean_object* v_s_2592_, lean_object* v_inst_2593_){
_start:
{
lean_object* v_str_2594_; lean_object* v_startInclusive_2595_; lean_object* v_endExclusive_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2600_; uint8_t v_isShared_2601_; uint8_t v_isSharedCheck_2606_; 
v_str_2594_ = lean_ctor_get(v_s_2592_, 0);
lean_inc_ref(v_str_2594_);
v_startInclusive_2595_ = lean_ctor_get(v_s_2592_, 1);
lean_inc(v_startInclusive_2595_);
v_endExclusive_2596_ = lean_ctor_get(v_s_2592_, 2);
v___x_2597_ = lean_nat_sub(v_endExclusive_2596_, v_startInclusive_2595_);
v___x_2598_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2592_, v___x_2597_, v_inst_2593_);
v_isSharedCheck_2606_ = !lean_is_exclusive(v_s_2592_);
if (v_isSharedCheck_2606_ == 0)
{
lean_object* v_unused_2607_; lean_object* v_unused_2608_; lean_object* v_unused_2609_; 
v_unused_2607_ = lean_ctor_get(v_s_2592_, 2);
lean_dec(v_unused_2607_);
v_unused_2608_ = lean_ctor_get(v_s_2592_, 1);
lean_dec(v_unused_2608_);
v_unused_2609_ = lean_ctor_get(v_s_2592_, 0);
lean_dec(v_unused_2609_);
v___x_2600_ = v_s_2592_;
v_isShared_2601_ = v_isSharedCheck_2606_;
goto v_resetjp_2599_;
}
else
{
lean_dec(v_s_2592_);
v___x_2600_ = lean_box(0);
v_isShared_2601_ = v_isSharedCheck_2606_;
goto v_resetjp_2599_;
}
v_resetjp_2599_:
{
lean_object* v___x_2602_; lean_object* v___x_2604_; 
v___x_2602_ = lean_nat_add(v_startInclusive_2595_, v___x_2598_);
lean_dec(v___x_2598_);
if (v_isShared_2601_ == 0)
{
lean_ctor_set(v___x_2600_, 2, v___x_2602_);
v___x_2604_ = v___x_2600_;
goto v_reusejp_2603_;
}
else
{
lean_object* v_reuseFailAlloc_2605_; 
v_reuseFailAlloc_2605_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2605_, 0, v_str_2594_);
lean_ctor_set(v_reuseFailAlloc_2605_, 1, v_startInclusive_2595_);
lean_ctor_set(v_reuseFailAlloc_2605_, 2, v___x_2602_);
v___x_2604_ = v_reuseFailAlloc_2605_;
goto v_reusejp_2603_;
}
v_reusejp_2603_:
{
return v___x_2604_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropEndWhile(lean_object* v_00_u03c1_2610_, lean_object* v_s_2611_, lean_object* v_pat_2612_, lean_object* v_inst_2613_){
_start:
{
lean_object* v_str_2614_; lean_object* v_startInclusive_2615_; lean_object* v_endExclusive_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2620_; uint8_t v_isShared_2621_; uint8_t v_isSharedCheck_2626_; 
v_str_2614_ = lean_ctor_get(v_s_2611_, 0);
lean_inc_ref(v_str_2614_);
v_startInclusive_2615_ = lean_ctor_get(v_s_2611_, 1);
lean_inc(v_startInclusive_2615_);
v_endExclusive_2616_ = lean_ctor_get(v_s_2611_, 2);
v___x_2617_ = lean_nat_sub(v_endExclusive_2616_, v_startInclusive_2615_);
v___x_2618_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2611_, v___x_2617_, v_inst_2613_);
v_isSharedCheck_2626_ = !lean_is_exclusive(v_s_2611_);
if (v_isSharedCheck_2626_ == 0)
{
lean_object* v_unused_2627_; lean_object* v_unused_2628_; lean_object* v_unused_2629_; 
v_unused_2627_ = lean_ctor_get(v_s_2611_, 2);
lean_dec(v_unused_2627_);
v_unused_2628_ = lean_ctor_get(v_s_2611_, 1);
lean_dec(v_unused_2628_);
v_unused_2629_ = lean_ctor_get(v_s_2611_, 0);
lean_dec(v_unused_2629_);
v___x_2620_ = v_s_2611_;
v_isShared_2621_ = v_isSharedCheck_2626_;
goto v_resetjp_2619_;
}
else
{
lean_dec(v_s_2611_);
v___x_2620_ = lean_box(0);
v_isShared_2621_ = v_isSharedCheck_2626_;
goto v_resetjp_2619_;
}
v_resetjp_2619_:
{
lean_object* v___x_2622_; lean_object* v___x_2624_; 
v___x_2622_ = lean_nat_add(v_startInclusive_2615_, v___x_2618_);
lean_dec(v___x_2618_);
if (v_isShared_2621_ == 0)
{
lean_ctor_set(v___x_2620_, 2, v___x_2622_);
v___x_2624_ = v___x_2620_;
goto v_reusejp_2623_;
}
else
{
lean_object* v_reuseFailAlloc_2625_; 
v_reuseFailAlloc_2625_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2625_, 0, v_str_2614_);
lean_ctor_set(v_reuseFailAlloc_2625_, 1, v_startInclusive_2615_);
lean_ctor_set(v_reuseFailAlloc_2625_, 2, v___x_2622_);
v___x_2624_ = v_reuseFailAlloc_2625_;
goto v_reusejp_2623_;
}
v_reusejp_2623_:
{
return v___x_2624_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropEndWhile___boxed(lean_object* v_00_u03c1_2630_, lean_object* v_s_2631_, lean_object* v_pat_2632_, lean_object* v_inst_2633_){
_start:
{
lean_object* v_res_2634_; 
v_res_2634_ = l_String_Slice_dropEndWhile(v_00_u03c1_2630_, v_s_2631_, v_pat_2632_, v_inst_2633_);
lean_dec(v_pat_2632_);
return v_res_2634_;
}
}
static lean_object* _init_l_String_Slice_trimAsciiEnd___closed__0(void){
_start:
{
lean_object* v___x_2635_; lean_object* v___x_2636_; 
v___x_2635_ = ((lean_object*)(l_String_Slice_trimAsciiStart___closed__0));
v___x_2636_ = l_String_Slice_Pattern_CharPred_instBackwardPatternForallCharBool(v___x_2635_);
return v___x_2636_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_trimAsciiEnd(lean_object* v_s_2637_){
_start:
{
lean_object* v___x_2638_; lean_object* v_str_2639_; lean_object* v_startInclusive_2640_; lean_object* v_endExclusive_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2645_; uint8_t v_isShared_2646_; uint8_t v_isSharedCheck_2651_; 
v___x_2638_ = lean_obj_once(&l_String_Slice_trimAsciiEnd___closed__0, &l_String_Slice_trimAsciiEnd___closed__0_once, _init_l_String_Slice_trimAsciiEnd___closed__0);
v_str_2639_ = lean_ctor_get(v_s_2637_, 0);
lean_inc_ref(v_str_2639_);
v_startInclusive_2640_ = lean_ctor_get(v_s_2637_, 1);
lean_inc(v_startInclusive_2640_);
v_endExclusive_2641_ = lean_ctor_get(v_s_2637_, 2);
v___x_2642_ = lean_nat_sub(v_endExclusive_2641_, v_startInclusive_2640_);
v___x_2643_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2637_, v___x_2642_, v___x_2638_);
v_isSharedCheck_2651_ = !lean_is_exclusive(v_s_2637_);
if (v_isSharedCheck_2651_ == 0)
{
lean_object* v_unused_2652_; lean_object* v_unused_2653_; lean_object* v_unused_2654_; 
v_unused_2652_ = lean_ctor_get(v_s_2637_, 2);
lean_dec(v_unused_2652_);
v_unused_2653_ = lean_ctor_get(v_s_2637_, 1);
lean_dec(v_unused_2653_);
v_unused_2654_ = lean_ctor_get(v_s_2637_, 0);
lean_dec(v_unused_2654_);
v___x_2645_ = v_s_2637_;
v_isShared_2646_ = v_isSharedCheck_2651_;
goto v_resetjp_2644_;
}
else
{
lean_dec(v_s_2637_);
v___x_2645_ = lean_box(0);
v_isShared_2646_ = v_isSharedCheck_2651_;
goto v_resetjp_2644_;
}
v_resetjp_2644_:
{
lean_object* v___x_2647_; lean_object* v___x_2649_; 
v___x_2647_ = lean_nat_add(v_startInclusive_2640_, v___x_2643_);
lean_dec(v___x_2643_);
if (v_isShared_2646_ == 0)
{
lean_ctor_set(v___x_2645_, 2, v___x_2647_);
v___x_2649_ = v___x_2645_;
goto v_reusejp_2648_;
}
else
{
lean_object* v_reuseFailAlloc_2650_; 
v_reuseFailAlloc_2650_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2650_, 0, v_str_2639_);
lean_ctor_set(v_reuseFailAlloc_2650_, 1, v_startInclusive_2640_);
lean_ctor_set(v_reuseFailAlloc_2650_, 2, v___x_2647_);
v___x_2649_ = v_reuseFailAlloc_2650_;
goto v_reusejp_2648_;
}
v_reusejp_2648_:
{
return v___x_2649_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_takeEndWhile___redArg(lean_object* v_s_2655_, lean_object* v_inst_2656_){
_start:
{
lean_object* v_str_2657_; lean_object* v_startInclusive_2658_; lean_object* v_endExclusive_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2669_; 
v_str_2657_ = lean_ctor_get(v_s_2655_, 0);
lean_inc_ref(v_str_2657_);
v_startInclusive_2658_ = lean_ctor_get(v_s_2655_, 1);
lean_inc(v_startInclusive_2658_);
v_endExclusive_2659_ = lean_ctor_get(v_s_2655_, 2);
lean_inc(v_endExclusive_2659_);
v___x_2660_ = lean_nat_sub(v_endExclusive_2659_, v_startInclusive_2658_);
v___x_2661_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2655_, v___x_2660_, v_inst_2656_);
v_isSharedCheck_2669_ = !lean_is_exclusive(v_s_2655_);
if (v_isSharedCheck_2669_ == 0)
{
lean_object* v_unused_2670_; lean_object* v_unused_2671_; lean_object* v_unused_2672_; 
v_unused_2670_ = lean_ctor_get(v_s_2655_, 2);
lean_dec(v_unused_2670_);
v_unused_2671_ = lean_ctor_get(v_s_2655_, 1);
lean_dec(v_unused_2671_);
v_unused_2672_ = lean_ctor_get(v_s_2655_, 0);
lean_dec(v_unused_2672_);
v___x_2663_ = v_s_2655_;
v_isShared_2664_ = v_isSharedCheck_2669_;
goto v_resetjp_2662_;
}
else
{
lean_dec(v_s_2655_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2669_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v___x_2665_; lean_object* v___x_2667_; 
v___x_2665_ = lean_nat_add(v_startInclusive_2658_, v___x_2661_);
lean_dec(v___x_2661_);
lean_dec(v_startInclusive_2658_);
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 1, v___x_2665_);
v___x_2667_ = v___x_2663_;
goto v_reusejp_2666_;
}
else
{
lean_object* v_reuseFailAlloc_2668_; 
v_reuseFailAlloc_2668_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2668_, 0, v_str_2657_);
lean_ctor_set(v_reuseFailAlloc_2668_, 1, v___x_2665_);
lean_ctor_set(v_reuseFailAlloc_2668_, 2, v_endExclusive_2659_);
v___x_2667_ = v_reuseFailAlloc_2668_;
goto v_reusejp_2666_;
}
v_reusejp_2666_:
{
return v___x_2667_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_takeEndWhile(lean_object* v_00_u03c1_2673_, lean_object* v_s_2674_, lean_object* v_pat_2675_, lean_object* v_inst_2676_){
_start:
{
lean_object* v_str_2677_; lean_object* v_startInclusive_2678_; lean_object* v_endExclusive_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2683_; uint8_t v_isShared_2684_; uint8_t v_isSharedCheck_2689_; 
v_str_2677_ = lean_ctor_get(v_s_2674_, 0);
lean_inc_ref(v_str_2677_);
v_startInclusive_2678_ = lean_ctor_get(v_s_2674_, 1);
lean_inc(v_startInclusive_2678_);
v_endExclusive_2679_ = lean_ctor_get(v_s_2674_, 2);
lean_inc(v_endExclusive_2679_);
v___x_2680_ = lean_nat_sub(v_endExclusive_2679_, v_startInclusive_2678_);
v___x_2681_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2674_, v___x_2680_, v_inst_2676_);
v_isSharedCheck_2689_ = !lean_is_exclusive(v_s_2674_);
if (v_isSharedCheck_2689_ == 0)
{
lean_object* v_unused_2690_; lean_object* v_unused_2691_; lean_object* v_unused_2692_; 
v_unused_2690_ = lean_ctor_get(v_s_2674_, 2);
lean_dec(v_unused_2690_);
v_unused_2691_ = lean_ctor_get(v_s_2674_, 1);
lean_dec(v_unused_2691_);
v_unused_2692_ = lean_ctor_get(v_s_2674_, 0);
lean_dec(v_unused_2692_);
v___x_2683_ = v_s_2674_;
v_isShared_2684_ = v_isSharedCheck_2689_;
goto v_resetjp_2682_;
}
else
{
lean_dec(v_s_2674_);
v___x_2683_ = lean_box(0);
v_isShared_2684_ = v_isSharedCheck_2689_;
goto v_resetjp_2682_;
}
v_resetjp_2682_:
{
lean_object* v___x_2685_; lean_object* v___x_2687_; 
v___x_2685_ = lean_nat_add(v_startInclusive_2678_, v___x_2681_);
lean_dec(v___x_2681_);
lean_dec(v_startInclusive_2678_);
if (v_isShared_2684_ == 0)
{
lean_ctor_set(v___x_2683_, 1, v___x_2685_);
v___x_2687_ = v___x_2683_;
goto v_reusejp_2686_;
}
else
{
lean_object* v_reuseFailAlloc_2688_; 
v_reuseFailAlloc_2688_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2688_, 0, v_str_2677_);
lean_ctor_set(v_reuseFailAlloc_2688_, 1, v___x_2685_);
lean_ctor_set(v_reuseFailAlloc_2688_, 2, v_endExclusive_2679_);
v___x_2687_ = v_reuseFailAlloc_2688_;
goto v_reusejp_2686_;
}
v_reusejp_2686_:
{
return v___x_2687_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_takeEndWhile___boxed(lean_object* v_00_u03c1_2693_, lean_object* v_s_2694_, lean_object* v_pat_2695_, lean_object* v_inst_2696_){
_start:
{
lean_object* v_res_2697_; 
v_res_2697_ = l_String_Slice_takeEndWhile(v_00_u03c1_2693_, v_s_2694_, v_pat_2695_, v_inst_2696_);
lean_dec(v_pat_2695_);
return v_res_2697_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___redArg(lean_object* v_inst_2698_, lean_object* v_s_2699_, lean_object* v_inst_2700_){
_start:
{
lean_object* v___f_2701_; lean_object* v_searcher_2702_; lean_object* v___x_2703_; lean_object* v___f_2704_; lean_object* v___x_2705_; 
v___f_2701_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref(v_s_2699_);
v_searcher_2702_ = lean_apply_1(v_inst_2700_, v_s_2699_);
v___x_2703_ = lean_box(0);
v___f_2704_ = ((lean_object*)(l_String_Slice_find_x3f___redArg___closed__0));
v___x_2705_ = lean_apply_7(v_inst_2698_, v_s_2699_, v___f_2701_, lean_box(0), lean_box(0), v_searcher_2702_, v___x_2703_, v___f_2704_);
return v___x_2705_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f(lean_object* v_00_u03c3_2706_, lean_object* v_inst_2707_, lean_object* v_inst_2708_, lean_object* v_00_u03c1_2709_, lean_object* v_s_2710_, lean_object* v_pat_2711_, lean_object* v_inst_2712_){
_start:
{
lean_object* v___x_2713_; 
v___x_2713_ = l_String_Slice_revFind_x3f___redArg(v_inst_2708_, v_s_2710_, v_inst_2712_);
return v___x_2713_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___boxed(lean_object* v_00_u03c3_2714_, lean_object* v_inst_2715_, lean_object* v_inst_2716_, lean_object* v_00_u03c1_2717_, lean_object* v_s_2718_, lean_object* v_pat_2719_, lean_object* v_inst_2720_){
_start:
{
lean_object* v_res_2721_; 
v_res_2721_ = l_String_Slice_revFind_x3f(v_00_u03c3_2714_, v_inst_2715_, v_inst_2716_, v_00_u03c1_2717_, v_s_2718_, v_pat_2719_, v_inst_2720_);
lean_dec(v_pat_2719_);
lean_dec(v_inst_2715_);
return v_res_2721_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00String_Slice_trimAscii_spec__0(lean_object* v_s_2722_, lean_object* v_pos_2723_){
_start:
{
lean_object* v_str_2724_; lean_object* v_startInclusive_2725_; lean_object* v_endExclusive_2726_; lean_object* v___x_2727_; lean_object* v___x_2736_; lean_object* v___x_2737_; uint8_t v_decide_2738_; 
v_str_2724_ = lean_ctor_get(v_s_2722_, 0);
v_startInclusive_2725_ = lean_ctor_get(v_s_2722_, 1);
v_endExclusive_2726_ = lean_ctor_get(v_s_2722_, 2);
v___x_2727_ = lean_nat_add(v_startInclusive_2725_, v_pos_2723_);
v___x_2736_ = lean_unsigned_to_nat(0u);
v___x_2737_ = lean_nat_sub(v_endExclusive_2726_, v___x_2727_);
v_decide_2738_ = lean_nat_dec_eq(v___x_2736_, v___x_2737_);
lean_dec(v___x_2737_);
if (v_decide_2738_ == 0)
{
uint32_t v___x_2739_; uint32_t v___x_2740_; uint8_t v___x_2741_; 
v___x_2739_ = lean_string_utf8_get_fast(v_str_2724_, v___x_2727_);
v___x_2740_ = 32;
v___x_2741_ = lean_uint32_dec_eq(v___x_2739_, v___x_2740_);
if (v___x_2741_ == 0)
{
uint32_t v___x_2742_; uint8_t v___x_2743_; 
v___x_2742_ = 9;
v___x_2743_ = lean_uint32_dec_eq(v___x_2739_, v___x_2742_);
if (v___x_2743_ == 0)
{
uint32_t v___x_2744_; uint8_t v___x_2745_; 
v___x_2744_ = 13;
v___x_2745_ = lean_uint32_dec_eq(v___x_2739_, v___x_2744_);
if (v___x_2745_ == 0)
{
uint32_t v___x_2746_; uint8_t v___x_2747_; 
v___x_2746_ = 10;
v___x_2747_ = lean_uint32_dec_eq(v___x_2739_, v___x_2746_);
if (v___x_2747_ == 0)
{
lean_dec(v___x_2727_);
return v_pos_2723_;
}
else
{
goto v___jp_2728_;
}
}
else
{
goto v___jp_2728_;
}
}
else
{
goto v___jp_2728_;
}
}
else
{
goto v___jp_2728_;
}
}
else
{
lean_dec(v___x_2727_);
return v_pos_2723_;
}
v___jp_2728_:
{
lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; uint8_t v___x_2734_; 
v___x_2729_ = lean_string_utf8_next_fast(v_str_2724_, v___x_2727_);
v___x_2730_ = lean_nat_sub(v___x_2729_, v___x_2727_);
lean_dec(v___x_2727_);
v___x_2731_ = lean_nat_add(v_pos_2723_, v___x_2730_);
lean_dec(v___x_2730_);
v___x_2732_ = lean_unsigned_to_nat(1u);
v___x_2733_ = lean_nat_add(v_pos_2723_, v___x_2732_);
v___x_2734_ = lean_nat_dec_le(v___x_2733_, v___x_2731_);
lean_dec(v___x_2733_);
if (v___x_2734_ == 0)
{
lean_dec(v___x_2731_);
return v_pos_2723_;
}
else
{
lean_dec(v_pos_2723_);
v_pos_2723_ = v___x_2731_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00String_Slice_trimAscii_spec__0___boxed(lean_object* v_s_2748_, lean_object* v_pos_2749_){
_start:
{
lean_object* v_res_2750_; 
v_res_2750_ = l_String_Slice_Pos_skipWhile___at___00String_Slice_trimAscii_spec__0(v_s_2748_, v_pos_2749_);
lean_dec_ref(v_s_2748_);
return v_res_2750_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00String_Slice_trimAscii_spec__1(lean_object* v_s_2751_, lean_object* v_pos_2752_){
_start:
{
lean_object* v_str_2753_; lean_object* v_startInclusive_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; uint8_t v_decide_2758_; 
v_str_2753_ = lean_ctor_get(v_s_2751_, 0);
v_startInclusive_2754_ = lean_ctor_get(v_s_2751_, 1);
v___x_2755_ = lean_nat_add(v_startInclusive_2754_, v_pos_2752_);
v___x_2756_ = lean_nat_sub(v___x_2755_, v_startInclusive_2754_);
v___x_2757_ = lean_unsigned_to_nat(0u);
v_decide_2758_ = lean_nat_dec_eq(v___x_2756_, v___x_2757_);
if (v_decide_2758_ == 0)
{
lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2767_; uint32_t v___x_2768_; uint32_t v___x_2769_; uint8_t v___x_2770_; 
lean_inc(v_startInclusive_2754_);
lean_inc_ref(v_str_2753_);
v___x_2759_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2759_, 0, v_str_2753_);
lean_ctor_set(v___x_2759_, 1, v_startInclusive_2754_);
lean_ctor_set(v___x_2759_, 2, v___x_2755_);
v___x_2760_ = lean_unsigned_to_nat(1u);
v___x_2761_ = lean_nat_sub(v___x_2756_, v___x_2760_);
lean_dec(v___x_2756_);
v___x_2762_ = l_String_Slice_posLE(v___x_2759_, v___x_2761_);
lean_dec_ref_known(v___x_2759_, 3);
v___x_2767_ = lean_nat_add(v_startInclusive_2754_, v___x_2762_);
v___x_2768_ = lean_string_utf8_get_fast(v_str_2753_, v___x_2767_);
lean_dec(v___x_2767_);
v___x_2769_ = 32;
v___x_2770_ = lean_uint32_dec_eq(v___x_2768_, v___x_2769_);
if (v___x_2770_ == 0)
{
uint32_t v___x_2771_; uint8_t v___x_2772_; 
v___x_2771_ = 9;
v___x_2772_ = lean_uint32_dec_eq(v___x_2768_, v___x_2771_);
if (v___x_2772_ == 0)
{
uint32_t v___x_2773_; uint8_t v___x_2774_; 
v___x_2773_ = 13;
v___x_2774_ = lean_uint32_dec_eq(v___x_2768_, v___x_2773_);
if (v___x_2774_ == 0)
{
uint32_t v___x_2775_; uint8_t v___x_2776_; 
v___x_2775_ = 10;
v___x_2776_ = lean_uint32_dec_eq(v___x_2768_, v___x_2775_);
if (v___x_2776_ == 0)
{
lean_dec(v___x_2762_);
return v_pos_2752_;
}
else
{
goto v___jp_2763_;
}
}
else
{
goto v___jp_2763_;
}
}
else
{
goto v___jp_2763_;
}
}
else
{
goto v___jp_2763_;
}
v___jp_2763_:
{
lean_object* v___x_2764_; uint8_t v___x_2765_; 
v___x_2764_ = lean_nat_add(v___x_2762_, v___x_2760_);
v___x_2765_ = lean_nat_dec_le(v___x_2764_, v_pos_2752_);
lean_dec(v___x_2764_);
if (v___x_2765_ == 0)
{
lean_dec(v___x_2762_);
return v_pos_2752_;
}
else
{
lean_dec(v_pos_2752_);
v_pos_2752_ = v___x_2762_;
goto _start;
}
}
}
else
{
lean_dec(v___x_2756_);
lean_dec(v___x_2755_);
return v_pos_2752_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00String_Slice_trimAscii_spec__1___boxed(lean_object* v_s_2777_, lean_object* v_pos_2778_){
_start:
{
lean_object* v_res_2779_; 
v_res_2779_ = l_String_Slice_Pos_revSkipWhile___at___00String_Slice_trimAscii_spec__1(v_s_2777_, v_pos_2778_);
lean_dec_ref(v_s_2777_);
return v_res_2779_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_trimAscii(lean_object* v_s_2780_){
_start:
{
lean_object* v_str_2781_; lean_object* v_startInclusive_2782_; lean_object* v_endExclusive_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2787_; uint8_t v_isShared_2788_; uint8_t v_isSharedCheck_2797_; 
v_str_2781_ = lean_ctor_get(v_s_2780_, 0);
lean_inc_ref(v_str_2781_);
v_startInclusive_2782_ = lean_ctor_get(v_s_2780_, 1);
lean_inc(v_startInclusive_2782_);
v_endExclusive_2783_ = lean_ctor_get(v_s_2780_, 2);
lean_inc(v_endExclusive_2783_);
v___x_2784_ = lean_unsigned_to_nat(0u);
v___x_2785_ = l_String_Slice_Pos_skipWhile___at___00String_Slice_trimAscii_spec__0(v_s_2780_, v___x_2784_);
v_isSharedCheck_2797_ = !lean_is_exclusive(v_s_2780_);
if (v_isSharedCheck_2797_ == 0)
{
lean_object* v_unused_2798_; lean_object* v_unused_2799_; lean_object* v_unused_2800_; 
v_unused_2798_ = lean_ctor_get(v_s_2780_, 2);
lean_dec(v_unused_2798_);
v_unused_2799_ = lean_ctor_get(v_s_2780_, 1);
lean_dec(v_unused_2799_);
v_unused_2800_ = lean_ctor_get(v_s_2780_, 0);
lean_dec(v_unused_2800_);
v___x_2787_ = v_s_2780_;
v_isShared_2788_ = v_isSharedCheck_2797_;
goto v_resetjp_2786_;
}
else
{
lean_dec(v_s_2780_);
v___x_2787_ = lean_box(0);
v_isShared_2788_ = v_isSharedCheck_2797_;
goto v_resetjp_2786_;
}
v_resetjp_2786_:
{
lean_object* v___x_2789_; lean_object* v___x_2791_; 
v___x_2789_ = lean_nat_add(v_startInclusive_2782_, v___x_2785_);
lean_dec(v___x_2785_);
lean_dec(v_startInclusive_2782_);
lean_inc(v_endExclusive_2783_);
lean_inc(v___x_2789_);
lean_inc_ref(v_str_2781_);
if (v_isShared_2788_ == 0)
{
lean_ctor_set(v___x_2787_, 1, v___x_2789_);
v___x_2791_ = v___x_2787_;
goto v_reusejp_2790_;
}
else
{
lean_object* v_reuseFailAlloc_2796_; 
v_reuseFailAlloc_2796_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2796_, 0, v_str_2781_);
lean_ctor_set(v_reuseFailAlloc_2796_, 1, v___x_2789_);
lean_ctor_set(v_reuseFailAlloc_2796_, 2, v_endExclusive_2783_);
v___x_2791_ = v_reuseFailAlloc_2796_;
goto v_reusejp_2790_;
}
v_reusejp_2790_:
{
lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; 
v___x_2792_ = lean_nat_sub(v_endExclusive_2783_, v___x_2789_);
lean_dec(v_endExclusive_2783_);
v___x_2793_ = l_String_Slice_Pos_revSkipWhile___at___00String_Slice_trimAscii_spec__1(v___x_2791_, v___x_2792_);
lean_dec_ref(v___x_2791_);
v___x_2794_ = lean_nat_add(v___x_2789_, v___x_2793_);
lean_dec(v___x_2793_);
v___x_2795_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2795_, 0, v_str_2781_);
lean_ctor_set(v___x_2795_, 1, v___x_2789_);
lean_ctor_set(v___x_2795_, 2, v___x_2794_);
return v___x_2795_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_lines_lineMap(lean_object* v_s_2801_){
_start:
{
lean_object* v_str_2802_; lean_object* v_startInclusive_2803_; lean_object* v_endExclusive_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; uint8_t v_decide_2807_; 
v_str_2802_ = lean_ctor_get(v_s_2801_, 0);
v_startInclusive_2803_ = lean_ctor_get(v_s_2801_, 1);
v_endExclusive_2804_ = lean_ctor_get(v_s_2801_, 2);
v___x_2805_ = lean_nat_sub(v_endExclusive_2804_, v_startInclusive_2803_);
v___x_2806_ = lean_unsigned_to_nat(0u);
v_decide_2807_ = lean_nat_dec_eq(v___x_2805_, v___x_2806_);
if (v_decide_2807_ == 0)
{
uint32_t v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; uint32_t v___x_2813_; uint8_t v___x_2814_; 
v___x_2808_ = 10;
v___x_2809_ = lean_unsigned_to_nat(1u);
v___x_2810_ = lean_nat_sub(v___x_2805_, v___x_2809_);
lean_dec(v___x_2805_);
v___x_2811_ = l_String_Slice_posLE(v_s_2801_, v___x_2810_);
v___x_2812_ = lean_nat_add(v_startInclusive_2803_, v___x_2811_);
lean_dec(v___x_2811_);
v___x_2813_ = lean_string_utf8_get_fast(v_str_2802_, v___x_2812_);
v___x_2814_ = lean_uint32_dec_eq(v___x_2813_, v___x_2808_);
if (v___x_2814_ == 0)
{
lean_dec(v___x_2812_);
return v_s_2801_;
}
else
{
lean_object* v___x_2816_; uint8_t v_isShared_2817_; uint8_t v_isSharedCheck_2830_; 
lean_inc(v_startInclusive_2803_);
lean_inc_ref(v_str_2802_);
v_isSharedCheck_2830_ = !lean_is_exclusive(v_s_2801_);
if (v_isSharedCheck_2830_ == 0)
{
lean_object* v_unused_2831_; lean_object* v_unused_2832_; lean_object* v_unused_2833_; 
v_unused_2831_ = lean_ctor_get(v_s_2801_, 2);
lean_dec(v_unused_2831_);
v_unused_2832_ = lean_ctor_get(v_s_2801_, 1);
lean_dec(v_unused_2832_);
v_unused_2833_ = lean_ctor_get(v_s_2801_, 0);
lean_dec(v_unused_2833_);
v___x_2816_ = v_s_2801_;
v_isShared_2817_ = v_isSharedCheck_2830_;
goto v_resetjp_2815_;
}
else
{
lean_dec(v_s_2801_);
v___x_2816_ = lean_box(0);
v_isShared_2817_ = v_isSharedCheck_2830_;
goto v_resetjp_2815_;
}
v_resetjp_2815_:
{
lean_object* v___x_2819_; 
lean_inc(v___x_2812_);
lean_inc(v_startInclusive_2803_);
lean_inc_ref(v_str_2802_);
if (v_isShared_2817_ == 0)
{
lean_ctor_set(v___x_2816_, 2, v___x_2812_);
v___x_2819_ = v___x_2816_;
goto v_reusejp_2818_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v_str_2802_);
lean_ctor_set(v_reuseFailAlloc_2829_, 1, v_startInclusive_2803_);
lean_ctor_set(v_reuseFailAlloc_2829_, 2, v___x_2812_);
v___x_2819_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2818_;
}
v_reusejp_2818_:
{
lean_object* v___x_2820_; uint8_t v_decide_2821_; 
v___x_2820_ = lean_nat_sub(v___x_2812_, v_startInclusive_2803_);
lean_dec(v___x_2812_);
v_decide_2821_ = lean_nat_dec_eq(v___x_2820_, v___x_2806_);
if (v_decide_2821_ == 0)
{
uint32_t v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; uint32_t v___x_2826_; uint8_t v___x_2827_; 
v___x_2822_ = 13;
v___x_2823_ = lean_nat_sub(v___x_2820_, v___x_2809_);
lean_dec(v___x_2820_);
v___x_2824_ = l_String_Slice_posLE(v___x_2819_, v___x_2823_);
v___x_2825_ = lean_nat_add(v_startInclusive_2803_, v___x_2824_);
lean_dec(v___x_2824_);
v___x_2826_ = lean_string_utf8_get_fast(v_str_2802_, v___x_2825_);
v___x_2827_ = lean_uint32_dec_eq(v___x_2826_, v___x_2822_);
if (v___x_2827_ == 0)
{
lean_dec(v___x_2825_);
lean_dec(v_startInclusive_2803_);
lean_dec_ref(v_str_2802_);
return v___x_2819_;
}
else
{
lean_object* v___x_2828_; 
lean_dec_ref(v___x_2819_);
v___x_2828_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2828_, 0, v_str_2802_);
lean_ctor_set(v___x_2828_, 1, v_startInclusive_2803_);
lean_ctor_set(v___x_2828_, 2, v___x_2825_);
return v___x_2828_;
}
}
else
{
lean_dec(v___x_2820_);
lean_dec(v_startInclusive_2803_);
lean_dec_ref(v_str_2802_);
return v___x_2819_;
}
}
}
}
}
else
{
lean_dec(v___x_2805_);
return v_s_2801_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg(){
_start:
{
lean_object* v___x_2837_; 
v___x_2837_ = ((lean_object*)(l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg___closed__0));
return v___x_2837_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg___boxed(lean_object* v___dummy_2838_){
_start:
{
lean_object* v_res_2839_; 
v_res_2839_ = l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg();
return v_res_2839_;
}
}
static lean_object* _init_l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2840_; 
v___x_2840_ = l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg();
return v___x_2840_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0(lean_object* v_s_2841_){
_start:
{
lean_object* v___x_2842_; 
v___x_2842_ = lean_obj_once(&l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0, &l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0_once, _init_l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0);
return v___x_2842_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___boxed(lean_object* v_s_2843_){
_start:
{
lean_object* v_res_2844_; 
v_res_2844_ = l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0(v_s_2843_);
lean_dec_ref(v_s_2843_);
return v_res_2844_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_lines(lean_object* v_s_2845_){
_start:
{
lean_object* v___x_2846_; 
v___x_2846_ = lean_obj_once(&l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0, &l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0_once, _init_l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0);
return v___x_2846_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_lines___boxed(lean_object* v_s_2847_){
_start:
{
lean_object* v_res_2848_; 
v_res_2848_ = l_String_Slice_lines(v_s_2847_);
lean_dec_ref(v_s_2847_);
return v_res_2848_;
}
}
lean_object* runtime_initialize_Init_Data_String_Slice_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Pattern(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_ToSlice(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Subslice(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Combinators_FilterMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Iter_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Loop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Termination(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_String_Slice_Pattern(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Slice_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_ToSlice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Subslice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Combinators_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Iter_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Termination(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_String_Slice_Pattern(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Slice_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Pattern(uint8_t builtin);
lean_object* initialize_Init_Data_String_ToSlice(uint8_t builtin);
lean_object* initialize_Init_Data_String_Subslice(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Combinators_FilterMap(uint8_t builtin);
lean_object* initialize_Init_Data_String_Iter_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Loop(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_String_Termination(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_String_Slice_Pattern(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Slice_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_ToSlice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Subslice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Combinators_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Iter_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Termination(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Slice_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_String_Slice_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_String_Slice_Pattern(builtin);
}
#ifdef __cplusplus
}
#endif
