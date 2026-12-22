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
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation___redArg(){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = lean_box(0);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation___redArg___boxed(lean_object* v___dummy_240_){
_start:
{
lean_object* v_res_241_; 
v_res_241_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation___redArg();
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation(lean_object* v_00_u03c1_242_, lean_object* v_00_u03c3_243_, lean_object* v_inst_244_, lean_object* v_pat_245_, lean_object* v_inst_246_, lean_object* v_s_247_, lean_object* v_inst_248_){
_start:
{
lean_object* v___x_249_; 
v___x_249_ = lean_box(0);
return v___x_249_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation___boxed(lean_object* v_00_u03c1_250_, lean_object* v_00_u03c3_251_, lean_object* v_inst_252_, lean_object* v_pat_253_, lean_object* v_inst_254_, lean_object* v_s_255_, lean_object* v_inst_256_){
_start:
{
lean_object* v_res_257_; 
v_res_257_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitIterator_finitenessRelation(v_00_u03c1_250_, v_00_u03c3_251_, v_inst_252_, v_pat_253_, v_inst_254_, v_s_255_, v_inst_256_);
lean_dec_ref(v_s_255_);
lean_dec(v_inst_254_);
lean_dec(v_pat_253_);
lean_dec(v_inst_252_);
return v_res_257_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__0(lean_object* v_toPure_258_, lean_object* v_recur_259_, lean_object* v_it_260_, lean_object* v_____do__lift_261_){
_start:
{
if (lean_obj_tag(v_____do__lift_261_) == 0)
{
lean_object* v_a_262_; lean_object* v___x_263_; 
lean_dec(v_it_260_);
lean_dec(v_recur_259_);
v_a_262_ = lean_ctor_get(v_____do__lift_261_, 0);
lean_inc(v_a_262_);
lean_dec_ref_known(v_____do__lift_261_, 1);
v___x_263_ = lean_apply_2(v_toPure_258_, lean_box(0), v_a_262_);
return v___x_263_;
}
else
{
lean_object* v_a_264_; lean_object* v___x_265_; 
lean_dec(v_toPure_258_);
v_a_264_ = lean_ctor_get(v_____do__lift_261_, 0);
lean_inc(v_a_264_);
lean_dec_ref_known(v_____do__lift_261_, 1);
v___x_265_ = lean_apply_4(v_recur_259_, v_it_260_, v_a_264_, lean_box(0), lean_box(0));
return v___x_265_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__1(lean_object* v_toPure_266_, lean_object* v_recur_267_, lean_object* v___y_268_, lean_object* v_acc_269_, lean_object* v_toBind_270_, lean_object* v_s_271_){
_start:
{
switch(lean_obj_tag(v_s_271_))
{
case 0:
{
lean_object* v_it_272_; lean_object* v_out_273_; lean_object* v___f_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v_it_272_ = lean_ctor_get(v_s_271_, 0);
lean_inc(v_it_272_);
v_out_273_ = lean_ctor_get(v_s_271_, 1);
lean_inc(v_out_273_);
lean_dec_ref_known(v_s_271_, 2);
v___f_274_ = lean_alloc_closure((void*)(l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__0), 4, 3);
lean_closure_set(v___f_274_, 0, v_toPure_266_);
lean_closure_set(v___f_274_, 1, v_recur_267_);
lean_closure_set(v___f_274_, 2, v_it_272_);
v___x_275_ = lean_apply_3(v___y_268_, v_out_273_, lean_box(0), v_acc_269_);
v___x_276_ = lean_apply_4(v_toBind_270_, lean_box(0), lean_box(0), v___x_275_, v___f_274_);
return v___x_276_;
}
case 1:
{
lean_object* v_it_277_; lean_object* v___x_278_; 
lean_dec(v_toBind_270_);
lean_dec(v___y_268_);
lean_dec(v_toPure_266_);
v_it_277_ = lean_ctor_get(v_s_271_, 0);
lean_inc(v_it_277_);
lean_dec_ref_known(v_s_271_, 1);
v___x_278_ = lean_apply_4(v_recur_267_, v_it_277_, v_acc_269_, lean_box(0), lean_box(0));
return v___x_278_;
}
default: 
{
lean_object* v___x_279_; 
lean_dec(v_toBind_270_);
lean_dec(v___y_268_);
lean_dec(v_recur_267_);
v___x_279_ = lean_apply_2(v_toPure_266_, lean_box(0), v_acc_269_);
return v___x_279_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__2(lean_object* v_toPure_280_, lean_object* v___y_281_, lean_object* v_toBind_282_, lean_object* v_inst_283_, lean_object* v_s_284_, lean_object* v_lift_285_, lean_object* v_it_286_, lean_object* v_acc_287_, lean_object* v_hP_288_, lean_object* v_recur_289_){
_start:
{
lean_object* v___f_290_; 
v___f_290_ = lean_alloc_closure((void*)(l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__1), 6, 5);
lean_closure_set(v___f_290_, 0, v_toPure_280_);
lean_closure_set(v___f_290_, 1, v_recur_289_);
lean_closure_set(v___f_290_, 2, v___y_281_);
lean_closure_set(v___f_290_, 3, v_acc_287_);
lean_closure_set(v___f_290_, 4, v_toBind_282_);
if (lean_obj_tag(v_it_286_) == 0)
{
lean_object* v_currPos_291_; lean_object* v_searcher_292_; lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_339_; 
v_currPos_291_ = lean_ctor_get(v_it_286_, 0);
v_searcher_292_ = lean_ctor_get(v_it_286_, 1);
v_isSharedCheck_339_ = !lean_is_exclusive(v_it_286_);
if (v_isSharedCheck_339_ == 0)
{
v___x_294_ = v_it_286_;
v_isShared_295_ = v_isSharedCheck_339_;
goto v_resetjp_293_;
}
else
{
lean_inc(v_searcher_292_);
lean_inc(v_currPos_291_);
lean_dec(v_it_286_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_339_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
lean_object* v___x_296_; 
lean_inc_ref(v_s_284_);
v___x_296_ = lean_apply_2(v_inst_283_, v_s_284_, v_searcher_292_);
switch(lean_obj_tag(v___x_296_))
{
case 0:
{
lean_object* v_out_297_; 
v_out_297_ = lean_ctor_get(v___x_296_, 1);
lean_inc(v_out_297_);
if (lean_obj_tag(v_out_297_) == 0)
{
lean_object* v_it_298_; lean_object* v___x_300_; 
lean_dec_ref_known(v_out_297_, 2);
lean_dec_ref(v_s_284_);
v_it_298_ = lean_ctor_get(v___x_296_, 0);
lean_inc(v_it_298_);
lean_dec_ref_known(v___x_296_, 2);
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 1, v_it_298_);
v___x_300_ = v___x_294_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v_currPos_291_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v_it_298_);
v___x_300_ = v_reuseFailAlloc_303_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_301_, 0, v___x_300_);
v___x_302_ = lean_apply_4(v_lift_285_, lean_box(0), lean_box(0), v___f_290_, v___x_301_);
return v___x_302_;
}
}
else
{
lean_object* v_it_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_318_; 
v_it_304_ = lean_ctor_get(v___x_296_, 0);
v_isSharedCheck_318_ = !lean_is_exclusive(v___x_296_);
if (v_isSharedCheck_318_ == 0)
{
lean_object* v_unused_319_; 
v_unused_319_ = lean_ctor_get(v___x_296_, 1);
lean_dec(v_unused_319_);
v___x_306_ = v___x_296_;
v_isShared_307_ = v_isSharedCheck_318_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_it_304_);
lean_dec(v___x_296_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_318_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v_startPos_308_; lean_object* v_endPos_309_; lean_object* v_slice_310_; lean_object* v_nextIt_312_; 
v_startPos_308_ = lean_ctor_get(v_out_297_, 0);
lean_inc(v_startPos_308_);
v_endPos_309_ = lean_ctor_get(v_out_297_, 1);
lean_inc(v_endPos_309_);
lean_dec_ref_known(v_out_297_, 2);
v_slice_310_ = l_String_Slice_subslice_x21(v_s_284_, v_currPos_291_, v_startPos_308_);
lean_dec_ref(v_s_284_);
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 1, v_it_304_);
lean_ctor_set(v___x_294_, 0, v_endPos_309_);
v_nextIt_312_ = v___x_294_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v_endPos_309_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v_it_304_);
v_nextIt_312_ = v_reuseFailAlloc_317_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
lean_object* v___x_314_; 
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 1, v_slice_310_);
lean_ctor_set(v___x_306_, 0, v_nextIt_312_);
v___x_314_ = v___x_306_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v_nextIt_312_);
lean_ctor_set(v_reuseFailAlloc_316_, 1, v_slice_310_);
v___x_314_ = v_reuseFailAlloc_316_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
lean_object* v___x_315_; 
v___x_315_ = lean_apply_4(v_lift_285_, lean_box(0), lean_box(0), v___f_290_, v___x_314_);
return v___x_315_;
}
}
}
}
}
case 1:
{
lean_object* v_it_320_; lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_331_; 
lean_dec_ref(v_s_284_);
v_it_320_ = lean_ctor_get(v___x_296_, 0);
v_isSharedCheck_331_ = !lean_is_exclusive(v___x_296_);
if (v_isSharedCheck_331_ == 0)
{
v___x_322_ = v___x_296_;
v_isShared_323_ = v_isSharedCheck_331_;
goto v_resetjp_321_;
}
else
{
lean_inc(v_it_320_);
lean_dec(v___x_296_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_331_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
lean_object* v___x_325_; 
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 1, v_it_320_);
v___x_325_ = v___x_294_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v_currPos_291_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_it_320_);
v___x_325_ = v_reuseFailAlloc_330_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
lean_object* v___x_327_; 
if (v_isShared_323_ == 0)
{
lean_ctor_set(v___x_322_, 0, v___x_325_);
v___x_327_ = v___x_322_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v___x_325_);
v___x_327_ = v_reuseFailAlloc_329_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
lean_object* v___x_328_; 
v___x_328_ = lean_apply_4(v_lift_285_, lean_box(0), lean_box(0), v___f_290_, v___x_327_);
return v___x_328_;
}
}
}
}
default: 
{
lean_object* v_startInclusive_332_; lean_object* v_endExclusive_333_; lean_object* v___x_334_; lean_object* v_slice_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
lean_del_object(v___x_294_);
v_startInclusive_332_ = lean_ctor_get(v_s_284_, 1);
lean_inc(v_startInclusive_332_);
v_endExclusive_333_ = lean_ctor_get(v_s_284_, 2);
lean_inc(v_endExclusive_333_);
lean_dec_ref(v_s_284_);
v___x_334_ = lean_nat_sub(v_endExclusive_333_, v_startInclusive_332_);
lean_dec(v_startInclusive_332_);
lean_dec(v_endExclusive_333_);
v_slice_335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_slice_335_, 0, v_currPos_291_);
lean_ctor_set(v_slice_335_, 1, v___x_334_);
v___x_336_ = lean_box(1);
v___x_337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_337_, 0, v___x_336_);
lean_ctor_set(v___x_337_, 1, v_slice_335_);
v___x_338_ = lean_apply_4(v_lift_285_, lean_box(0), lean_box(0), v___f_290_, v___x_337_);
return v___x_338_;
}
}
}
}
else
{
lean_object* v___x_340_; lean_object* v___x_341_; 
lean_dec_ref(v_s_284_);
lean_dec(v_inst_283_);
v___x_340_ = lean_box(2);
v___x_341_ = lean_apply_4(v_lift_285_, lean_box(0), lean_box(0), v___f_290_, v___x_340_);
return v___x_341_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__3(lean_object* v_inst_342_, lean_object* v_inst_343_, lean_object* v_s_344_, lean_object* v_lift_345_, lean_object* v_00_u03b3_346_, lean_object* v_Pl_347_, lean_object* v_it_348_, lean_object* v_init_349_, lean_object* v___y_350_){
_start:
{
lean_object* v_toApplicative_351_; lean_object* v_toBind_352_; lean_object* v_toPure_353_; lean_object* v___f_354_; lean_object* v___x_355_; 
v_toApplicative_351_ = lean_ctor_get(v_inst_342_, 0);
lean_inc_ref(v_toApplicative_351_);
v_toBind_352_ = lean_ctor_get(v_inst_342_, 1);
lean_inc(v_toBind_352_);
lean_dec_ref(v_inst_342_);
v_toPure_353_ = lean_ctor_get(v_toApplicative_351_, 1);
lean_inc(v_toPure_353_);
lean_dec_ref(v_toApplicative_351_);
v___f_354_ = lean_alloc_closure((void*)(l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__2), 10, 6);
lean_closure_set(v___f_354_, 0, v_toPure_353_);
lean_closure_set(v___f_354_, 1, v___y_350_);
lean_closure_set(v___f_354_, 2, v_toBind_352_);
lean_closure_set(v___f_354_, 3, v_inst_343_);
lean_closure_set(v___f_354_, 4, v_s_344_);
lean_closure_set(v___f_354_, 5, v_lift_345_);
v___x_355_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_354_, v_it_348_, v_init_349_, lean_box(0));
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg(lean_object* v_inst_356_, lean_object* v_s_357_, lean_object* v_inst_358_){
_start:
{
lean_object* v___f_359_; 
v___f_359_ = lean_alloc_closure((void*)(l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__3), 9, 3);
lean_closure_set(v___f_359_, 0, v_inst_358_);
lean_closure_set(v___f_359_, 1, v_inst_356_);
lean_closure_set(v___f_359_, 2, v_s_357_);
return v___f_359_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad(lean_object* v_00_u03c1_360_, lean_object* v_00_u03c3_361_, lean_object* v_inst_362_, lean_object* v_pat_363_, lean_object* v_inst_364_, lean_object* v_n_365_, lean_object* v_s_366_, lean_object* v_inst_367_){
_start:
{
lean_object* v___f_368_; 
v___f_368_ = lean_alloc_closure((void*)(l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___redArg___lam__3), 9, 3);
lean_closure_set(v___f_368_, 0, v_inst_367_);
lean_closure_set(v___f_368_, 1, v_inst_362_);
lean_closure_set(v___f_368_, 2, v_s_366_);
return v___f_368_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad___boxed(lean_object* v_00_u03c1_369_, lean_object* v_00_u03c3_370_, lean_object* v_inst_371_, lean_object* v_pat_372_, lean_object* v_inst_373_, lean_object* v_n_374_, lean_object* v_s_375_, lean_object* v_inst_376_){
_start:
{
lean_object* v_res_377_; 
v_res_377_ = l_String_Slice_SplitIterator_instIteratorLoopIdSubsliceOfMonad(v_00_u03c1_369_, v_00_u03c3_370_, v_inst_371_, v_pat_372_, v_inst_373_, v_n_374_, v_s_375_, v_inst_376_);
lean_dec(v_inst_373_);
lean_dec(v_pat_372_);
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___redArg(lean_object* v_s_378_, lean_object* v_inst_379_){
_start:
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_380_ = lean_unsigned_to_nat(0u);
v___x_381_ = lean_apply_1(v_inst_379_, v_s_378_);
v___x_382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_382_, 0, v___x_380_);
lean_ctor_set(v___x_382_, 1, v___x_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice(lean_object* v_00_u03c1_383_, lean_object* v_00_u03c3_384_, lean_object* v_s_385_, lean_object* v_pat_386_, lean_object* v_inst_387_){
_start:
{
lean_object* v___x_388_; 
v___x_388_ = l_String_Slice_splitToSubslice___redArg(v_s_385_, v_inst_387_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___boxed(lean_object* v_00_u03c1_389_, lean_object* v_00_u03c3_390_, lean_object* v_s_391_, lean_object* v_pat_392_, lean_object* v_inst_393_){
_start:
{
lean_object* v_res_394_; 
v_res_394_ = l_String_Slice_splitToSubslice(v_00_u03c1_389_, v_00_u03c3_390_, v_s_391_, v_pat_392_, v_inst_393_);
lean_dec(v_pat_392_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_split___redArg(lean_object* v_s_395_, lean_object* v_inst_396_){
_start:
{
lean_object* v___x_397_; 
v___x_397_ = l_String_Slice_splitToSubslice___redArg(v_s_395_, v_inst_396_);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_split(lean_object* v_00_u03c1_398_, lean_object* v_00_u03c3_399_, lean_object* v_inst_400_, lean_object* v_s_401_, lean_object* v_pat_402_, lean_object* v_inst_403_){
_start:
{
lean_object* v___x_404_; 
v___x_404_ = l_String_Slice_splitToSubslice___redArg(v_s_401_, v_inst_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_split___boxed(lean_object* v_00_u03c1_405_, lean_object* v_00_u03c3_406_, lean_object* v_inst_407_, lean_object* v_s_408_, lean_object* v_pat_409_, lean_object* v_inst_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l_String_Slice_split(v_00_u03c1_405_, v_00_u03c3_406_, v_inst_407_, v_s_408_, v_pat_409_, v_inst_410_);
lean_dec(v_pat_409_);
lean_dec(v_inst_407_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorIdx___impl___redArg(lean_object* v_x_412_){
_start:
{
lean_object* v___x_413_; 
v___x_413_ = lean_obj_tag_nat(v_x_412_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorIdx___impl___redArg___boxed(lean_object* v_x_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l_String_Slice_SplitInclusiveIterator_ctorIdx___impl___redArg(v_x_414_);
lean_dec(v_x_414_);
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorIdx___impl(lean_object* v_00_u03c3_416_, lean_object* v_00_u03c1_417_, lean_object* v_pat_418_, lean_object* v_s_419_, lean_object* v_inst_420_, lean_object* v_x_421_){
_start:
{
lean_object* v___x_422_; 
v___x_422_ = lean_obj_tag_nat(v_x_421_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorIdx___impl___boxed(lean_object* v_00_u03c3_423_, lean_object* v_00_u03c1_424_, lean_object* v_pat_425_, lean_object* v_s_426_, lean_object* v_inst_427_, lean_object* v_x_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = l_String_Slice_SplitInclusiveIterator_ctorIdx___impl(v_00_u03c3_423_, v_00_u03c1_424_, v_pat_425_, v_s_426_, v_inst_427_, v_x_428_);
lean_dec(v_x_428_);
lean_dec(v_inst_427_);
lean_dec_ref(v_s_426_);
lean_dec(v_pat_425_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(lean_object* v_t_430_, lean_object* v_k_431_){
_start:
{
if (lean_obj_tag(v_t_430_) == 0)
{
lean_object* v_currPos_432_; lean_object* v_searcher_433_; lean_object* v___x_434_; 
v_currPos_432_ = lean_ctor_get(v_t_430_, 0);
lean_inc(v_currPos_432_);
v_searcher_433_ = lean_ctor_get(v_t_430_, 1);
lean_inc(v_searcher_433_);
lean_dec_ref_known(v_t_430_, 2);
v___x_434_ = lean_apply_2(v_k_431_, v_currPos_432_, v_searcher_433_);
return v___x_434_;
}
else
{
return v_k_431_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorElim(lean_object* v_00_u03c3_435_, lean_object* v_00_u03c1_436_, lean_object* v_pat_437_, lean_object* v_s_438_, lean_object* v_inst_439_, lean_object* v_motive_440_, lean_object* v_ctorIdx_441_, lean_object* v_t_442_, lean_object* v_h_443_, lean_object* v_k_444_){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(v_t_442_, v_k_444_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_ctorElim___boxed(lean_object* v_00_u03c3_446_, lean_object* v_00_u03c1_447_, lean_object* v_pat_448_, lean_object* v_s_449_, lean_object* v_inst_450_, lean_object* v_motive_451_, lean_object* v_ctorIdx_452_, lean_object* v_t_453_, lean_object* v_h_454_, lean_object* v_k_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l_String_Slice_SplitInclusiveIterator_ctorElim(v_00_u03c3_446_, v_00_u03c1_447_, v_pat_448_, v_s_449_, v_inst_450_, v_motive_451_, v_ctorIdx_452_, v_t_453_, v_h_454_, v_k_455_);
lean_dec(v_ctorIdx_452_);
lean_dec(v_inst_450_);
lean_dec_ref(v_s_449_);
lean_dec(v_pat_448_);
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_operating_elim___redArg(lean_object* v_t_457_, lean_object* v_operating_458_){
_start:
{
lean_object* v___x_459_; 
v___x_459_ = l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(v_t_457_, v_operating_458_);
return v___x_459_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_operating_elim(lean_object* v_00_u03c3_460_, lean_object* v_00_u03c1_461_, lean_object* v_pat_462_, lean_object* v_s_463_, lean_object* v_inst_464_, lean_object* v_motive_465_, lean_object* v_t_466_, lean_object* v_h_467_, lean_object* v_operating_468_){
_start:
{
lean_object* v___x_469_; 
v___x_469_ = l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(v_t_466_, v_operating_468_);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_operating_elim___boxed(lean_object* v_00_u03c3_470_, lean_object* v_00_u03c1_471_, lean_object* v_pat_472_, lean_object* v_s_473_, lean_object* v_inst_474_, lean_object* v_motive_475_, lean_object* v_t_476_, lean_object* v_h_477_, lean_object* v_operating_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l_String_Slice_SplitInclusiveIterator_operating_elim(v_00_u03c3_470_, v_00_u03c1_471_, v_pat_472_, v_s_473_, v_inst_474_, v_motive_475_, v_t_476_, v_h_477_, v_operating_478_);
lean_dec(v_inst_474_);
lean_dec_ref(v_s_473_);
lean_dec(v_pat_472_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_atEnd_elim___redArg(lean_object* v_t_480_, lean_object* v_atEnd_481_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(v_t_480_, v_atEnd_481_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_atEnd_elim(lean_object* v_00_u03c3_483_, lean_object* v_00_u03c1_484_, lean_object* v_pat_485_, lean_object* v_s_486_, lean_object* v_inst_487_, lean_object* v_motive_488_, lean_object* v_t_489_, lean_object* v_h_490_, lean_object* v_atEnd_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_String_Slice_SplitInclusiveIterator_ctorElim___redArg(v_t_489_, v_atEnd_491_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_atEnd_elim___boxed(lean_object* v_00_u03c3_493_, lean_object* v_00_u03c1_494_, lean_object* v_pat_495_, lean_object* v_s_496_, lean_object* v_inst_497_, lean_object* v_motive_498_, lean_object* v_t_499_, lean_object* v_h_500_, lean_object* v_atEnd_501_){
_start:
{
lean_object* v_res_502_; 
v_res_502_ = l_String_Slice_SplitInclusiveIterator_atEnd_elim(v_00_u03c3_493_, v_00_u03c1_494_, v_pat_495_, v_s_496_, v_inst_497_, v_motive_498_, v_t_499_, v_h_500_, v_atEnd_501_);
lean_dec(v_inst_497_);
lean_dec_ref(v_s_496_);
lean_dec(v_pat_495_);
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator_default___redArg(){
_start:
{
lean_object* v___x_504_; 
v___x_504_ = lean_box(1);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator_default___redArg___boxed(lean_object* v___dummy_505_){
_start:
{
lean_object* v_res_506_; 
v_res_506_ = l_String_Slice_instInhabitedSplitInclusiveIterator_default___redArg();
return v_res_506_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator_default(lean_object* v_00_u03c3_507_, lean_object* v_00_u03c1_508_, lean_object* v_pat_509_, lean_object* v_s_510_, lean_object* v_inst_511_){
_start:
{
lean_object* v___x_512_; 
v___x_512_ = lean_box(1);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator_default___boxed(lean_object* v_00_u03c3_513_, lean_object* v_00_u03c1_514_, lean_object* v_pat_515_, lean_object* v_s_516_, lean_object* v_inst_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = l_String_Slice_instInhabitedSplitInclusiveIterator_default(v_00_u03c3_513_, v_00_u03c1_514_, v_pat_515_, v_s_516_, v_inst_517_);
lean_dec(v_inst_517_);
lean_dec_ref(v_s_516_);
lean_dec(v_pat_515_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator___redArg(){
_start:
{
lean_object* v___x_520_; 
v___x_520_ = lean_box(1);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator___redArg___boxed(lean_object* v___dummy_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l_String_Slice_instInhabitedSplitInclusiveIterator___redArg();
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator(lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = lean_box(1);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedSplitInclusiveIterator___boxed(lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_){
_start:
{
lean_object* v_res_534_; 
v_res_534_ = l_String_Slice_instInhabitedSplitInclusiveIterator(v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_);
lean_dec(v_a_533_);
lean_dec_ref(v_a_532_);
lean_dec(v_a_531_);
return v_res_534_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorId___redArg___lam__0(lean_object* v_inst_535_, lean_object* v_s_536_, lean_object* v_x_537_){
_start:
{
if (lean_obj_tag(v_x_537_) == 0)
{
lean_object* v_currPos_538_; lean_object* v_searcher_539_; lean_object* v___x_541_; uint8_t v_isShared_542_; uint8_t v_isSharedCheck_591_; 
v_currPos_538_ = lean_ctor_get(v_x_537_, 0);
v_searcher_539_ = lean_ctor_get(v_x_537_, 1);
v_isSharedCheck_591_ = !lean_is_exclusive(v_x_537_);
if (v_isSharedCheck_591_ == 0)
{
v___x_541_ = v_x_537_;
v_isShared_542_ = v_isSharedCheck_591_;
goto v_resetjp_540_;
}
else
{
lean_inc(v_searcher_539_);
lean_inc(v_currPos_538_);
lean_dec(v_x_537_);
v___x_541_ = lean_box(0);
v_isShared_542_ = v_isSharedCheck_591_;
goto v_resetjp_540_;
}
v_resetjp_540_:
{
lean_object* v___x_543_; 
lean_inc_ref(v_s_536_);
v___x_543_ = lean_apply_2(v_inst_535_, v_s_536_, v_searcher_539_);
switch(lean_obj_tag(v___x_543_))
{
case 0:
{
lean_object* v_out_544_; 
v_out_544_ = lean_ctor_get(v___x_543_, 1);
lean_inc(v_out_544_);
if (lean_obj_tag(v_out_544_) == 0)
{
lean_object* v_it_545_; lean_object* v___x_547_; 
lean_dec_ref_known(v_out_544_, 2);
lean_dec_ref(v_s_536_);
v_it_545_ = lean_ctor_get(v___x_543_, 0);
lean_inc(v_it_545_);
lean_dec_ref_known(v___x_543_, 2);
if (v_isShared_542_ == 0)
{
lean_ctor_set(v___x_541_, 1, v_it_545_);
v___x_547_ = v___x_541_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_currPos_538_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v_it_545_);
v___x_547_ = v_reuseFailAlloc_549_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
lean_object* v___x_548_; 
v___x_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_548_, 0, v___x_547_);
return v___x_548_;
}
}
else
{
lean_object* v_it_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_562_; 
v_it_550_ = lean_ctor_get(v___x_543_, 0);
v_isSharedCheck_562_ = !lean_is_exclusive(v___x_543_);
if (v_isSharedCheck_562_ == 0)
{
lean_object* v_unused_563_; 
v_unused_563_ = lean_ctor_get(v___x_543_, 1);
lean_dec(v_unused_563_);
v___x_552_ = v___x_543_;
v_isShared_553_ = v_isSharedCheck_562_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_it_550_);
lean_dec(v___x_543_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_562_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
lean_object* v_endPos_554_; lean_object* v_slice_555_; lean_object* v_nextIt_557_; 
v_endPos_554_ = lean_ctor_get(v_out_544_, 1);
lean_inc(v_endPos_554_);
lean_dec_ref_known(v_out_544_, 2);
v_slice_555_ = l_String_Slice_slice_x21(v_s_536_, v_currPos_538_, v_endPos_554_);
lean_dec(v_currPos_538_);
if (v_isShared_542_ == 0)
{
lean_ctor_set(v___x_541_, 1, v_it_550_);
lean_ctor_set(v___x_541_, 0, v_endPos_554_);
v_nextIt_557_ = v___x_541_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v_endPos_554_);
lean_ctor_set(v_reuseFailAlloc_561_, 1, v_it_550_);
v_nextIt_557_ = v_reuseFailAlloc_561_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
lean_object* v___x_559_; 
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 1, v_slice_555_);
lean_ctor_set(v___x_552_, 0, v_nextIt_557_);
v___x_559_ = v___x_552_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v_nextIt_557_);
lean_ctor_set(v_reuseFailAlloc_560_, 1, v_slice_555_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
}
}
}
case 1:
{
lean_object* v_it_564_; lean_object* v___x_566_; uint8_t v_isShared_567_; uint8_t v_isSharedCheck_574_; 
lean_dec_ref(v_s_536_);
v_it_564_ = lean_ctor_get(v___x_543_, 0);
v_isSharedCheck_574_ = !lean_is_exclusive(v___x_543_);
if (v_isSharedCheck_574_ == 0)
{
v___x_566_ = v___x_543_;
v_isShared_567_ = v_isSharedCheck_574_;
goto v_resetjp_565_;
}
else
{
lean_inc(v_it_564_);
lean_dec(v___x_543_);
v___x_566_ = lean_box(0);
v_isShared_567_ = v_isSharedCheck_574_;
goto v_resetjp_565_;
}
v_resetjp_565_:
{
lean_object* v___x_569_; 
if (v_isShared_542_ == 0)
{
lean_ctor_set(v___x_541_, 1, v_it_564_);
v___x_569_ = v___x_541_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v_currPos_538_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v_it_564_);
v___x_569_ = v_reuseFailAlloc_573_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
lean_object* v___x_571_; 
if (v_isShared_567_ == 0)
{
lean_ctor_set(v___x_566_, 0, v___x_569_);
v___x_571_ = v___x_566_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v___x_569_);
v___x_571_ = v_reuseFailAlloc_572_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
return v___x_571_;
}
}
}
}
default: 
{
lean_object* v_str_575_; lean_object* v_startInclusive_576_; lean_object* v_endExclusive_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_590_; 
lean_del_object(v___x_541_);
v_str_575_ = lean_ctor_get(v_s_536_, 0);
v_startInclusive_576_ = lean_ctor_get(v_s_536_, 1);
v_endExclusive_577_ = lean_ctor_get(v_s_536_, 2);
v_isSharedCheck_590_ = !lean_is_exclusive(v_s_536_);
if (v_isSharedCheck_590_ == 0)
{
v___x_579_ = v_s_536_;
v_isShared_580_ = v_isSharedCheck_590_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_endExclusive_577_);
lean_inc(v_startInclusive_576_);
lean_inc(v_str_575_);
lean_dec(v_s_536_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_590_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_581_; uint8_t v_decide_582_; 
v___x_581_ = lean_nat_sub(v_endExclusive_577_, v_startInclusive_576_);
v_decide_582_ = lean_nat_dec_eq(v_currPos_538_, v___x_581_);
lean_dec(v___x_581_);
if (v_decide_582_ == 0)
{
lean_object* v___x_583_; lean_object* v_slice_585_; 
v___x_583_ = lean_nat_add(v_startInclusive_576_, v_currPos_538_);
lean_dec(v_currPos_538_);
lean_dec(v_startInclusive_576_);
if (v_isShared_580_ == 0)
{
lean_ctor_set(v___x_579_, 1, v___x_583_);
v_slice_585_ = v___x_579_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v_str_575_);
lean_ctor_set(v_reuseFailAlloc_588_, 1, v___x_583_);
lean_ctor_set(v_reuseFailAlloc_588_, 2, v_endExclusive_577_);
v_slice_585_ = v_reuseFailAlloc_588_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
lean_object* v___x_586_; lean_object* v___x_587_; 
v___x_586_ = lean_box(1);
v___x_587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_587_, 0, v___x_586_);
lean_ctor_set(v___x_587_, 1, v_slice_585_);
return v___x_587_;
}
}
else
{
lean_object* v___x_589_; 
lean_del_object(v___x_579_);
lean_dec(v_endExclusive_577_);
lean_dec(v_startInclusive_576_);
lean_dec_ref(v_str_575_);
lean_dec(v_currPos_538_);
v___x_589_ = lean_box(2);
return v___x_589_;
}
}
}
}
}
}
else
{
lean_object* v___x_592_; 
lean_dec_ref(v_s_536_);
lean_dec(v_inst_535_);
v___x_592_ = lean_box(2);
return v___x_592_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorId___redArg(lean_object* v_inst_593_, lean_object* v_s_594_){
_start:
{
lean_object* v___f_595_; 
v___f_595_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorId___redArg___lam__0), 3, 2);
lean_closure_set(v___f_595_, 0, v_inst_593_);
lean_closure_set(v___f_595_, 1, v_s_594_);
return v___f_595_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorId(lean_object* v_00_u03c1_596_, lean_object* v_00_u03c3_597_, lean_object* v_inst_598_, lean_object* v_pat_599_, lean_object* v_inst_600_, lean_object* v_s_601_){
_start:
{
lean_object* v___f_602_; 
v___f_602_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorId___redArg___lam__0), 3, 2);
lean_closure_set(v___f_602_, 0, v_inst_598_);
lean_closure_set(v___f_602_, 1, v_s_601_);
return v___f_602_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorId___boxed(lean_object* v_00_u03c1_603_, lean_object* v_00_u03c3_604_, lean_object* v_inst_605_, lean_object* v_pat_606_, lean_object* v_inst_607_, lean_object* v_s_608_){
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l_String_Slice_SplitInclusiveIterator_instIteratorId(v_00_u03c1_603_, v_00_u03c3_604_, v_inst_605_, v_pat_606_, v_inst_607_, v_s_608_);
lean_dec(v_inst_607_);
lean_dec(v_pat_606_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___redArg(lean_object* v_x_610_){
_start:
{
if (lean_obj_tag(v_x_610_) == 0)
{
lean_object* v_searcher_611_; lean_object* v___x_612_; 
v_searcher_611_ = lean_ctor_get(v_x_610_, 1);
lean_inc(v_searcher_611_);
v___x_612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_612_, 0, v_searcher_611_);
return v___x_612_;
}
else
{
lean_object* v___x_613_; 
v___x_613_ = lean_box(0);
return v___x_613_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___redArg___boxed(lean_object* v_x_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___redArg(v_x_614_);
lean_dec(v_x_614_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption(lean_object* v_00_u03c1_616_, lean_object* v_00_u03c3_617_, lean_object* v_pat_618_, lean_object* v_inst_619_, lean_object* v_s_620_, lean_object* v_x_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___redArg(v_x_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption___boxed(lean_object* v_00_u03c1_623_, lean_object* v_00_u03c3_624_, lean_object* v_pat_625_, lean_object* v_inst_626_, lean_object* v_s_627_, lean_object* v_x_628_){
_start:
{
lean_object* v_res_629_; 
v_res_629_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_toOption(v_00_u03c1_623_, v_00_u03c3_624_, v_pat_625_, v_inst_626_, v_s_627_, v_x_628_);
lean_dec(v_x_628_);
lean_dec_ref(v_s_627_);
lean_dec(v_inst_626_);
lean_dec(v_pat_625_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation___redArg(){
_start:
{
lean_object* v___x_631_; 
v___x_631_ = lean_box(0);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation___redArg___boxed(lean_object* v___dummy_632_){
_start:
{
lean_object* v_res_633_; 
v_res_633_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation___redArg();
return v_res_633_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation(lean_object* v_00_u03c1_634_, lean_object* v_00_u03c3_635_, lean_object* v_inst_636_, lean_object* v_pat_637_, lean_object* v_inst_638_, lean_object* v_s_639_, lean_object* v_inst_640_){
_start:
{
lean_object* v___x_641_; 
v___x_641_ = lean_box(0);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation___boxed(lean_object* v_00_u03c1_642_, lean_object* v_00_u03c3_643_, lean_object* v_inst_644_, lean_object* v_pat_645_, lean_object* v_inst_646_, lean_object* v_s_647_, lean_object* v_inst_648_){
_start:
{
lean_object* v_res_649_; 
v_res_649_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_SplitInclusiveIterator_finitenessRelation(v_00_u03c1_642_, v_00_u03c3_643_, v_inst_644_, v_pat_645_, v_inst_646_, v_s_647_, v_inst_648_);
lean_dec_ref(v_s_647_);
lean_dec(v_inst_646_);
lean_dec(v_pat_645_);
lean_dec(v_inst_644_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__0(lean_object* v_toPure_650_, lean_object* v_recur_651_, lean_object* v_it_652_, lean_object* v_____do__lift_653_){
_start:
{
if (lean_obj_tag(v_____do__lift_653_) == 0)
{
lean_object* v_a_654_; lean_object* v___x_655_; 
lean_dec(v_it_652_);
lean_dec(v_recur_651_);
v_a_654_ = lean_ctor_get(v_____do__lift_653_, 0);
lean_inc(v_a_654_);
lean_dec_ref_known(v_____do__lift_653_, 1);
v___x_655_ = lean_apply_2(v_toPure_650_, lean_box(0), v_a_654_);
return v___x_655_;
}
else
{
lean_object* v_a_656_; lean_object* v___x_657_; 
lean_dec(v_toPure_650_);
v_a_656_ = lean_ctor_get(v_____do__lift_653_, 0);
lean_inc(v_a_656_);
lean_dec_ref_known(v_____do__lift_653_, 1);
v___x_657_ = lean_apply_4(v_recur_651_, v_it_652_, v_a_656_, lean_box(0), lean_box(0));
return v___x_657_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__1(lean_object* v_toPure_658_, lean_object* v_recur_659_, lean_object* v___y_660_, lean_object* v_acc_661_, lean_object* v_toBind_662_, lean_object* v_s_663_){
_start:
{
switch(lean_obj_tag(v_s_663_))
{
case 0:
{
lean_object* v_it_664_; lean_object* v_out_665_; lean_object* v___f_666_; lean_object* v___x_667_; lean_object* v___x_668_; 
v_it_664_ = lean_ctor_get(v_s_663_, 0);
lean_inc(v_it_664_);
v_out_665_ = lean_ctor_get(v_s_663_, 1);
lean_inc(v_out_665_);
lean_dec_ref_known(v_s_663_, 2);
v___f_666_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__0), 4, 3);
lean_closure_set(v___f_666_, 0, v_toPure_658_);
lean_closure_set(v___f_666_, 1, v_recur_659_);
lean_closure_set(v___f_666_, 2, v_it_664_);
v___x_667_ = lean_apply_3(v___y_660_, v_out_665_, lean_box(0), v_acc_661_);
v___x_668_ = lean_apply_4(v_toBind_662_, lean_box(0), lean_box(0), v___x_667_, v___f_666_);
return v___x_668_;
}
case 1:
{
lean_object* v_it_669_; lean_object* v___x_670_; 
lean_dec(v_toBind_662_);
lean_dec(v___y_660_);
lean_dec(v_toPure_658_);
v_it_669_ = lean_ctor_get(v_s_663_, 0);
lean_inc(v_it_669_);
lean_dec_ref_known(v_s_663_, 1);
v___x_670_ = lean_apply_4(v_recur_659_, v_it_669_, v_acc_661_, lean_box(0), lean_box(0));
return v___x_670_;
}
default: 
{
lean_object* v___x_671_; 
lean_dec(v_toBind_662_);
lean_dec(v___y_660_);
lean_dec(v_recur_659_);
v___x_671_ = lean_apply_2(v_toPure_658_, lean_box(0), v_acc_661_);
return v___x_671_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__2(lean_object* v_toPure_672_, lean_object* v___y_673_, lean_object* v_toBind_674_, lean_object* v_inst_675_, lean_object* v_s_676_, lean_object* v_lift_677_, lean_object* v_it_678_, lean_object* v_acc_679_, lean_object* v_hP_680_, lean_object* v_recur_681_){
_start:
{
lean_object* v___f_682_; 
v___f_682_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__1), 6, 5);
lean_closure_set(v___f_682_, 0, v_toPure_672_);
lean_closure_set(v___f_682_, 1, v_recur_681_);
lean_closure_set(v___f_682_, 2, v___y_673_);
lean_closure_set(v___f_682_, 3, v_acc_679_);
lean_closure_set(v___f_682_, 4, v_toBind_674_);
if (lean_obj_tag(v_it_678_) == 0)
{
lean_object* v_currPos_683_; lean_object* v_searcher_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_741_; 
v_currPos_683_ = lean_ctor_get(v_it_678_, 0);
v_searcher_684_ = lean_ctor_get(v_it_678_, 1);
v_isSharedCheck_741_ = !lean_is_exclusive(v_it_678_);
if (v_isSharedCheck_741_ == 0)
{
v___x_686_ = v_it_678_;
v_isShared_687_ = v_isSharedCheck_741_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_searcher_684_);
lean_inc(v_currPos_683_);
lean_dec(v_it_678_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_741_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___x_688_; 
lean_inc_ref(v_s_676_);
v___x_688_ = lean_apply_2(v_inst_675_, v_s_676_, v_searcher_684_);
switch(lean_obj_tag(v___x_688_))
{
case 0:
{
lean_object* v_out_689_; 
v_out_689_ = lean_ctor_get(v___x_688_, 1);
lean_inc(v_out_689_);
if (lean_obj_tag(v_out_689_) == 0)
{
lean_object* v_it_690_; lean_object* v___x_692_; 
lean_dec_ref_known(v_out_689_, 2);
lean_dec_ref(v_s_676_);
v_it_690_ = lean_ctor_get(v___x_688_, 0);
lean_inc(v_it_690_);
lean_dec_ref_known(v___x_688_, 2);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 1, v_it_690_);
v___x_692_ = v___x_686_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v_currPos_683_);
lean_ctor_set(v_reuseFailAlloc_695_, 1, v_it_690_);
v___x_692_ = v_reuseFailAlloc_695_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_693_, 0, v___x_692_);
v___x_694_ = lean_apply_4(v_lift_677_, lean_box(0), lean_box(0), v___f_682_, v___x_693_);
return v___x_694_;
}
}
else
{
lean_object* v_it_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_709_; 
v_it_696_ = lean_ctor_get(v___x_688_, 0);
v_isSharedCheck_709_ = !lean_is_exclusive(v___x_688_);
if (v_isSharedCheck_709_ == 0)
{
lean_object* v_unused_710_; 
v_unused_710_ = lean_ctor_get(v___x_688_, 1);
lean_dec(v_unused_710_);
v___x_698_ = v___x_688_;
v_isShared_699_ = v_isSharedCheck_709_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_it_696_);
lean_dec(v___x_688_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_709_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v_endPos_700_; lean_object* v_slice_701_; lean_object* v_nextIt_703_; 
v_endPos_700_ = lean_ctor_get(v_out_689_, 1);
lean_inc(v_endPos_700_);
lean_dec_ref_known(v_out_689_, 2);
v_slice_701_ = l_String_Slice_slice_x21(v_s_676_, v_currPos_683_, v_endPos_700_);
lean_dec(v_currPos_683_);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 1, v_it_696_);
lean_ctor_set(v___x_686_, 0, v_endPos_700_);
v_nextIt_703_ = v___x_686_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_708_; 
v_reuseFailAlloc_708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_708_, 0, v_endPos_700_);
lean_ctor_set(v_reuseFailAlloc_708_, 1, v_it_696_);
v_nextIt_703_ = v_reuseFailAlloc_708_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
lean_object* v___x_705_; 
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 1, v_slice_701_);
lean_ctor_set(v___x_698_, 0, v_nextIt_703_);
v___x_705_ = v___x_698_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v_nextIt_703_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v_slice_701_);
v___x_705_ = v_reuseFailAlloc_707_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
lean_object* v___x_706_; 
v___x_706_ = lean_apply_4(v_lift_677_, lean_box(0), lean_box(0), v___f_682_, v___x_705_);
return v___x_706_;
}
}
}
}
}
case 1:
{
lean_object* v_it_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_722_; 
lean_dec_ref(v_s_676_);
v_it_711_ = lean_ctor_get(v___x_688_, 0);
v_isSharedCheck_722_ = !lean_is_exclusive(v___x_688_);
if (v_isSharedCheck_722_ == 0)
{
v___x_713_ = v___x_688_;
v_isShared_714_ = v_isSharedCheck_722_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_it_711_);
lean_dec(v___x_688_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_722_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v___x_716_; 
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 1, v_it_711_);
v___x_716_ = v___x_686_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v_currPos_683_);
lean_ctor_set(v_reuseFailAlloc_721_, 1, v_it_711_);
v___x_716_ = v_reuseFailAlloc_721_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
lean_object* v___x_718_; 
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 0, v___x_716_);
v___x_718_ = v___x_713_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v___x_716_);
v___x_718_ = v_reuseFailAlloc_720_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
lean_object* v___x_719_; 
v___x_719_ = lean_apply_4(v_lift_677_, lean_box(0), lean_box(0), v___f_682_, v___x_718_);
return v___x_719_;
}
}
}
}
default: 
{
lean_object* v_str_723_; lean_object* v_startInclusive_724_; lean_object* v_endExclusive_725_; lean_object* v___x_727_; uint8_t v_isShared_728_; uint8_t v_isSharedCheck_740_; 
lean_del_object(v___x_686_);
v_str_723_ = lean_ctor_get(v_s_676_, 0);
v_startInclusive_724_ = lean_ctor_get(v_s_676_, 1);
v_endExclusive_725_ = lean_ctor_get(v_s_676_, 2);
v_isSharedCheck_740_ = !lean_is_exclusive(v_s_676_);
if (v_isSharedCheck_740_ == 0)
{
v___x_727_ = v_s_676_;
v_isShared_728_ = v_isSharedCheck_740_;
goto v_resetjp_726_;
}
else
{
lean_inc(v_endExclusive_725_);
lean_inc(v_startInclusive_724_);
lean_inc(v_str_723_);
lean_dec(v_s_676_);
v___x_727_ = lean_box(0);
v_isShared_728_ = v_isSharedCheck_740_;
goto v_resetjp_726_;
}
v_resetjp_726_:
{
lean_object* v___x_729_; uint8_t v_decide_730_; 
v___x_729_ = lean_nat_sub(v_endExclusive_725_, v_startInclusive_724_);
v_decide_730_ = lean_nat_dec_eq(v_currPos_683_, v___x_729_);
lean_dec(v___x_729_);
if (v_decide_730_ == 0)
{
lean_object* v___x_731_; lean_object* v_slice_733_; 
v___x_731_ = lean_nat_add(v_startInclusive_724_, v_currPos_683_);
lean_dec(v_currPos_683_);
lean_dec(v_startInclusive_724_);
if (v_isShared_728_ == 0)
{
lean_ctor_set(v___x_727_, 1, v___x_731_);
v_slice_733_ = v___x_727_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v_str_723_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v___x_731_);
lean_ctor_set(v_reuseFailAlloc_737_, 2, v_endExclusive_725_);
v_slice_733_ = v_reuseFailAlloc_737_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_734_ = lean_box(1);
v___x_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_735_, 0, v___x_734_);
lean_ctor_set(v___x_735_, 1, v_slice_733_);
v___x_736_ = lean_apply_4(v_lift_677_, lean_box(0), lean_box(0), v___f_682_, v___x_735_);
return v___x_736_;
}
}
else
{
lean_object* v___x_738_; lean_object* v___x_739_; 
lean_del_object(v___x_727_);
lean_dec(v_endExclusive_725_);
lean_dec(v_startInclusive_724_);
lean_dec_ref(v_str_723_);
lean_dec(v_currPos_683_);
v___x_738_ = lean_box(2);
v___x_739_ = lean_apply_4(v_lift_677_, lean_box(0), lean_box(0), v___f_682_, v___x_738_);
return v___x_739_;
}
}
}
}
}
}
else
{
lean_object* v___x_742_; lean_object* v___x_743_; 
lean_dec_ref(v_s_676_);
lean_dec(v_inst_675_);
v___x_742_ = lean_box(2);
v___x_743_ = lean_apply_4(v_lift_677_, lean_box(0), lean_box(0), v___f_682_, v___x_742_);
return v___x_743_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__3(lean_object* v_inst_744_, lean_object* v_inst_745_, lean_object* v_s_746_, lean_object* v_lift_747_, lean_object* v_00_u03b3_748_, lean_object* v_Pl_749_, lean_object* v_it_750_, lean_object* v_init_751_, lean_object* v___y_752_){
_start:
{
lean_object* v_toApplicative_753_; lean_object* v_toBind_754_; lean_object* v_toPure_755_; lean_object* v___f_756_; lean_object* v___x_757_; 
v_toApplicative_753_ = lean_ctor_get(v_inst_744_, 0);
lean_inc_ref(v_toApplicative_753_);
v_toBind_754_ = lean_ctor_get(v_inst_744_, 1);
lean_inc(v_toBind_754_);
lean_dec_ref(v_inst_744_);
v_toPure_755_ = lean_ctor_get(v_toApplicative_753_, 1);
lean_inc(v_toPure_755_);
lean_dec_ref(v_toApplicative_753_);
v___f_756_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__2), 10, 6);
lean_closure_set(v___f_756_, 0, v_toPure_755_);
lean_closure_set(v___f_756_, 1, v___y_752_);
lean_closure_set(v___f_756_, 2, v_toBind_754_);
lean_closure_set(v___f_756_, 3, v_inst_745_);
lean_closure_set(v___f_756_, 4, v_s_746_);
lean_closure_set(v___f_756_, 5, v_lift_747_);
v___x_757_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_756_, v_it_750_, v_init_751_, lean_box(0));
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg(lean_object* v_inst_758_, lean_object* v_inst_759_, lean_object* v_s_760_){
_start:
{
lean_object* v___f_761_; 
v___f_761_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__3), 9, 3);
lean_closure_set(v___f_761_, 0, v_inst_759_);
lean_closure_set(v___f_761_, 1, v_inst_758_);
lean_closure_set(v___f_761_, 2, v_s_760_);
return v___f_761_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad(lean_object* v_00_u03c1_762_, lean_object* v_00_u03c3_763_, lean_object* v_inst_764_, lean_object* v_pat_765_, lean_object* v_inst_766_, lean_object* v_n_767_, lean_object* v_inst_768_, lean_object* v_s_769_){
_start:
{
lean_object* v___f_770_; 
v___f_770_ = lean_alloc_closure((void*)(l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___redArg___lam__3), 9, 3);
lean_closure_set(v___f_770_, 0, v_inst_768_);
lean_closure_set(v___f_770_, 1, v_inst_764_);
lean_closure_set(v___f_770_, 2, v_s_769_);
return v___f_770_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad___boxed(lean_object* v_00_u03c1_771_, lean_object* v_00_u03c3_772_, lean_object* v_inst_773_, lean_object* v_pat_774_, lean_object* v_inst_775_, lean_object* v_n_776_, lean_object* v_inst_777_, lean_object* v_s_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l_String_Slice_SplitInclusiveIterator_instIteratorLoopIdOfMonad(v_00_u03c1_771_, v_00_u03c3_772_, v_inst_773_, v_pat_774_, v_inst_775_, v_n_776_, v_inst_777_, v_s_778_);
lean_dec(v_inst_775_);
lean_dec(v_pat_774_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___redArg(lean_object* v_s_780_, lean_object* v_inst_781_){
_start:
{
lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_782_ = lean_unsigned_to_nat(0u);
v___x_783_ = lean_apply_1(v_inst_781_, v_s_780_);
v___x_784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_784_, 0, v___x_782_);
lean_ctor_set(v___x_784_, 1, v___x_783_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive(lean_object* v_00_u03c1_785_, lean_object* v_00_u03c3_786_, lean_object* v_s_787_, lean_object* v_pat_788_, lean_object* v_inst_789_){
_start:
{
lean_object* v___x_790_; 
v___x_790_ = l_String_Slice_splitInclusive___redArg(v_s_787_, v_inst_789_);
return v___x_790_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___boxed(lean_object* v_00_u03c1_791_, lean_object* v_00_u03c3_792_, lean_object* v_s_793_, lean_object* v_pat_794_, lean_object* v_inst_795_){
_start:
{
lean_object* v_res_796_; 
v_res_796_ = l_String_Slice_splitInclusive(v_00_u03c1_791_, v_00_u03c3_792_, v_s_793_, v_pat_794_, v_inst_795_);
lean_dec(v_pat_794_);
return v_res_796_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefix_x3f___redArg(lean_object* v_s_797_, lean_object* v_inst_798_){
_start:
{
lean_object* v_skipPrefix_x3f_799_; lean_object* v___x_800_; 
v_skipPrefix_x3f_799_ = lean_ctor_get(v_inst_798_, 0);
lean_inc_ref(v_skipPrefix_x3f_799_);
lean_dec_ref(v_inst_798_);
v___x_800_ = lean_apply_1(v_skipPrefix_x3f_799_, v_s_797_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefix_x3f(lean_object* v_00_u03c1_801_, lean_object* v_s_802_, lean_object* v_pat_803_, lean_object* v_inst_804_){
_start:
{
lean_object* v_skipPrefix_x3f_805_; lean_object* v___x_806_; 
v_skipPrefix_x3f_805_ = lean_ctor_get(v_inst_804_, 0);
lean_inc_ref(v_skipPrefix_x3f_805_);
lean_dec_ref(v_inst_804_);
v___x_806_ = lean_apply_1(v_skipPrefix_x3f_805_, v_s_802_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefix_x3f___boxed(lean_object* v_00_u03c1_807_, lean_object* v_s_808_, lean_object* v_pat_809_, lean_object* v_inst_810_){
_start:
{
lean_object* v_res_811_; 
v_res_811_ = l_String_Slice_skipPrefix_x3f(v_00_u03c1_807_, v_s_808_, v_pat_809_, v_inst_810_);
lean_dec(v_pat_809_);
return v_res_811_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skip_x3f___redArg(lean_object* v_s_812_, lean_object* v_pos_813_, lean_object* v_inst_814_){
_start:
{
lean_object* v_str_815_; lean_object* v_startInclusive_816_; lean_object* v_endExclusive_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_836_; 
v_str_815_ = lean_ctor_get(v_s_812_, 0);
v_startInclusive_816_ = lean_ctor_get(v_s_812_, 1);
v_endExclusive_817_ = lean_ctor_get(v_s_812_, 2);
v_isSharedCheck_836_ = !lean_is_exclusive(v_s_812_);
if (v_isSharedCheck_836_ == 0)
{
v___x_819_ = v_s_812_;
v_isShared_820_ = v_isSharedCheck_836_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_endExclusive_817_);
lean_inc(v_startInclusive_816_);
lean_inc(v_str_815_);
lean_dec(v_s_812_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_836_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v_skipPrefix_x3f_821_; lean_object* v___x_822_; lean_object* v___x_824_; 
v_skipPrefix_x3f_821_ = lean_ctor_get(v_inst_814_, 0);
lean_inc_ref(v_skipPrefix_x3f_821_);
lean_dec_ref(v_inst_814_);
v___x_822_ = lean_nat_add(v_startInclusive_816_, v_pos_813_);
lean_dec(v_startInclusive_816_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 1, v___x_822_);
v___x_824_ = v___x_819_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v_str_815_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v___x_822_);
lean_ctor_set(v_reuseFailAlloc_835_, 2, v_endExclusive_817_);
v___x_824_ = v_reuseFailAlloc_835_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
lean_object* v___x_825_; 
v___x_825_ = lean_apply_1(v_skipPrefix_x3f_821_, v___x_824_);
if (lean_obj_tag(v___x_825_) == 0)
{
return v___x_825_;
}
else
{
lean_object* v_val_826_; lean_object* v___x_828_; uint8_t v_isShared_829_; uint8_t v_isSharedCheck_834_; 
v_val_826_ = lean_ctor_get(v___x_825_, 0);
v_isSharedCheck_834_ = !lean_is_exclusive(v___x_825_);
if (v_isSharedCheck_834_ == 0)
{
v___x_828_ = v___x_825_;
v_isShared_829_ = v_isSharedCheck_834_;
goto v_resetjp_827_;
}
else
{
lean_inc(v_val_826_);
lean_dec(v___x_825_);
v___x_828_ = lean_box(0);
v_isShared_829_ = v_isSharedCheck_834_;
goto v_resetjp_827_;
}
v_resetjp_827_:
{
lean_object* v___x_830_; lean_object* v___x_832_; 
v___x_830_ = lean_nat_add(v_pos_813_, v_val_826_);
lean_dec(v_val_826_);
if (v_isShared_829_ == 0)
{
lean_ctor_set(v___x_828_, 0, v___x_830_);
v___x_832_ = v___x_828_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v___x_830_);
v___x_832_ = v_reuseFailAlloc_833_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
return v___x_832_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skip_x3f___redArg___boxed(lean_object* v_s_837_, lean_object* v_pos_838_, lean_object* v_inst_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l_String_Slice_Pos_skip_x3f___redArg(v_s_837_, v_pos_838_, v_inst_839_);
lean_dec(v_pos_838_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skip_x3f(lean_object* v_00_u03c1_841_, lean_object* v_s_842_, lean_object* v_pos_843_, lean_object* v_pat_844_, lean_object* v_inst_845_){
_start:
{
lean_object* v_str_846_; lean_object* v_startInclusive_847_; lean_object* v_endExclusive_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_867_; 
v_str_846_ = lean_ctor_get(v_s_842_, 0);
v_startInclusive_847_ = lean_ctor_get(v_s_842_, 1);
v_endExclusive_848_ = lean_ctor_get(v_s_842_, 2);
v_isSharedCheck_867_ = !lean_is_exclusive(v_s_842_);
if (v_isSharedCheck_867_ == 0)
{
v___x_850_ = v_s_842_;
v_isShared_851_ = v_isSharedCheck_867_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_endExclusive_848_);
lean_inc(v_startInclusive_847_);
lean_inc(v_str_846_);
lean_dec(v_s_842_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_867_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v_skipPrefix_x3f_852_; lean_object* v___x_853_; lean_object* v___x_855_; 
v_skipPrefix_x3f_852_ = lean_ctor_get(v_inst_845_, 0);
lean_inc_ref(v_skipPrefix_x3f_852_);
lean_dec_ref(v_inst_845_);
v___x_853_ = lean_nat_add(v_startInclusive_847_, v_pos_843_);
lean_dec(v_startInclusive_847_);
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 1, v___x_853_);
v___x_855_ = v___x_850_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v_str_846_);
lean_ctor_set(v_reuseFailAlloc_866_, 1, v___x_853_);
lean_ctor_set(v_reuseFailAlloc_866_, 2, v_endExclusive_848_);
v___x_855_ = v_reuseFailAlloc_866_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
lean_object* v___x_856_; 
v___x_856_ = lean_apply_1(v_skipPrefix_x3f_852_, v___x_855_);
if (lean_obj_tag(v___x_856_) == 0)
{
return v___x_856_;
}
else
{
lean_object* v_val_857_; lean_object* v___x_859_; uint8_t v_isShared_860_; uint8_t v_isSharedCheck_865_; 
v_val_857_ = lean_ctor_get(v___x_856_, 0);
v_isSharedCheck_865_ = !lean_is_exclusive(v___x_856_);
if (v_isSharedCheck_865_ == 0)
{
v___x_859_ = v___x_856_;
v_isShared_860_ = v_isSharedCheck_865_;
goto v_resetjp_858_;
}
else
{
lean_inc(v_val_857_);
lean_dec(v___x_856_);
v___x_859_ = lean_box(0);
v_isShared_860_ = v_isSharedCheck_865_;
goto v_resetjp_858_;
}
v_resetjp_858_:
{
lean_object* v___x_861_; lean_object* v___x_863_; 
v___x_861_ = lean_nat_add(v_pos_843_, v_val_857_);
lean_dec(v_val_857_);
if (v_isShared_860_ == 0)
{
lean_ctor_set(v___x_859_, 0, v___x_861_);
v___x_863_ = v___x_859_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v___x_861_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
return v___x_863_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skip_x3f___boxed(lean_object* v_00_u03c1_868_, lean_object* v_s_869_, lean_object* v_pos_870_, lean_object* v_pat_871_, lean_object* v_inst_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l_String_Slice_Pos_skip_x3f(v_00_u03c1_868_, v_s_869_, v_pos_870_, v_pat_871_, v_inst_872_);
lean_dec(v_pat_871_);
lean_dec(v_pos_870_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix_x3f___redArg(lean_object* v_s_874_, lean_object* v_inst_875_){
_start:
{
lean_object* v_skipPrefix_x3f_876_; lean_object* v___x_877_; 
v_skipPrefix_x3f_876_ = lean_ctor_get(v_inst_875_, 0);
lean_inc_ref(v_skipPrefix_x3f_876_);
lean_dec_ref(v_inst_875_);
lean_inc_ref(v_s_874_);
v___x_877_ = lean_apply_1(v_skipPrefix_x3f_876_, v_s_874_);
if (lean_obj_tag(v___x_877_) == 0)
{
lean_object* v___x_878_; 
lean_dec_ref(v_s_874_);
v___x_878_ = lean_box(0);
return v___x_878_;
}
else
{
lean_object* v_val_879_; lean_object* v___x_881_; uint8_t v_isShared_882_; uint8_t v_isSharedCheck_897_; 
v_val_879_ = lean_ctor_get(v___x_877_, 0);
v_isSharedCheck_897_ = !lean_is_exclusive(v___x_877_);
if (v_isSharedCheck_897_ == 0)
{
v___x_881_ = v___x_877_;
v_isShared_882_ = v_isSharedCheck_897_;
goto v_resetjp_880_;
}
else
{
lean_inc(v_val_879_);
lean_dec(v___x_877_);
v___x_881_ = lean_box(0);
v_isShared_882_ = v_isSharedCheck_897_;
goto v_resetjp_880_;
}
v_resetjp_880_:
{
lean_object* v_str_883_; lean_object* v_startInclusive_884_; lean_object* v_endExclusive_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_896_; 
v_str_883_ = lean_ctor_get(v_s_874_, 0);
v_startInclusive_884_ = lean_ctor_get(v_s_874_, 1);
v_endExclusive_885_ = lean_ctor_get(v_s_874_, 2);
v_isSharedCheck_896_ = !lean_is_exclusive(v_s_874_);
if (v_isSharedCheck_896_ == 0)
{
v___x_887_ = v_s_874_;
v_isShared_888_ = v_isSharedCheck_896_;
goto v_resetjp_886_;
}
else
{
lean_inc(v_endExclusive_885_);
lean_inc(v_startInclusive_884_);
lean_inc(v_str_883_);
lean_dec(v_s_874_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_896_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_889_; lean_object* v___x_891_; 
v___x_889_ = lean_nat_add(v_startInclusive_884_, v_val_879_);
lean_dec(v_val_879_);
lean_dec(v_startInclusive_884_);
if (v_isShared_888_ == 0)
{
lean_ctor_set(v___x_887_, 1, v___x_889_);
v___x_891_ = v___x_887_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_str_883_);
lean_ctor_set(v_reuseFailAlloc_895_, 1, v___x_889_);
lean_ctor_set(v_reuseFailAlloc_895_, 2, v_endExclusive_885_);
v___x_891_ = v_reuseFailAlloc_895_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
lean_object* v___x_893_; 
if (v_isShared_882_ == 0)
{
lean_ctor_set(v___x_881_, 0, v___x_891_);
v___x_893_ = v___x_881_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_894_; 
v_reuseFailAlloc_894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_894_, 0, v___x_891_);
v___x_893_ = v_reuseFailAlloc_894_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
return v___x_893_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix_x3f(lean_object* v_00_u03c1_898_, lean_object* v_s_899_, lean_object* v_pat_900_, lean_object* v_inst_901_){
_start:
{
lean_object* v_skipPrefix_x3f_902_; lean_object* v___x_903_; 
v_skipPrefix_x3f_902_ = lean_ctor_get(v_inst_901_, 0);
lean_inc_ref(v_skipPrefix_x3f_902_);
lean_dec_ref(v_inst_901_);
lean_inc_ref(v_s_899_);
v___x_903_ = lean_apply_1(v_skipPrefix_x3f_902_, v_s_899_);
if (lean_obj_tag(v___x_903_) == 0)
{
lean_object* v___x_904_; 
lean_dec_ref(v_s_899_);
v___x_904_ = lean_box(0);
return v___x_904_;
}
else
{
lean_object* v_val_905_; lean_object* v___x_907_; uint8_t v_isShared_908_; uint8_t v_isSharedCheck_923_; 
v_val_905_ = lean_ctor_get(v___x_903_, 0);
v_isSharedCheck_923_ = !lean_is_exclusive(v___x_903_);
if (v_isSharedCheck_923_ == 0)
{
v___x_907_ = v___x_903_;
v_isShared_908_ = v_isSharedCheck_923_;
goto v_resetjp_906_;
}
else
{
lean_inc(v_val_905_);
lean_dec(v___x_903_);
v___x_907_ = lean_box(0);
v_isShared_908_ = v_isSharedCheck_923_;
goto v_resetjp_906_;
}
v_resetjp_906_:
{
lean_object* v_str_909_; lean_object* v_startInclusive_910_; lean_object* v_endExclusive_911_; lean_object* v___x_913_; uint8_t v_isShared_914_; uint8_t v_isSharedCheck_922_; 
v_str_909_ = lean_ctor_get(v_s_899_, 0);
v_startInclusive_910_ = lean_ctor_get(v_s_899_, 1);
v_endExclusive_911_ = lean_ctor_get(v_s_899_, 2);
v_isSharedCheck_922_ = !lean_is_exclusive(v_s_899_);
if (v_isSharedCheck_922_ == 0)
{
v___x_913_ = v_s_899_;
v_isShared_914_ = v_isSharedCheck_922_;
goto v_resetjp_912_;
}
else
{
lean_inc(v_endExclusive_911_);
lean_inc(v_startInclusive_910_);
lean_inc(v_str_909_);
lean_dec(v_s_899_);
v___x_913_ = lean_box(0);
v_isShared_914_ = v_isSharedCheck_922_;
goto v_resetjp_912_;
}
v_resetjp_912_:
{
lean_object* v___x_915_; lean_object* v___x_917_; 
v___x_915_ = lean_nat_add(v_startInclusive_910_, v_val_905_);
lean_dec(v_val_905_);
lean_dec(v_startInclusive_910_);
if (v_isShared_914_ == 0)
{
lean_ctor_set(v___x_913_, 1, v___x_915_);
v___x_917_ = v___x_913_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_str_909_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_921_, 2, v_endExclusive_911_);
v___x_917_ = v_reuseFailAlloc_921_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
lean_object* v___x_919_; 
if (v_isShared_908_ == 0)
{
lean_ctor_set(v___x_907_, 0, v___x_917_);
v___x_919_ = v___x_907_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v___x_917_);
v___x_919_ = v_reuseFailAlloc_920_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
return v___x_919_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix_x3f___boxed(lean_object* v_00_u03c1_924_, lean_object* v_s_925_, lean_object* v_pat_926_, lean_object* v_inst_927_){
_start:
{
lean_object* v_res_928_; 
v_res_928_ = l_String_Slice_dropPrefix_x3f(v_00_u03c1_924_, v_s_925_, v_pat_926_, v_inst_927_);
lean_dec(v_pat_926_);
return v_res_928_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix___redArg(lean_object* v_s_929_, lean_object* v_inst_930_){
_start:
{
lean_object* v_skipPrefix_x3f_931_; lean_object* v___x_932_; 
v_skipPrefix_x3f_931_ = lean_ctor_get(v_inst_930_, 0);
lean_inc_ref(v_skipPrefix_x3f_931_);
lean_dec_ref(v_inst_930_);
lean_inc_ref(v_s_929_);
v___x_932_ = lean_apply_1(v_skipPrefix_x3f_931_, v_s_929_);
if (lean_obj_tag(v___x_932_) == 0)
{
return v_s_929_;
}
else
{
lean_object* v_val_933_; lean_object* v_str_934_; lean_object* v_startInclusive_935_; lean_object* v_endExclusive_936_; lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_944_; 
v_val_933_ = lean_ctor_get(v___x_932_, 0);
lean_inc(v_val_933_);
lean_dec_ref_known(v___x_932_, 1);
v_str_934_ = lean_ctor_get(v_s_929_, 0);
v_startInclusive_935_ = lean_ctor_get(v_s_929_, 1);
v_endExclusive_936_ = lean_ctor_get(v_s_929_, 2);
v_isSharedCheck_944_ = !lean_is_exclusive(v_s_929_);
if (v_isSharedCheck_944_ == 0)
{
v___x_938_ = v_s_929_;
v_isShared_939_ = v_isSharedCheck_944_;
goto v_resetjp_937_;
}
else
{
lean_inc(v_endExclusive_936_);
lean_inc(v_startInclusive_935_);
lean_inc(v_str_934_);
lean_dec(v_s_929_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_944_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
lean_object* v___x_940_; lean_object* v___x_942_; 
v___x_940_ = lean_nat_add(v_startInclusive_935_, v_val_933_);
lean_dec(v_val_933_);
lean_dec(v_startInclusive_935_);
if (v_isShared_939_ == 0)
{
lean_ctor_set(v___x_938_, 1, v___x_940_);
v___x_942_ = v___x_938_;
goto v_reusejp_941_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v_str_934_);
lean_ctor_set(v_reuseFailAlloc_943_, 1, v___x_940_);
lean_ctor_set(v_reuseFailAlloc_943_, 2, v_endExclusive_936_);
v___x_942_ = v_reuseFailAlloc_943_;
goto v_reusejp_941_;
}
v_reusejp_941_:
{
return v___x_942_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix(lean_object* v_00_u03c1_945_, lean_object* v_s_946_, lean_object* v_pat_947_, lean_object* v_inst_948_){
_start:
{
lean_object* v___x_949_; 
v___x_949_ = l_String_Slice_dropPrefix___redArg(v_s_946_, v_inst_948_);
return v___x_949_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropPrefix___boxed(lean_object* v_00_u03c1_950_, lean_object* v_s_951_, lean_object* v_pat_952_, lean_object* v_inst_953_){
_start:
{
lean_object* v_res_954_; 
v_res_954_ = l_String_Slice_dropPrefix(v_00_u03c1_950_, v_s_951_, v_pat_952_, v_inst_953_);
lean_dec(v_pat_952_);
return v_res_954_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___redArg___lam__0(lean_object* v_x_955_, lean_object* v_x_956_, lean_object* v_f_957_, lean_object* v_c_958_){
_start:
{
lean_object* v___x_959_; 
v___x_959_ = lean_apply_1(v_f_957_, v_c_958_);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___redArg___lam__1(lean_object* v_s_960_, lean_object* v_inst_961_, lean_object* v_replacement_962_, lean_object* v_x1_963_, lean_object* v_x2_964_, lean_object* v_x3_965_){
_start:
{
if (lean_obj_tag(v_x1_963_) == 0)
{
lean_object* v_startPos_966_; lean_object* v_endPos_967_; lean_object* v___x_968_; lean_object* v_str_969_; lean_object* v_startInclusive_970_; lean_object* v_endExclusive_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; 
lean_dec(v_replacement_962_);
lean_dec_ref(v_inst_961_);
v_startPos_966_ = lean_ctor_get(v_x1_963_, 0);
v_endPos_967_ = lean_ctor_get(v_x1_963_, 1);
v___x_968_ = l_String_Slice_slice_x21(v_s_960_, v_startPos_966_, v_endPos_967_);
v_str_969_ = lean_ctor_get(v___x_968_, 0);
lean_inc_ref(v_str_969_);
v_startInclusive_970_ = lean_ctor_get(v___x_968_, 1);
lean_inc(v_startInclusive_970_);
v_endExclusive_971_ = lean_ctor_get(v___x_968_, 2);
lean_inc(v_endExclusive_971_);
lean_dec_ref(v___x_968_);
v___x_972_ = lean_string_utf8_extract_fast(v_str_969_, v_startInclusive_970_, v_endExclusive_971_);
lean_dec(v_endExclusive_971_);
lean_dec(v_startInclusive_970_);
lean_dec_ref(v_str_969_);
v___x_973_ = lean_string_append(v_x3_965_, v___x_972_);
lean_dec_ref(v___x_972_);
v___x_974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_974_, 0, v___x_973_);
return v___x_974_;
}
else
{
lean_object* v___x_975_; lean_object* v_str_976_; lean_object* v_startInclusive_977_; lean_object* v_endExclusive_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; 
lean_dec_ref(v_s_960_);
v___x_975_ = lean_apply_1(v_inst_961_, v_replacement_962_);
v_str_976_ = lean_ctor_get(v___x_975_, 0);
lean_inc_ref(v_str_976_);
v_startInclusive_977_ = lean_ctor_get(v___x_975_, 1);
lean_inc(v_startInclusive_977_);
v_endExclusive_978_ = lean_ctor_get(v___x_975_, 2);
lean_inc(v_endExclusive_978_);
lean_dec_ref(v___x_975_);
v___x_979_ = lean_string_utf8_extract_fast(v_str_976_, v_startInclusive_977_, v_endExclusive_978_);
lean_dec(v_endExclusive_978_);
lean_dec(v_startInclusive_977_);
lean_dec_ref(v_str_976_);
v___x_980_ = lean_string_append(v_x3_965_, v___x_979_);
lean_dec_ref(v___x_979_);
v___x_981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_981_, 0, v___x_980_);
return v___x_981_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___redArg___lam__1___boxed(lean_object* v_s_982_, lean_object* v_inst_983_, lean_object* v_replacement_984_, lean_object* v_x1_985_, lean_object* v_x2_986_, lean_object* v_x3_987_){
_start:
{
lean_object* v_res_988_; 
v_res_988_ = l_String_Slice_replace___redArg___lam__1(v_s_982_, v_inst_983_, v_replacement_984_, v_x1_985_, v_x2_986_, v_x3_987_);
lean_dec_ref(v_x1_985_);
return v_res_988_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___redArg(lean_object* v_inst_991_, lean_object* v_inst_992_, lean_object* v_s_993_, lean_object* v_inst_994_, lean_object* v_replacement_995_){
_start:
{
lean_object* v___f_996_; lean_object* v___f_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; 
v___f_996_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref_n(v_s_993_, 2);
v___f_997_ = lean_alloc_closure((void*)(l_String_Slice_replace___redArg___lam__1___boxed), 6, 3);
lean_closure_set(v___f_997_, 0, v_s_993_);
lean_closure_set(v___f_997_, 1, v_inst_992_);
lean_closure_set(v___f_997_, 2, v_replacement_995_);
v___x_998_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__1));
v___x_999_ = lean_apply_1(v_inst_994_, v_s_993_);
v___x_1000_ = lean_apply_7(v_inst_991_, v_s_993_, v___f_996_, lean_box(0), lean_box(0), v___x_999_, v___x_998_, v___f_997_);
return v___x_1000_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace(lean_object* v_00_u03c1_1001_, lean_object* v_00_u03c3_1002_, lean_object* v_inst_1003_, lean_object* v_inst_1004_, lean_object* v_00_u03b1_1005_, lean_object* v_inst_1006_, lean_object* v_s_1007_, lean_object* v_pattern_1008_, lean_object* v_inst_1009_, lean_object* v_replacement_1010_){
_start:
{
lean_object* v___x_1011_; 
v___x_1011_ = l_String_Slice_replace___redArg(v_inst_1004_, v_inst_1006_, v_s_1007_, v_inst_1009_, v_replacement_1010_);
return v___x_1011_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___boxed(lean_object* v_00_u03c1_1012_, lean_object* v_00_u03c3_1013_, lean_object* v_inst_1014_, lean_object* v_inst_1015_, lean_object* v_00_u03b1_1016_, lean_object* v_inst_1017_, lean_object* v_s_1018_, lean_object* v_pattern_1019_, lean_object* v_inst_1020_, lean_object* v_replacement_1021_){
_start:
{
lean_object* v_res_1022_; 
v_res_1022_ = l_String_Slice_replace(v_00_u03c1_1012_, v_00_u03c3_1013_, v_inst_1014_, v_inst_1015_, v_00_u03b1_1016_, v_inst_1017_, v_s_1018_, v_pattern_1019_, v_inst_1020_, v_replacement_1021_);
lean_dec(v_pattern_1019_);
lean_dec(v_inst_1014_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___redArg(lean_object* v_s_1023_, lean_object* v_pos_1024_, lean_object* v_inst_1025_){
_start:
{
lean_object* v_str_1026_; lean_object* v_startInclusive_1027_; lean_object* v_endExclusive_1028_; lean_object* v_skipPrefix_x3f_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; 
v_str_1026_ = lean_ctor_get(v_s_1023_, 0);
v_startInclusive_1027_ = lean_ctor_get(v_s_1023_, 1);
v_endExclusive_1028_ = lean_ctor_get(v_s_1023_, 2);
v_skipPrefix_x3f_1029_ = lean_ctor_get(v_inst_1025_, 0);
v___x_1030_ = lean_nat_add(v_startInclusive_1027_, v_pos_1024_);
lean_inc(v_endExclusive_1028_);
lean_inc_ref(v_str_1026_);
v___x_1031_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1031_, 0, v_str_1026_);
lean_ctor_set(v___x_1031_, 1, v___x_1030_);
lean_ctor_set(v___x_1031_, 2, v_endExclusive_1028_);
lean_inc_ref(v_skipPrefix_x3f_1029_);
v___x_1032_ = lean_apply_1(v_skipPrefix_x3f_1029_, v___x_1031_);
if (lean_obj_tag(v___x_1032_) == 0)
{
lean_dec_ref(v_inst_1025_);
return v_pos_1024_;
}
else
{
lean_object* v_val_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; uint8_t v___x_1037_; 
v_val_1033_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_val_1033_);
lean_dec_ref_known(v___x_1032_, 1);
v___x_1034_ = lean_nat_add(v_pos_1024_, v_val_1033_);
lean_dec(v_val_1033_);
v___x_1035_ = lean_unsigned_to_nat(1u);
v___x_1036_ = lean_nat_add(v_pos_1024_, v___x_1035_);
v___x_1037_ = lean_nat_dec_le(v___x_1036_, v___x_1034_);
lean_dec(v___x_1036_);
if (v___x_1037_ == 0)
{
lean_dec(v___x_1034_);
lean_dec_ref(v_inst_1025_);
return v_pos_1024_;
}
else
{
lean_dec(v_pos_1024_);
v_pos_1024_ = v___x_1034_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___redArg___boxed(lean_object* v_s_1039_, lean_object* v_pos_1040_, lean_object* v_inst_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1039_, v_pos_1040_, v_inst_1041_);
lean_dec_ref(v_s_1039_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile(lean_object* v_00_u03c1_1043_, lean_object* v_s_1044_, lean_object* v_pos_1045_, lean_object* v_pat_1046_, lean_object* v_inst_1047_){
_start:
{
lean_object* v___x_1048_; 
v___x_1048_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1044_, v_pos_1045_, v_inst_1047_);
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___boxed(lean_object* v_00_u03c1_1049_, lean_object* v_s_1050_, lean_object* v_pos_1051_, lean_object* v_pat_1052_, lean_object* v_inst_1053_){
_start:
{
lean_object* v_res_1054_; 
v_res_1054_ = l_String_Slice_Pos_skipWhile(v_00_u03c1_1049_, v_s_1050_, v_pos_1051_, v_pat_1052_, v_inst_1053_);
lean_dec(v_pat_1052_);
lean_dec_ref(v_s_1050_);
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefixWhile___redArg(lean_object* v_s_1055_, lean_object* v_inst_1056_){
_start:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1057_ = lean_unsigned_to_nat(0u);
v___x_1058_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1055_, v___x_1057_, v_inst_1056_);
return v___x_1058_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefixWhile___redArg___boxed(lean_object* v_s_1059_, lean_object* v_inst_1060_){
_start:
{
lean_object* v_res_1061_; 
v_res_1061_ = l_String_Slice_skipPrefixWhile___redArg(v_s_1059_, v_inst_1060_);
lean_dec_ref(v_s_1059_);
return v_res_1061_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefixWhile(lean_object* v_00_u03c1_1062_, lean_object* v_s_1063_, lean_object* v_pat_1064_, lean_object* v_inst_1065_){
_start:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; 
v___x_1066_ = lean_unsigned_to_nat(0u);
v___x_1067_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1063_, v___x_1066_, v_inst_1065_);
return v___x_1067_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipPrefixWhile___boxed(lean_object* v_00_u03c1_1068_, lean_object* v_s_1069_, lean_object* v_pat_1070_, lean_object* v_inst_1071_){
_start:
{
lean_object* v_res_1072_; 
v_res_1072_ = l_String_Slice_skipPrefixWhile(v_00_u03c1_1068_, v_s_1069_, v_pat_1070_, v_inst_1071_);
lean_dec(v_pat_1070_);
lean_dec_ref(v_s_1069_);
return v_res_1072_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropWhile___redArg(lean_object* v_s_1073_, lean_object* v_inst_1074_){
_start:
{
lean_object* v_str_1075_; lean_object* v_startInclusive_1076_; lean_object* v_endExclusive_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1087_; 
v_str_1075_ = lean_ctor_get(v_s_1073_, 0);
lean_inc_ref(v_str_1075_);
v_startInclusive_1076_ = lean_ctor_get(v_s_1073_, 1);
lean_inc(v_startInclusive_1076_);
v_endExclusive_1077_ = lean_ctor_get(v_s_1073_, 2);
lean_inc(v_endExclusive_1077_);
v___x_1078_ = lean_unsigned_to_nat(0u);
v___x_1079_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1073_, v___x_1078_, v_inst_1074_);
v_isSharedCheck_1087_ = !lean_is_exclusive(v_s_1073_);
if (v_isSharedCheck_1087_ == 0)
{
lean_object* v_unused_1088_; lean_object* v_unused_1089_; lean_object* v_unused_1090_; 
v_unused_1088_ = lean_ctor_get(v_s_1073_, 2);
lean_dec(v_unused_1088_);
v_unused_1089_ = lean_ctor_get(v_s_1073_, 1);
lean_dec(v_unused_1089_);
v_unused_1090_ = lean_ctor_get(v_s_1073_, 0);
lean_dec(v_unused_1090_);
v___x_1081_ = v_s_1073_;
v_isShared_1082_ = v_isSharedCheck_1087_;
goto v_resetjp_1080_;
}
else
{
lean_dec(v_s_1073_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1087_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
lean_object* v___x_1083_; lean_object* v___x_1085_; 
v___x_1083_ = lean_nat_add(v_startInclusive_1076_, v___x_1079_);
lean_dec(v___x_1079_);
lean_dec(v_startInclusive_1076_);
if (v_isShared_1082_ == 0)
{
lean_ctor_set(v___x_1081_, 1, v___x_1083_);
v___x_1085_ = v___x_1081_;
goto v_reusejp_1084_;
}
else
{
lean_object* v_reuseFailAlloc_1086_; 
v_reuseFailAlloc_1086_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1086_, 0, v_str_1075_);
lean_ctor_set(v_reuseFailAlloc_1086_, 1, v___x_1083_);
lean_ctor_set(v_reuseFailAlloc_1086_, 2, v_endExclusive_1077_);
v___x_1085_ = v_reuseFailAlloc_1086_;
goto v_reusejp_1084_;
}
v_reusejp_1084_:
{
return v___x_1085_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropWhile(lean_object* v_00_u03c1_1091_, lean_object* v_s_1092_, lean_object* v_pat_1093_, lean_object* v_inst_1094_){
_start:
{
lean_object* v_str_1095_; lean_object* v_startInclusive_1096_; lean_object* v_endExclusive_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1107_; 
v_str_1095_ = lean_ctor_get(v_s_1092_, 0);
lean_inc_ref(v_str_1095_);
v_startInclusive_1096_ = lean_ctor_get(v_s_1092_, 1);
lean_inc(v_startInclusive_1096_);
v_endExclusive_1097_ = lean_ctor_get(v_s_1092_, 2);
lean_inc(v_endExclusive_1097_);
v___x_1098_ = lean_unsigned_to_nat(0u);
v___x_1099_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1092_, v___x_1098_, v_inst_1094_);
v_isSharedCheck_1107_ = !lean_is_exclusive(v_s_1092_);
if (v_isSharedCheck_1107_ == 0)
{
lean_object* v_unused_1108_; lean_object* v_unused_1109_; lean_object* v_unused_1110_; 
v_unused_1108_ = lean_ctor_get(v_s_1092_, 2);
lean_dec(v_unused_1108_);
v_unused_1109_ = lean_ctor_get(v_s_1092_, 1);
lean_dec(v_unused_1109_);
v_unused_1110_ = lean_ctor_get(v_s_1092_, 0);
lean_dec(v_unused_1110_);
v___x_1101_ = v_s_1092_;
v_isShared_1102_ = v_isSharedCheck_1107_;
goto v_resetjp_1100_;
}
else
{
lean_dec(v_s_1092_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1107_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
lean_object* v___x_1103_; lean_object* v___x_1105_; 
v___x_1103_ = lean_nat_add(v_startInclusive_1096_, v___x_1099_);
lean_dec(v___x_1099_);
lean_dec(v_startInclusive_1096_);
if (v_isShared_1102_ == 0)
{
lean_ctor_set(v___x_1101_, 1, v___x_1103_);
v___x_1105_ = v___x_1101_;
goto v_reusejp_1104_;
}
else
{
lean_object* v_reuseFailAlloc_1106_; 
v_reuseFailAlloc_1106_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1106_, 0, v_str_1095_);
lean_ctor_set(v_reuseFailAlloc_1106_, 1, v___x_1103_);
lean_ctor_set(v_reuseFailAlloc_1106_, 2, v_endExclusive_1097_);
v___x_1105_ = v_reuseFailAlloc_1106_;
goto v_reusejp_1104_;
}
v_reusejp_1104_:
{
return v___x_1105_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropWhile___boxed(lean_object* v_00_u03c1_1111_, lean_object* v_s_1112_, lean_object* v_pat_1113_, lean_object* v_inst_1114_){
_start:
{
lean_object* v_res_1115_; 
v_res_1115_ = l_String_Slice_dropWhile(v_00_u03c1_1111_, v_s_1112_, v_pat_1113_, v_inst_1114_);
lean_dec(v_pat_1113_);
return v_res_1115_;
}
}
static lean_object* _init_l_String_Slice_trimAsciiStart___closed__1(void){
_start:
{
lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1117_ = ((lean_object*)(l_String_Slice_trimAsciiStart___closed__0));
v___x_1118_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v___x_1117_);
return v___x_1118_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_trimAsciiStart(lean_object* v_s_1119_){
_start:
{
lean_object* v___x_1120_; lean_object* v_str_1121_; lean_object* v_startInclusive_1122_; lean_object* v_endExclusive_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1127_; uint8_t v_isShared_1128_; uint8_t v_isSharedCheck_1133_; 
v___x_1120_ = lean_obj_once(&l_String_Slice_trimAsciiStart___closed__1, &l_String_Slice_trimAsciiStart___closed__1_once, _init_l_String_Slice_trimAsciiStart___closed__1);
v_str_1121_ = lean_ctor_get(v_s_1119_, 0);
lean_inc_ref(v_str_1121_);
v_startInclusive_1122_ = lean_ctor_get(v_s_1119_, 1);
lean_inc(v_startInclusive_1122_);
v_endExclusive_1123_ = lean_ctor_get(v_s_1119_, 2);
lean_inc(v_endExclusive_1123_);
v___x_1124_ = lean_unsigned_to_nat(0u);
v___x_1125_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1119_, v___x_1124_, v___x_1120_);
v_isSharedCheck_1133_ = !lean_is_exclusive(v_s_1119_);
if (v_isSharedCheck_1133_ == 0)
{
lean_object* v_unused_1134_; lean_object* v_unused_1135_; lean_object* v_unused_1136_; 
v_unused_1134_ = lean_ctor_get(v_s_1119_, 2);
lean_dec(v_unused_1134_);
v_unused_1135_ = lean_ctor_get(v_s_1119_, 1);
lean_dec(v_unused_1135_);
v_unused_1136_ = lean_ctor_get(v_s_1119_, 0);
lean_dec(v_unused_1136_);
v___x_1127_ = v_s_1119_;
v_isShared_1128_ = v_isSharedCheck_1133_;
goto v_resetjp_1126_;
}
else
{
lean_dec(v_s_1119_);
v___x_1127_ = lean_box(0);
v_isShared_1128_ = v_isSharedCheck_1133_;
goto v_resetjp_1126_;
}
v_resetjp_1126_:
{
lean_object* v___x_1129_; lean_object* v___x_1131_; 
v___x_1129_ = lean_nat_add(v_startInclusive_1122_, v___x_1125_);
lean_dec(v___x_1125_);
lean_dec(v_startInclusive_1122_);
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 1, v___x_1129_);
v___x_1131_ = v___x_1127_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v_str_1121_);
lean_ctor_set(v_reuseFailAlloc_1132_, 1, v___x_1129_);
lean_ctor_set(v_reuseFailAlloc_1132_, 2, v_endExclusive_1123_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_takeWhile___redArg(lean_object* v_s_1137_, lean_object* v_inst_1138_){
_start:
{
lean_object* v_str_1139_; lean_object* v_startInclusive_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1150_; 
v_str_1139_ = lean_ctor_get(v_s_1137_, 0);
lean_inc_ref(v_str_1139_);
v_startInclusive_1140_ = lean_ctor_get(v_s_1137_, 1);
lean_inc(v_startInclusive_1140_);
v___x_1141_ = lean_unsigned_to_nat(0u);
v___x_1142_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1137_, v___x_1141_, v_inst_1138_);
v_isSharedCheck_1150_ = !lean_is_exclusive(v_s_1137_);
if (v_isSharedCheck_1150_ == 0)
{
lean_object* v_unused_1151_; lean_object* v_unused_1152_; lean_object* v_unused_1153_; 
v_unused_1151_ = lean_ctor_get(v_s_1137_, 2);
lean_dec(v_unused_1151_);
v_unused_1152_ = lean_ctor_get(v_s_1137_, 1);
lean_dec(v_unused_1152_);
v_unused_1153_ = lean_ctor_get(v_s_1137_, 0);
lean_dec(v_unused_1153_);
v___x_1144_ = v_s_1137_;
v_isShared_1145_ = v_isSharedCheck_1150_;
goto v_resetjp_1143_;
}
else
{
lean_dec(v_s_1137_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1150_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
lean_object* v___x_1146_; lean_object* v___x_1148_; 
v___x_1146_ = lean_nat_add(v_startInclusive_1140_, v___x_1142_);
lean_dec(v___x_1142_);
if (v_isShared_1145_ == 0)
{
lean_ctor_set(v___x_1144_, 2, v___x_1146_);
v___x_1148_ = v___x_1144_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1149_; 
v_reuseFailAlloc_1149_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1149_, 0, v_str_1139_);
lean_ctor_set(v_reuseFailAlloc_1149_, 1, v_startInclusive_1140_);
lean_ctor_set(v_reuseFailAlloc_1149_, 2, v___x_1146_);
v___x_1148_ = v_reuseFailAlloc_1149_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
return v___x_1148_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_takeWhile(lean_object* v_00_u03c1_1154_, lean_object* v_s_1155_, lean_object* v_pat_1156_, lean_object* v_inst_1157_){
_start:
{
lean_object* v_str_1158_; lean_object* v_startInclusive_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1169_; 
v_str_1158_ = lean_ctor_get(v_s_1155_, 0);
lean_inc_ref(v_str_1158_);
v_startInclusive_1159_ = lean_ctor_get(v_s_1155_, 1);
lean_inc(v_startInclusive_1159_);
v___x_1160_ = lean_unsigned_to_nat(0u);
v___x_1161_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1155_, v___x_1160_, v_inst_1157_);
v_isSharedCheck_1169_ = !lean_is_exclusive(v_s_1155_);
if (v_isSharedCheck_1169_ == 0)
{
lean_object* v_unused_1170_; lean_object* v_unused_1171_; lean_object* v_unused_1172_; 
v_unused_1170_ = lean_ctor_get(v_s_1155_, 2);
lean_dec(v_unused_1170_);
v_unused_1171_ = lean_ctor_get(v_s_1155_, 1);
lean_dec(v_unused_1171_);
v_unused_1172_ = lean_ctor_get(v_s_1155_, 0);
lean_dec(v_unused_1172_);
v___x_1163_ = v_s_1155_;
v_isShared_1164_ = v_isSharedCheck_1169_;
goto v_resetjp_1162_;
}
else
{
lean_dec(v_s_1155_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1169_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1165_; lean_object* v___x_1167_; 
v___x_1165_ = lean_nat_add(v_startInclusive_1159_, v___x_1161_);
lean_dec(v___x_1161_);
if (v_isShared_1164_ == 0)
{
lean_ctor_set(v___x_1163_, 2, v___x_1165_);
v___x_1167_ = v___x_1163_;
goto v_reusejp_1166_;
}
else
{
lean_object* v_reuseFailAlloc_1168_; 
v_reuseFailAlloc_1168_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1168_, 0, v_str_1158_);
lean_ctor_set(v_reuseFailAlloc_1168_, 1, v_startInclusive_1159_);
lean_ctor_set(v_reuseFailAlloc_1168_, 2, v___x_1165_);
v___x_1167_ = v_reuseFailAlloc_1168_;
goto v_reusejp_1166_;
}
v_reusejp_1166_:
{
return v___x_1167_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_takeWhile___boxed(lean_object* v_00_u03c1_1173_, lean_object* v_s_1174_, lean_object* v_pat_1175_, lean_object* v_inst_1176_){
_start:
{
lean_object* v_res_1177_; 
v_res_1177_ = l_String_Slice_takeWhile(v_00_u03c1_1173_, v_s_1174_, v_pat_1175_, v_inst_1176_);
lean_dec(v_pat_1175_);
return v_res_1177_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_find_x3f___redArg___lam__1(lean_object* v___x_1178_, lean_object* v_x1_1179_, lean_object* v_x2_1180_, lean_object* v_x3_1181_){
_start:
{
if (lean_obj_tag(v_x1_1179_) == 0)
{
lean_object* v___x_1182_; 
v___x_1182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1182_, 0, v___x_1178_);
return v___x_1182_;
}
else
{
lean_object* v_startPos_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; 
lean_dec(v___x_1178_);
v_startPos_1183_ = lean_ctor_get(v_x1_1179_, 0);
lean_inc(v_startPos_1183_);
v___x_1184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1184_, 0, v_startPos_1183_);
v___x_1185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1185_, 0, v___x_1184_);
return v___x_1185_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_find_x3f___redArg___lam__1___boxed(lean_object* v___x_1186_, lean_object* v_x1_1187_, lean_object* v_x2_1188_, lean_object* v_x3_1189_){
_start:
{
lean_object* v_res_1190_; 
v_res_1190_ = l_String_Slice_find_x3f___redArg___lam__1(v___x_1186_, v_x1_1187_, v_x2_1188_, v_x3_1189_);
lean_dec(v_x3_1189_);
lean_dec_ref(v_x1_1187_);
return v_res_1190_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_find_x3f___redArg(lean_object* v_inst_1193_, lean_object* v_s_1194_, lean_object* v_inst_1195_){
_start:
{
lean_object* v___f_1196_; lean_object* v_searcher_1197_; lean_object* v___x_1198_; lean_object* v___f_1199_; lean_object* v___x_1200_; 
v___f_1196_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref(v_s_1194_);
v_searcher_1197_ = lean_apply_1(v_inst_1195_, v_s_1194_);
v___x_1198_ = lean_box(0);
v___f_1199_ = ((lean_object*)(l_String_Slice_find_x3f___redArg___closed__0));
v___x_1200_ = lean_apply_7(v_inst_1193_, v_s_1194_, v___f_1196_, lean_box(0), lean_box(0), v_searcher_1197_, v___x_1198_, v___f_1199_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_find_x3f(lean_object* v_00_u03c1_1201_, lean_object* v_00_u03c3_1202_, lean_object* v_inst_1203_, lean_object* v_inst_1204_, lean_object* v_s_1205_, lean_object* v_pat_1206_, lean_object* v_inst_1207_){
_start:
{
lean_object* v___f_1208_; lean_object* v_searcher_1209_; lean_object* v___x_1210_; lean_object* v___f_1211_; lean_object* v___x_1212_; 
v___f_1208_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref(v_s_1205_);
v_searcher_1209_ = lean_apply_1(v_inst_1207_, v_s_1205_);
v___x_1210_ = lean_box(0);
v___f_1211_ = ((lean_object*)(l_String_Slice_find_x3f___redArg___closed__0));
v___x_1212_ = lean_apply_7(v_inst_1204_, v_s_1205_, v___f_1208_, lean_box(0), lean_box(0), v_searcher_1209_, v___x_1210_, v___f_1211_);
return v___x_1212_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_find_x3f___boxed(lean_object* v_00_u03c1_1213_, lean_object* v_00_u03c3_1214_, lean_object* v_inst_1215_, lean_object* v_inst_1216_, lean_object* v_s_1217_, lean_object* v_pat_1218_, lean_object* v_inst_1219_){
_start:
{
lean_object* v_res_1220_; 
v_res_1220_ = l_String_Slice_find_x3f(v_00_u03c1_1213_, v_00_u03c3_1214_, v_inst_1215_, v_inst_1216_, v_s_1217_, v_pat_1218_, v_inst_1219_);
lean_dec(v_pat_1218_);
lean_dec(v_inst_1215_);
return v_res_1220_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_find___redArg(lean_object* v_inst_1221_, lean_object* v_s_1222_, lean_object* v_inst_1223_){
_start:
{
lean_object* v___f_1224_; lean_object* v_searcher_1225_; lean_object* v___x_1226_; lean_object* v___f_1227_; lean_object* v___x_1228_; 
v___f_1224_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref_n(v_s_1222_, 2);
v_searcher_1225_ = lean_apply_1(v_inst_1223_, v_s_1222_);
v___x_1226_ = lean_box(0);
v___f_1227_ = ((lean_object*)(l_String_Slice_find_x3f___redArg___closed__0));
v___x_1228_ = lean_apply_7(v_inst_1221_, v_s_1222_, v___f_1224_, lean_box(0), lean_box(0), v_searcher_1225_, v___x_1226_, v___f_1227_);
if (lean_obj_tag(v___x_1228_) == 0)
{
lean_object* v_startInclusive_1229_; lean_object* v_endExclusive_1230_; lean_object* v___x_1231_; 
v_startInclusive_1229_ = lean_ctor_get(v_s_1222_, 1);
lean_inc(v_startInclusive_1229_);
v_endExclusive_1230_ = lean_ctor_get(v_s_1222_, 2);
lean_inc(v_endExclusive_1230_);
lean_dec_ref(v_s_1222_);
v___x_1231_ = lean_nat_sub(v_endExclusive_1230_, v_startInclusive_1229_);
lean_dec(v_startInclusive_1229_);
lean_dec(v_endExclusive_1230_);
return v___x_1231_;
}
else
{
lean_object* v_val_1232_; 
lean_dec_ref(v_s_1222_);
v_val_1232_ = lean_ctor_get(v___x_1228_, 0);
lean_inc(v_val_1232_);
lean_dec_ref_known(v___x_1228_, 1);
return v_val_1232_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_find(lean_object* v_00_u03c1_1233_, lean_object* v_00_u03c3_1234_, lean_object* v_inst_1235_, lean_object* v_inst_1236_, lean_object* v_s_1237_, lean_object* v_pat_1238_, lean_object* v_inst_1239_){
_start:
{
lean_object* v___f_1240_; lean_object* v_searcher_1241_; lean_object* v___x_1242_; lean_object* v___f_1243_; lean_object* v___x_1244_; 
v___f_1240_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref_n(v_s_1237_, 2);
v_searcher_1241_ = lean_apply_1(v_inst_1239_, v_s_1237_);
v___x_1242_ = lean_box(0);
v___f_1243_ = ((lean_object*)(l_String_Slice_find_x3f___redArg___closed__0));
v___x_1244_ = lean_apply_7(v_inst_1236_, v_s_1237_, v___f_1240_, lean_box(0), lean_box(0), v_searcher_1241_, v___x_1242_, v___f_1243_);
if (lean_obj_tag(v___x_1244_) == 0)
{
lean_object* v_startInclusive_1245_; lean_object* v_endExclusive_1246_; lean_object* v___x_1247_; 
v_startInclusive_1245_ = lean_ctor_get(v_s_1237_, 1);
lean_inc(v_startInclusive_1245_);
v_endExclusive_1246_ = lean_ctor_get(v_s_1237_, 2);
lean_inc(v_endExclusive_1246_);
lean_dec_ref(v_s_1237_);
v___x_1247_ = lean_nat_sub(v_endExclusive_1246_, v_startInclusive_1245_);
lean_dec(v_startInclusive_1245_);
lean_dec(v_endExclusive_1246_);
return v___x_1247_;
}
else
{
lean_object* v_val_1248_; 
lean_dec_ref(v_s_1237_);
v_val_1248_ = lean_ctor_get(v___x_1244_, 0);
lean_inc(v_val_1248_);
lean_dec_ref_known(v___x_1244_, 1);
return v_val_1248_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_find___boxed(lean_object* v_00_u03c1_1249_, lean_object* v_00_u03c3_1250_, lean_object* v_inst_1251_, lean_object* v_inst_1252_, lean_object* v_s_1253_, lean_object* v_pat_1254_, lean_object* v_inst_1255_){
_start:
{
lean_object* v_res_1256_; 
v_res_1256_ = l_String_Slice_find(v_00_u03c1_1249_, v_00_u03c3_1250_, v_inst_1251_, v_inst_1252_, v_s_1253_, v_pat_1254_, v_inst_1255_);
lean_dec(v_pat_1254_);
lean_dec(v_inst_1251_);
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___redArg___lam__1(uint8_t v___x_1260_, lean_object* v_x1_1261_, lean_object* v_x2_1262_, uint8_t v_x3_1263_){
_start:
{
if (lean_obj_tag(v_x1_1261_) == 0)
{
lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1264_ = lean_box(v___x_1260_);
v___x_1265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1265_, 0, v___x_1264_);
return v___x_1265_;
}
else
{
lean_object* v___x_1266_; 
v___x_1266_ = ((lean_object*)(l_String_Slice_contains___redArg___lam__1___closed__0));
return v___x_1266_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___redArg___lam__1___boxed(lean_object* v___x_1267_, lean_object* v_x1_1268_, lean_object* v_x2_1269_, lean_object* v_x3_1270_){
_start:
{
uint8_t v___x_89__boxed_1271_; uint8_t v_x3_92__boxed_1272_; lean_object* v_res_1273_; 
v___x_89__boxed_1271_ = lean_unbox(v___x_1267_);
v_x3_92__boxed_1272_ = lean_unbox(v_x3_1270_);
v_res_1273_ = l_String_Slice_contains___redArg___lam__1(v___x_89__boxed_1271_, v_x1_1268_, v_x2_1269_, v_x3_92__boxed_1272_);
lean_dec_ref(v_x1_1268_);
return v_res_1273_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___redArg(lean_object* v_inst_1277_, lean_object* v_s_1278_, lean_object* v_inst_1279_){
_start:
{
lean_object* v___f_1280_; lean_object* v_searcher_1281_; uint8_t v___x_1282_; lean_object* v___f_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; uint8_t v___x_1286_; 
v___f_1280_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref(v_s_1278_);
v_searcher_1281_ = lean_apply_1(v_inst_1279_, v_s_1278_);
v___x_1282_ = 0;
v___f_1283_ = ((lean_object*)(l_String_Slice_contains___redArg___closed__0));
v___x_1284_ = lean_box(v___x_1282_);
v___x_1285_ = lean_apply_7(v_inst_1277_, v_s_1278_, v___f_1280_, lean_box(0), lean_box(0), v_searcher_1281_, v___x_1284_, v___f_1283_);
v___x_1286_ = lean_unbox(v___x_1285_);
return v___x_1286_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___redArg___boxed(lean_object* v_inst_1287_, lean_object* v_s_1288_, lean_object* v_inst_1289_){
_start:
{
uint8_t v_res_1290_; lean_object* v_r_1291_; 
v_res_1290_ = l_String_Slice_contains___redArg(v_inst_1287_, v_s_1288_, v_inst_1289_);
v_r_1291_ = lean_box(v_res_1290_);
return v_r_1291_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains(lean_object* v_00_u03c1_1292_, lean_object* v_00_u03c3_1293_, lean_object* v_inst_1294_, lean_object* v_inst_1295_, lean_object* v_s_1296_, lean_object* v_pat_1297_, lean_object* v_inst_1298_){
_start:
{
uint8_t v___x_1299_; 
v___x_1299_ = l_String_Slice_contains___redArg(v_inst_1295_, v_s_1296_, v_inst_1298_);
return v___x_1299_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___boxed(lean_object* v_00_u03c1_1300_, lean_object* v_00_u03c3_1301_, lean_object* v_inst_1302_, lean_object* v_inst_1303_, lean_object* v_s_1304_, lean_object* v_pat_1305_, lean_object* v_inst_1306_){
_start:
{
uint8_t v_res_1307_; lean_object* v_r_1308_; 
v_res_1307_ = l_String_Slice_contains(v_00_u03c1_1300_, v_00_u03c3_1301_, v_inst_1302_, v_inst_1303_, v_s_1304_, v_pat_1305_, v_inst_1306_);
lean_dec(v_pat_1305_);
lean_dec(v_inst_1302_);
v_r_1308_ = lean_box(v_res_1307_);
return v_r_1308_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_any___redArg(lean_object* v_inst_1309_, lean_object* v_s_1310_, lean_object* v_inst_1311_){
_start:
{
uint8_t v___x_1312_; 
v___x_1312_ = l_String_Slice_contains___redArg(v_inst_1309_, v_s_1310_, v_inst_1311_);
return v___x_1312_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_any___redArg___boxed(lean_object* v_inst_1313_, lean_object* v_s_1314_, lean_object* v_inst_1315_){
_start:
{
uint8_t v_res_1316_; lean_object* v_r_1317_; 
v_res_1316_ = l_String_Slice_any___redArg(v_inst_1313_, v_s_1314_, v_inst_1315_);
v_r_1317_ = lean_box(v_res_1316_);
return v_r_1317_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_any(lean_object* v_00_u03c1_1318_, lean_object* v_00_u03c3_1319_, lean_object* v_inst_1320_, lean_object* v_inst_1321_, lean_object* v_s_1322_, lean_object* v_pat_1323_, lean_object* v_inst_1324_){
_start:
{
uint8_t v___x_1325_; 
v___x_1325_ = l_String_Slice_contains___redArg(v_inst_1321_, v_s_1322_, v_inst_1324_);
return v___x_1325_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_any___boxed(lean_object* v_00_u03c1_1326_, lean_object* v_00_u03c3_1327_, lean_object* v_inst_1328_, lean_object* v_inst_1329_, lean_object* v_s_1330_, lean_object* v_pat_1331_, lean_object* v_inst_1332_){
_start:
{
uint8_t v_res_1333_; lean_object* v_r_1334_; 
v_res_1333_ = l_String_Slice_any(v_00_u03c1_1326_, v_00_u03c3_1327_, v_inst_1328_, v_inst_1329_, v_s_1330_, v_pat_1331_, v_inst_1332_);
lean_dec(v_pat_1331_);
lean_dec(v_inst_1328_);
v_r_1334_ = lean_box(v_res_1333_);
return v_r_1334_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_all___redArg(lean_object* v_s_1335_, lean_object* v_inst_1336_){
_start:
{
lean_object* v_startInclusive_1337_; lean_object* v_endExclusive_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; uint8_t v_decide_1342_; 
v_startInclusive_1337_ = lean_ctor_get(v_s_1335_, 1);
v_endExclusive_1338_ = lean_ctor_get(v_s_1335_, 2);
v___x_1339_ = lean_unsigned_to_nat(0u);
v___x_1340_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1335_, v___x_1339_, v_inst_1336_);
v___x_1341_ = lean_nat_sub(v_endExclusive_1338_, v_startInclusive_1337_);
v_decide_1342_ = lean_nat_dec_eq(v___x_1340_, v___x_1341_);
lean_dec(v___x_1341_);
lean_dec(v___x_1340_);
return v_decide_1342_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_all___redArg___boxed(lean_object* v_s_1343_, lean_object* v_inst_1344_){
_start:
{
uint8_t v_res_1345_; lean_object* v_r_1346_; 
v_res_1345_ = l_String_Slice_all___redArg(v_s_1343_, v_inst_1344_);
lean_dec_ref(v_s_1343_);
v_r_1346_ = lean_box(v_res_1345_);
return v_r_1346_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_all(lean_object* v_00_u03c1_1347_, lean_object* v_s_1348_, lean_object* v_pat_1349_, lean_object* v_inst_1350_){
_start:
{
lean_object* v_startInclusive_1351_; lean_object* v_endExclusive_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; uint8_t v_decide_1356_; 
v_startInclusive_1351_ = lean_ctor_get(v_s_1348_, 1);
v_endExclusive_1352_ = lean_ctor_get(v_s_1348_, 2);
v___x_1353_ = lean_unsigned_to_nat(0u);
v___x_1354_ = l_String_Slice_Pos_skipWhile___redArg(v_s_1348_, v___x_1353_, v_inst_1350_);
v___x_1355_ = lean_nat_sub(v_endExclusive_1352_, v_startInclusive_1351_);
v_decide_1356_ = lean_nat_dec_eq(v___x_1354_, v___x_1355_);
lean_dec(v___x_1355_);
lean_dec(v___x_1354_);
return v_decide_1356_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_all___boxed(lean_object* v_00_u03c1_1357_, lean_object* v_s_1358_, lean_object* v_pat_1359_, lean_object* v_inst_1360_){
_start:
{
uint8_t v_res_1361_; lean_object* v_r_1362_; 
v_res_1361_ = l_String_Slice_all(v_00_u03c1_1357_, v_s_1358_, v_pat_1359_, v_inst_1360_);
lean_dec(v_pat_1359_);
lean_dec_ref(v_s_1358_);
v_r_1362_ = lean_box(v_res_1361_);
return v_r_1362_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_endsWith___redArg(lean_object* v_s_1363_, lean_object* v_inst_1364_){
_start:
{
lean_object* v_endsWith_1365_; lean_object* v___x_1366_; uint8_t v___x_1367_; 
v_endsWith_1365_ = lean_ctor_get(v_inst_1364_, 2);
lean_inc_ref(v_endsWith_1365_);
lean_dec_ref(v_inst_1364_);
v___x_1366_ = lean_apply_1(v_endsWith_1365_, v_s_1363_);
v___x_1367_ = lean_unbox(v___x_1366_);
return v___x_1367_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_endsWith___redArg___boxed(lean_object* v_s_1368_, lean_object* v_inst_1369_){
_start:
{
uint8_t v_res_1370_; lean_object* v_r_1371_; 
v_res_1370_ = l_String_Slice_endsWith___redArg(v_s_1368_, v_inst_1369_);
v_r_1371_ = lean_box(v_res_1370_);
return v_r_1371_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_endsWith(lean_object* v_00_u03c1_1372_, lean_object* v_s_1373_, lean_object* v_pat_1374_, lean_object* v_inst_1375_){
_start:
{
lean_object* v_endsWith_1376_; lean_object* v___x_1377_; uint8_t v___x_1378_; 
v_endsWith_1376_ = lean_ctor_get(v_inst_1375_, 2);
lean_inc_ref(v_endsWith_1376_);
lean_dec_ref(v_inst_1375_);
v___x_1377_ = lean_apply_1(v_endsWith_1376_, v_s_1373_);
v___x_1378_ = lean_unbox(v___x_1377_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_endsWith___boxed(lean_object* v_00_u03c1_1379_, lean_object* v_s_1380_, lean_object* v_pat_1381_, lean_object* v_inst_1382_){
_start:
{
uint8_t v_res_1383_; lean_object* v_r_1384_; 
v_res_1383_ = l_String_Slice_endsWith(v_00_u03c1_1379_, v_s_1380_, v_pat_1381_, v_inst_1382_);
lean_dec(v_pat_1381_);
v_r_1384_ = lean_box(v_res_1383_);
return v_r_1384_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorIdx___impl___redArg(lean_object* v_x_1385_){
_start:
{
lean_object* v___x_1386_; 
v___x_1386_ = lean_obj_tag_nat(v_x_1385_);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorIdx___impl___redArg___boxed(lean_object* v_x_1387_){
_start:
{
lean_object* v_res_1388_; 
v_res_1388_ = l_String_Slice_RevSplitIterator_ctorIdx___impl___redArg(v_x_1387_);
lean_dec(v_x_1387_);
return v_res_1388_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorIdx___impl(lean_object* v_00_u03c3_1389_, lean_object* v_00_u03c1_1390_, lean_object* v_pat_1391_, lean_object* v_s_1392_, lean_object* v_inst_1393_, lean_object* v_x_1394_){
_start:
{
lean_object* v___x_1395_; 
v___x_1395_ = lean_obj_tag_nat(v_x_1394_);
return v___x_1395_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorIdx___impl___boxed(lean_object* v_00_u03c3_1396_, lean_object* v_00_u03c1_1397_, lean_object* v_pat_1398_, lean_object* v_s_1399_, lean_object* v_inst_1400_, lean_object* v_x_1401_){
_start:
{
lean_object* v_res_1402_; 
v_res_1402_ = l_String_Slice_RevSplitIterator_ctorIdx___impl(v_00_u03c3_1396_, v_00_u03c1_1397_, v_pat_1398_, v_s_1399_, v_inst_1400_, v_x_1401_);
lean_dec(v_x_1401_);
lean_dec(v_inst_1400_);
lean_dec_ref(v_s_1399_);
lean_dec(v_pat_1398_);
return v_res_1402_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorElim___redArg(lean_object* v_t_1403_, lean_object* v_k_1404_){
_start:
{
if (lean_obj_tag(v_t_1403_) == 0)
{
lean_object* v_currPos_1405_; lean_object* v_searcher_1406_; lean_object* v___x_1407_; 
v_currPos_1405_ = lean_ctor_get(v_t_1403_, 0);
lean_inc(v_currPos_1405_);
v_searcher_1406_ = lean_ctor_get(v_t_1403_, 1);
lean_inc(v_searcher_1406_);
lean_dec_ref_known(v_t_1403_, 2);
v___x_1407_ = lean_apply_2(v_k_1404_, v_currPos_1405_, v_searcher_1406_);
return v___x_1407_;
}
else
{
return v_k_1404_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorElim(lean_object* v_00_u03c3_1408_, lean_object* v_00_u03c1_1409_, lean_object* v_pat_1410_, lean_object* v_s_1411_, lean_object* v_inst_1412_, lean_object* v_motive_1413_, lean_object* v_ctorIdx_1414_, lean_object* v_t_1415_, lean_object* v_h_1416_, lean_object* v_k_1417_){
_start:
{
lean_object* v___x_1418_; 
v___x_1418_ = l_String_Slice_RevSplitIterator_ctorElim___redArg(v_t_1415_, v_k_1417_);
return v___x_1418_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_ctorElim___boxed(lean_object* v_00_u03c3_1419_, lean_object* v_00_u03c1_1420_, lean_object* v_pat_1421_, lean_object* v_s_1422_, lean_object* v_inst_1423_, lean_object* v_motive_1424_, lean_object* v_ctorIdx_1425_, lean_object* v_t_1426_, lean_object* v_h_1427_, lean_object* v_k_1428_){
_start:
{
lean_object* v_res_1429_; 
v_res_1429_ = l_String_Slice_RevSplitIterator_ctorElim(v_00_u03c3_1419_, v_00_u03c1_1420_, v_pat_1421_, v_s_1422_, v_inst_1423_, v_motive_1424_, v_ctorIdx_1425_, v_t_1426_, v_h_1427_, v_k_1428_);
lean_dec(v_ctorIdx_1425_);
lean_dec(v_inst_1423_);
lean_dec_ref(v_s_1422_);
lean_dec(v_pat_1421_);
return v_res_1429_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_operating_elim___redArg(lean_object* v_t_1430_, lean_object* v_operating_1431_){
_start:
{
lean_object* v___x_1432_; 
v___x_1432_ = l_String_Slice_RevSplitIterator_ctorElim___redArg(v_t_1430_, v_operating_1431_);
return v___x_1432_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_operating_elim(lean_object* v_00_u03c3_1433_, lean_object* v_00_u03c1_1434_, lean_object* v_pat_1435_, lean_object* v_s_1436_, lean_object* v_inst_1437_, lean_object* v_motive_1438_, lean_object* v_t_1439_, lean_object* v_h_1440_, lean_object* v_operating_1441_){
_start:
{
lean_object* v___x_1442_; 
v___x_1442_ = l_String_Slice_RevSplitIterator_ctorElim___redArg(v_t_1439_, v_operating_1441_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_operating_elim___boxed(lean_object* v_00_u03c3_1443_, lean_object* v_00_u03c1_1444_, lean_object* v_pat_1445_, lean_object* v_s_1446_, lean_object* v_inst_1447_, lean_object* v_motive_1448_, lean_object* v_t_1449_, lean_object* v_h_1450_, lean_object* v_operating_1451_){
_start:
{
lean_object* v_res_1452_; 
v_res_1452_ = l_String_Slice_RevSplitIterator_operating_elim(v_00_u03c3_1443_, v_00_u03c1_1444_, v_pat_1445_, v_s_1446_, v_inst_1447_, v_motive_1448_, v_t_1449_, v_h_1450_, v_operating_1451_);
lean_dec(v_inst_1447_);
lean_dec_ref(v_s_1446_);
lean_dec(v_pat_1445_);
return v_res_1452_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_atEnd_elim___redArg(lean_object* v_t_1453_, lean_object* v_atEnd_1454_){
_start:
{
lean_object* v___x_1455_; 
v___x_1455_ = l_String_Slice_RevSplitIterator_ctorElim___redArg(v_t_1453_, v_atEnd_1454_);
return v___x_1455_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_atEnd_elim(lean_object* v_00_u03c3_1456_, lean_object* v_00_u03c1_1457_, lean_object* v_pat_1458_, lean_object* v_s_1459_, lean_object* v_inst_1460_, lean_object* v_motive_1461_, lean_object* v_t_1462_, lean_object* v_h_1463_, lean_object* v_atEnd_1464_){
_start:
{
lean_object* v___x_1465_; 
v___x_1465_ = l_String_Slice_RevSplitIterator_ctorElim___redArg(v_t_1462_, v_atEnd_1464_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_atEnd_elim___boxed(lean_object* v_00_u03c3_1466_, lean_object* v_00_u03c1_1467_, lean_object* v_pat_1468_, lean_object* v_s_1469_, lean_object* v_inst_1470_, lean_object* v_motive_1471_, lean_object* v_t_1472_, lean_object* v_h_1473_, lean_object* v_atEnd_1474_){
_start:
{
lean_object* v_res_1475_; 
v_res_1475_ = l_String_Slice_RevSplitIterator_atEnd_elim(v_00_u03c3_1466_, v_00_u03c1_1467_, v_pat_1468_, v_s_1469_, v_inst_1470_, v_motive_1471_, v_t_1472_, v_h_1473_, v_atEnd_1474_);
lean_dec(v_inst_1470_);
lean_dec_ref(v_s_1469_);
lean_dec(v_pat_1468_);
return v_res_1475_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator_default___redArg(){
_start:
{
lean_object* v___x_1477_; 
v___x_1477_ = lean_box(1);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator_default___redArg___boxed(lean_object* v___dummy_1478_){
_start:
{
lean_object* v_res_1479_; 
v_res_1479_ = l_String_Slice_instInhabitedRevSplitIterator_default___redArg();
return v_res_1479_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator_default(lean_object* v_00_u03c3_1480_, lean_object* v_00_u03c1_1481_, lean_object* v_pat_1482_, lean_object* v_s_1483_, lean_object* v_inst_1484_){
_start:
{
lean_object* v___x_1485_; 
v___x_1485_ = lean_box(1);
return v___x_1485_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator_default___boxed(lean_object* v_00_u03c3_1486_, lean_object* v_00_u03c1_1487_, lean_object* v_pat_1488_, lean_object* v_s_1489_, lean_object* v_inst_1490_){
_start:
{
lean_object* v_res_1491_; 
v_res_1491_ = l_String_Slice_instInhabitedRevSplitIterator_default(v_00_u03c3_1486_, v_00_u03c1_1487_, v_pat_1488_, v_s_1489_, v_inst_1490_);
lean_dec(v_inst_1490_);
lean_dec_ref(v_s_1489_);
lean_dec(v_pat_1488_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator___redArg(){
_start:
{
lean_object* v___x_1493_; 
v___x_1493_ = lean_box(1);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator___redArg___boxed(lean_object* v___dummy_1494_){
_start:
{
lean_object* v_res_1495_; 
v_res_1495_ = l_String_Slice_instInhabitedRevSplitIterator___redArg();
return v_res_1495_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator(lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_){
_start:
{
lean_object* v___x_1501_; 
v___x_1501_ = lean_box(1);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_instInhabitedRevSplitIterator___boxed(lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_){
_start:
{
lean_object* v_res_1507_; 
v_res_1507_ = l_String_Slice_instInhabitedRevSplitIterator(v_a_1502_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_);
lean_dec(v_a_1506_);
lean_dec_ref(v_a_1505_);
lean_dec(v_a_1504_);
return v_res_1507_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorOfPure___redArg___lam__0(lean_object* v_inst_1508_, lean_object* v_s_1509_, lean_object* v_inst_1510_, lean_object* v_x_1511_){
_start:
{
if (lean_obj_tag(v_x_1511_) == 0)
{
lean_object* v_currPos_1512_; lean_object* v_searcher_1513_; lean_object* v___x_1515_; uint8_t v_isShared_1516_; uint8_t v_isSharedCheck_1571_; 
v_currPos_1512_ = lean_ctor_get(v_x_1511_, 0);
v_searcher_1513_ = lean_ctor_get(v_x_1511_, 1);
v_isSharedCheck_1571_ = !lean_is_exclusive(v_x_1511_);
if (v_isSharedCheck_1571_ == 0)
{
v___x_1515_ = v_x_1511_;
v_isShared_1516_ = v_isSharedCheck_1571_;
goto v_resetjp_1514_;
}
else
{
lean_inc(v_searcher_1513_);
lean_inc(v_currPos_1512_);
lean_dec(v_x_1511_);
v___x_1515_ = lean_box(0);
v_isShared_1516_ = v_isSharedCheck_1571_;
goto v_resetjp_1514_;
}
v_resetjp_1514_:
{
lean_object* v___x_1517_; 
lean_inc_ref(v_s_1509_);
v___x_1517_ = lean_apply_2(v_inst_1508_, v_s_1509_, v_searcher_1513_);
switch(lean_obj_tag(v___x_1517_))
{
case 0:
{
lean_object* v_out_1518_; 
v_out_1518_ = lean_ctor_get(v___x_1517_, 1);
lean_inc(v_out_1518_);
if (lean_obj_tag(v_out_1518_) == 0)
{
lean_object* v_it_1519_; lean_object* v___x_1521_; 
lean_dec_ref_known(v_out_1518_, 2);
lean_dec_ref(v_s_1509_);
v_it_1519_ = lean_ctor_get(v___x_1517_, 0);
lean_inc(v_it_1519_);
lean_dec_ref_known(v___x_1517_, 2);
if (v_isShared_1516_ == 0)
{
lean_ctor_set(v___x_1515_, 1, v_it_1519_);
v___x_1521_ = v___x_1515_;
goto v_reusejp_1520_;
}
else
{
lean_object* v_reuseFailAlloc_1524_; 
v_reuseFailAlloc_1524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1524_, 0, v_currPos_1512_);
lean_ctor_set(v_reuseFailAlloc_1524_, 1, v_it_1519_);
v___x_1521_ = v_reuseFailAlloc_1524_;
goto v_reusejp_1520_;
}
v_reusejp_1520_:
{
lean_object* v___x_1522_; lean_object* v___x_1523_; 
v___x_1522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1521_);
v___x_1523_ = lean_apply_2(v_inst_1510_, lean_box(0), v___x_1522_);
return v___x_1523_;
}
}
else
{
lean_object* v_it_1525_; lean_object* v___x_1527_; uint8_t v_isShared_1528_; uint8_t v_isSharedCheck_1539_; 
v_it_1525_ = lean_ctor_get(v___x_1517_, 0);
v_isSharedCheck_1539_ = !lean_is_exclusive(v___x_1517_);
if (v_isSharedCheck_1539_ == 0)
{
lean_object* v_unused_1540_; 
v_unused_1540_ = lean_ctor_get(v___x_1517_, 1);
lean_dec(v_unused_1540_);
v___x_1527_ = v___x_1517_;
v_isShared_1528_ = v_isSharedCheck_1539_;
goto v_resetjp_1526_;
}
else
{
lean_inc(v_it_1525_);
lean_dec(v___x_1517_);
v___x_1527_ = lean_box(0);
v_isShared_1528_ = v_isSharedCheck_1539_;
goto v_resetjp_1526_;
}
v_resetjp_1526_:
{
lean_object* v_startPos_1529_; lean_object* v_endPos_1530_; lean_object* v_slice_1531_; lean_object* v_nextIt_1533_; 
v_startPos_1529_ = lean_ctor_get(v_out_1518_, 0);
lean_inc(v_startPos_1529_);
v_endPos_1530_ = lean_ctor_get(v_out_1518_, 1);
lean_inc(v_endPos_1530_);
lean_dec_ref_known(v_out_1518_, 2);
v_slice_1531_ = l_String_Slice_slice_x21(v_s_1509_, v_endPos_1530_, v_currPos_1512_);
lean_dec(v_currPos_1512_);
lean_dec(v_endPos_1530_);
if (v_isShared_1516_ == 0)
{
lean_ctor_set(v___x_1515_, 1, v_it_1525_);
lean_ctor_set(v___x_1515_, 0, v_startPos_1529_);
v_nextIt_1533_ = v___x_1515_;
goto v_reusejp_1532_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v_startPos_1529_);
lean_ctor_set(v_reuseFailAlloc_1538_, 1, v_it_1525_);
v_nextIt_1533_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1532_;
}
v_reusejp_1532_:
{
lean_object* v___x_1535_; 
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 1, v_slice_1531_);
lean_ctor_set(v___x_1527_, 0, v_nextIt_1533_);
v___x_1535_ = v___x_1527_;
goto v_reusejp_1534_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v_nextIt_1533_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v_slice_1531_);
v___x_1535_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1534_;
}
v_reusejp_1534_:
{
lean_object* v___x_1536_; 
v___x_1536_ = lean_apply_2(v_inst_1510_, lean_box(0), v___x_1535_);
return v___x_1536_;
}
}
}
}
}
case 1:
{
lean_object* v_it_1541_; lean_object* v___x_1543_; uint8_t v_isShared_1544_; uint8_t v_isSharedCheck_1552_; 
lean_dec_ref(v_s_1509_);
v_it_1541_ = lean_ctor_get(v___x_1517_, 0);
v_isSharedCheck_1552_ = !lean_is_exclusive(v___x_1517_);
if (v_isSharedCheck_1552_ == 0)
{
v___x_1543_ = v___x_1517_;
v_isShared_1544_ = v_isSharedCheck_1552_;
goto v_resetjp_1542_;
}
else
{
lean_inc(v_it_1541_);
lean_dec(v___x_1517_);
v___x_1543_ = lean_box(0);
v_isShared_1544_ = v_isSharedCheck_1552_;
goto v_resetjp_1542_;
}
v_resetjp_1542_:
{
lean_object* v___x_1546_; 
if (v_isShared_1516_ == 0)
{
lean_ctor_set(v___x_1515_, 1, v_it_1541_);
v___x_1546_ = v___x_1515_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v_currPos_1512_);
lean_ctor_set(v_reuseFailAlloc_1551_, 1, v_it_1541_);
v___x_1546_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
lean_object* v___x_1548_; 
if (v_isShared_1544_ == 0)
{
lean_ctor_set(v___x_1543_, 0, v___x_1546_);
v___x_1548_ = v___x_1543_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v___x_1546_);
v___x_1548_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
lean_object* v___x_1549_; 
v___x_1549_ = lean_apply_2(v_inst_1510_, lean_box(0), v___x_1548_);
return v___x_1549_;
}
}
}
}
default: 
{
lean_object* v___x_1553_; uint8_t v_decide_1554_; 
lean_del_object(v___x_1515_);
v___x_1553_ = lean_unsigned_to_nat(0u);
v_decide_1554_ = lean_nat_dec_eq(v_currPos_1512_, v___x_1553_);
if (v_decide_1554_ == 0)
{
lean_object* v_str_1555_; lean_object* v_startInclusive_1556_; lean_object* v___x_1558_; uint8_t v_isShared_1559_; uint8_t v_isSharedCheck_1567_; 
v_str_1555_ = lean_ctor_get(v_s_1509_, 0);
v_startInclusive_1556_ = lean_ctor_get(v_s_1509_, 1);
v_isSharedCheck_1567_ = !lean_is_exclusive(v_s_1509_);
if (v_isSharedCheck_1567_ == 0)
{
lean_object* v_unused_1568_; 
v_unused_1568_ = lean_ctor_get(v_s_1509_, 2);
lean_dec(v_unused_1568_);
v___x_1558_ = v_s_1509_;
v_isShared_1559_ = v_isSharedCheck_1567_;
goto v_resetjp_1557_;
}
else
{
lean_inc(v_startInclusive_1556_);
lean_inc(v_str_1555_);
lean_dec(v_s_1509_);
v___x_1558_ = lean_box(0);
v_isShared_1559_ = v_isSharedCheck_1567_;
goto v_resetjp_1557_;
}
v_resetjp_1557_:
{
lean_object* v___x_1560_; lean_object* v_slice_1562_; 
v___x_1560_ = lean_nat_add(v_startInclusive_1556_, v_currPos_1512_);
lean_dec(v_currPos_1512_);
if (v_isShared_1559_ == 0)
{
lean_ctor_set(v___x_1558_, 2, v___x_1560_);
v_slice_1562_ = v___x_1558_;
goto v_reusejp_1561_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v_str_1555_);
lean_ctor_set(v_reuseFailAlloc_1566_, 1, v_startInclusive_1556_);
lean_ctor_set(v_reuseFailAlloc_1566_, 2, v___x_1560_);
v_slice_1562_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1561_;
}
v_reusejp_1561_:
{
lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; 
v___x_1563_ = lean_box(1);
v___x_1564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1563_);
lean_ctor_set(v___x_1564_, 1, v_slice_1562_);
v___x_1565_ = lean_apply_2(v_inst_1510_, lean_box(0), v___x_1564_);
return v___x_1565_;
}
}
}
else
{
lean_object* v___x_1569_; lean_object* v___x_1570_; 
lean_dec(v_currPos_1512_);
lean_dec_ref(v_s_1509_);
v___x_1569_ = lean_box(2);
v___x_1570_ = lean_apply_2(v_inst_1510_, lean_box(0), v___x_1569_);
return v___x_1570_;
}
}
}
}
}
else
{
lean_object* v___x_1572_; lean_object* v___x_1573_; 
lean_dec_ref(v_s_1509_);
lean_dec(v_inst_1508_);
v___x_1572_ = lean_box(2);
v___x_1573_ = lean_apply_2(v_inst_1510_, lean_box(0), v___x_1572_);
return v___x_1573_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorOfPure___redArg(lean_object* v_inst_1574_, lean_object* v_s_1575_, lean_object* v_inst_1576_){
_start:
{
lean_object* v___f_1577_; 
v___f_1577_ = lean_alloc_closure((void*)(l_String_Slice_RevSplitIterator_instIteratorOfPure___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1577_, 0, v_inst_1574_);
lean_closure_set(v___f_1577_, 1, v_s_1575_);
lean_closure_set(v___f_1577_, 2, v_inst_1576_);
return v___f_1577_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorOfPure(lean_object* v_00_u03c1_1578_, lean_object* v_00_u03c1_1579_, lean_object* v_00_u03c3_1580_, lean_object* v_inst_1581_, lean_object* v_inst_1582_, lean_object* v_m_1583_, lean_object* v_s_1584_, lean_object* v_inst_1585_){
_start:
{
lean_object* v___f_1586_; 
v___f_1586_ = lean_alloc_closure((void*)(l_String_Slice_RevSplitIterator_instIteratorOfPure___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1586_, 0, v_inst_1581_);
lean_closure_set(v___f_1586_, 1, v_s_1584_);
lean_closure_set(v___f_1586_, 2, v_inst_1585_);
return v___f_1586_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorOfPure___boxed(lean_object* v_00_u03c1_1587_, lean_object* v_00_u03c1_1588_, lean_object* v_00_u03c3_1589_, lean_object* v_inst_1590_, lean_object* v_inst_1591_, lean_object* v_m_1592_, lean_object* v_s_1593_, lean_object* v_inst_1594_){
_start:
{
lean_object* v_res_1595_; 
v_res_1595_ = l_String_Slice_RevSplitIterator_instIteratorOfPure(v_00_u03c1_1587_, v_00_u03c1_1588_, v_00_u03c3_1589_, v_inst_1590_, v_inst_1591_, v_m_1592_, v_s_1593_, v_inst_1594_);
lean_dec(v_inst_1591_);
lean_dec(v_00_u03c1_1588_);
return v_res_1595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___redArg(lean_object* v_x_1596_){
_start:
{
if (lean_obj_tag(v_x_1596_) == 0)
{
lean_object* v_searcher_1597_; lean_object* v___x_1598_; 
v_searcher_1597_ = lean_ctor_get(v_x_1596_, 1);
lean_inc(v_searcher_1597_);
v___x_1598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1598_, 0, v_searcher_1597_);
return v___x_1598_;
}
else
{
lean_object* v___x_1599_; 
v___x_1599_ = lean_box(0);
return v___x_1599_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___redArg___boxed(lean_object* v_x_1600_){
_start:
{
lean_object* v_res_1601_; 
v_res_1601_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___redArg(v_x_1600_);
lean_dec(v_x_1600_);
return v_res_1601_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption(lean_object* v_00_u03c1_1602_, lean_object* v_00_u03c1_1603_, lean_object* v_00_u03c3_1604_, lean_object* v_inst_1605_, lean_object* v_s_1606_, lean_object* v_x_1607_){
_start:
{
lean_object* v___x_1608_; 
v___x_1608_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___redArg(v_x_1607_);
return v___x_1608_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption___boxed(lean_object* v_00_u03c1_1609_, lean_object* v_00_u03c1_1610_, lean_object* v_00_u03c3_1611_, lean_object* v_inst_1612_, lean_object* v_s_1613_, lean_object* v_x_1614_){
_start:
{
lean_object* v_res_1615_; 
v_res_1615_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_toOption(v_00_u03c1_1609_, v_00_u03c1_1610_, v_00_u03c3_1611_, v_inst_1612_, v_s_1613_, v_x_1614_);
lean_dec(v_x_1614_);
lean_dec_ref(v_s_1613_);
lean_dec(v_inst_1612_);
lean_dec(v_00_u03c1_1610_);
return v_res_1615_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation___redArg(){
_start:
{
lean_object* v___x_1617_; 
v___x_1617_ = lean_box(0);
return v___x_1617_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation___redArg___boxed(lean_object* v___dummy_1618_){
_start:
{
lean_object* v_res_1619_; 
v_res_1619_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation___redArg();
return v_res_1619_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation(lean_object* v_00_u03c1_1620_, lean_object* v_00_u03c1_1621_, lean_object* v_00_u03c3_1622_, lean_object* v_inst_1623_, lean_object* v_inst_1624_, lean_object* v_s_1625_, lean_object* v_inst_1626_){
_start:
{
lean_object* v___x_1627_; 
v___x_1627_ = lean_box(0);
return v___x_1627_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation___boxed(lean_object* v_00_u03c1_1628_, lean_object* v_00_u03c1_1629_, lean_object* v_00_u03c3_1630_, lean_object* v_inst_1631_, lean_object* v_inst_1632_, lean_object* v_s_1633_, lean_object* v_inst_1634_){
_start:
{
lean_object* v_res_1635_; 
v_res_1635_ = l___private_Init_Data_String_Slice_Pattern_0__String_Slice_RevSplitIterator_finitenessRelation(v_00_u03c1_1628_, v_00_u03c1_1629_, v_00_u03c3_1630_, v_inst_1631_, v_inst_1632_, v_s_1633_, v_inst_1634_);
lean_dec_ref(v_s_1633_);
lean_dec(v_inst_1632_);
lean_dec(v_inst_1631_);
lean_dec(v_00_u03c1_1629_);
return v_res_1635_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__0(lean_object* v_toPure_1636_, lean_object* v_recur_1637_, lean_object* v_it_1638_, lean_object* v_____do__lift_1639_){
_start:
{
if (lean_obj_tag(v_____do__lift_1639_) == 0)
{
lean_object* v_a_1640_; lean_object* v___x_1641_; 
lean_dec(v_it_1638_);
lean_dec(v_recur_1637_);
v_a_1640_ = lean_ctor_get(v_____do__lift_1639_, 0);
lean_inc(v_a_1640_);
lean_dec_ref_known(v_____do__lift_1639_, 1);
v___x_1641_ = lean_apply_2(v_toPure_1636_, lean_box(0), v_a_1640_);
return v___x_1641_;
}
else
{
lean_object* v_a_1642_; lean_object* v___x_1643_; 
lean_dec(v_toPure_1636_);
v_a_1642_ = lean_ctor_get(v_____do__lift_1639_, 0);
lean_inc(v_a_1642_);
lean_dec_ref_known(v_____do__lift_1639_, 1);
v___x_1643_ = lean_apply_4(v_recur_1637_, v_it_1638_, v_a_1642_, lean_box(0), lean_box(0));
return v___x_1643_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__1(lean_object* v_toPure_1644_, lean_object* v_recur_1645_, lean_object* v___y_1646_, lean_object* v_acc_1647_, lean_object* v_toBind_1648_, lean_object* v_s_1649_){
_start:
{
switch(lean_obj_tag(v_s_1649_))
{
case 0:
{
lean_object* v_it_1650_; lean_object* v_out_1651_; lean_object* v___f_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; 
v_it_1650_ = lean_ctor_get(v_s_1649_, 0);
lean_inc(v_it_1650_);
v_out_1651_ = lean_ctor_get(v_s_1649_, 1);
lean_inc(v_out_1651_);
lean_dec_ref_known(v_s_1649_, 2);
v___f_1652_ = lean_alloc_closure((void*)(l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1652_, 0, v_toPure_1644_);
lean_closure_set(v___f_1652_, 1, v_recur_1645_);
lean_closure_set(v___f_1652_, 2, v_it_1650_);
v___x_1653_ = lean_apply_3(v___y_1646_, v_out_1651_, lean_box(0), v_acc_1647_);
v___x_1654_ = lean_apply_4(v_toBind_1648_, lean_box(0), lean_box(0), v___x_1653_, v___f_1652_);
return v___x_1654_;
}
case 1:
{
lean_object* v_it_1655_; lean_object* v___x_1656_; 
lean_dec(v_toBind_1648_);
lean_dec(v___y_1646_);
lean_dec(v_toPure_1644_);
v_it_1655_ = lean_ctor_get(v_s_1649_, 0);
lean_inc(v_it_1655_);
lean_dec_ref_known(v_s_1649_, 1);
v___x_1656_ = lean_apply_4(v_recur_1645_, v_it_1655_, v_acc_1647_, lean_box(0), lean_box(0));
return v___x_1656_;
}
default: 
{
lean_object* v___x_1657_; 
lean_dec(v_toBind_1648_);
lean_dec(v___y_1646_);
lean_dec(v_recur_1645_);
v___x_1657_ = lean_apply_2(v_toPure_1644_, lean_box(0), v_acc_1647_);
return v___x_1657_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__2(lean_object* v_toPure_1658_, lean_object* v___y_1659_, lean_object* v_toBind_1660_, lean_object* v_inst_1661_, lean_object* v_s_1662_, lean_object* v_toPure_1663_, lean_object* v_lift_1664_, lean_object* v_it_1665_, lean_object* v_acc_1666_, lean_object* v_hP_1667_, lean_object* v_recur_1668_){
_start:
{
lean_object* v___f_1669_; 
v___f_1669_ = lean_alloc_closure((void*)(l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__1), 6, 5);
lean_closure_set(v___f_1669_, 0, v_toPure_1658_);
lean_closure_set(v___f_1669_, 1, v_recur_1668_);
lean_closure_set(v___f_1669_, 2, v___y_1659_);
lean_closure_set(v___f_1669_, 3, v_acc_1666_);
lean_closure_set(v___f_1669_, 4, v_toBind_1660_);
if (lean_obj_tag(v_it_1665_) == 0)
{
lean_object* v_currPos_1670_; lean_object* v_searcher_1671_; lean_object* v___x_1673_; uint8_t v_isShared_1674_; uint8_t v_isSharedCheck_1734_; 
v_currPos_1670_ = lean_ctor_get(v_it_1665_, 0);
v_searcher_1671_ = lean_ctor_get(v_it_1665_, 1);
v_isSharedCheck_1734_ = !lean_is_exclusive(v_it_1665_);
if (v_isSharedCheck_1734_ == 0)
{
v___x_1673_ = v_it_1665_;
v_isShared_1674_ = v_isSharedCheck_1734_;
goto v_resetjp_1672_;
}
else
{
lean_inc(v_searcher_1671_);
lean_inc(v_currPos_1670_);
lean_dec(v_it_1665_);
v___x_1673_ = lean_box(0);
v_isShared_1674_ = v_isSharedCheck_1734_;
goto v_resetjp_1672_;
}
v_resetjp_1672_:
{
lean_object* v___x_1675_; 
lean_inc_ref(v_s_1662_);
v___x_1675_ = lean_apply_2(v_inst_1661_, v_s_1662_, v_searcher_1671_);
switch(lean_obj_tag(v___x_1675_))
{
case 0:
{
lean_object* v_out_1676_; 
v_out_1676_ = lean_ctor_get(v___x_1675_, 1);
lean_inc(v_out_1676_);
if (lean_obj_tag(v_out_1676_) == 0)
{
lean_object* v_it_1677_; lean_object* v___x_1679_; 
lean_dec_ref_known(v_out_1676_, 2);
lean_dec_ref(v_s_1662_);
v_it_1677_ = lean_ctor_get(v___x_1675_, 0);
lean_inc(v_it_1677_);
lean_dec_ref_known(v___x_1675_, 2);
if (v_isShared_1674_ == 0)
{
lean_ctor_set(v___x_1673_, 1, v_it_1677_);
v___x_1679_ = v___x_1673_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1683_; 
v_reuseFailAlloc_1683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1683_, 0, v_currPos_1670_);
lean_ctor_set(v_reuseFailAlloc_1683_, 1, v_it_1677_);
v___x_1679_ = v_reuseFailAlloc_1683_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1680_, 0, v___x_1679_);
v___x_1681_ = lean_apply_2(v_toPure_1663_, lean_box(0), v___x_1680_);
v___x_1682_ = lean_apply_4(v_lift_1664_, lean_box(0), lean_box(0), v___f_1669_, v___x_1681_);
return v___x_1682_;
}
}
else
{
lean_object* v_it_1684_; lean_object* v___x_1686_; uint8_t v_isShared_1687_; uint8_t v_isSharedCheck_1699_; 
v_it_1684_ = lean_ctor_get(v___x_1675_, 0);
v_isSharedCheck_1699_ = !lean_is_exclusive(v___x_1675_);
if (v_isSharedCheck_1699_ == 0)
{
lean_object* v_unused_1700_; 
v_unused_1700_ = lean_ctor_get(v___x_1675_, 1);
lean_dec(v_unused_1700_);
v___x_1686_ = v___x_1675_;
v_isShared_1687_ = v_isSharedCheck_1699_;
goto v_resetjp_1685_;
}
else
{
lean_inc(v_it_1684_);
lean_dec(v___x_1675_);
v___x_1686_ = lean_box(0);
v_isShared_1687_ = v_isSharedCheck_1699_;
goto v_resetjp_1685_;
}
v_resetjp_1685_:
{
lean_object* v_startPos_1688_; lean_object* v_endPos_1689_; lean_object* v_slice_1690_; lean_object* v_nextIt_1692_; 
v_startPos_1688_ = lean_ctor_get(v_out_1676_, 0);
lean_inc(v_startPos_1688_);
v_endPos_1689_ = lean_ctor_get(v_out_1676_, 1);
lean_inc(v_endPos_1689_);
lean_dec_ref_known(v_out_1676_, 2);
v_slice_1690_ = l_String_Slice_slice_x21(v_s_1662_, v_endPos_1689_, v_currPos_1670_);
lean_dec(v_currPos_1670_);
lean_dec(v_endPos_1689_);
if (v_isShared_1674_ == 0)
{
lean_ctor_set(v___x_1673_, 1, v_it_1684_);
lean_ctor_set(v___x_1673_, 0, v_startPos_1688_);
v_nextIt_1692_ = v___x_1673_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_startPos_1688_);
lean_ctor_set(v_reuseFailAlloc_1698_, 1, v_it_1684_);
v_nextIt_1692_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
lean_object* v___x_1694_; 
if (v_isShared_1687_ == 0)
{
lean_ctor_set(v___x_1686_, 1, v_slice_1690_);
lean_ctor_set(v___x_1686_, 0, v_nextIt_1692_);
v___x_1694_ = v___x_1686_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1697_; 
v_reuseFailAlloc_1697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1697_, 0, v_nextIt_1692_);
lean_ctor_set(v_reuseFailAlloc_1697_, 1, v_slice_1690_);
v___x_1694_ = v_reuseFailAlloc_1697_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
lean_object* v___x_1695_; lean_object* v___x_1696_; 
v___x_1695_ = lean_apply_2(v_toPure_1663_, lean_box(0), v___x_1694_);
v___x_1696_ = lean_apply_4(v_lift_1664_, lean_box(0), lean_box(0), v___f_1669_, v___x_1695_);
return v___x_1696_;
}
}
}
}
}
case 1:
{
lean_object* v_it_1701_; lean_object* v___x_1703_; uint8_t v_isShared_1704_; uint8_t v_isSharedCheck_1713_; 
lean_dec_ref(v_s_1662_);
v_it_1701_ = lean_ctor_get(v___x_1675_, 0);
v_isSharedCheck_1713_ = !lean_is_exclusive(v___x_1675_);
if (v_isSharedCheck_1713_ == 0)
{
v___x_1703_ = v___x_1675_;
v_isShared_1704_ = v_isSharedCheck_1713_;
goto v_resetjp_1702_;
}
else
{
lean_inc(v_it_1701_);
lean_dec(v___x_1675_);
v___x_1703_ = lean_box(0);
v_isShared_1704_ = v_isSharedCheck_1713_;
goto v_resetjp_1702_;
}
v_resetjp_1702_:
{
lean_object* v___x_1706_; 
if (v_isShared_1674_ == 0)
{
lean_ctor_set(v___x_1673_, 1, v_it_1701_);
v___x_1706_ = v___x_1673_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v_currPos_1670_);
lean_ctor_set(v_reuseFailAlloc_1712_, 1, v_it_1701_);
v___x_1706_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
lean_object* v___x_1708_; 
if (v_isShared_1704_ == 0)
{
lean_ctor_set(v___x_1703_, 0, v___x_1706_);
v___x_1708_ = v___x_1703_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v___x_1706_);
v___x_1708_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1709_ = lean_apply_2(v_toPure_1663_, lean_box(0), v___x_1708_);
v___x_1710_ = lean_apply_4(v_lift_1664_, lean_box(0), lean_box(0), v___f_1669_, v___x_1709_);
return v___x_1710_;
}
}
}
}
default: 
{
lean_object* v___x_1714_; uint8_t v_decide_1715_; 
lean_del_object(v___x_1673_);
v___x_1714_ = lean_unsigned_to_nat(0u);
v_decide_1715_ = lean_nat_dec_eq(v_currPos_1670_, v___x_1714_);
if (v_decide_1715_ == 0)
{
lean_object* v_str_1716_; lean_object* v_startInclusive_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1729_; 
v_str_1716_ = lean_ctor_get(v_s_1662_, 0);
v_startInclusive_1717_ = lean_ctor_get(v_s_1662_, 1);
v_isSharedCheck_1729_ = !lean_is_exclusive(v_s_1662_);
if (v_isSharedCheck_1729_ == 0)
{
lean_object* v_unused_1730_; 
v_unused_1730_ = lean_ctor_get(v_s_1662_, 2);
lean_dec(v_unused_1730_);
v___x_1719_ = v_s_1662_;
v_isShared_1720_ = v_isSharedCheck_1729_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_startInclusive_1717_);
lean_inc(v_str_1716_);
lean_dec(v_s_1662_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1729_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v___x_1721_; lean_object* v_slice_1723_; 
v___x_1721_ = lean_nat_add(v_startInclusive_1717_, v_currPos_1670_);
lean_dec(v_currPos_1670_);
if (v_isShared_1720_ == 0)
{
lean_ctor_set(v___x_1719_, 2, v___x_1721_);
v_slice_1723_ = v___x_1719_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v_str_1716_);
lean_ctor_set(v_reuseFailAlloc_1728_, 1, v_startInclusive_1717_);
lean_ctor_set(v_reuseFailAlloc_1728_, 2, v___x_1721_);
v_slice_1723_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; 
v___x_1724_ = lean_box(1);
v___x_1725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1725_, 0, v___x_1724_);
lean_ctor_set(v___x_1725_, 1, v_slice_1723_);
v___x_1726_ = lean_apply_2(v_toPure_1663_, lean_box(0), v___x_1725_);
v___x_1727_ = lean_apply_4(v_lift_1664_, lean_box(0), lean_box(0), v___f_1669_, v___x_1726_);
return v___x_1727_;
}
}
}
else
{
lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; 
lean_dec(v_currPos_1670_);
lean_dec_ref(v_s_1662_);
v___x_1731_ = lean_box(2);
v___x_1732_ = lean_apply_2(v_toPure_1663_, lean_box(0), v___x_1731_);
v___x_1733_ = lean_apply_4(v_lift_1664_, lean_box(0), lean_box(0), v___f_1669_, v___x_1732_);
return v___x_1733_;
}
}
}
}
}
else
{
lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
lean_dec_ref(v_s_1662_);
lean_dec(v_inst_1661_);
v___x_1735_ = lean_box(2);
v___x_1736_ = lean_apply_2(v_toPure_1663_, lean_box(0), v___x_1735_);
v___x_1737_ = lean_apply_4(v_lift_1664_, lean_box(0), lean_box(0), v___f_1669_, v___x_1736_);
return v___x_1737_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__3(lean_object* v_inst_1738_, lean_object* v_inst_1739_, lean_object* v_s_1740_, lean_object* v_toPure_1741_, lean_object* v_lift_1742_, lean_object* v_00_u03b3_1743_, lean_object* v_Pl_1744_, lean_object* v_it_1745_, lean_object* v_init_1746_, lean_object* v___y_1747_){
_start:
{
lean_object* v_toApplicative_1748_; lean_object* v_toBind_1749_; lean_object* v_toPure_1750_; lean_object* v___f_1751_; lean_object* v___x_1752_; 
v_toApplicative_1748_ = lean_ctor_get(v_inst_1738_, 0);
lean_inc_ref(v_toApplicative_1748_);
v_toBind_1749_ = lean_ctor_get(v_inst_1738_, 1);
lean_inc(v_toBind_1749_);
lean_dec_ref(v_inst_1738_);
v_toPure_1750_ = lean_ctor_get(v_toApplicative_1748_, 1);
lean_inc(v_toPure_1750_);
lean_dec_ref(v_toApplicative_1748_);
v___f_1751_ = lean_alloc_closure((void*)(l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__2), 11, 7);
lean_closure_set(v___f_1751_, 0, v_toPure_1750_);
lean_closure_set(v___f_1751_, 1, v___y_1747_);
lean_closure_set(v___f_1751_, 2, v_toBind_1749_);
lean_closure_set(v___f_1751_, 3, v_inst_1739_);
lean_closure_set(v___f_1751_, 4, v_s_1740_);
lean_closure_set(v___f_1751_, 5, v_toPure_1741_);
lean_closure_set(v___f_1751_, 6, v_lift_1742_);
v___x_1752_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_1751_, v_it_1745_, v_init_1746_, lean_box(0));
return v___x_1752_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg(lean_object* v_inst_1753_, lean_object* v_s_1754_, lean_object* v_inst_1755_, lean_object* v_inst_1756_){
_start:
{
lean_object* v_toApplicative_1757_; lean_object* v_toPure_1758_; lean_object* v___f_1759_; 
v_toApplicative_1757_ = lean_ctor_get(v_inst_1755_, 0);
lean_inc_ref(v_toApplicative_1757_);
lean_dec_ref(v_inst_1755_);
v_toPure_1758_ = lean_ctor_get(v_toApplicative_1757_, 1);
lean_inc(v_toPure_1758_);
lean_dec_ref(v_toApplicative_1757_);
v___f_1759_ = lean_alloc_closure((void*)(l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg___lam__3), 10, 4);
lean_closure_set(v___f_1759_, 0, v_inst_1756_);
lean_closure_set(v___f_1759_, 1, v_inst_1753_);
lean_closure_set(v___f_1759_, 2, v_s_1754_);
lean_closure_set(v___f_1759_, 3, v_toPure_1758_);
return v___f_1759_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad(lean_object* v_00_u03c1_1760_, lean_object* v_00_u03c1_1761_, lean_object* v_00_u03c3_1762_, lean_object* v_inst_1763_, lean_object* v_inst_1764_, lean_object* v_m_1765_, lean_object* v_n_1766_, lean_object* v_s_1767_, lean_object* v_inst_1768_, lean_object* v_inst_1769_){
_start:
{
lean_object* v___x_1770_; 
v___x_1770_ = l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___redArg(v_inst_1763_, v_s_1767_, v_inst_1768_, v_inst_1769_);
return v___x_1770_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad___boxed(lean_object* v_00_u03c1_1771_, lean_object* v_00_u03c1_1772_, lean_object* v_00_u03c3_1773_, lean_object* v_inst_1774_, lean_object* v_inst_1775_, lean_object* v_m_1776_, lean_object* v_n_1777_, lean_object* v_s_1778_, lean_object* v_inst_1779_, lean_object* v_inst_1780_){
_start:
{
lean_object* v_res_1781_; 
v_res_1781_ = l_String_Slice_RevSplitIterator_instIteratorLoopOfMonad(v_00_u03c1_1771_, v_00_u03c1_1772_, v_00_u03c3_1773_, v_inst_1774_, v_inst_1775_, v_m_1776_, v_n_1777_, v_s_1778_, v_inst_1779_, v_inst_1780_);
lean_dec(v_inst_1775_);
lean_dec(v_00_u03c1_1772_);
return v_res_1781_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revSplit___redArg(lean_object* v_s_1782_, lean_object* v_inst_1783_){
_start:
{
lean_object* v_startInclusive_1784_; lean_object* v_endExclusive_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; 
v_startInclusive_1784_ = lean_ctor_get(v_s_1782_, 1);
v_endExclusive_1785_ = lean_ctor_get(v_s_1782_, 2);
v___x_1786_ = lean_nat_sub(v_endExclusive_1785_, v_startInclusive_1784_);
v___x_1787_ = lean_apply_1(v_inst_1783_, v_s_1782_);
v___x_1788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1788_, 0, v___x_1786_);
lean_ctor_set(v___x_1788_, 1, v___x_1787_);
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revSplit(lean_object* v_00_u03c3_1789_, lean_object* v_00_u03c1_1790_, lean_object* v_s_1791_, lean_object* v_pat_1792_, lean_object* v_inst_1793_){
_start:
{
lean_object* v___x_1794_; 
v___x_1794_ = l_String_Slice_revSplit___redArg(v_s_1791_, v_inst_1793_);
return v___x_1794_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revSplit___boxed(lean_object* v_00_u03c3_1795_, lean_object* v_00_u03c1_1796_, lean_object* v_s_1797_, lean_object* v_pat_1798_, lean_object* v_inst_1799_){
_start:
{
lean_object* v_res_1800_; 
v_res_1800_ = l_String_Slice_revSplit(v_00_u03c3_1795_, v_00_u03c1_1796_, v_s_1797_, v_pat_1798_, v_inst_1799_);
lean_dec(v_pat_1798_);
return v_res_1800_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffix_x3f___redArg(lean_object* v_s_1801_, lean_object* v_inst_1802_){
_start:
{
lean_object* v_skipSuffix_x3f_1803_; lean_object* v___x_1804_; 
v_skipSuffix_x3f_1803_ = lean_ctor_get(v_inst_1802_, 0);
lean_inc_ref(v_skipSuffix_x3f_1803_);
lean_dec_ref(v_inst_1802_);
v___x_1804_ = lean_apply_1(v_skipSuffix_x3f_1803_, v_s_1801_);
return v___x_1804_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffix_x3f(lean_object* v_00_u03c1_1805_, lean_object* v_s_1806_, lean_object* v_pat_1807_, lean_object* v_inst_1808_){
_start:
{
lean_object* v_skipSuffix_x3f_1809_; lean_object* v___x_1810_; 
v_skipSuffix_x3f_1809_ = lean_ctor_get(v_inst_1808_, 0);
lean_inc_ref(v_skipSuffix_x3f_1809_);
lean_dec_ref(v_inst_1808_);
v___x_1810_ = lean_apply_1(v_skipSuffix_x3f_1809_, v_s_1806_);
return v___x_1810_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffix_x3f___boxed(lean_object* v_00_u03c1_1811_, lean_object* v_s_1812_, lean_object* v_pat_1813_, lean_object* v_inst_1814_){
_start:
{
lean_object* v_res_1815_; 
v_res_1815_ = l_String_Slice_skipSuffix_x3f(v_00_u03c1_1811_, v_s_1812_, v_pat_1813_, v_inst_1814_);
lean_dec(v_pat_1813_);
return v_res_1815_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkip_x3f___redArg(lean_object* v_s_1816_, lean_object* v_pos_1817_, lean_object* v_inst_1818_){
_start:
{
lean_object* v_str_1819_; lean_object* v_startInclusive_1820_; lean_object* v___x_1822_; uint8_t v_isShared_1823_; uint8_t v_isSharedCheck_1838_; 
v_str_1819_ = lean_ctor_get(v_s_1816_, 0);
v_startInclusive_1820_ = lean_ctor_get(v_s_1816_, 1);
v_isSharedCheck_1838_ = !lean_is_exclusive(v_s_1816_);
if (v_isSharedCheck_1838_ == 0)
{
lean_object* v_unused_1839_; 
v_unused_1839_ = lean_ctor_get(v_s_1816_, 2);
lean_dec(v_unused_1839_);
v___x_1822_ = v_s_1816_;
v_isShared_1823_ = v_isSharedCheck_1838_;
goto v_resetjp_1821_;
}
else
{
lean_inc(v_startInclusive_1820_);
lean_inc(v_str_1819_);
lean_dec(v_s_1816_);
v___x_1822_ = lean_box(0);
v_isShared_1823_ = v_isSharedCheck_1838_;
goto v_resetjp_1821_;
}
v_resetjp_1821_:
{
lean_object* v_skipSuffix_x3f_1824_; lean_object* v___x_1825_; lean_object* v___x_1827_; 
v_skipSuffix_x3f_1824_ = lean_ctor_get(v_inst_1818_, 0);
lean_inc_ref(v_skipSuffix_x3f_1824_);
lean_dec_ref(v_inst_1818_);
v___x_1825_ = lean_nat_add(v_startInclusive_1820_, v_pos_1817_);
if (v_isShared_1823_ == 0)
{
lean_ctor_set(v___x_1822_, 2, v___x_1825_);
v___x_1827_ = v___x_1822_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1837_; 
v_reuseFailAlloc_1837_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1837_, 0, v_str_1819_);
lean_ctor_set(v_reuseFailAlloc_1837_, 1, v_startInclusive_1820_);
lean_ctor_set(v_reuseFailAlloc_1837_, 2, v___x_1825_);
v___x_1827_ = v_reuseFailAlloc_1837_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
lean_object* v___x_1828_; 
v___x_1828_ = lean_apply_1(v_skipSuffix_x3f_1824_, v___x_1827_);
if (lean_obj_tag(v___x_1828_) == 0)
{
return v___x_1828_;
}
else
{
lean_object* v_val_1829_; lean_object* v___x_1831_; uint8_t v_isShared_1832_; uint8_t v_isSharedCheck_1836_; 
v_val_1829_ = lean_ctor_get(v___x_1828_, 0);
v_isSharedCheck_1836_ = !lean_is_exclusive(v___x_1828_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1831_ = v___x_1828_;
v_isShared_1832_ = v_isSharedCheck_1836_;
goto v_resetjp_1830_;
}
else
{
lean_inc(v_val_1829_);
lean_dec(v___x_1828_);
v___x_1831_ = lean_box(0);
v_isShared_1832_ = v_isSharedCheck_1836_;
goto v_resetjp_1830_;
}
v_resetjp_1830_:
{
lean_object* v___x_1834_; 
if (v_isShared_1832_ == 0)
{
v___x_1834_ = v___x_1831_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v_val_1829_);
v___x_1834_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
return v___x_1834_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkip_x3f___redArg___boxed(lean_object* v_s_1840_, lean_object* v_pos_1841_, lean_object* v_inst_1842_){
_start:
{
lean_object* v_res_1843_; 
v_res_1843_ = l_String_Slice_Pos_revSkip_x3f___redArg(v_s_1840_, v_pos_1841_, v_inst_1842_);
lean_dec(v_pos_1841_);
return v_res_1843_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkip_x3f(lean_object* v_00_u03c1_1844_, lean_object* v_s_1845_, lean_object* v_pos_1846_, lean_object* v_pat_1847_, lean_object* v_inst_1848_){
_start:
{
lean_object* v_str_1849_; lean_object* v_startInclusive_1850_; lean_object* v___x_1852_; uint8_t v_isShared_1853_; uint8_t v_isSharedCheck_1868_; 
v_str_1849_ = lean_ctor_get(v_s_1845_, 0);
v_startInclusive_1850_ = lean_ctor_get(v_s_1845_, 1);
v_isSharedCheck_1868_ = !lean_is_exclusive(v_s_1845_);
if (v_isSharedCheck_1868_ == 0)
{
lean_object* v_unused_1869_; 
v_unused_1869_ = lean_ctor_get(v_s_1845_, 2);
lean_dec(v_unused_1869_);
v___x_1852_ = v_s_1845_;
v_isShared_1853_ = v_isSharedCheck_1868_;
goto v_resetjp_1851_;
}
else
{
lean_inc(v_startInclusive_1850_);
lean_inc(v_str_1849_);
lean_dec(v_s_1845_);
v___x_1852_ = lean_box(0);
v_isShared_1853_ = v_isSharedCheck_1868_;
goto v_resetjp_1851_;
}
v_resetjp_1851_:
{
lean_object* v_skipSuffix_x3f_1854_; lean_object* v___x_1855_; lean_object* v___x_1857_; 
v_skipSuffix_x3f_1854_ = lean_ctor_get(v_inst_1848_, 0);
lean_inc_ref(v_skipSuffix_x3f_1854_);
lean_dec_ref(v_inst_1848_);
v___x_1855_ = lean_nat_add(v_startInclusive_1850_, v_pos_1846_);
if (v_isShared_1853_ == 0)
{
lean_ctor_set(v___x_1852_, 2, v___x_1855_);
v___x_1857_ = v___x_1852_;
goto v_reusejp_1856_;
}
else
{
lean_object* v_reuseFailAlloc_1867_; 
v_reuseFailAlloc_1867_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1867_, 0, v_str_1849_);
lean_ctor_set(v_reuseFailAlloc_1867_, 1, v_startInclusive_1850_);
lean_ctor_set(v_reuseFailAlloc_1867_, 2, v___x_1855_);
v___x_1857_ = v_reuseFailAlloc_1867_;
goto v_reusejp_1856_;
}
v_reusejp_1856_:
{
lean_object* v___x_1858_; 
v___x_1858_ = lean_apply_1(v_skipSuffix_x3f_1854_, v___x_1857_);
if (lean_obj_tag(v___x_1858_) == 0)
{
return v___x_1858_;
}
else
{
lean_object* v_val_1859_; lean_object* v___x_1861_; uint8_t v_isShared_1862_; uint8_t v_isSharedCheck_1866_; 
v_val_1859_ = lean_ctor_get(v___x_1858_, 0);
v_isSharedCheck_1866_ = !lean_is_exclusive(v___x_1858_);
if (v_isSharedCheck_1866_ == 0)
{
v___x_1861_ = v___x_1858_;
v_isShared_1862_ = v_isSharedCheck_1866_;
goto v_resetjp_1860_;
}
else
{
lean_inc(v_val_1859_);
lean_dec(v___x_1858_);
v___x_1861_ = lean_box(0);
v_isShared_1862_ = v_isSharedCheck_1866_;
goto v_resetjp_1860_;
}
v_resetjp_1860_:
{
lean_object* v___x_1864_; 
if (v_isShared_1862_ == 0)
{
v___x_1864_ = v___x_1861_;
goto v_reusejp_1863_;
}
else
{
lean_object* v_reuseFailAlloc_1865_; 
v_reuseFailAlloc_1865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1865_, 0, v_val_1859_);
v___x_1864_ = v_reuseFailAlloc_1865_;
goto v_reusejp_1863_;
}
v_reusejp_1863_:
{
return v___x_1864_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkip_x3f___boxed(lean_object* v_00_u03c1_1870_, lean_object* v_s_1871_, lean_object* v_pos_1872_, lean_object* v_pat_1873_, lean_object* v_inst_1874_){
_start:
{
lean_object* v_res_1875_; 
v_res_1875_ = l_String_Slice_Pos_revSkip_x3f(v_00_u03c1_1870_, v_s_1871_, v_pos_1872_, v_pat_1873_, v_inst_1874_);
lean_dec(v_pat_1873_);
lean_dec(v_pos_1872_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix_x3f___redArg(lean_object* v_s_1876_, lean_object* v_inst_1877_){
_start:
{
lean_object* v_skipSuffix_x3f_1878_; lean_object* v___x_1879_; 
v_skipSuffix_x3f_1878_ = lean_ctor_get(v_inst_1877_, 0);
lean_inc_ref(v_skipSuffix_x3f_1878_);
lean_dec_ref(v_inst_1877_);
lean_inc_ref(v_s_1876_);
v___x_1879_ = lean_apply_1(v_skipSuffix_x3f_1878_, v_s_1876_);
if (lean_obj_tag(v___x_1879_) == 0)
{
lean_object* v___x_1880_; 
lean_dec_ref(v_s_1876_);
v___x_1880_ = lean_box(0);
return v___x_1880_;
}
else
{
lean_object* v_val_1881_; lean_object* v___x_1883_; uint8_t v_isShared_1884_; uint8_t v_isSharedCheck_1899_; 
v_val_1881_ = lean_ctor_get(v___x_1879_, 0);
v_isSharedCheck_1899_ = !lean_is_exclusive(v___x_1879_);
if (v_isSharedCheck_1899_ == 0)
{
v___x_1883_ = v___x_1879_;
v_isShared_1884_ = v_isSharedCheck_1899_;
goto v_resetjp_1882_;
}
else
{
lean_inc(v_val_1881_);
lean_dec(v___x_1879_);
v___x_1883_ = lean_box(0);
v_isShared_1884_ = v_isSharedCheck_1899_;
goto v_resetjp_1882_;
}
v_resetjp_1882_:
{
lean_object* v_str_1885_; lean_object* v_startInclusive_1886_; lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1897_; 
v_str_1885_ = lean_ctor_get(v_s_1876_, 0);
v_startInclusive_1886_ = lean_ctor_get(v_s_1876_, 1);
v_isSharedCheck_1897_ = !lean_is_exclusive(v_s_1876_);
if (v_isSharedCheck_1897_ == 0)
{
lean_object* v_unused_1898_; 
v_unused_1898_ = lean_ctor_get(v_s_1876_, 2);
lean_dec(v_unused_1898_);
v___x_1888_ = v_s_1876_;
v_isShared_1889_ = v_isSharedCheck_1897_;
goto v_resetjp_1887_;
}
else
{
lean_inc(v_startInclusive_1886_);
lean_inc(v_str_1885_);
lean_dec(v_s_1876_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1897_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v___x_1890_; lean_object* v___x_1892_; 
v___x_1890_ = lean_nat_add(v_startInclusive_1886_, v_val_1881_);
lean_dec(v_val_1881_);
if (v_isShared_1889_ == 0)
{
lean_ctor_set(v___x_1888_, 2, v___x_1890_);
v___x_1892_ = v___x_1888_;
goto v_reusejp_1891_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v_str_1885_);
lean_ctor_set(v_reuseFailAlloc_1896_, 1, v_startInclusive_1886_);
lean_ctor_set(v_reuseFailAlloc_1896_, 2, v___x_1890_);
v___x_1892_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1891_;
}
v_reusejp_1891_:
{
lean_object* v___x_1894_; 
if (v_isShared_1884_ == 0)
{
lean_ctor_set(v___x_1883_, 0, v___x_1892_);
v___x_1894_ = v___x_1883_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v___x_1892_);
v___x_1894_ = v_reuseFailAlloc_1895_;
goto v_reusejp_1893_;
}
v_reusejp_1893_:
{
return v___x_1894_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix_x3f(lean_object* v_00_u03c1_1900_, lean_object* v_s_1901_, lean_object* v_pat_1902_, lean_object* v_inst_1903_){
_start:
{
lean_object* v_skipSuffix_x3f_1904_; lean_object* v___x_1905_; 
v_skipSuffix_x3f_1904_ = lean_ctor_get(v_inst_1903_, 0);
lean_inc_ref(v_skipSuffix_x3f_1904_);
lean_dec_ref(v_inst_1903_);
lean_inc_ref(v_s_1901_);
v___x_1905_ = lean_apply_1(v_skipSuffix_x3f_1904_, v_s_1901_);
if (lean_obj_tag(v___x_1905_) == 0)
{
lean_object* v___x_1906_; 
lean_dec_ref(v_s_1901_);
v___x_1906_ = lean_box(0);
return v___x_1906_;
}
else
{
lean_object* v_val_1907_; lean_object* v___x_1909_; uint8_t v_isShared_1910_; uint8_t v_isSharedCheck_1925_; 
v_val_1907_ = lean_ctor_get(v___x_1905_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1905_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1909_ = v___x_1905_;
v_isShared_1910_ = v_isSharedCheck_1925_;
goto v_resetjp_1908_;
}
else
{
lean_inc(v_val_1907_);
lean_dec(v___x_1905_);
v___x_1909_ = lean_box(0);
v_isShared_1910_ = v_isSharedCheck_1925_;
goto v_resetjp_1908_;
}
v_resetjp_1908_:
{
lean_object* v_str_1911_; lean_object* v_startInclusive_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1923_; 
v_str_1911_ = lean_ctor_get(v_s_1901_, 0);
v_startInclusive_1912_ = lean_ctor_get(v_s_1901_, 1);
v_isSharedCheck_1923_ = !lean_is_exclusive(v_s_1901_);
if (v_isSharedCheck_1923_ == 0)
{
lean_object* v_unused_1924_; 
v_unused_1924_ = lean_ctor_get(v_s_1901_, 2);
lean_dec(v_unused_1924_);
v___x_1914_ = v_s_1901_;
v_isShared_1915_ = v_isSharedCheck_1923_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_startInclusive_1912_);
lean_inc(v_str_1911_);
lean_dec(v_s_1901_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1923_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1916_; lean_object* v___x_1918_; 
v___x_1916_ = lean_nat_add(v_startInclusive_1912_, v_val_1907_);
lean_dec(v_val_1907_);
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 2, v___x_1916_);
v___x_1918_ = v___x_1914_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_str_1911_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v_startInclusive_1912_);
lean_ctor_set(v_reuseFailAlloc_1922_, 2, v___x_1916_);
v___x_1918_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
lean_object* v___x_1920_; 
if (v_isShared_1910_ == 0)
{
lean_ctor_set(v___x_1909_, 0, v___x_1918_);
v___x_1920_ = v___x_1909_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v___x_1918_);
v___x_1920_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
return v___x_1920_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix_x3f___boxed(lean_object* v_00_u03c1_1926_, lean_object* v_s_1927_, lean_object* v_pat_1928_, lean_object* v_inst_1929_){
_start:
{
lean_object* v_res_1930_; 
v_res_1930_ = l_String_Slice_dropSuffix_x3f(v_00_u03c1_1926_, v_s_1927_, v_pat_1928_, v_inst_1929_);
lean_dec(v_pat_1928_);
return v_res_1930_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___redArg(lean_object* v_s_1931_, lean_object* v_inst_1932_){
_start:
{
lean_object* v_skipSuffix_x3f_1933_; lean_object* v___x_1934_; 
v_skipSuffix_x3f_1933_ = lean_ctor_get(v_inst_1932_, 0);
lean_inc_ref(v_skipSuffix_x3f_1933_);
lean_dec_ref(v_inst_1932_);
lean_inc_ref(v_s_1931_);
v___x_1934_ = lean_apply_1(v_skipSuffix_x3f_1933_, v_s_1931_);
if (lean_obj_tag(v___x_1934_) == 0)
{
return v_s_1931_;
}
else
{
lean_object* v_val_1935_; lean_object* v_str_1936_; lean_object* v_startInclusive_1937_; lean_object* v___x_1939_; uint8_t v_isShared_1940_; uint8_t v_isSharedCheck_1945_; 
v_val_1935_ = lean_ctor_get(v___x_1934_, 0);
lean_inc(v_val_1935_);
lean_dec_ref_known(v___x_1934_, 1);
v_str_1936_ = lean_ctor_get(v_s_1931_, 0);
v_startInclusive_1937_ = lean_ctor_get(v_s_1931_, 1);
v_isSharedCheck_1945_ = !lean_is_exclusive(v_s_1931_);
if (v_isSharedCheck_1945_ == 0)
{
lean_object* v_unused_1946_; 
v_unused_1946_ = lean_ctor_get(v_s_1931_, 2);
lean_dec(v_unused_1946_);
v___x_1939_ = v_s_1931_;
v_isShared_1940_ = v_isSharedCheck_1945_;
goto v_resetjp_1938_;
}
else
{
lean_inc(v_startInclusive_1937_);
lean_inc(v_str_1936_);
lean_dec(v_s_1931_);
v___x_1939_ = lean_box(0);
v_isShared_1940_ = v_isSharedCheck_1945_;
goto v_resetjp_1938_;
}
v_resetjp_1938_:
{
lean_object* v___x_1941_; lean_object* v___x_1943_; 
v___x_1941_ = lean_nat_add(v_startInclusive_1937_, v_val_1935_);
lean_dec(v_val_1935_);
if (v_isShared_1940_ == 0)
{
lean_ctor_set(v___x_1939_, 2, v___x_1941_);
v___x_1943_ = v___x_1939_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v_str_1936_);
lean_ctor_set(v_reuseFailAlloc_1944_, 1, v_startInclusive_1937_);
lean_ctor_set(v_reuseFailAlloc_1944_, 2, v___x_1941_);
v___x_1943_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
return v___x_1943_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix(lean_object* v_00_u03c1_1947_, lean_object* v_s_1948_, lean_object* v_pat_1949_, lean_object* v_inst_1950_){
_start:
{
lean_object* v___x_1951_; 
v___x_1951_ = l_String_Slice_dropSuffix___redArg(v_s_1948_, v_inst_1950_);
return v___x_1951_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___boxed(lean_object* v_00_u03c1_1952_, lean_object* v_s_1953_, lean_object* v_pat_1954_, lean_object* v_inst_1955_){
_start:
{
lean_object* v_res_1956_; 
v_res_1956_ = l_String_Slice_dropSuffix(v_00_u03c1_1952_, v_s_1953_, v_pat_1954_, v_inst_1955_);
lean_dec(v_pat_1954_);
return v_res_1956_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___redArg(lean_object* v_s_1957_, lean_object* v_pos_1958_, lean_object* v_inst_1959_){
_start:
{
lean_object* v_str_1960_; lean_object* v_startInclusive_1961_; lean_object* v_skipSuffix_x3f_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; 
v_str_1960_ = lean_ctor_get(v_s_1957_, 0);
v_startInclusive_1961_ = lean_ctor_get(v_s_1957_, 1);
v_skipSuffix_x3f_1962_ = lean_ctor_get(v_inst_1959_, 0);
v___x_1963_ = lean_nat_add(v_startInclusive_1961_, v_pos_1958_);
lean_inc(v_startInclusive_1961_);
lean_inc_ref(v_str_1960_);
v___x_1964_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1964_, 0, v_str_1960_);
lean_ctor_set(v___x_1964_, 1, v_startInclusive_1961_);
lean_ctor_set(v___x_1964_, 2, v___x_1963_);
lean_inc_ref(v_skipSuffix_x3f_1962_);
v___x_1965_ = lean_apply_1(v_skipSuffix_x3f_1962_, v___x_1964_);
if (lean_obj_tag(v___x_1965_) == 0)
{
lean_dec_ref(v_inst_1959_);
return v_pos_1958_;
}
else
{
lean_object* v_val_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; uint8_t v___x_1969_; 
v_val_1966_ = lean_ctor_get(v___x_1965_, 0);
lean_inc(v_val_1966_);
lean_dec_ref_known(v___x_1965_, 1);
v___x_1967_ = lean_unsigned_to_nat(1u);
v___x_1968_ = lean_nat_add(v_val_1966_, v___x_1967_);
v___x_1969_ = lean_nat_dec_le(v___x_1968_, v_pos_1958_);
lean_dec(v___x_1968_);
if (v___x_1969_ == 0)
{
lean_dec(v_val_1966_);
lean_dec_ref(v_inst_1959_);
return v_pos_1958_;
}
else
{
lean_dec(v_pos_1958_);
v_pos_1958_ = v_val_1966_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___redArg___boxed(lean_object* v_s_1971_, lean_object* v_pos_1972_, lean_object* v_inst_1973_){
_start:
{
lean_object* v_res_1974_; 
v_res_1974_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_1971_, v_pos_1972_, v_inst_1973_);
lean_dec_ref(v_s_1971_);
return v_res_1974_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile(lean_object* v_00_u03c1_1975_, lean_object* v_s_1976_, lean_object* v_pos_1977_, lean_object* v_pat_1978_, lean_object* v_inst_1979_){
_start:
{
lean_object* v___x_1980_; 
v___x_1980_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_1976_, v_pos_1977_, v_inst_1979_);
return v___x_1980_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___boxed(lean_object* v_00_u03c1_1981_, lean_object* v_s_1982_, lean_object* v_pos_1983_, lean_object* v_pat_1984_, lean_object* v_inst_1985_){
_start:
{
lean_object* v_res_1986_; 
v_res_1986_ = l_String_Slice_Pos_revSkipWhile(v_00_u03c1_1981_, v_s_1982_, v_pos_1983_, v_pat_1984_, v_inst_1985_);
lean_dec(v_pat_1984_);
lean_dec_ref(v_s_1982_);
return v_res_1986_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffixWhile___redArg(lean_object* v_s_1987_, lean_object* v_inst_1988_){
_start:
{
lean_object* v_startInclusive_1989_; lean_object* v_endExclusive_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; 
v_startInclusive_1989_ = lean_ctor_get(v_s_1987_, 1);
v_endExclusive_1990_ = lean_ctor_get(v_s_1987_, 2);
v___x_1991_ = lean_nat_sub(v_endExclusive_1990_, v_startInclusive_1989_);
v___x_1992_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_1987_, v___x_1991_, v_inst_1988_);
return v___x_1992_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffixWhile___redArg___boxed(lean_object* v_s_1993_, lean_object* v_inst_1994_){
_start:
{
lean_object* v_res_1995_; 
v_res_1995_ = l_String_Slice_skipSuffixWhile___redArg(v_s_1993_, v_inst_1994_);
lean_dec_ref(v_s_1993_);
return v_res_1995_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffixWhile(lean_object* v_00_u03c1_1996_, lean_object* v_s_1997_, lean_object* v_pat_1998_, lean_object* v_inst_1999_){
_start:
{
lean_object* v_startInclusive_2000_; lean_object* v_endExclusive_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; 
v_startInclusive_2000_ = lean_ctor_get(v_s_1997_, 1);
v_endExclusive_2001_ = lean_ctor_get(v_s_1997_, 2);
v___x_2002_ = lean_nat_sub(v_endExclusive_2001_, v_startInclusive_2000_);
v___x_2003_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_1997_, v___x_2002_, v_inst_1999_);
return v___x_2003_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_skipSuffixWhile___boxed(lean_object* v_00_u03c1_2004_, lean_object* v_s_2005_, lean_object* v_pat_2006_, lean_object* v_inst_2007_){
_start:
{
lean_object* v_res_2008_; 
v_res_2008_ = l_String_Slice_skipSuffixWhile(v_00_u03c1_2004_, v_s_2005_, v_pat_2006_, v_inst_2007_);
lean_dec(v_pat_2006_);
lean_dec_ref(v_s_2005_);
return v_res_2008_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_revAll___redArg(lean_object* v_s_2009_, lean_object* v_inst_2010_){
_start:
{
lean_object* v_startInclusive_2011_; lean_object* v_endExclusive_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; uint8_t v_decide_2016_; 
v_startInclusive_2011_ = lean_ctor_get(v_s_2009_, 1);
v_endExclusive_2012_ = lean_ctor_get(v_s_2009_, 2);
v___x_2013_ = lean_nat_sub(v_endExclusive_2012_, v_startInclusive_2011_);
v___x_2014_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2009_, v___x_2013_, v_inst_2010_);
v___x_2015_ = lean_unsigned_to_nat(0u);
v_decide_2016_ = lean_nat_dec_eq(v___x_2014_, v___x_2015_);
lean_dec(v___x_2014_);
return v_decide_2016_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revAll___redArg___boxed(lean_object* v_s_2017_, lean_object* v_inst_2018_){
_start:
{
uint8_t v_res_2019_; lean_object* v_r_2020_; 
v_res_2019_ = l_String_Slice_revAll___redArg(v_s_2017_, v_inst_2018_);
lean_dec_ref(v_s_2017_);
v_r_2020_ = lean_box(v_res_2019_);
return v_r_2020_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_revAll(lean_object* v_00_u03c1_2021_, lean_object* v_s_2022_, lean_object* v_pat_2023_, lean_object* v_inst_2024_){
_start:
{
lean_object* v_startInclusive_2025_; lean_object* v_endExclusive_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; uint8_t v_decide_2030_; 
v_startInclusive_2025_ = lean_ctor_get(v_s_2022_, 1);
v_endExclusive_2026_ = lean_ctor_get(v_s_2022_, 2);
v___x_2027_ = lean_nat_sub(v_endExclusive_2026_, v_startInclusive_2025_);
v___x_2028_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2022_, v___x_2027_, v_inst_2024_);
v___x_2029_ = lean_unsigned_to_nat(0u);
v_decide_2030_ = lean_nat_dec_eq(v___x_2028_, v___x_2029_);
lean_dec(v___x_2028_);
return v_decide_2030_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revAll___boxed(lean_object* v_00_u03c1_2031_, lean_object* v_s_2032_, lean_object* v_pat_2033_, lean_object* v_inst_2034_){
_start:
{
uint8_t v_res_2035_; lean_object* v_r_2036_; 
v_res_2035_ = l_String_Slice_revAll(v_00_u03c1_2031_, v_s_2032_, v_pat_2033_, v_inst_2034_);
lean_dec(v_pat_2033_);
lean_dec_ref(v_s_2032_);
v_r_2036_ = lean_box(v_res_2035_);
return v_r_2036_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropEndWhile___redArg(lean_object* v_s_2037_, lean_object* v_inst_2038_){
_start:
{
lean_object* v_str_2039_; lean_object* v_startInclusive_2040_; lean_object* v_endExclusive_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2045_; uint8_t v_isShared_2046_; uint8_t v_isSharedCheck_2051_; 
v_str_2039_ = lean_ctor_get(v_s_2037_, 0);
lean_inc_ref(v_str_2039_);
v_startInclusive_2040_ = lean_ctor_get(v_s_2037_, 1);
lean_inc(v_startInclusive_2040_);
v_endExclusive_2041_ = lean_ctor_get(v_s_2037_, 2);
v___x_2042_ = lean_nat_sub(v_endExclusive_2041_, v_startInclusive_2040_);
v___x_2043_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2037_, v___x_2042_, v_inst_2038_);
v_isSharedCheck_2051_ = !lean_is_exclusive(v_s_2037_);
if (v_isSharedCheck_2051_ == 0)
{
lean_object* v_unused_2052_; lean_object* v_unused_2053_; lean_object* v_unused_2054_; 
v_unused_2052_ = lean_ctor_get(v_s_2037_, 2);
lean_dec(v_unused_2052_);
v_unused_2053_ = lean_ctor_get(v_s_2037_, 1);
lean_dec(v_unused_2053_);
v_unused_2054_ = lean_ctor_get(v_s_2037_, 0);
lean_dec(v_unused_2054_);
v___x_2045_ = v_s_2037_;
v_isShared_2046_ = v_isSharedCheck_2051_;
goto v_resetjp_2044_;
}
else
{
lean_dec(v_s_2037_);
v___x_2045_ = lean_box(0);
v_isShared_2046_ = v_isSharedCheck_2051_;
goto v_resetjp_2044_;
}
v_resetjp_2044_:
{
lean_object* v___x_2047_; lean_object* v___x_2049_; 
v___x_2047_ = lean_nat_add(v_startInclusive_2040_, v___x_2043_);
lean_dec(v___x_2043_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 2, v___x_2047_);
v___x_2049_ = v___x_2045_;
goto v_reusejp_2048_;
}
else
{
lean_object* v_reuseFailAlloc_2050_; 
v_reuseFailAlloc_2050_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2050_, 0, v_str_2039_);
lean_ctor_set(v_reuseFailAlloc_2050_, 1, v_startInclusive_2040_);
lean_ctor_set(v_reuseFailAlloc_2050_, 2, v___x_2047_);
v___x_2049_ = v_reuseFailAlloc_2050_;
goto v_reusejp_2048_;
}
v_reusejp_2048_:
{
return v___x_2049_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropEndWhile(lean_object* v_00_u03c1_2055_, lean_object* v_s_2056_, lean_object* v_pat_2057_, lean_object* v_inst_2058_){
_start:
{
lean_object* v_str_2059_; lean_object* v_startInclusive_2060_; lean_object* v_endExclusive_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2065_; uint8_t v_isShared_2066_; uint8_t v_isSharedCheck_2071_; 
v_str_2059_ = lean_ctor_get(v_s_2056_, 0);
lean_inc_ref(v_str_2059_);
v_startInclusive_2060_ = lean_ctor_get(v_s_2056_, 1);
lean_inc(v_startInclusive_2060_);
v_endExclusive_2061_ = lean_ctor_get(v_s_2056_, 2);
v___x_2062_ = lean_nat_sub(v_endExclusive_2061_, v_startInclusive_2060_);
v___x_2063_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2056_, v___x_2062_, v_inst_2058_);
v_isSharedCheck_2071_ = !lean_is_exclusive(v_s_2056_);
if (v_isSharedCheck_2071_ == 0)
{
lean_object* v_unused_2072_; lean_object* v_unused_2073_; lean_object* v_unused_2074_; 
v_unused_2072_ = lean_ctor_get(v_s_2056_, 2);
lean_dec(v_unused_2072_);
v_unused_2073_ = lean_ctor_get(v_s_2056_, 1);
lean_dec(v_unused_2073_);
v_unused_2074_ = lean_ctor_get(v_s_2056_, 0);
lean_dec(v_unused_2074_);
v___x_2065_ = v_s_2056_;
v_isShared_2066_ = v_isSharedCheck_2071_;
goto v_resetjp_2064_;
}
else
{
lean_dec(v_s_2056_);
v___x_2065_ = lean_box(0);
v_isShared_2066_ = v_isSharedCheck_2071_;
goto v_resetjp_2064_;
}
v_resetjp_2064_:
{
lean_object* v___x_2067_; lean_object* v___x_2069_; 
v___x_2067_ = lean_nat_add(v_startInclusive_2060_, v___x_2063_);
lean_dec(v___x_2063_);
if (v_isShared_2066_ == 0)
{
lean_ctor_set(v___x_2065_, 2, v___x_2067_);
v___x_2069_ = v___x_2065_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v_str_2059_);
lean_ctor_set(v_reuseFailAlloc_2070_, 1, v_startInclusive_2060_);
lean_ctor_set(v_reuseFailAlloc_2070_, 2, v___x_2067_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropEndWhile___boxed(lean_object* v_00_u03c1_2075_, lean_object* v_s_2076_, lean_object* v_pat_2077_, lean_object* v_inst_2078_){
_start:
{
lean_object* v_res_2079_; 
v_res_2079_ = l_String_Slice_dropEndWhile(v_00_u03c1_2075_, v_s_2076_, v_pat_2077_, v_inst_2078_);
lean_dec(v_pat_2077_);
return v_res_2079_;
}
}
static lean_object* _init_l_String_Slice_trimAsciiEnd___closed__0(void){
_start:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; 
v___x_2080_ = ((lean_object*)(l_String_Slice_trimAsciiStart___closed__0));
v___x_2081_ = l_String_Slice_Pattern_CharPred_instBackwardPatternForallCharBool(v___x_2080_);
return v___x_2081_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_trimAsciiEnd(lean_object* v_s_2082_){
_start:
{
lean_object* v___x_2083_; lean_object* v_str_2084_; lean_object* v_startInclusive_2085_; lean_object* v_endExclusive_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2096_; 
v___x_2083_ = lean_obj_once(&l_String_Slice_trimAsciiEnd___closed__0, &l_String_Slice_trimAsciiEnd___closed__0_once, _init_l_String_Slice_trimAsciiEnd___closed__0);
v_str_2084_ = lean_ctor_get(v_s_2082_, 0);
lean_inc_ref(v_str_2084_);
v_startInclusive_2085_ = lean_ctor_get(v_s_2082_, 1);
lean_inc(v_startInclusive_2085_);
v_endExclusive_2086_ = lean_ctor_get(v_s_2082_, 2);
v___x_2087_ = lean_nat_sub(v_endExclusive_2086_, v_startInclusive_2085_);
v___x_2088_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2082_, v___x_2087_, v___x_2083_);
v_isSharedCheck_2096_ = !lean_is_exclusive(v_s_2082_);
if (v_isSharedCheck_2096_ == 0)
{
lean_object* v_unused_2097_; lean_object* v_unused_2098_; lean_object* v_unused_2099_; 
v_unused_2097_ = lean_ctor_get(v_s_2082_, 2);
lean_dec(v_unused_2097_);
v_unused_2098_ = lean_ctor_get(v_s_2082_, 1);
lean_dec(v_unused_2098_);
v_unused_2099_ = lean_ctor_get(v_s_2082_, 0);
lean_dec(v_unused_2099_);
v___x_2090_ = v_s_2082_;
v_isShared_2091_ = v_isSharedCheck_2096_;
goto v_resetjp_2089_;
}
else
{
lean_dec(v_s_2082_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2096_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v___x_2092_; lean_object* v___x_2094_; 
v___x_2092_ = lean_nat_add(v_startInclusive_2085_, v___x_2088_);
lean_dec(v___x_2088_);
if (v_isShared_2091_ == 0)
{
lean_ctor_set(v___x_2090_, 2, v___x_2092_);
v___x_2094_ = v___x_2090_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v_str_2084_);
lean_ctor_set(v_reuseFailAlloc_2095_, 1, v_startInclusive_2085_);
lean_ctor_set(v_reuseFailAlloc_2095_, 2, v___x_2092_);
v___x_2094_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
return v___x_2094_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_takeEndWhile___redArg(lean_object* v_s_2100_, lean_object* v_inst_2101_){
_start:
{
lean_object* v_str_2102_; lean_object* v_startInclusive_2103_; lean_object* v_endExclusive_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2108_; uint8_t v_isShared_2109_; uint8_t v_isSharedCheck_2114_; 
v_str_2102_ = lean_ctor_get(v_s_2100_, 0);
lean_inc_ref(v_str_2102_);
v_startInclusive_2103_ = lean_ctor_get(v_s_2100_, 1);
lean_inc(v_startInclusive_2103_);
v_endExclusive_2104_ = lean_ctor_get(v_s_2100_, 2);
lean_inc(v_endExclusive_2104_);
v___x_2105_ = lean_nat_sub(v_endExclusive_2104_, v_startInclusive_2103_);
v___x_2106_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2100_, v___x_2105_, v_inst_2101_);
v_isSharedCheck_2114_ = !lean_is_exclusive(v_s_2100_);
if (v_isSharedCheck_2114_ == 0)
{
lean_object* v_unused_2115_; lean_object* v_unused_2116_; lean_object* v_unused_2117_; 
v_unused_2115_ = lean_ctor_get(v_s_2100_, 2);
lean_dec(v_unused_2115_);
v_unused_2116_ = lean_ctor_get(v_s_2100_, 1);
lean_dec(v_unused_2116_);
v_unused_2117_ = lean_ctor_get(v_s_2100_, 0);
lean_dec(v_unused_2117_);
v___x_2108_ = v_s_2100_;
v_isShared_2109_ = v_isSharedCheck_2114_;
goto v_resetjp_2107_;
}
else
{
lean_dec(v_s_2100_);
v___x_2108_ = lean_box(0);
v_isShared_2109_ = v_isSharedCheck_2114_;
goto v_resetjp_2107_;
}
v_resetjp_2107_:
{
lean_object* v___x_2110_; lean_object* v___x_2112_; 
v___x_2110_ = lean_nat_add(v_startInclusive_2103_, v___x_2106_);
lean_dec(v___x_2106_);
lean_dec(v_startInclusive_2103_);
if (v_isShared_2109_ == 0)
{
lean_ctor_set(v___x_2108_, 1, v___x_2110_);
v___x_2112_ = v___x_2108_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2113_; 
v_reuseFailAlloc_2113_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2113_, 0, v_str_2102_);
lean_ctor_set(v_reuseFailAlloc_2113_, 1, v___x_2110_);
lean_ctor_set(v_reuseFailAlloc_2113_, 2, v_endExclusive_2104_);
v___x_2112_ = v_reuseFailAlloc_2113_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
return v___x_2112_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_takeEndWhile(lean_object* v_00_u03c1_2118_, lean_object* v_s_2119_, lean_object* v_pat_2120_, lean_object* v_inst_2121_){
_start:
{
lean_object* v_str_2122_; lean_object* v_startInclusive_2123_; lean_object* v_endExclusive_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2128_; uint8_t v_isShared_2129_; uint8_t v_isSharedCheck_2134_; 
v_str_2122_ = lean_ctor_get(v_s_2119_, 0);
lean_inc_ref(v_str_2122_);
v_startInclusive_2123_ = lean_ctor_get(v_s_2119_, 1);
lean_inc(v_startInclusive_2123_);
v_endExclusive_2124_ = lean_ctor_get(v_s_2119_, 2);
lean_inc(v_endExclusive_2124_);
v___x_2125_ = lean_nat_sub(v_endExclusive_2124_, v_startInclusive_2123_);
v___x_2126_ = l_String_Slice_Pos_revSkipWhile___redArg(v_s_2119_, v___x_2125_, v_inst_2121_);
v_isSharedCheck_2134_ = !lean_is_exclusive(v_s_2119_);
if (v_isSharedCheck_2134_ == 0)
{
lean_object* v_unused_2135_; lean_object* v_unused_2136_; lean_object* v_unused_2137_; 
v_unused_2135_ = lean_ctor_get(v_s_2119_, 2);
lean_dec(v_unused_2135_);
v_unused_2136_ = lean_ctor_get(v_s_2119_, 1);
lean_dec(v_unused_2136_);
v_unused_2137_ = lean_ctor_get(v_s_2119_, 0);
lean_dec(v_unused_2137_);
v___x_2128_ = v_s_2119_;
v_isShared_2129_ = v_isSharedCheck_2134_;
goto v_resetjp_2127_;
}
else
{
lean_dec(v_s_2119_);
v___x_2128_ = lean_box(0);
v_isShared_2129_ = v_isSharedCheck_2134_;
goto v_resetjp_2127_;
}
v_resetjp_2127_:
{
lean_object* v___x_2130_; lean_object* v___x_2132_; 
v___x_2130_ = lean_nat_add(v_startInclusive_2123_, v___x_2126_);
lean_dec(v___x_2126_);
lean_dec(v_startInclusive_2123_);
if (v_isShared_2129_ == 0)
{
lean_ctor_set(v___x_2128_, 1, v___x_2130_);
v___x_2132_ = v___x_2128_;
goto v_reusejp_2131_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v_str_2122_);
lean_ctor_set(v_reuseFailAlloc_2133_, 1, v___x_2130_);
lean_ctor_set(v_reuseFailAlloc_2133_, 2, v_endExclusive_2124_);
v___x_2132_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2131_;
}
v_reusejp_2131_:
{
return v___x_2132_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_takeEndWhile___boxed(lean_object* v_00_u03c1_2138_, lean_object* v_s_2139_, lean_object* v_pat_2140_, lean_object* v_inst_2141_){
_start:
{
lean_object* v_res_2142_; 
v_res_2142_ = l_String_Slice_takeEndWhile(v_00_u03c1_2138_, v_s_2139_, v_pat_2140_, v_inst_2141_);
lean_dec(v_pat_2140_);
return v_res_2142_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___redArg(lean_object* v_inst_2143_, lean_object* v_s_2144_, lean_object* v_inst_2145_){
_start:
{
lean_object* v___f_2146_; lean_object* v_searcher_2147_; lean_object* v___x_2148_; lean_object* v___f_2149_; lean_object* v___x_2150_; 
v___f_2146_ = ((lean_object*)(l_String_Slice_replace___redArg___closed__0));
lean_inc_ref(v_s_2144_);
v_searcher_2147_ = lean_apply_1(v_inst_2145_, v_s_2144_);
v___x_2148_ = lean_box(0);
v___f_2149_ = ((lean_object*)(l_String_Slice_find_x3f___redArg___closed__0));
v___x_2150_ = lean_apply_7(v_inst_2143_, v_s_2144_, v___f_2146_, lean_box(0), lean_box(0), v_searcher_2147_, v___x_2148_, v___f_2149_);
return v___x_2150_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f(lean_object* v_00_u03c3_2151_, lean_object* v_inst_2152_, lean_object* v_inst_2153_, lean_object* v_00_u03c1_2154_, lean_object* v_s_2155_, lean_object* v_pat_2156_, lean_object* v_inst_2157_){
_start:
{
lean_object* v___x_2158_; 
v___x_2158_ = l_String_Slice_revFind_x3f___redArg(v_inst_2153_, v_s_2155_, v_inst_2157_);
return v___x_2158_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_revFind_x3f___boxed(lean_object* v_00_u03c3_2159_, lean_object* v_inst_2160_, lean_object* v_inst_2161_, lean_object* v_00_u03c1_2162_, lean_object* v_s_2163_, lean_object* v_pat_2164_, lean_object* v_inst_2165_){
_start:
{
lean_object* v_res_2166_; 
v_res_2166_ = l_String_Slice_revFind_x3f(v_00_u03c3_2159_, v_inst_2160_, v_inst_2161_, v_00_u03c1_2162_, v_s_2163_, v_pat_2164_, v_inst_2165_);
lean_dec(v_pat_2164_);
lean_dec(v_inst_2160_);
return v_res_2166_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00String_Slice_trimAscii_spec__0(lean_object* v_s_2167_, lean_object* v_pos_2168_){
_start:
{
lean_object* v_str_2169_; lean_object* v_startInclusive_2170_; lean_object* v_endExclusive_2171_; lean_object* v___x_2172_; lean_object* v___x_2181_; lean_object* v___x_2182_; uint8_t v_decide_2183_; 
v_str_2169_ = lean_ctor_get(v_s_2167_, 0);
v_startInclusive_2170_ = lean_ctor_get(v_s_2167_, 1);
v_endExclusive_2171_ = lean_ctor_get(v_s_2167_, 2);
v___x_2172_ = lean_nat_add(v_startInclusive_2170_, v_pos_2168_);
v___x_2181_ = lean_unsigned_to_nat(0u);
v___x_2182_ = lean_nat_sub(v_endExclusive_2171_, v___x_2172_);
v_decide_2183_ = lean_nat_dec_eq(v___x_2181_, v___x_2182_);
lean_dec(v___x_2182_);
if (v_decide_2183_ == 0)
{
uint32_t v___x_2184_; uint32_t v___x_2185_; uint8_t v___x_2186_; 
v___x_2184_ = lean_string_utf8_get_fast(v_str_2169_, v___x_2172_);
v___x_2185_ = 32;
v___x_2186_ = lean_uint32_dec_eq(v___x_2184_, v___x_2185_);
if (v___x_2186_ == 0)
{
uint32_t v___x_2187_; uint8_t v___x_2188_; 
v___x_2187_ = 9;
v___x_2188_ = lean_uint32_dec_eq(v___x_2184_, v___x_2187_);
if (v___x_2188_ == 0)
{
uint32_t v___x_2189_; uint8_t v___x_2190_; 
v___x_2189_ = 13;
v___x_2190_ = lean_uint32_dec_eq(v___x_2184_, v___x_2189_);
if (v___x_2190_ == 0)
{
uint32_t v___x_2191_; uint8_t v___x_2192_; 
v___x_2191_ = 10;
v___x_2192_ = lean_uint32_dec_eq(v___x_2184_, v___x_2191_);
if (v___x_2192_ == 0)
{
lean_dec(v___x_2172_);
return v_pos_2168_;
}
else
{
goto v___jp_2173_;
}
}
else
{
goto v___jp_2173_;
}
}
else
{
goto v___jp_2173_;
}
}
else
{
goto v___jp_2173_;
}
}
else
{
lean_dec(v___x_2172_);
return v_pos_2168_;
}
v___jp_2173_:
{
lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; uint8_t v___x_2179_; 
v___x_2174_ = lean_string_utf8_next_fast(v_str_2169_, v___x_2172_);
v___x_2175_ = lean_nat_sub(v___x_2174_, v___x_2172_);
lean_dec(v___x_2172_);
v___x_2176_ = lean_nat_add(v_pos_2168_, v___x_2175_);
lean_dec(v___x_2175_);
v___x_2177_ = lean_unsigned_to_nat(1u);
v___x_2178_ = lean_nat_add(v_pos_2168_, v___x_2177_);
v___x_2179_ = lean_nat_dec_le(v___x_2178_, v___x_2176_);
lean_dec(v___x_2178_);
if (v___x_2179_ == 0)
{
lean_dec(v___x_2176_);
return v_pos_2168_;
}
else
{
lean_dec(v_pos_2168_);
v_pos_2168_ = v___x_2176_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00String_Slice_trimAscii_spec__0___boxed(lean_object* v_s_2193_, lean_object* v_pos_2194_){
_start:
{
lean_object* v_res_2195_; 
v_res_2195_ = l_String_Slice_Pos_skipWhile___at___00String_Slice_trimAscii_spec__0(v_s_2193_, v_pos_2194_);
lean_dec_ref(v_s_2193_);
return v_res_2195_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00String_Slice_trimAscii_spec__1(lean_object* v_s_2196_, lean_object* v_pos_2197_){
_start:
{
lean_object* v_str_2198_; lean_object* v_startInclusive_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; uint8_t v_decide_2203_; 
v_str_2198_ = lean_ctor_get(v_s_2196_, 0);
v_startInclusive_2199_ = lean_ctor_get(v_s_2196_, 1);
v___x_2200_ = lean_nat_add(v_startInclusive_2199_, v_pos_2197_);
v___x_2201_ = lean_nat_sub(v___x_2200_, v_startInclusive_2199_);
v___x_2202_ = lean_unsigned_to_nat(0u);
v_decide_2203_ = lean_nat_dec_eq(v___x_2201_, v___x_2202_);
if (v_decide_2203_ == 0)
{
lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2212_; uint32_t v___x_2213_; uint32_t v___x_2214_; uint8_t v___x_2215_; 
lean_inc(v_startInclusive_2199_);
lean_inc_ref(v_str_2198_);
v___x_2204_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2204_, 0, v_str_2198_);
lean_ctor_set(v___x_2204_, 1, v_startInclusive_2199_);
lean_ctor_set(v___x_2204_, 2, v___x_2200_);
v___x_2205_ = lean_unsigned_to_nat(1u);
v___x_2206_ = lean_nat_sub(v___x_2201_, v___x_2205_);
lean_dec(v___x_2201_);
v___x_2207_ = l_String_Slice_posLE(v___x_2204_, v___x_2206_);
lean_dec_ref_known(v___x_2204_, 3);
v___x_2212_ = lean_nat_add(v_startInclusive_2199_, v___x_2207_);
v___x_2213_ = lean_string_utf8_get_fast(v_str_2198_, v___x_2212_);
lean_dec(v___x_2212_);
v___x_2214_ = 32;
v___x_2215_ = lean_uint32_dec_eq(v___x_2213_, v___x_2214_);
if (v___x_2215_ == 0)
{
uint32_t v___x_2216_; uint8_t v___x_2217_; 
v___x_2216_ = 9;
v___x_2217_ = lean_uint32_dec_eq(v___x_2213_, v___x_2216_);
if (v___x_2217_ == 0)
{
uint32_t v___x_2218_; uint8_t v___x_2219_; 
v___x_2218_ = 13;
v___x_2219_ = lean_uint32_dec_eq(v___x_2213_, v___x_2218_);
if (v___x_2219_ == 0)
{
uint32_t v___x_2220_; uint8_t v___x_2221_; 
v___x_2220_ = 10;
v___x_2221_ = lean_uint32_dec_eq(v___x_2213_, v___x_2220_);
if (v___x_2221_ == 0)
{
lean_dec(v___x_2207_);
return v_pos_2197_;
}
else
{
goto v___jp_2208_;
}
}
else
{
goto v___jp_2208_;
}
}
else
{
goto v___jp_2208_;
}
}
else
{
goto v___jp_2208_;
}
v___jp_2208_:
{
lean_object* v___x_2209_; uint8_t v___x_2210_; 
v___x_2209_ = lean_nat_add(v___x_2207_, v___x_2205_);
v___x_2210_ = lean_nat_dec_le(v___x_2209_, v_pos_2197_);
lean_dec(v___x_2209_);
if (v___x_2210_ == 0)
{
lean_dec(v___x_2207_);
return v_pos_2197_;
}
else
{
lean_dec(v_pos_2197_);
v_pos_2197_ = v___x_2207_;
goto _start;
}
}
}
else
{
lean_dec(v___x_2201_);
lean_dec(v___x_2200_);
return v_pos_2197_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_revSkipWhile___at___00String_Slice_trimAscii_spec__1___boxed(lean_object* v_s_2222_, lean_object* v_pos_2223_){
_start:
{
lean_object* v_res_2224_; 
v_res_2224_ = l_String_Slice_Pos_revSkipWhile___at___00String_Slice_trimAscii_spec__1(v_s_2222_, v_pos_2223_);
lean_dec_ref(v_s_2222_);
return v_res_2224_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_trimAscii(lean_object* v_s_2225_){
_start:
{
lean_object* v_str_2226_; lean_object* v_startInclusive_2227_; lean_object* v_endExclusive_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2232_; uint8_t v_isShared_2233_; uint8_t v_isSharedCheck_2242_; 
v_str_2226_ = lean_ctor_get(v_s_2225_, 0);
lean_inc_ref(v_str_2226_);
v_startInclusive_2227_ = lean_ctor_get(v_s_2225_, 1);
lean_inc(v_startInclusive_2227_);
v_endExclusive_2228_ = lean_ctor_get(v_s_2225_, 2);
lean_inc(v_endExclusive_2228_);
v___x_2229_ = lean_unsigned_to_nat(0u);
v___x_2230_ = l_String_Slice_Pos_skipWhile___at___00String_Slice_trimAscii_spec__0(v_s_2225_, v___x_2229_);
v_isSharedCheck_2242_ = !lean_is_exclusive(v_s_2225_);
if (v_isSharedCheck_2242_ == 0)
{
lean_object* v_unused_2243_; lean_object* v_unused_2244_; lean_object* v_unused_2245_; 
v_unused_2243_ = lean_ctor_get(v_s_2225_, 2);
lean_dec(v_unused_2243_);
v_unused_2244_ = lean_ctor_get(v_s_2225_, 1);
lean_dec(v_unused_2244_);
v_unused_2245_ = lean_ctor_get(v_s_2225_, 0);
lean_dec(v_unused_2245_);
v___x_2232_ = v_s_2225_;
v_isShared_2233_ = v_isSharedCheck_2242_;
goto v_resetjp_2231_;
}
else
{
lean_dec(v_s_2225_);
v___x_2232_ = lean_box(0);
v_isShared_2233_ = v_isSharedCheck_2242_;
goto v_resetjp_2231_;
}
v_resetjp_2231_:
{
lean_object* v___x_2234_; lean_object* v___x_2236_; 
v___x_2234_ = lean_nat_add(v_startInclusive_2227_, v___x_2230_);
lean_dec(v___x_2230_);
lean_dec(v_startInclusive_2227_);
lean_inc(v_endExclusive_2228_);
lean_inc(v___x_2234_);
lean_inc_ref(v_str_2226_);
if (v_isShared_2233_ == 0)
{
lean_ctor_set(v___x_2232_, 1, v___x_2234_);
v___x_2236_ = v___x_2232_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2241_; 
v_reuseFailAlloc_2241_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2241_, 0, v_str_2226_);
lean_ctor_set(v_reuseFailAlloc_2241_, 1, v___x_2234_);
lean_ctor_set(v_reuseFailAlloc_2241_, 2, v_endExclusive_2228_);
v___x_2236_ = v_reuseFailAlloc_2241_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___x_2237_ = lean_nat_sub(v_endExclusive_2228_, v___x_2234_);
lean_dec(v_endExclusive_2228_);
v___x_2238_ = l_String_Slice_Pos_revSkipWhile___at___00String_Slice_trimAscii_spec__1(v___x_2236_, v___x_2237_);
lean_dec_ref(v___x_2236_);
v___x_2239_ = lean_nat_add(v___x_2234_, v___x_2238_);
lean_dec(v___x_2238_);
v___x_2240_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2240_, 0, v_str_2226_);
lean_ctor_set(v___x_2240_, 1, v___x_2234_);
lean_ctor_set(v___x_2240_, 2, v___x_2239_);
return v___x_2240_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_lines_lineMap(lean_object* v_s_2246_){
_start:
{
lean_object* v_str_2247_; lean_object* v_startInclusive_2248_; lean_object* v_endExclusive_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; uint8_t v_decide_2252_; 
v_str_2247_ = lean_ctor_get(v_s_2246_, 0);
v_startInclusive_2248_ = lean_ctor_get(v_s_2246_, 1);
v_endExclusive_2249_ = lean_ctor_get(v_s_2246_, 2);
v___x_2250_ = lean_nat_sub(v_endExclusive_2249_, v_startInclusive_2248_);
v___x_2251_ = lean_unsigned_to_nat(0u);
v_decide_2252_ = lean_nat_dec_eq(v___x_2250_, v___x_2251_);
if (v_decide_2252_ == 0)
{
uint32_t v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; uint32_t v___x_2258_; uint8_t v___x_2259_; 
v___x_2253_ = 10;
v___x_2254_ = lean_unsigned_to_nat(1u);
v___x_2255_ = lean_nat_sub(v___x_2250_, v___x_2254_);
lean_dec(v___x_2250_);
v___x_2256_ = l_String_Slice_posLE(v_s_2246_, v___x_2255_);
v___x_2257_ = lean_nat_add(v_startInclusive_2248_, v___x_2256_);
lean_dec(v___x_2256_);
v___x_2258_ = lean_string_utf8_get_fast(v_str_2247_, v___x_2257_);
v___x_2259_ = lean_uint32_dec_eq(v___x_2258_, v___x_2253_);
if (v___x_2259_ == 0)
{
lean_dec(v___x_2257_);
return v_s_2246_;
}
else
{
lean_object* v___x_2261_; uint8_t v_isShared_2262_; uint8_t v_isSharedCheck_2275_; 
lean_inc(v_startInclusive_2248_);
lean_inc_ref(v_str_2247_);
v_isSharedCheck_2275_ = !lean_is_exclusive(v_s_2246_);
if (v_isSharedCheck_2275_ == 0)
{
lean_object* v_unused_2276_; lean_object* v_unused_2277_; lean_object* v_unused_2278_; 
v_unused_2276_ = lean_ctor_get(v_s_2246_, 2);
lean_dec(v_unused_2276_);
v_unused_2277_ = lean_ctor_get(v_s_2246_, 1);
lean_dec(v_unused_2277_);
v_unused_2278_ = lean_ctor_get(v_s_2246_, 0);
lean_dec(v_unused_2278_);
v___x_2261_ = v_s_2246_;
v_isShared_2262_ = v_isSharedCheck_2275_;
goto v_resetjp_2260_;
}
else
{
lean_dec(v_s_2246_);
v___x_2261_ = lean_box(0);
v_isShared_2262_ = v_isSharedCheck_2275_;
goto v_resetjp_2260_;
}
v_resetjp_2260_:
{
lean_object* v___x_2264_; 
lean_inc(v___x_2257_);
lean_inc(v_startInclusive_2248_);
lean_inc_ref(v_str_2247_);
if (v_isShared_2262_ == 0)
{
lean_ctor_set(v___x_2261_, 2, v___x_2257_);
v___x_2264_ = v___x_2261_;
goto v_reusejp_2263_;
}
else
{
lean_object* v_reuseFailAlloc_2274_; 
v_reuseFailAlloc_2274_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2274_, 0, v_str_2247_);
lean_ctor_set(v_reuseFailAlloc_2274_, 1, v_startInclusive_2248_);
lean_ctor_set(v_reuseFailAlloc_2274_, 2, v___x_2257_);
v___x_2264_ = v_reuseFailAlloc_2274_;
goto v_reusejp_2263_;
}
v_reusejp_2263_:
{
lean_object* v___x_2265_; uint8_t v_decide_2266_; 
v___x_2265_ = lean_nat_sub(v___x_2257_, v_startInclusive_2248_);
lean_dec(v___x_2257_);
v_decide_2266_ = lean_nat_dec_eq(v___x_2265_, v___x_2251_);
if (v_decide_2266_ == 0)
{
uint32_t v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; uint32_t v___x_2271_; uint8_t v___x_2272_; 
v___x_2267_ = 13;
v___x_2268_ = lean_nat_sub(v___x_2265_, v___x_2254_);
lean_dec(v___x_2265_);
v___x_2269_ = l_String_Slice_posLE(v___x_2264_, v___x_2268_);
v___x_2270_ = lean_nat_add(v_startInclusive_2248_, v___x_2269_);
lean_dec(v___x_2269_);
v___x_2271_ = lean_string_utf8_get_fast(v_str_2247_, v___x_2270_);
v___x_2272_ = lean_uint32_dec_eq(v___x_2271_, v___x_2267_);
if (v___x_2272_ == 0)
{
lean_dec(v___x_2270_);
lean_dec(v_startInclusive_2248_);
lean_dec_ref(v_str_2247_);
return v___x_2264_;
}
else
{
lean_object* v___x_2273_; 
lean_dec_ref(v___x_2264_);
v___x_2273_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2273_, 0, v_str_2247_);
lean_ctor_set(v___x_2273_, 1, v_startInclusive_2248_);
lean_ctor_set(v___x_2273_, 2, v___x_2270_);
return v___x_2273_;
}
}
else
{
lean_dec(v___x_2265_);
lean_dec(v_startInclusive_2248_);
lean_dec_ref(v_str_2247_);
return v___x_2264_;
}
}
}
}
}
else
{
lean_dec(v___x_2250_);
return v_s_2246_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg(){
_start:
{
lean_object* v___x_2282_; 
v___x_2282_ = ((lean_object*)(l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg___closed__0));
return v___x_2282_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg___boxed(lean_object* v___dummy_2283_){
_start:
{
lean_object* v_res_2284_; 
v_res_2284_ = l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg();
return v_res_2284_;
}
}
static lean_object* _init_l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2285_; 
v___x_2285_ = l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___redArg();
return v___x_2285_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0(lean_object* v_s_2286_){
_start:
{
lean_object* v___x_2287_; 
v___x_2287_ = lean_obj_once(&l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0, &l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0_once, _init_l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0);
return v___x_2287_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___boxed(lean_object* v_s_2288_){
_start:
{
lean_object* v_res_2289_; 
v_res_2289_ = l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0(v_s_2288_);
lean_dec_ref(v_s_2288_);
return v_res_2289_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_lines(lean_object* v_s_2290_){
_start:
{
lean_object* v___x_2291_; 
v___x_2291_ = lean_obj_once(&l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0, &l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0_once, _init_l_String_Slice_splitInclusive___at___00String_Slice_lines_spec__0___closed__0);
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_lines___boxed(lean_object* v_s_2292_){
_start:
{
lean_object* v_res_2293_; 
v_res_2293_ = l_String_Slice_lines(v_s_2292_);
lean_dec_ref(v_s_2292_);
return v_res_2293_;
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
