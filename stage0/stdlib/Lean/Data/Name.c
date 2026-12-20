// Lean compiler output
// Module: Lean.Data.Name
// Imports: public import Init.Data.Ord.Basic public import Init.Data.Iterators.Consumers.Loop import Init.Data.Iterators.Consumers.Collect import Init.Data.String.TakeDrop import Init.Data.Ord.String import Init.Data.Ord.UInt import Init.Data.String.Search import Init.Data.String.Length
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
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Name_getRoot(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_String_Slice_Pos_get_x3f(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint8_t lean_string_compare(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
LEAN_EXPORT uint64_t lean_name_hash_exported(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_hashEx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_getPrefix(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_getPrefix___boxed(lean_object*);
static const lean_string_object l_panic___at___00Lean_Name_getString_x21_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_panic___at___00Lean_Name_getString_x21_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lean_Name_getString_x21_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Name_getString_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Name_getString_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Data.Name"};
static const lean_object* l_Lean_Name_getString_x21___closed__0 = (const lean_object*)&l_Lean_Name_getString_x21___closed__0_value;
static const lean_string_object l_Lean_Name_getString_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Name.getString!"};
static const lean_object* l_Lean_Name_getString_x21___closed__1 = (const lean_object*)&l_Lean_Name_getString_x21___closed__1_value;
static const lean_string_object l_Lean_Name_getString_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Name_getString_x21___closed__2 = (const lean_object*)&l_Lean_Name_getString_x21___closed__2_value;
static lean_once_cell_t l_Lean_Name_getString_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Name_getString_x21___closed__3;
LEAN_EXPORT lean_object* l_Lean_Name_getString_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_getString_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_getNumParts(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_getNumParts___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_updatePrefix(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_componentsRev(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_components(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_dropLastComponents(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_dropLastComponents___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_instInhabitedRevComponentIterator_default;
LEAN_EXPORT lean_object* l_Lean_Name_instInhabitedRevComponentIterator;
LEAN_EXPORT lean_object* l_Lean_Name_revIter(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_revIter___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_step___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_step(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorOfPure___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorOfPure___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorOfPure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_RevComponentIterator_finitenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_RevComponentIterator_finitenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_RevComponentIterator_finitenessRelation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_RevComponentIterator_finitenessRelation___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Name_instInhabitedComponentIterator___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Name_instInhabitedComponentIterator___closed__0 = (const lean_object*)&l_Lean_Name_instInhabitedComponentIterator___closed__0_value;
static const lean_ctor_object l_Lean_Name_instInhabitedComponentIterator___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Name_instInhabitedComponentIterator___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Name_instInhabitedComponentIterator___closed__1 = (const lean_object*)&l_Lean_Name_instInhabitedComponentIterator___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Name_instInhabitedComponentIterator = (const lean_object*)&l_Lean_Name_instInhabitedComponentIterator___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Name_iter_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_iter(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Name_iter_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_step___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_step(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorOfPure___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorOfPure___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorOfPure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_ComponentIterator_finitenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_ComponentIterator_finitenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_ComponentIterator_finitenessRelation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_ComponentIterator_finitenessRelation___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_eqStr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_eqStr___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_isPrefixOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_isSuffixOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_isSuffixOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_cmp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_cmp___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_lt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_quickCmpAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_quickCmpAux___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl_unsafe__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl_unsafe__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_quickLt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_isInternal(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_isInternal___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_isInternalOrNum(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_isInternalOrNum___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Name_isInternalDetail___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "eq_"};
static const lean_object* l_Lean_Name_isInternalDetail___closed__0 = (const lean_object*)&l_Lean_Name_isInternalDetail___closed__0_value;
static const lean_string_object l_Lean_Name_isInternalDetail___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "match_"};
static const lean_object* l_Lean_Name_isInternalDetail___closed__1 = (const lean_object*)&l_Lean_Name_isInternalDetail___closed__1_value;
static const lean_string_object l_Lean_Name_isInternalDetail___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "proof_"};
static const lean_object* l_Lean_Name_isInternalDetail___closed__2 = (const lean_object*)&l_Lean_Name_isInternalDetail___closed__2_value;
static const lean_string_object l_Lean_Name_isInternalDetail___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "omega_"};
static const lean_object* l_Lean_Name_isInternalDetail___closed__3 = (const lean_object*)&l_Lean_Name_isInternalDetail___closed__3_value;
static const lean_string_object l_Lean_Name_isInternalDetail___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Name_isInternalDetail___closed__4 = (const lean_object*)&l_Lean_Name_isInternalDetail___closed__4_value;
LEAN_EXPORT uint8_t l_Lean_Name_isInternalDetail(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_isInternalDetail___boxed(lean_object*);
static const lean_string_object l_Lean_Name_isImplementationDetail___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "__"};
static const lean_object* l_Lean_Name_isImplementationDetail___closed__0 = (const lean_object*)&l_Lean_Name_isImplementationDetail___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Name_isImplementationDetail(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_isImplementationDetail___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_isAtomic(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_isAtomic___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_hasSingleComponent(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_hasSingleComponent___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_isAnonymous(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_isAnonymous___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_isStr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_isStr___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_isNum(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_isNum___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Name_anyS(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_anyS___boxed(lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linter"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Simproc"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__3_value;
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg(uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Name_isMetaprogramming___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Name_isMetaprogramming___closed__0 = (const lean_object*)&l_Lean_Name_isMetaprogramming___closed__0_value;
static const lean_ctor_object l_Lean_Name_isMetaprogramming___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Name_isMetaprogramming___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_object* l_Lean_Name_isMetaprogramming___closed__1 = (const lean_object*)&l_Lean_Name_isMetaprogramming___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Name_isMetaprogramming(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Name_isMetaprogramming___boxed(lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t lean_name_hash_exported(lean_object* v_a_1_){
_start:
{
if (lean_obj_tag(v_a_1_) == 0)
{
uint64_t v___x_2_; 
v___x_2_ = 1723ULL;
return v___x_2_;
}
else
{
uint64_t v_hash_3_; 
v_hash_3_ = lean_ctor_get_uint64(v_a_1_, sizeof(void*)*2);
return v_hash_3_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_hashEx___boxed(lean_object* v_a_4_){
_start:
{
uint64_t v_res_5_; lean_object* v_r_6_; 
v_res_5_ = lean_name_hash_exported(v_a_4_);
lean_dec(v_a_4_);
v_r_6_ = lean_box_uint64(v_res_5_);
return v_r_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_getPrefix(lean_object* v_x_7_){
_start:
{
if (lean_obj_tag(v_x_7_) == 0)
{
return v_x_7_;
}
else
{
lean_object* v_pre_8_; 
v_pre_8_ = lean_ctor_get(v_x_7_, 0);
lean_inc(v_pre_8_);
return v_pre_8_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_getPrefix___boxed(lean_object* v_x_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_Name_getPrefix(v_x_9_);
lean_dec(v_x_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Name_getString_x21_spec__0(lean_object* v_msg_12_){
_start:
{
lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_13_ = ((lean_object*)(l_panic___at___00Lean_Name_getString_x21_spec__0___closed__0));
v___x_14_ = lean_panic_fn_borrowed(v___x_13_, v_msg_12_);
return v___x_14_;
}
}
static lean_object* _init_l_Lean_Name_getString_x21___closed__3(void){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; 
v___x_18_ = ((lean_object*)(l_Lean_Name_getString_x21___closed__2));
v___x_19_ = lean_unsigned_to_nat(15u);
v___x_20_ = lean_unsigned_to_nat(34u);
v___x_21_ = ((lean_object*)(l_Lean_Name_getString_x21___closed__1));
v___x_22_ = ((lean_object*)(l_Lean_Name_getString_x21___closed__0));
v___x_23_ = l_mkPanicMessageWithDecl(v___x_22_, v___x_21_, v___x_20_, v___x_19_, v___x_18_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_getString_x21(lean_object* v_x_24_){
_start:
{
if (lean_obj_tag(v_x_24_) == 1)
{
lean_object* v_str_25_; 
v_str_25_ = lean_ctor_get(v_x_24_, 1);
lean_inc_ref(v_str_25_);
return v_str_25_;
}
else
{
lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_26_ = lean_obj_once(&l_Lean_Name_getString_x21___closed__3, &l_Lean_Name_getString_x21___closed__3_once, _init_l_Lean_Name_getString_x21___closed__3);
v___x_27_ = l_panic___at___00Lean_Name_getString_x21_spec__0(v___x_26_);
return v___x_27_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_getString_x21___boxed(lean_object* v_x_28_){
_start:
{
lean_object* v_res_29_; 
v_res_29_ = l_Lean_Name_getString_x21(v_x_28_);
lean_dec(v_x_28_);
return v_res_29_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_getNumParts(lean_object* v_x_30_){
_start:
{
if (lean_obj_tag(v_x_30_) == 0)
{
lean_object* v___x_31_; 
v___x_31_ = lean_unsigned_to_nat(0u);
return v___x_31_;
}
else
{
lean_object* v_pre_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
v_pre_32_ = lean_ctor_get(v_x_30_, 0);
v___x_33_ = l_Lean_Name_getNumParts(v_pre_32_);
v___x_34_ = lean_unsigned_to_nat(1u);
v___x_35_ = lean_nat_add(v___x_33_, v___x_34_);
lean_dec(v___x_33_);
return v___x_35_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_getNumParts___boxed(lean_object* v_x_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_Name_getNumParts(v_x_36_);
lean_dec(v_x_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_updatePrefix(lean_object* v_x_38_, lean_object* v_x_39_){
_start:
{
switch(lean_obj_tag(v_x_38_))
{
case 0:
{
lean_dec(v_x_39_);
return v_x_38_;
}
case 1:
{
lean_object* v_str_40_; lean_object* v___x_41_; 
v_str_40_ = lean_ctor_get(v_x_38_, 1);
lean_inc_ref(v_str_40_);
lean_dec_ref_known(v_x_38_, 2);
v___x_41_ = l_Lean_Name_str___override(v_x_39_, v_str_40_);
return v___x_41_;
}
default: 
{
lean_object* v_i_42_; lean_object* v___x_43_; 
v_i_42_ = lean_ctor_get(v_x_38_, 1);
lean_inc(v_i_42_);
lean_dec_ref_known(v_x_38_, 2);
v___x_43_ = l_Lean_Name_num___override(v_x_39_, v_i_42_);
return v___x_43_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_componentsRev(lean_object* v_x_44_){
_start:
{
switch(lean_obj_tag(v_x_44_))
{
case 0:
{
lean_object* v___x_45_; 
v___x_45_ = lean_box(0);
return v___x_45_;
}
case 1:
{
lean_object* v_pre_46_; lean_object* v_str_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v_pre_46_ = lean_ctor_get(v_x_44_, 0);
lean_inc(v_pre_46_);
v_str_47_ = lean_ctor_get(v_x_44_, 1);
lean_inc_ref(v_str_47_);
lean_dec_ref_known(v_x_44_, 2);
v___x_48_ = lean_box(0);
v___x_49_ = l_Lean_Name_str___override(v___x_48_, v_str_47_);
v___x_50_ = l_Lean_Name_componentsRev(v_pre_46_);
v___x_51_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_51_, 0, v___x_49_);
lean_ctor_set(v___x_51_, 1, v___x_50_);
return v___x_51_;
}
default: 
{
lean_object* v_pre_52_; lean_object* v_i_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; 
v_pre_52_ = lean_ctor_get(v_x_44_, 0);
lean_inc(v_pre_52_);
v_i_53_ = lean_ctor_get(v_x_44_, 1);
lean_inc(v_i_53_);
lean_dec_ref_known(v_x_44_, 2);
v___x_54_ = lean_box(0);
v___x_55_ = l_Lean_Name_num___override(v___x_54_, v_i_53_);
v___x_56_ = l_Lean_Name_componentsRev(v_pre_52_);
v___x_57_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_57_, 0, v___x_55_);
lean_ctor_set(v___x_57_, 1, v___x_56_);
return v___x_57_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_components(lean_object* v_n_58_){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = l_Lean_Name_componentsRev(v_n_58_);
v___x_60_ = l_List_reverse___redArg(v___x_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_dropLastComponents(lean_object* v_x_61_, lean_object* v_x_62_){
_start:
{
lean_object* v_zero_63_; uint8_t v_isZero_64_; 
v_zero_63_ = lean_unsigned_to_nat(0u);
v_isZero_64_ = lean_nat_dec_eq(v_x_62_, v_zero_63_);
if (v_isZero_64_ == 1)
{
lean_dec(v_x_62_);
lean_inc(v_x_61_);
return v_x_61_;
}
else
{
lean_object* v_one_65_; lean_object* v_n_66_; 
v_one_65_ = lean_unsigned_to_nat(1u);
v_n_66_ = lean_nat_sub(v_x_62_, v_one_65_);
lean_dec(v_x_62_);
if (lean_obj_tag(v_x_61_) == 0)
{
lean_dec(v_n_66_);
return v_x_61_;
}
else
{
lean_object* v_pre_67_; 
v_pre_67_ = lean_ctor_get(v_x_61_, 0);
v_x_61_ = v_pre_67_;
v_x_62_ = v_n_66_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_dropLastComponents___boxed(lean_object* v_x_69_, lean_object* v_x_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = l_Lean_Name_dropLastComponents(v_x_69_, v_x_70_);
lean_dec(v_x_69_);
return v_res_71_;
}
}
static lean_object* _init_l_Lean_Name_instInhabitedRevComponentIterator_default(void){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = lean_box(0);
return v___x_72_;
}
}
static lean_object* _init_l_Lean_Name_instInhabitedRevComponentIterator(void){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = lean_box(0);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_revIter(lean_object* v_n_74_){
_start:
{
lean_inc(v_n_74_);
return v_n_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_revIter___boxed(lean_object* v_n_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l_Lean_Name_revIter(v_n_75_);
lean_dec(v_n_75_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_step___redArg(lean_object* v_x_77_){
_start:
{
switch(lean_obj_tag(v_x_77_))
{
case 0:
{
lean_object* v___x_78_; 
v___x_78_ = lean_box(2);
return v___x_78_;
}
case 1:
{
lean_object* v_pre_79_; lean_object* v_str_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; 
v_pre_79_ = lean_ctor_get(v_x_77_, 0);
lean_inc(v_pre_79_);
v_str_80_ = lean_ctor_get(v_x_77_, 1);
lean_inc_ref(v_str_80_);
lean_dec_ref_known(v_x_77_, 2);
v___x_81_ = lean_box(0);
v___x_82_ = l_Lean_Name_str___override(v___x_81_, v_str_80_);
v___x_83_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_83_, 0, v_pre_79_);
lean_ctor_set(v___x_83_, 1, v___x_82_);
return v___x_83_;
}
default: 
{
lean_object* v_pre_84_; lean_object* v_i_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v_pre_84_ = lean_ctor_get(v_x_77_, 0);
lean_inc(v_pre_84_);
v_i_85_ = lean_ctor_get(v_x_77_, 1);
lean_inc(v_i_85_);
lean_dec_ref_known(v_x_77_, 2);
v___x_86_ = lean_box(0);
v___x_87_ = l_Lean_Name_num___override(v___x_86_, v_i_85_);
v___x_88_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_88_, 0, v_pre_84_);
lean_ctor_set(v___x_88_, 1, v___x_87_);
return v___x_88_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_step(lean_object* v_m_89_, lean_object* v_x_90_){
_start:
{
switch(lean_obj_tag(v_x_90_))
{
case 0:
{
lean_object* v___x_91_; 
v___x_91_ = lean_box(2);
return v___x_91_;
}
case 1:
{
lean_object* v_pre_92_; lean_object* v_str_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v_pre_92_ = lean_ctor_get(v_x_90_, 0);
lean_inc(v_pre_92_);
v_str_93_ = lean_ctor_get(v_x_90_, 1);
lean_inc_ref(v_str_93_);
lean_dec_ref_known(v_x_90_, 2);
v___x_94_ = lean_box(0);
v___x_95_ = l_Lean_Name_str___override(v___x_94_, v_str_93_);
v___x_96_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_96_, 0, v_pre_92_);
lean_ctor_set(v___x_96_, 1, v___x_95_);
return v___x_96_;
}
default: 
{
lean_object* v_pre_97_; lean_object* v_i_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v_pre_97_ = lean_ctor_get(v_x_90_, 0);
lean_inc(v_pre_97_);
v_i_98_ = lean_ctor_get(v_x_90_, 1);
lean_inc(v_i_98_);
lean_dec_ref_known(v_x_90_, 2);
v___x_99_ = lean_box(0);
v___x_100_ = l_Lean_Name_num___override(v___x_99_, v_i_98_);
v___x_101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_101_, 0, v_pre_97_);
lean_ctor_set(v___x_101_, 1, v___x_100_);
return v___x_101_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorOfPure___redArg___lam__0(lean_object* v_inst_102_, lean_object* v_it_103_){
_start:
{
switch(lean_obj_tag(v_it_103_))
{
case 0:
{
lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_104_ = lean_box(2);
v___x_105_ = lean_apply_2(v_inst_102_, lean_box(0), v___x_104_);
return v___x_105_;
}
case 1:
{
lean_object* v_pre_106_; lean_object* v_str_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v_pre_106_ = lean_ctor_get(v_it_103_, 0);
lean_inc(v_pre_106_);
v_str_107_ = lean_ctor_get(v_it_103_, 1);
lean_inc_ref(v_str_107_);
lean_dec_ref_known(v_it_103_, 2);
v___x_108_ = lean_box(0);
v___x_109_ = l_Lean_Name_str___override(v___x_108_, v_str_107_);
v___x_110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_110_, 0, v_pre_106_);
lean_ctor_set(v___x_110_, 1, v___x_109_);
v___x_111_ = lean_apply_2(v_inst_102_, lean_box(0), v___x_110_);
return v___x_111_;
}
default: 
{
lean_object* v_pre_112_; lean_object* v_i_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v_pre_112_ = lean_ctor_get(v_it_103_, 0);
lean_inc(v_pre_112_);
v_i_113_ = lean_ctor_get(v_it_103_, 1);
lean_inc(v_i_113_);
lean_dec_ref_known(v_it_103_, 2);
v___x_114_ = lean_box(0);
v___x_115_ = l_Lean_Name_num___override(v___x_114_, v_i_113_);
v___x_116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_116_, 0, v_pre_112_);
lean_ctor_set(v___x_116_, 1, v___x_115_);
v___x_117_ = lean_apply_2(v_inst_102_, lean_box(0), v___x_116_);
return v___x_117_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorOfPure___redArg(lean_object* v_inst_118_){
_start:
{
lean_object* v___f_119_; 
v___f_119_ = lean_alloc_closure((void*)(l_Lean_Name_RevComponentIterator_instIteratorOfPure___redArg___lam__0), 2, 1);
lean_closure_set(v___f_119_, 0, v_inst_118_);
return v___f_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorOfPure(lean_object* v_m_120_, lean_object* v_inst_121_){
_start:
{
lean_object* v___f_122_; 
v___f_122_ = lean_alloc_closure((void*)(l_Lean_Name_RevComponentIterator_instIteratorOfPure___redArg___lam__0), 2, 1);
lean_closure_set(v___f_122_, 0, v_inst_121_);
return v___f_122_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_RevComponentIterator_finitenessRelation___redArg(){
_start:
{
lean_object* v___x_124_; 
v___x_124_ = lean_box(0);
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_RevComponentIterator_finitenessRelation___redArg___boxed(lean_object* v___dummy_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l___private_Lean_Data_Name_0__Lean_Name_RevComponentIterator_finitenessRelation___redArg();
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_RevComponentIterator_finitenessRelation(lean_object* v_m_127_, lean_object* v_inst_128_){
_start:
{
lean_object* v___x_129_; 
v___x_129_ = lean_box(0);
return v___x_129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_RevComponentIterator_finitenessRelation___boxed(lean_object* v_m_130_, lean_object* v_inst_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l___private_Lean_Data_Name_0__Lean_Name_RevComponentIterator_finitenessRelation(v_m_130_, v_inst_131_);
lean_dec(v_inst_131_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg___lam__0(lean_object* v_toPure_133_, lean_object* v_recur_134_, lean_object* v_it_135_, lean_object* v_____do__lift_136_){
_start:
{
if (lean_obj_tag(v_____do__lift_136_) == 0)
{
lean_object* v_a_137_; lean_object* v___x_138_; 
lean_dec(v_it_135_);
lean_dec(v_recur_134_);
v_a_137_ = lean_ctor_get(v_____do__lift_136_, 0);
lean_inc(v_a_137_);
lean_dec_ref_known(v_____do__lift_136_, 1);
v___x_138_ = lean_apply_2(v_toPure_133_, lean_box(0), v_a_137_);
return v___x_138_;
}
else
{
lean_object* v_a_139_; lean_object* v___x_140_; 
lean_dec(v_toPure_133_);
v_a_139_ = lean_ctor_get(v_____do__lift_136_, 0);
lean_inc(v_a_139_);
lean_dec_ref_known(v_____do__lift_136_, 1);
v___x_140_ = lean_apply_4(v_recur_134_, v_it_135_, v_a_139_, lean_box(0), lean_box(0));
return v___x_140_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg___lam__1(lean_object* v_toPure_141_, lean_object* v_recur_142_, lean_object* v___y_143_, lean_object* v_acc_144_, lean_object* v_toBind_145_, lean_object* v_s_146_){
_start:
{
switch(lean_obj_tag(v_s_146_))
{
case 0:
{
lean_object* v_it_147_; lean_object* v_out_148_; lean_object* v___f_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v_it_147_ = lean_ctor_get(v_s_146_, 0);
lean_inc(v_it_147_);
v_out_148_ = lean_ctor_get(v_s_146_, 1);
lean_inc(v_out_148_);
lean_dec_ref_known(v_s_146_, 2);
v___f_149_ = lean_alloc_closure((void*)(l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg___lam__0), 4, 3);
lean_closure_set(v___f_149_, 0, v_toPure_141_);
lean_closure_set(v___f_149_, 1, v_recur_142_);
lean_closure_set(v___f_149_, 2, v_it_147_);
v___x_150_ = lean_apply_3(v___y_143_, v_out_148_, lean_box(0), v_acc_144_);
v___x_151_ = lean_apply_4(v_toBind_145_, lean_box(0), lean_box(0), v___x_150_, v___f_149_);
return v___x_151_;
}
case 1:
{
lean_object* v_it_152_; lean_object* v___x_153_; 
lean_dec(v_toBind_145_);
lean_dec(v___y_143_);
lean_dec(v_toPure_141_);
v_it_152_ = lean_ctor_get(v_s_146_, 0);
lean_inc(v_it_152_);
lean_dec_ref_known(v_s_146_, 1);
v___x_153_ = lean_apply_4(v_recur_142_, v_it_152_, v_acc_144_, lean_box(0), lean_box(0));
return v___x_153_;
}
default: 
{
lean_object* v___x_154_; 
lean_dec(v_toBind_145_);
lean_dec(v___y_143_);
lean_dec(v_recur_142_);
v___x_154_ = lean_apply_2(v_toPure_141_, lean_box(0), v_acc_144_);
return v___x_154_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg___lam__2(lean_object* v_toPure_155_, lean_object* v___y_156_, lean_object* v_toBind_157_, lean_object* v_toPure_158_, lean_object* v_lift_159_, lean_object* v_it_160_, lean_object* v_acc_161_, lean_object* v_hP_162_, lean_object* v_recur_163_){
_start:
{
lean_object* v___f_164_; lean_object* v___y_166_; 
v___f_164_ = lean_alloc_closure((void*)(l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg___lam__1), 6, 5);
lean_closure_set(v___f_164_, 0, v_toPure_155_);
lean_closure_set(v___f_164_, 1, v_recur_163_);
lean_closure_set(v___f_164_, 2, v___y_156_);
lean_closure_set(v___f_164_, 3, v_acc_161_);
lean_closure_set(v___f_164_, 4, v_toBind_157_);
switch(lean_obj_tag(v_it_160_))
{
case 0:
{
lean_object* v___x_169_; 
v___x_169_ = lean_box(2);
v___y_166_ = v___x_169_;
goto v___jp_165_;
}
case 1:
{
lean_object* v_pre_170_; lean_object* v_str_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v_pre_170_ = lean_ctor_get(v_it_160_, 0);
lean_inc(v_pre_170_);
v_str_171_ = lean_ctor_get(v_it_160_, 1);
lean_inc_ref(v_str_171_);
lean_dec_ref_known(v_it_160_, 2);
v___x_172_ = lean_box(0);
v___x_173_ = l_Lean_Name_str___override(v___x_172_, v_str_171_);
v___x_174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_174_, 0, v_pre_170_);
lean_ctor_set(v___x_174_, 1, v___x_173_);
v___y_166_ = v___x_174_;
goto v___jp_165_;
}
default: 
{
lean_object* v_pre_175_; lean_object* v_i_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v_pre_175_ = lean_ctor_get(v_it_160_, 0);
lean_inc(v_pre_175_);
v_i_176_ = lean_ctor_get(v_it_160_, 1);
lean_inc(v_i_176_);
lean_dec_ref_known(v_it_160_, 2);
v___x_177_ = lean_box(0);
v___x_178_ = l_Lean_Name_num___override(v___x_177_, v_i_176_);
v___x_179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_179_, 0, v_pre_175_);
lean_ctor_set(v___x_179_, 1, v___x_178_);
v___y_166_ = v___x_179_;
goto v___jp_165_;
}
}
v___jp_165_:
{
lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_167_ = lean_apply_2(v_toPure_158_, lean_box(0), v___y_166_);
v___x_168_ = lean_apply_4(v_lift_159_, lean_box(0), lean_box(0), v___f_164_, v___x_167_);
return v___x_168_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg___lam__3(lean_object* v_inst_180_, lean_object* v_toPure_181_, lean_object* v_lift_182_, lean_object* v_00_u03b3_183_, lean_object* v_Pl_184_, lean_object* v_it_185_, lean_object* v_init_186_, lean_object* v___y_187_){
_start:
{
lean_object* v_toApplicative_188_; lean_object* v_toBind_189_; lean_object* v_toPure_190_; lean_object* v___f_191_; lean_object* v___x_192_; 
v_toApplicative_188_ = lean_ctor_get(v_inst_180_, 0);
lean_inc_ref(v_toApplicative_188_);
v_toBind_189_ = lean_ctor_get(v_inst_180_, 1);
lean_inc(v_toBind_189_);
lean_dec_ref(v_inst_180_);
v_toPure_190_ = lean_ctor_get(v_toApplicative_188_, 1);
lean_inc(v_toPure_190_);
lean_dec_ref(v_toApplicative_188_);
v___f_191_ = lean_alloc_closure((void*)(l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg___lam__2), 9, 5);
lean_closure_set(v___f_191_, 0, v_toPure_190_);
lean_closure_set(v___f_191_, 1, v___y_187_);
lean_closure_set(v___f_191_, 2, v_toBind_189_);
lean_closure_set(v___f_191_, 3, v_toPure_181_);
lean_closure_set(v___f_191_, 4, v_lift_182_);
v___x_192_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_191_, v_it_185_, v_init_186_, lean_box(0));
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg(lean_object* v_inst_193_, lean_object* v_inst_194_){
_start:
{
lean_object* v_toApplicative_195_; lean_object* v_toPure_196_; lean_object* v___f_197_; 
v_toApplicative_195_ = lean_ctor_get(v_inst_193_, 0);
lean_inc_ref(v_toApplicative_195_);
lean_dec_ref(v_inst_193_);
v_toPure_196_ = lean_ctor_get(v_toApplicative_195_, 1);
lean_inc(v_toPure_196_);
lean_dec_ref(v_toApplicative_195_);
v___f_197_ = lean_alloc_closure((void*)(l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg___lam__3), 8, 2);
lean_closure_set(v___f_197_, 0, v_inst_194_);
lean_closure_set(v___f_197_, 1, v_toPure_196_);
return v___f_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad(lean_object* v_m_198_, lean_object* v_n_199_, lean_object* v_inst_200_, lean_object* v_inst_201_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = l_Lean_Name_RevComponentIterator_instIteratorLoopOfMonad___redArg(v_inst_200_, v_inst_201_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Name_iter_spec__0___redArg(lean_object* v_a_209_, lean_object* v_b_210_){
_start:
{
lean_object* v_it_212_; lean_object* v_out_213_; 
switch(lean_obj_tag(v_a_209_))
{
case 0:
{
return v_b_210_;
}
case 1:
{
lean_object* v_pre_216_; lean_object* v_str_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v_pre_216_ = lean_ctor_get(v_a_209_, 0);
lean_inc(v_pre_216_);
v_str_217_ = lean_ctor_get(v_a_209_, 1);
lean_inc_ref(v_str_217_);
lean_dec_ref_known(v_a_209_, 2);
v___x_218_ = lean_box(0);
v___x_219_ = l_Lean_Name_str___override(v___x_218_, v_str_217_);
v_it_212_ = v_pre_216_;
v_out_213_ = v___x_219_;
goto v___jp_211_;
}
default: 
{
lean_object* v_pre_220_; lean_object* v_i_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v_pre_220_ = lean_ctor_get(v_a_209_, 0);
lean_inc(v_pre_220_);
v_i_221_ = lean_ctor_get(v_a_209_, 1);
lean_inc(v_i_221_);
lean_dec_ref_known(v_a_209_, 2);
v___x_222_ = lean_box(0);
v___x_223_ = l_Lean_Name_num___override(v___x_222_, v_i_221_);
v_it_212_ = v_pre_220_;
v_out_213_ = v___x_223_;
goto v___jp_211_;
}
}
v___jp_211_:
{
lean_object* v___x_214_; 
v___x_214_ = lean_array_push(v_b_210_, v_out_213_);
v_a_209_ = v_it_212_;
v_b_210_ = v___x_214_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_iter(lean_object* v_n_224_){
_start:
{
lean_object* v___x_225_; lean_object* v_revComponents_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_225_ = ((lean_object*)(l_Lean_Name_instInhabitedComponentIterator___closed__0));
v_revComponents_226_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Name_iter_spec__0___redArg(v_n_224_, v___x_225_);
v___x_227_ = lean_array_get_size(v_revComponents_226_);
v___x_228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_228_, 0, v_revComponents_226_);
lean_ctor_set(v___x_228_, 1, v___x_227_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Name_iter_spec__0(lean_object* v_inst_229_, lean_object* v_R_230_, lean_object* v_a_231_, lean_object* v_b_232_){
_start:
{
lean_object* v___x_233_; 
v___x_233_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Name_iter_spec__0___redArg(v_a_231_, v_b_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_step___redArg(lean_object* v_x_234_){
_start:
{
lean_object* v_revComponents_235_; lean_object* v_pos_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_250_; 
v_revComponents_235_ = lean_ctor_get(v_x_234_, 0);
v_pos_236_ = lean_ctor_get(v_x_234_, 1);
v_isSharedCheck_250_ = !lean_is_exclusive(v_x_234_);
if (v_isSharedCheck_250_ == 0)
{
v___x_238_ = v_x_234_;
v_isShared_239_ = v_isSharedCheck_250_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_pos_236_);
lean_inc(v_revComponents_235_);
lean_dec(v_x_234_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_250_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v_zero_240_; uint8_t v_isZero_241_; 
v_zero_240_ = lean_unsigned_to_nat(0u);
v_isZero_241_ = lean_nat_dec_eq(v_pos_236_, v_zero_240_);
if (v_isZero_241_ == 1)
{
lean_object* v___x_242_; 
lean_del_object(v___x_238_);
lean_dec(v_pos_236_);
lean_dec_ref(v_revComponents_235_);
v___x_242_ = lean_box(2);
return v___x_242_;
}
else
{
lean_object* v_one_243_; lean_object* v_n_244_; lean_object* v___x_246_; 
v_one_243_ = lean_unsigned_to_nat(1u);
v_n_244_ = lean_nat_sub(v_pos_236_, v_one_243_);
lean_dec(v_pos_236_);
lean_inc(v_n_244_);
lean_inc_ref(v_revComponents_235_);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 1, v_n_244_);
v___x_246_ = v___x_238_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v_revComponents_235_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v_n_244_);
v___x_246_ = v_reuseFailAlloc_249_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_247_ = lean_array_fget(v_revComponents_235_, v_n_244_);
lean_dec(v_n_244_);
lean_dec_ref(v_revComponents_235_);
v___x_248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_248_, 0, v___x_246_);
lean_ctor_set(v___x_248_, 1, v___x_247_);
return v___x_248_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_step(lean_object* v_m_251_, lean_object* v_x_252_){
_start:
{
lean_object* v_revComponents_253_; lean_object* v_pos_254_; lean_object* v___x_256_; uint8_t v_isShared_257_; uint8_t v_isSharedCheck_268_; 
v_revComponents_253_ = lean_ctor_get(v_x_252_, 0);
v_pos_254_ = lean_ctor_get(v_x_252_, 1);
v_isSharedCheck_268_ = !lean_is_exclusive(v_x_252_);
if (v_isSharedCheck_268_ == 0)
{
v___x_256_ = v_x_252_;
v_isShared_257_ = v_isSharedCheck_268_;
goto v_resetjp_255_;
}
else
{
lean_inc(v_pos_254_);
lean_inc(v_revComponents_253_);
lean_dec(v_x_252_);
v___x_256_ = lean_box(0);
v_isShared_257_ = v_isSharedCheck_268_;
goto v_resetjp_255_;
}
v_resetjp_255_:
{
lean_object* v_zero_258_; uint8_t v_isZero_259_; 
v_zero_258_ = lean_unsigned_to_nat(0u);
v_isZero_259_ = lean_nat_dec_eq(v_pos_254_, v_zero_258_);
if (v_isZero_259_ == 1)
{
lean_object* v___x_260_; 
lean_del_object(v___x_256_);
lean_dec(v_pos_254_);
lean_dec_ref(v_revComponents_253_);
v___x_260_ = lean_box(2);
return v___x_260_;
}
else
{
lean_object* v_one_261_; lean_object* v_n_262_; lean_object* v___x_264_; 
v_one_261_ = lean_unsigned_to_nat(1u);
v_n_262_ = lean_nat_sub(v_pos_254_, v_one_261_);
lean_dec(v_pos_254_);
lean_inc(v_n_262_);
lean_inc_ref(v_revComponents_253_);
if (v_isShared_257_ == 0)
{
lean_ctor_set(v___x_256_, 1, v_n_262_);
v___x_264_ = v___x_256_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v_revComponents_253_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v_n_262_);
v___x_264_ = v_reuseFailAlloc_267_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
lean_object* v___x_265_; lean_object* v___x_266_; 
v___x_265_ = lean_array_fget(v_revComponents_253_, v_n_262_);
lean_dec(v_n_262_);
lean_dec_ref(v_revComponents_253_);
v___x_266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_266_, 0, v___x_264_);
lean_ctor_set(v___x_266_, 1, v___x_265_);
return v___x_266_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorOfPure___redArg___lam__0(lean_object* v_inst_269_, lean_object* v_it_270_){
_start:
{
lean_object* v_revComponents_271_; lean_object* v_pos_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_288_; 
v_revComponents_271_ = lean_ctor_get(v_it_270_, 0);
v_pos_272_ = lean_ctor_get(v_it_270_, 1);
v_isSharedCheck_288_ = !lean_is_exclusive(v_it_270_);
if (v_isSharedCheck_288_ == 0)
{
v___x_274_ = v_it_270_;
v_isShared_275_ = v_isSharedCheck_288_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_pos_272_);
lean_inc(v_revComponents_271_);
lean_dec(v_it_270_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_288_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v_zero_276_; uint8_t v_isZero_277_; 
v_zero_276_ = lean_unsigned_to_nat(0u);
v_isZero_277_ = lean_nat_dec_eq(v_pos_272_, v_zero_276_);
if (v_isZero_277_ == 1)
{
lean_object* v___x_278_; lean_object* v___x_279_; 
lean_del_object(v___x_274_);
lean_dec(v_pos_272_);
lean_dec_ref(v_revComponents_271_);
v___x_278_ = lean_box(2);
v___x_279_ = lean_apply_2(v_inst_269_, lean_box(0), v___x_278_);
return v___x_279_;
}
else
{
lean_object* v_one_280_; lean_object* v_n_281_; lean_object* v___x_283_; 
v_one_280_ = lean_unsigned_to_nat(1u);
v_n_281_ = lean_nat_sub(v_pos_272_, v_one_280_);
lean_dec(v_pos_272_);
lean_inc(v_n_281_);
lean_inc_ref(v_revComponents_271_);
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 1, v_n_281_);
v___x_283_ = v___x_274_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v_revComponents_271_);
lean_ctor_set(v_reuseFailAlloc_287_, 1, v_n_281_);
v___x_283_ = v_reuseFailAlloc_287_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_284_ = lean_array_fget(v_revComponents_271_, v_n_281_);
lean_dec(v_n_281_);
lean_dec_ref(v_revComponents_271_);
v___x_285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_285_, 0, v___x_283_);
lean_ctor_set(v___x_285_, 1, v___x_284_);
v___x_286_ = lean_apply_2(v_inst_269_, lean_box(0), v___x_285_);
return v___x_286_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorOfPure___redArg(lean_object* v_inst_289_){
_start:
{
lean_object* v___f_290_; 
v___f_290_ = lean_alloc_closure((void*)(l_Lean_Name_ComponentIterator_instIteratorOfPure___redArg___lam__0), 2, 1);
lean_closure_set(v___f_290_, 0, v_inst_289_);
return v___f_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorOfPure(lean_object* v_m_291_, lean_object* v_inst_292_){
_start:
{
lean_object* v___f_293_; 
v___f_293_ = lean_alloc_closure((void*)(l_Lean_Name_ComponentIterator_instIteratorOfPure___redArg___lam__0), 2, 1);
lean_closure_set(v___f_293_, 0, v_inst_292_);
return v___f_293_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_ComponentIterator_finitenessRelation___redArg(){
_start:
{
lean_object* v___x_295_; 
v___x_295_ = lean_box(0);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_ComponentIterator_finitenessRelation___redArg___boxed(lean_object* v___dummy_296_){
_start:
{
lean_object* v_res_297_; 
v_res_297_ = l___private_Lean_Data_Name_0__Lean_Name_ComponentIterator_finitenessRelation___redArg();
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_ComponentIterator_finitenessRelation(lean_object* v_m_298_, lean_object* v_inst_299_){
_start:
{
lean_object* v___x_300_; 
v___x_300_ = lean_box(0);
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_ComponentIterator_finitenessRelation___boxed(lean_object* v_m_301_, lean_object* v_inst_302_){
_start:
{
lean_object* v_res_303_; 
v_res_303_ = l___private_Lean_Data_Name_0__Lean_Name_ComponentIterator_finitenessRelation(v_m_301_, v_inst_302_);
lean_dec(v_inst_302_);
return v_res_303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg___lam__0(lean_object* v_toPure_304_, lean_object* v_recur_305_, lean_object* v_it_306_, lean_object* v_____do__lift_307_){
_start:
{
if (lean_obj_tag(v_____do__lift_307_) == 0)
{
lean_object* v_a_308_; lean_object* v___x_309_; 
lean_dec_ref(v_it_306_);
lean_dec(v_recur_305_);
v_a_308_ = lean_ctor_get(v_____do__lift_307_, 0);
lean_inc(v_a_308_);
lean_dec_ref_known(v_____do__lift_307_, 1);
v___x_309_ = lean_apply_2(v_toPure_304_, lean_box(0), v_a_308_);
return v___x_309_;
}
else
{
lean_object* v_a_310_; lean_object* v___x_311_; 
lean_dec(v_toPure_304_);
v_a_310_ = lean_ctor_get(v_____do__lift_307_, 0);
lean_inc(v_a_310_);
lean_dec_ref_known(v_____do__lift_307_, 1);
v___x_311_ = lean_apply_4(v_recur_305_, v_it_306_, v_a_310_, lean_box(0), lean_box(0));
return v___x_311_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg___lam__1(lean_object* v_toPure_312_, lean_object* v_recur_313_, lean_object* v___y_314_, lean_object* v_acc_315_, lean_object* v_toBind_316_, lean_object* v_s_317_){
_start:
{
switch(lean_obj_tag(v_s_317_))
{
case 0:
{
lean_object* v_it_318_; lean_object* v_out_319_; lean_object* v___f_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v_it_318_ = lean_ctor_get(v_s_317_, 0);
lean_inc(v_it_318_);
v_out_319_ = lean_ctor_get(v_s_317_, 1);
lean_inc(v_out_319_);
lean_dec_ref_known(v_s_317_, 2);
v___f_320_ = lean_alloc_closure((void*)(l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg___lam__0), 4, 3);
lean_closure_set(v___f_320_, 0, v_toPure_312_);
lean_closure_set(v___f_320_, 1, v_recur_313_);
lean_closure_set(v___f_320_, 2, v_it_318_);
v___x_321_ = lean_apply_3(v___y_314_, v_out_319_, lean_box(0), v_acc_315_);
v___x_322_ = lean_apply_4(v_toBind_316_, lean_box(0), lean_box(0), v___x_321_, v___f_320_);
return v___x_322_;
}
case 1:
{
lean_object* v_it_323_; lean_object* v___x_324_; 
lean_dec(v_toBind_316_);
lean_dec(v___y_314_);
lean_dec(v_toPure_312_);
v_it_323_ = lean_ctor_get(v_s_317_, 0);
lean_inc(v_it_323_);
lean_dec_ref_known(v_s_317_, 1);
v___x_324_ = lean_apply_4(v_recur_313_, v_it_323_, v_acc_315_, lean_box(0), lean_box(0));
return v___x_324_;
}
default: 
{
lean_object* v___x_325_; 
lean_dec(v_toBind_316_);
lean_dec(v___y_314_);
lean_dec(v_recur_313_);
v___x_325_ = lean_apply_2(v_toPure_312_, lean_box(0), v_acc_315_);
return v___x_325_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg___lam__2(lean_object* v_toPure_326_, lean_object* v___y_327_, lean_object* v_toBind_328_, lean_object* v_toPure_329_, lean_object* v_lift_330_, lean_object* v_it_331_, lean_object* v_acc_332_, lean_object* v_hP_333_, lean_object* v_recur_334_){
_start:
{
lean_object* v_revComponents_335_; lean_object* v_pos_336_; lean_object* v___x_338_; uint8_t v_isShared_339_; uint8_t v_isSharedCheck_355_; 
v_revComponents_335_ = lean_ctor_get(v_it_331_, 0);
v_pos_336_ = lean_ctor_get(v_it_331_, 1);
v_isSharedCheck_355_ = !lean_is_exclusive(v_it_331_);
if (v_isSharedCheck_355_ == 0)
{
v___x_338_ = v_it_331_;
v_isShared_339_ = v_isSharedCheck_355_;
goto v_resetjp_337_;
}
else
{
lean_inc(v_pos_336_);
lean_inc(v_revComponents_335_);
lean_dec(v_it_331_);
v___x_338_ = lean_box(0);
v_isShared_339_ = v_isSharedCheck_355_;
goto v_resetjp_337_;
}
v_resetjp_337_:
{
lean_object* v___f_340_; lean_object* v___y_342_; lean_object* v_zero_345_; uint8_t v_isZero_346_; 
v___f_340_ = lean_alloc_closure((void*)(l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg___lam__1), 6, 5);
lean_closure_set(v___f_340_, 0, v_toPure_326_);
lean_closure_set(v___f_340_, 1, v_recur_334_);
lean_closure_set(v___f_340_, 2, v___y_327_);
lean_closure_set(v___f_340_, 3, v_acc_332_);
lean_closure_set(v___f_340_, 4, v_toBind_328_);
v_zero_345_ = lean_unsigned_to_nat(0u);
v_isZero_346_ = lean_nat_dec_eq(v_pos_336_, v_zero_345_);
if (v_isZero_346_ == 1)
{
lean_object* v___x_347_; 
lean_del_object(v___x_338_);
lean_dec(v_pos_336_);
lean_dec_ref(v_revComponents_335_);
v___x_347_ = lean_box(2);
v___y_342_ = v___x_347_;
goto v___jp_341_;
}
else
{
lean_object* v_one_348_; lean_object* v_n_349_; lean_object* v___x_351_; 
v_one_348_ = lean_unsigned_to_nat(1u);
v_n_349_ = lean_nat_sub(v_pos_336_, v_one_348_);
lean_dec(v_pos_336_);
lean_inc(v_n_349_);
lean_inc_ref(v_revComponents_335_);
if (v_isShared_339_ == 0)
{
lean_ctor_set(v___x_338_, 1, v_n_349_);
v___x_351_ = v___x_338_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v_revComponents_335_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_n_349_);
v___x_351_ = v_reuseFailAlloc_354_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_352_ = lean_array_fget(v_revComponents_335_, v_n_349_);
lean_dec(v_n_349_);
lean_dec_ref(v_revComponents_335_);
v___x_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_353_, 0, v___x_351_);
lean_ctor_set(v___x_353_, 1, v___x_352_);
v___y_342_ = v___x_353_;
goto v___jp_341_;
}
}
v___jp_341_:
{
lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_343_ = lean_apply_2(v_toPure_329_, lean_box(0), v___y_342_);
v___x_344_ = lean_apply_4(v_lift_330_, lean_box(0), lean_box(0), v___f_340_, v___x_343_);
return v___x_344_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg___lam__3(lean_object* v_inst_356_, lean_object* v_toPure_357_, lean_object* v_lift_358_, lean_object* v_00_u03b3_359_, lean_object* v_Pl_360_, lean_object* v_it_361_, lean_object* v_init_362_, lean_object* v___y_363_){
_start:
{
lean_object* v_toApplicative_364_; lean_object* v_toBind_365_; lean_object* v_toPure_366_; lean_object* v___f_367_; lean_object* v___x_368_; 
v_toApplicative_364_ = lean_ctor_get(v_inst_356_, 0);
lean_inc_ref(v_toApplicative_364_);
v_toBind_365_ = lean_ctor_get(v_inst_356_, 1);
lean_inc(v_toBind_365_);
lean_dec_ref(v_inst_356_);
v_toPure_366_ = lean_ctor_get(v_toApplicative_364_, 1);
lean_inc(v_toPure_366_);
lean_dec_ref(v_toApplicative_364_);
v___f_367_ = lean_alloc_closure((void*)(l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg___lam__2), 9, 5);
lean_closure_set(v___f_367_, 0, v_toPure_366_);
lean_closure_set(v___f_367_, 1, v___y_363_);
lean_closure_set(v___f_367_, 2, v_toBind_365_);
lean_closure_set(v___f_367_, 3, v_toPure_357_);
lean_closure_set(v___f_367_, 4, v_lift_358_);
v___x_368_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_367_, v_it_361_, v_init_362_, lean_box(0));
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg(lean_object* v_inst_369_, lean_object* v_inst_370_){
_start:
{
lean_object* v_toApplicative_371_; lean_object* v_toPure_372_; lean_object* v___f_373_; 
v_toApplicative_371_ = lean_ctor_get(v_inst_369_, 0);
lean_inc_ref(v_toApplicative_371_);
lean_dec_ref(v_inst_369_);
v_toPure_372_ = lean_ctor_get(v_toApplicative_371_, 1);
lean_inc(v_toPure_372_);
lean_dec_ref(v_toApplicative_371_);
v___f_373_ = lean_alloc_closure((void*)(l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg___lam__3), 8, 2);
lean_closure_set(v___f_373_, 0, v_inst_370_);
lean_closure_set(v___f_373_, 1, v_toPure_372_);
return v___f_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad(lean_object* v_m_374_, lean_object* v_n_375_, lean_object* v_inst_376_, lean_object* v_inst_377_){
_start:
{
lean_object* v___x_378_; 
v___x_378_ = l_Lean_Name_ComponentIterator_instIteratorLoopOfMonad___redArg(v_inst_376_, v_inst_377_);
return v___x_378_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_eqStr(lean_object* v_x_379_, lean_object* v_x_380_){
_start:
{
if (lean_obj_tag(v_x_379_) == 1)
{
lean_object* v_pre_381_; 
v_pre_381_ = lean_ctor_get(v_x_379_, 0);
if (lean_obj_tag(v_pre_381_) == 0)
{
lean_object* v_str_382_; uint8_t v___x_383_; 
v_str_382_ = lean_ctor_get(v_x_379_, 1);
v___x_383_ = lean_string_dec_eq(v_str_382_, v_x_380_);
return v___x_383_;
}
else
{
uint8_t v___x_384_; 
v___x_384_ = 0;
return v___x_384_;
}
}
else
{
uint8_t v___x_385_; 
v___x_385_ = 0;
return v___x_385_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_eqStr___boxed(lean_object* v_x_386_, lean_object* v_x_387_){
_start:
{
uint8_t v_res_388_; lean_object* v_r_389_; 
v_res_388_ = l_Lean_Name_eqStr(v_x_386_, v_x_387_);
lean_dec_ref(v_x_387_);
lean_dec(v_x_386_);
v_r_389_ = lean_box(v_res_388_);
return v_r_389_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_isPrefixOf(lean_object* v_x_390_, lean_object* v_x_391_){
_start:
{
if (lean_obj_tag(v_x_391_) == 0)
{
uint8_t v___x_392_; 
v___x_392_ = lean_name_eq(v_x_390_, v_x_391_);
return v___x_392_;
}
else
{
lean_object* v_pre_393_; uint8_t v___x_394_; 
v_pre_393_ = lean_ctor_get(v_x_391_, 0);
v___x_394_ = lean_name_eq(v_x_390_, v_x_391_);
if (v___x_394_ == 0)
{
v_x_391_ = v_pre_393_;
goto _start;
}
else
{
return v___x_394_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_isPrefixOf___boxed(lean_object* v_x_396_, lean_object* v_x_397_){
_start:
{
uint8_t v_res_398_; lean_object* v_r_399_; 
v_res_398_ = l_Lean_Name_isPrefixOf(v_x_396_, v_x_397_);
lean_dec(v_x_397_);
lean_dec(v_x_396_);
v_r_399_ = lean_box(v_res_398_);
return v_r_399_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_isSuffixOf(lean_object* v_x_400_, lean_object* v_x_401_){
_start:
{
switch(lean_obj_tag(v_x_400_))
{
case 0:
{
uint8_t v___x_402_; 
v___x_402_ = 1;
return v___x_402_;
}
case 1:
{
if (lean_obj_tag(v_x_401_) == 1)
{
lean_object* v_pre_403_; lean_object* v_str_404_; lean_object* v_pre_405_; lean_object* v_str_406_; uint8_t v___x_407_; 
v_pre_403_ = lean_ctor_get(v_x_400_, 0);
v_str_404_ = lean_ctor_get(v_x_400_, 1);
v_pre_405_ = lean_ctor_get(v_x_401_, 0);
v_str_406_ = lean_ctor_get(v_x_401_, 1);
v___x_407_ = lean_string_dec_eq(v_str_404_, v_str_406_);
if (v___x_407_ == 0)
{
return v___x_407_;
}
else
{
v_x_400_ = v_pre_403_;
v_x_401_ = v_pre_405_;
goto _start;
}
}
else
{
uint8_t v___x_409_; 
v___x_409_ = 0;
return v___x_409_;
}
}
default: 
{
if (lean_obj_tag(v_x_401_) == 2)
{
lean_object* v_pre_410_; lean_object* v_i_411_; lean_object* v_pre_412_; lean_object* v_i_413_; uint8_t v___x_414_; 
v_pre_410_ = lean_ctor_get(v_x_400_, 0);
v_i_411_ = lean_ctor_get(v_x_400_, 1);
v_pre_412_ = lean_ctor_get(v_x_401_, 0);
v_i_413_ = lean_ctor_get(v_x_401_, 1);
v___x_414_ = lean_nat_dec_eq(v_i_411_, v_i_413_);
if (v___x_414_ == 0)
{
return v___x_414_;
}
else
{
v_x_400_ = v_pre_410_;
v_x_401_ = v_pre_412_;
goto _start;
}
}
else
{
uint8_t v___x_416_; 
v___x_416_ = 0;
return v___x_416_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_isSuffixOf___boxed(lean_object* v_x_417_, lean_object* v_x_418_){
_start:
{
uint8_t v_res_419_; lean_object* v_r_420_; 
v_res_419_ = l_Lean_Name_isSuffixOf(v_x_417_, v_x_418_);
lean_dec(v_x_418_);
lean_dec(v_x_417_);
v_r_420_ = lean_box(v_res_419_);
return v_r_420_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_cmp(lean_object* v_x_421_, lean_object* v_x_422_){
_start:
{
switch(lean_obj_tag(v_x_421_))
{
case 0:
{
if (lean_obj_tag(v_x_422_) == 0)
{
uint8_t v___x_423_; 
v___x_423_ = 1;
return v___x_423_;
}
else
{
uint8_t v___x_424_; 
v___x_424_ = 0;
return v___x_424_;
}
}
case 1:
{
if (lean_obj_tag(v_x_422_) == 1)
{
lean_object* v_pre_425_; lean_object* v_str_426_; lean_object* v_pre_427_; lean_object* v_str_428_; uint8_t v___x_429_; 
v_pre_425_ = lean_ctor_get(v_x_421_, 0);
v_str_426_ = lean_ctor_get(v_x_421_, 1);
v_pre_427_ = lean_ctor_get(v_x_422_, 0);
v_str_428_ = lean_ctor_get(v_x_422_, 1);
v___x_429_ = l_Lean_Name_cmp(v_pre_425_, v_pre_427_);
if (v___x_429_ == 1)
{
uint8_t v___x_430_; 
v___x_430_ = lean_string_compare(v_str_426_, v_str_428_);
return v___x_430_;
}
else
{
return v___x_429_;
}
}
else
{
uint8_t v___x_431_; 
v___x_431_ = 2;
return v___x_431_;
}
}
default: 
{
switch(lean_obj_tag(v_x_422_))
{
case 0:
{
uint8_t v___x_432_; 
v___x_432_ = 2;
return v___x_432_;
}
case 1:
{
uint8_t v___x_433_; 
v___x_433_ = 0;
return v___x_433_;
}
default: 
{
lean_object* v_pre_434_; lean_object* v_i_435_; lean_object* v_pre_436_; lean_object* v_i_437_; uint8_t v___x_438_; 
v_pre_434_ = lean_ctor_get(v_x_421_, 0);
v_i_435_ = lean_ctor_get(v_x_421_, 1);
v_pre_436_ = lean_ctor_get(v_x_422_, 0);
v_i_437_ = lean_ctor_get(v_x_422_, 1);
v___x_438_ = l_Lean_Name_cmp(v_pre_434_, v_pre_436_);
if (v___x_438_ == 1)
{
uint8_t v___x_439_; 
v___x_439_ = lean_nat_dec_lt(v_i_435_, v_i_437_);
if (v___x_439_ == 0)
{
uint8_t v___x_440_; 
v___x_440_ = lean_nat_dec_eq(v_i_435_, v_i_437_);
if (v___x_440_ == 0)
{
uint8_t v___x_441_; 
v___x_441_ = 2;
return v___x_441_;
}
else
{
return v___x_438_;
}
}
else
{
uint8_t v___x_442_; 
v___x_442_ = 0;
return v___x_442_;
}
}
else
{
return v___x_438_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_cmp___boxed(lean_object* v_x_443_, lean_object* v_x_444_){
_start:
{
uint8_t v_res_445_; lean_object* v_r_446_; 
v_res_445_ = l_Lean_Name_cmp(v_x_443_, v_x_444_);
lean_dec(v_x_444_);
lean_dec(v_x_443_);
v_r_446_ = lean_box(v_res_445_);
return v_r_446_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_lt(lean_object* v_x_447_, lean_object* v_y_448_){
_start:
{
uint8_t v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; uint8_t v___x_453_; 
v___x_449_ = l_Lean_Name_cmp(v_x_447_, v_y_448_);
v___x_450_ = lean_box(v___x_449_);
v___x_451_ = lean_obj_tag_nat(v___x_450_);
lean_dec(v___x_450_);
v___x_452_ = lean_unsigned_to_nat(0u);
v___x_453_ = lean_nat_dec_eq(v___x_451_, v___x_452_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_lt___boxed(lean_object* v_x_454_, lean_object* v_y_455_){
_start:
{
uint8_t v_res_456_; lean_object* v_r_457_; 
v_res_456_ = l_Lean_Name_lt(v_x_454_, v_y_455_);
lean_dec(v_y_455_);
lean_dec(v_x_454_);
v_r_457_ = lean_box(v_res_456_);
return v_r_457_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_quickCmpAux(lean_object* v_x_458_, lean_object* v_x_459_){
_start:
{
switch(lean_obj_tag(v_x_458_))
{
case 0:
{
if (lean_obj_tag(v_x_459_) == 0)
{
uint8_t v___x_460_; 
v___x_460_ = 1;
return v___x_460_;
}
else
{
uint8_t v___x_461_; 
v___x_461_ = 0;
return v___x_461_;
}
}
case 1:
{
if (lean_obj_tag(v_x_459_) == 1)
{
lean_object* v_pre_462_; lean_object* v_str_463_; lean_object* v_pre_464_; lean_object* v_str_465_; uint8_t v___x_466_; 
v_pre_462_ = lean_ctor_get(v_x_458_, 0);
v_str_463_ = lean_ctor_get(v_x_458_, 1);
v_pre_464_ = lean_ctor_get(v_x_459_, 0);
v_str_465_ = lean_ctor_get(v_x_459_, 1);
v___x_466_ = lean_string_compare(v_str_463_, v_str_465_);
if (v___x_466_ == 1)
{
v_x_458_ = v_pre_462_;
v_x_459_ = v_pre_464_;
goto _start;
}
else
{
return v___x_466_;
}
}
else
{
uint8_t v___x_468_; 
v___x_468_ = 2;
return v___x_468_;
}
}
default: 
{
switch(lean_obj_tag(v_x_459_))
{
case 0:
{
uint8_t v___x_469_; 
v___x_469_ = 2;
return v___x_469_;
}
case 1:
{
uint8_t v___x_470_; 
v___x_470_ = 0;
return v___x_470_;
}
default: 
{
lean_object* v_pre_471_; lean_object* v_i_472_; lean_object* v_pre_473_; lean_object* v_i_474_; uint8_t v___x_475_; 
v_pre_471_ = lean_ctor_get(v_x_458_, 0);
v_i_472_ = lean_ctor_get(v_x_458_, 1);
v_pre_473_ = lean_ctor_get(v_x_459_, 0);
v_i_474_ = lean_ctor_get(v_x_459_, 1);
v___x_475_ = lean_nat_dec_lt(v_i_472_, v_i_474_);
if (v___x_475_ == 0)
{
uint8_t v___x_476_; 
v___x_476_ = lean_nat_dec_eq(v_i_472_, v_i_474_);
if (v___x_476_ == 0)
{
uint8_t v___x_477_; 
v___x_477_ = 2;
return v___x_477_;
}
else
{
v_x_458_ = v_pre_471_;
v_x_459_ = v_pre_473_;
goto _start;
}
}
else
{
uint8_t v___x_479_; 
v___x_479_ = 0;
return v___x_479_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_quickCmpAux___boxed(lean_object* v_x_480_, lean_object* v_x_481_){
_start:
{
uint8_t v_res_482_; lean_object* v_r_483_; 
v_res_482_ = l_Lean_Name_quickCmpAux(v_x_480_, v_x_481_);
lean_dec(v_x_481_);
lean_dec(v_x_480_);
v_r_483_ = lean_box(v_res_482_);
return v_r_483_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl_unsafe__1(lean_object* v_n_u2081_484_, lean_object* v_n_u2082_485_){
_start:
{
size_t v___x_486_; size_t v___x_487_; uint8_t v___x_488_; 
v___x_486_ = lean_ptr_addr(v_n_u2081_484_);
v___x_487_ = lean_ptr_addr(v_n_u2082_485_);
v___x_488_ = lean_usize_dec_eq(v___x_486_, v___x_487_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl_unsafe__1___boxed(lean_object* v_n_u2081_489_, lean_object* v_n_u2082_490_){
_start:
{
uint8_t v_res_491_; lean_object* v_r_492_; 
v_res_491_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl_unsafe__1(v_n_u2081_489_, v_n_u2082_490_);
lean_dec(v_n_u2082_490_);
lean_dec(v_n_u2081_489_);
v_r_492_ = lean_box(v_res_491_);
return v_r_492_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object* v_n_u2081_493_, lean_object* v_n_u2082_494_){
_start:
{
uint64_t v___y_496_; uint64_t v___y_497_; uint64_t v___y_504_; size_t v___x_507_; size_t v___x_508_; uint8_t v___x_509_; 
v___x_507_ = lean_ptr_addr(v_n_u2081_493_);
v___x_508_ = lean_ptr_addr(v_n_u2082_494_);
v___x_509_ = lean_usize_dec_eq(v___x_507_, v___x_508_);
if (v___x_509_ == 0)
{
if (lean_obj_tag(v_n_u2081_493_) == 0)
{
uint64_t v___x_510_; 
v___x_510_ = 1723ULL;
v___y_504_ = v___x_510_;
goto v___jp_503_;
}
else
{
uint64_t v_hash_511_; 
v_hash_511_ = lean_ctor_get_uint64(v_n_u2081_493_, sizeof(void*)*2);
v___y_504_ = v_hash_511_;
goto v___jp_503_;
}
}
else
{
uint8_t v___x_512_; 
v___x_512_ = 1;
return v___x_512_;
}
v___jp_495_:
{
uint8_t v___x_498_; 
v___x_498_ = lean_uint64_dec_lt(v___y_496_, v___y_497_);
if (v___x_498_ == 0)
{
uint8_t v___x_499_; 
v___x_499_ = lean_uint64_dec_eq(v___y_496_, v___y_497_);
if (v___x_499_ == 0)
{
uint8_t v___x_500_; 
v___x_500_ = 2;
return v___x_500_;
}
else
{
uint8_t v___x_501_; 
v___x_501_ = l_Lean_Name_quickCmpAux(v_n_u2081_493_, v_n_u2082_494_);
return v___x_501_;
}
}
else
{
uint8_t v___x_502_; 
v___x_502_ = 0;
return v___x_502_;
}
}
v___jp_503_:
{
if (lean_obj_tag(v_n_u2082_494_) == 0)
{
uint64_t v___x_505_; 
v___x_505_ = 1723ULL;
v___y_496_ = v___y_504_;
v___y_497_ = v___x_505_;
goto v___jp_495_;
}
else
{
uint64_t v_hash_506_; 
v_hash_506_ = lean_ctor_get_uint64(v_n_u2082_494_, sizeof(void*)*2);
v___y_496_ = v___y_504_;
v___y_497_ = v_hash_506_;
goto v___jp_495_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object* v_n_u2081_513_, lean_object* v_n_u2082_514_){
_start:
{
uint8_t v_res_515_; lean_object* v_r_516_; 
v_res_515_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_n_u2081_513_, v_n_u2082_514_);
lean_dec(v_n_u2082_514_);
lean_dec(v_n_u2081_513_);
v_r_516_ = lean_box(v_res_515_);
return v_r_516_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_quickLt(lean_object* v_n_u2081_517_, lean_object* v_n_u2082_518_){
_start:
{
uint8_t v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; uint8_t v___x_523_; 
v___x_519_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_n_u2081_517_, v_n_u2082_518_);
v___x_520_ = lean_box(v___x_519_);
v___x_521_ = lean_obj_tag_nat(v___x_520_);
lean_dec(v___x_520_);
v___x_522_ = lean_unsigned_to_nat(0u);
v___x_523_ = lean_nat_dec_eq(v___x_521_, v___x_522_);
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Name_quickLt___boxed(lean_object* v_n_u2081_524_, lean_object* v_n_u2082_525_){
_start:
{
uint8_t v_res_526_; lean_object* v_r_527_; 
v_res_526_ = l_Lean_Name_quickLt(v_n_u2081_524_, v_n_u2082_525_);
lean_dec(v_n_u2082_525_);
lean_dec(v_n_u2081_524_);
v_r_527_ = lean_box(v_res_526_);
return v_r_527_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_isInternal(lean_object* v_x_528_){
_start:
{
switch(lean_obj_tag(v_x_528_))
{
case 0:
{
uint8_t v___x_529_; 
v___x_529_ = 0;
return v___x_529_;
}
case 1:
{
lean_object* v_pre_530_; lean_object* v_str_531_; uint32_t v___y_533_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; 
v_pre_530_ = lean_ctor_get(v_x_528_, 0);
v_str_531_ = lean_ctor_get(v_x_528_, 1);
v___x_537_ = lean_unsigned_to_nat(0u);
v___x_538_ = lean_string_utf8_byte_size(v_str_531_);
lean_inc_ref(v_str_531_);
v___x_539_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_539_, 0, v_str_531_);
lean_ctor_set(v___x_539_, 1, v___x_537_);
lean_ctor_set(v___x_539_, 2, v___x_538_);
v___x_540_ = l_String_Slice_Pos_get_x3f(v___x_539_, v___x_537_);
lean_dec_ref_known(v___x_539_, 3);
if (lean_obj_tag(v___x_540_) == 0)
{
uint32_t v___x_541_; 
v___x_541_ = 65;
v___y_533_ = v___x_541_;
goto v___jp_532_;
}
else
{
lean_object* v_val_542_; uint32_t v___x_543_; 
v_val_542_ = lean_ctor_get(v___x_540_, 0);
lean_inc(v_val_542_);
lean_dec_ref_known(v___x_540_, 1);
v___x_543_ = lean_unbox_uint32(v_val_542_);
lean_dec(v_val_542_);
v___y_533_ = v___x_543_;
goto v___jp_532_;
}
v___jp_532_:
{
uint32_t v___x_534_; uint8_t v___x_535_; 
v___x_534_ = 95;
v___x_535_ = lean_uint32_dec_eq(v___y_533_, v___x_534_);
if (v___x_535_ == 0)
{
v_x_528_ = v_pre_530_;
goto _start;
}
else
{
return v___x_535_;
}
}
}
default: 
{
lean_object* v_pre_544_; 
v_pre_544_ = lean_ctor_get(v_x_528_, 0);
v_x_528_ = v_pre_544_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_isInternal___boxed(lean_object* v_x_546_){
_start:
{
uint8_t v_res_547_; lean_object* v_r_548_; 
v_res_547_ = l_Lean_Name_isInternal(v_x_546_);
lean_dec(v_x_546_);
v_r_548_ = lean_box(v_res_547_);
return v_r_548_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_isInternalOrNum(lean_object* v_x_549_){
_start:
{
switch(lean_obj_tag(v_x_549_))
{
case 0:
{
uint8_t v___x_550_; 
v___x_550_ = 0;
return v___x_550_;
}
case 1:
{
lean_object* v_pre_551_; lean_object* v_str_552_; uint32_t v___y_554_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v_pre_551_ = lean_ctor_get(v_x_549_, 0);
v_str_552_ = lean_ctor_get(v_x_549_, 1);
v___x_558_ = lean_unsigned_to_nat(0u);
v___x_559_ = lean_string_utf8_byte_size(v_str_552_);
lean_inc_ref(v_str_552_);
v___x_560_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_560_, 0, v_str_552_);
lean_ctor_set(v___x_560_, 1, v___x_558_);
lean_ctor_set(v___x_560_, 2, v___x_559_);
v___x_561_ = l_String_Slice_Pos_get_x3f(v___x_560_, v___x_558_);
lean_dec_ref_known(v___x_560_, 3);
if (lean_obj_tag(v___x_561_) == 0)
{
uint32_t v___x_562_; 
v___x_562_ = 65;
v___y_554_ = v___x_562_;
goto v___jp_553_;
}
else
{
lean_object* v_val_563_; uint32_t v___x_564_; 
v_val_563_ = lean_ctor_get(v___x_561_, 0);
lean_inc(v_val_563_);
lean_dec_ref_known(v___x_561_, 1);
v___x_564_ = lean_unbox_uint32(v_val_563_);
lean_dec(v_val_563_);
v___y_554_ = v___x_564_;
goto v___jp_553_;
}
v___jp_553_:
{
uint32_t v___x_555_; uint8_t v___x_556_; 
v___x_555_ = 95;
v___x_556_ = lean_uint32_dec_eq(v___y_554_, v___x_555_);
if (v___x_556_ == 0)
{
v_x_549_ = v_pre_551_;
goto _start;
}
else
{
return v___x_556_;
}
}
}
default: 
{
uint8_t v___x_565_; 
v___x_565_ = 1;
return v___x_565_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_isInternalOrNum___boxed(lean_object* v_x_566_){
_start:
{
uint8_t v_res_567_; lean_object* v_r_568_; 
v_res_567_ = l_Lean_Name_isInternalOrNum(v_x_566_);
lean_dec(v_x_566_);
v_r_568_ = lean_box(v_res_567_);
return v_r_568_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__0___redArg(lean_object* v_pre_569_, lean_object* v_s_570_){
_start:
{
lean_object* v___x_571_; lean_object* v___x_572_; uint8_t v___x_573_; 
v___x_571_ = lean_string_utf8_byte_size(v_s_570_);
v___x_572_ = lean_string_utf8_byte_size(v_pre_569_);
v___x_573_ = lean_nat_dec_le(v___x_572_, v___x_571_);
if (v___x_573_ == 0)
{
lean_object* v___x_574_; 
lean_dec_ref(v_s_570_);
v___x_574_ = lean_box(0);
return v___x_574_;
}
else
{
lean_object* v___x_575_; uint8_t v___x_576_; 
v___x_575_ = lean_unsigned_to_nat(0u);
v___x_576_ = lean_string_memcmp(v_s_570_, v_pre_569_, v___x_575_, v___x_575_, v___x_572_);
if (v___x_576_ == 0)
{
lean_object* v___x_577_; 
lean_dec_ref(v_s_570_);
v___x_577_ = lean_box(0);
return v___x_577_;
}
else
{
lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; 
lean_inc_ref(v_s_570_);
v___x_578_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_578_, 0, v_s_570_);
lean_ctor_set(v___x_578_, 1, v___x_575_);
lean_ctor_set(v___x_578_, 2, v___x_571_);
v___x_579_ = l_String_Slice_pos_x21(v___x_578_, v___x_572_);
lean_dec_ref_known(v___x_578_, 3);
v___x_580_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_580_, 0, v_s_570_);
lean_ctor_set(v___x_580_, 1, v___x_579_);
lean_ctor_set(v___x_580_, 2, v___x_571_);
v___x_581_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_581_, 0, v___x_580_);
return v___x_581_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__0___redArg___boxed(lean_object* v_pre_582_, lean_object* v_s_583_){
_start:
{
lean_object* v_res_584_; 
v_res_584_ = l_String_dropPrefix_x3f___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__0___redArg(v_pre_582_, v_s_583_);
lean_dec_ref(v_pre_582_);
return v_res_584_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__0(lean_object* v_pre_585_, lean_object* v_s_586_, lean_object* v_pat_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l_String_dropPrefix_x3f___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__0___redArg(v_pre_585_, v_s_586_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__0___boxed(lean_object* v_pre_589_, lean_object* v_s_590_, lean_object* v_pat_591_){
_start:
{
lean_object* v_res_592_; 
v_res_592_ = l_String_dropPrefix_x3f___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__0(v_pre_589_, v_s_590_, v_pat_591_);
lean_dec_ref(v_pat_591_);
lean_dec_ref(v_pre_589_);
return v_res_592_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__1(lean_object* v_s_593_, lean_object* v_pos_594_){
_start:
{
lean_object* v_str_595_; lean_object* v_startInclusive_596_; lean_object* v_endExclusive_597_; lean_object* v___x_598_; lean_object* v___x_607_; lean_object* v___x_608_; uint8_t v_decide_609_; 
v_str_595_ = lean_ctor_get(v_s_593_, 0);
v_startInclusive_596_ = lean_ctor_get(v_s_593_, 1);
v_endExclusive_597_ = lean_ctor_get(v_s_593_, 2);
v___x_598_ = lean_nat_add(v_startInclusive_596_, v_pos_594_);
v___x_607_ = lean_unsigned_to_nat(0u);
v___x_608_ = lean_nat_sub(v_endExclusive_597_, v___x_598_);
v_decide_609_ = lean_nat_dec_eq(v___x_607_, v___x_608_);
lean_dec(v___x_608_);
if (v_decide_609_ == 0)
{
uint32_t v___x_610_; uint32_t v___x_614_; uint8_t v___x_615_; 
v___x_610_ = lean_string_utf8_get_fast(v_str_595_, v___x_598_);
v___x_614_ = 48;
v___x_615_ = lean_uint32_dec_le(v___x_614_, v___x_610_);
if (v___x_615_ == 0)
{
goto v___jp_611_;
}
else
{
uint32_t v___x_616_; uint8_t v___x_617_; 
v___x_616_ = 57;
v___x_617_ = lean_uint32_dec_le(v___x_610_, v___x_616_);
if (v___x_617_ == 0)
{
goto v___jp_611_;
}
else
{
goto v___jp_599_;
}
}
v___jp_611_:
{
uint32_t v___x_612_; uint8_t v___x_613_; 
v___x_612_ = 95;
v___x_613_ = lean_uint32_dec_eq(v___x_610_, v___x_612_);
if (v___x_613_ == 0)
{
lean_dec(v___x_598_);
return v_pos_594_;
}
else
{
goto v___jp_599_;
}
}
}
else
{
lean_dec(v___x_598_);
return v_pos_594_;
}
v___jp_599_:
{
lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; uint8_t v___x_605_; 
v___x_600_ = lean_string_utf8_next_fast(v_str_595_, v___x_598_);
v___x_601_ = lean_nat_sub(v___x_600_, v___x_598_);
lean_dec(v___x_598_);
v___x_602_ = lean_nat_add(v_pos_594_, v___x_601_);
lean_dec(v___x_601_);
v___x_603_ = lean_unsigned_to_nat(1u);
v___x_604_ = lean_nat_add(v_pos_594_, v___x_603_);
v___x_605_ = lean_nat_dec_le(v___x_604_, v___x_602_);
lean_dec(v___x_604_);
if (v___x_605_ == 0)
{
lean_dec(v___x_602_);
return v_pos_594_;
}
else
{
lean_dec(v_pos_594_);
v_pos_594_ = v___x_602_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__1___boxed(lean_object* v_s_618_, lean_object* v_pos_619_){
_start:
{
lean_object* v_res_620_; 
v_res_620_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__1(v_s_618_, v_pos_619_);
lean_dec_ref(v_s_618_);
return v_res_620_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix(lean_object* v_s_621_, lean_object* v_pre_622_){
_start:
{
lean_object* v___x_623_; 
v___x_623_ = l_String_dropPrefix_x3f___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__0___redArg(v_pre_622_, v_s_621_);
if (lean_obj_tag(v___x_623_) == 0)
{
uint8_t v___x_624_; 
v___x_624_ = 0;
return v___x_624_;
}
else
{
lean_object* v_val_625_; lean_object* v_startInclusive_626_; lean_object* v_endExclusive_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; uint8_t v_decide_631_; 
v_val_625_ = lean_ctor_get(v___x_623_, 0);
lean_inc(v_val_625_);
lean_dec_ref_known(v___x_623_, 1);
v_startInclusive_626_ = lean_ctor_get(v_val_625_, 1);
lean_inc(v_startInclusive_626_);
v_endExclusive_627_ = lean_ctor_get(v_val_625_, 2);
lean_inc(v_endExclusive_627_);
v___x_628_ = lean_unsigned_to_nat(0u);
v___x_629_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix_spec__1(v_val_625_, v___x_628_);
lean_dec(v_val_625_);
v___x_630_ = lean_nat_sub(v_endExclusive_627_, v_startInclusive_626_);
lean_dec(v_startInclusive_626_);
lean_dec(v_endExclusive_627_);
v_decide_631_ = lean_nat_dec_eq(v___x_629_, v___x_630_);
lean_dec(v___x_630_);
lean_dec(v___x_629_);
return v_decide_631_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix___boxed(lean_object* v_s_632_, lean_object* v_pre_633_){
_start:
{
uint8_t v_res_634_; lean_object* v_r_635_; 
v_res_634_ = l___private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix(v_s_632_, v_pre_633_);
lean_dec_ref(v_pre_633_);
v_r_635_ = lean_box(v_res_634_);
return v_r_635_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_isInternalDetail(lean_object* v_x_641_){
_start:
{
switch(lean_obj_tag(v_x_641_))
{
case 0:
{
uint8_t v___x_642_; 
v___x_642_ = l_Lean_Name_isInternalOrNum(v_x_641_);
return v___x_642_;
}
case 1:
{
lean_object* v_pre_643_; lean_object* v_str_644_; lean_object* v___x_655_; lean_object* v___x_656_; uint8_t v___x_657_; 
v_pre_643_ = lean_ctor_get(v_x_641_, 0);
lean_inc(v_pre_643_);
v_str_644_ = lean_ctor_get(v_x_641_, 1);
lean_inc_ref(v_str_644_);
lean_dec_ref_known(v_x_641_, 2);
v___x_655_ = lean_string_utf8_byte_size(v_str_644_);
v___x_656_ = lean_unsigned_to_nat(1u);
v___x_657_ = lean_nat_dec_le(v___x_656_, v___x_655_);
if (v___x_657_ == 0)
{
goto v___jp_645_;
}
else
{
lean_object* v___x_658_; lean_object* v___x_659_; uint8_t v___x_660_; 
v___x_658_ = ((lean_object*)(l_Lean_Name_isInternalDetail___closed__4));
v___x_659_ = lean_unsigned_to_nat(0u);
v___x_660_ = lean_string_memcmp(v_str_644_, v___x_658_, v___x_659_, v___x_659_, v___x_656_);
if (v___x_660_ == 0)
{
goto v___jp_645_;
}
else
{
lean_dec_ref(v_str_644_);
lean_dec(v_pre_643_);
return v___x_660_;
}
}
v___jp_645_:
{
lean_object* v___x_646_; uint8_t v___x_647_; 
v___x_646_ = ((lean_object*)(l_Lean_Name_isInternalDetail___closed__0));
lean_inc_ref(v_str_644_);
v___x_647_ = l___private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix(v_str_644_, v___x_646_);
if (v___x_647_ == 0)
{
lean_object* v___x_648_; uint8_t v___x_649_; 
v___x_648_ = ((lean_object*)(l_Lean_Name_isInternalDetail___closed__1));
lean_inc_ref(v_str_644_);
v___x_649_ = l___private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix(v_str_644_, v___x_648_);
if (v___x_649_ == 0)
{
lean_object* v___x_650_; uint8_t v___x_651_; 
v___x_650_ = ((lean_object*)(l_Lean_Name_isInternalDetail___closed__2));
lean_inc_ref(v_str_644_);
v___x_651_ = l___private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix(v_str_644_, v___x_650_);
if (v___x_651_ == 0)
{
lean_object* v___x_652_; uint8_t v___x_653_; 
v___x_652_ = ((lean_object*)(l_Lean_Name_isInternalDetail___closed__3));
v___x_653_ = l___private_Lean_Data_Name_0__Lean_Name_isInternalDetail_matchPrefix(v_str_644_, v___x_652_);
if (v___x_653_ == 0)
{
uint8_t v___x_654_; 
v___x_654_ = l_Lean_Name_isInternalOrNum(v_pre_643_);
lean_dec(v_pre_643_);
return v___x_654_;
}
else
{
lean_dec(v_pre_643_);
return v___x_653_;
}
}
else
{
lean_dec_ref(v_str_644_);
lean_dec(v_pre_643_);
return v___x_651_;
}
}
else
{
lean_dec_ref(v_str_644_);
lean_dec(v_pre_643_);
return v___x_649_;
}
}
else
{
lean_dec_ref(v_str_644_);
lean_dec(v_pre_643_);
return v___x_647_;
}
}
}
default: 
{
uint8_t v___x_661_; 
lean_dec_ref_known(v_x_641_, 2);
v___x_661_ = 1;
return v___x_661_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_isInternalDetail___boxed(lean_object* v_x_662_){
_start:
{
uint8_t v_res_663_; lean_object* v_r_664_; 
v_res_663_ = l_Lean_Name_isInternalDetail(v_x_662_);
v_r_664_ = lean_box(v_res_663_);
return v_r_664_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_isImplementationDetail(lean_object* v_x_666_){
_start:
{
switch(lean_obj_tag(v_x_666_))
{
case 0:
{
uint8_t v___x_667_; 
v___x_667_ = 0;
return v___x_667_;
}
case 1:
{
lean_object* v_pre_668_; 
v_pre_668_ = lean_ctor_get(v_x_666_, 0);
if (lean_obj_tag(v_pre_668_) == 0)
{
lean_object* v_str_669_; lean_object* v___x_670_; lean_object* v___x_671_; uint8_t v___x_672_; 
v_str_669_ = lean_ctor_get(v_x_666_, 1);
v___x_670_ = lean_string_utf8_byte_size(v_str_669_);
v___x_671_ = lean_unsigned_to_nat(2u);
v___x_672_ = lean_nat_dec_le(v___x_671_, v___x_670_);
if (v___x_672_ == 0)
{
return v___x_672_;
}
else
{
lean_object* v___x_673_; lean_object* v___x_674_; uint8_t v___x_675_; 
v___x_673_ = ((lean_object*)(l_Lean_Name_isImplementationDetail___closed__0));
v___x_674_ = lean_unsigned_to_nat(0u);
v___x_675_ = lean_string_memcmp(v_str_669_, v___x_673_, v___x_674_, v___x_674_, v___x_671_);
return v___x_675_;
}
}
else
{
v_x_666_ = v_pre_668_;
goto _start;
}
}
default: 
{
lean_object* v_pre_677_; 
v_pre_677_ = lean_ctor_get(v_x_666_, 0);
v_x_666_ = v_pre_677_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_isImplementationDetail___boxed(lean_object* v_x_679_){
_start:
{
uint8_t v_res_680_; lean_object* v_r_681_; 
v_res_680_ = l_Lean_Name_isImplementationDetail(v_x_679_);
lean_dec(v_x_679_);
v_r_681_ = lean_box(v_res_680_);
return v_r_681_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_isAtomic(lean_object* v_x_682_){
_start:
{
if (lean_obj_tag(v_x_682_) == 0)
{
uint8_t v___x_683_; 
v___x_683_ = 1;
return v___x_683_;
}
else
{
lean_object* v_pre_684_; 
v_pre_684_ = lean_ctor_get(v_x_682_, 0);
if (lean_obj_tag(v_pre_684_) == 0)
{
uint8_t v___x_685_; 
v___x_685_ = 1;
return v___x_685_;
}
else
{
uint8_t v___x_686_; 
v___x_686_ = 0;
return v___x_686_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_isAtomic___boxed(lean_object* v_x_687_){
_start:
{
uint8_t v_res_688_; lean_object* v_r_689_; 
v_res_688_ = l_Lean_Name_isAtomic(v_x_687_);
lean_dec(v_x_687_);
v_r_689_ = lean_box(v_res_688_);
return v_r_689_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_hasSingleComponent(lean_object* v_x_690_){
_start:
{
if (lean_obj_tag(v_x_690_) == 0)
{
uint8_t v___x_691_; 
v___x_691_ = 0;
return v___x_691_;
}
else
{
lean_object* v_pre_692_; 
v_pre_692_ = lean_ctor_get(v_x_690_, 0);
if (lean_obj_tag(v_pre_692_) == 0)
{
uint8_t v___x_693_; 
v___x_693_ = 1;
return v___x_693_;
}
else
{
uint8_t v___x_694_; 
v___x_694_ = 0;
return v___x_694_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_hasSingleComponent___boxed(lean_object* v_x_695_){
_start:
{
uint8_t v_res_696_; lean_object* v_r_697_; 
v_res_696_ = l_Lean_Name_hasSingleComponent(v_x_695_);
lean_dec(v_x_695_);
v_r_697_ = lean_box(v_res_696_);
return v_r_697_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_isAnonymous(lean_object* v_x_698_){
_start:
{
if (lean_obj_tag(v_x_698_) == 0)
{
uint8_t v___x_699_; 
v___x_699_ = 1;
return v___x_699_;
}
else
{
uint8_t v___x_700_; 
v___x_700_ = 0;
return v___x_700_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_isAnonymous___boxed(lean_object* v_x_701_){
_start:
{
uint8_t v_res_702_; lean_object* v_r_703_; 
v_res_702_ = l_Lean_Name_isAnonymous(v_x_701_);
lean_dec(v_x_701_);
v_r_703_ = lean_box(v_res_702_);
return v_r_703_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_isStr(lean_object* v_x_704_){
_start:
{
if (lean_obj_tag(v_x_704_) == 1)
{
uint8_t v___x_705_; 
v___x_705_ = 1;
return v___x_705_;
}
else
{
uint8_t v___x_706_; 
v___x_706_ = 0;
return v___x_706_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_isStr___boxed(lean_object* v_x_707_){
_start:
{
uint8_t v_res_708_; lean_object* v_r_709_; 
v_res_708_ = l_Lean_Name_isStr(v_x_707_);
lean_dec(v_x_707_);
v_r_709_ = lean_box(v_res_708_);
return v_r_709_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_isNum(lean_object* v_x_710_){
_start:
{
if (lean_obj_tag(v_x_710_) == 2)
{
uint8_t v___x_711_; 
v___x_711_ = 1;
return v___x_711_;
}
else
{
uint8_t v___x_712_; 
v___x_712_ = 0;
return v___x_712_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_isNum___boxed(lean_object* v_x_713_){
_start:
{
uint8_t v_res_714_; lean_object* v_r_715_; 
v_res_714_ = l_Lean_Name_isNum(v_x_713_);
lean_dec(v_x_713_);
v_r_715_ = lean_box(v_res_714_);
return v_r_715_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_anyS(lean_object* v_n_716_, lean_object* v_f_717_){
_start:
{
switch(lean_obj_tag(v_n_716_))
{
case 0:
{
uint8_t v___x_718_; 
lean_dec_ref(v_f_717_);
v___x_718_ = 0;
return v___x_718_;
}
case 1:
{
lean_object* v_pre_719_; lean_object* v_str_720_; lean_object* v___x_721_; uint8_t v___x_722_; 
v_pre_719_ = lean_ctor_get(v_n_716_, 0);
lean_inc(v_pre_719_);
v_str_720_ = lean_ctor_get(v_n_716_, 1);
lean_inc_ref(v_str_720_);
lean_dec_ref_known(v_n_716_, 2);
lean_inc_ref(v_f_717_);
v___x_721_ = lean_apply_1(v_f_717_, v_str_720_);
v___x_722_ = lean_unbox(v___x_721_);
if (v___x_722_ == 0)
{
v_n_716_ = v_pre_719_;
goto _start;
}
else
{
uint8_t v___x_724_; 
lean_dec(v_pre_719_);
lean_dec_ref(v_f_717_);
v___x_724_ = lean_unbox(v___x_721_);
return v___x_724_;
}
}
default: 
{
lean_object* v_pre_725_; 
v_pre_725_ = lean_ctor_get(v_n_716_, 0);
lean_inc(v_pre_725_);
lean_dec_ref_known(v_n_716_, 2);
v_n_716_ = v_pre_725_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_anyS___boxed(lean_object* v_n_727_, lean_object* v_f_728_){
_start:
{
uint8_t v_res_729_; lean_object* v_r_730_; 
v_res_729_ = l_Lean_Name_anyS(v_n_727_, v_f_728_);
v_r_730_ = lean_box(v_res_729_);
return v_r_730_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg(uint8_t v___x_735_, lean_object* v_a_736_, uint8_t v_b_737_){
_start:
{
lean_object* v_it_739_; lean_object* v_out_740_; 
switch(lean_obj_tag(v_a_736_))
{
case 0:
{
return v_b_737_;
}
case 1:
{
lean_object* v_pre_754_; lean_object* v_str_755_; lean_object* v___x_756_; lean_object* v___x_757_; 
v_pre_754_ = lean_ctor_get(v_a_736_, 0);
lean_inc(v_pre_754_);
v_str_755_ = lean_ctor_get(v_a_736_, 1);
lean_inc_ref(v_str_755_);
lean_dec_ref_known(v_a_736_, 2);
v___x_756_ = lean_box(0);
v___x_757_ = l_Lean_Name_str___override(v___x_756_, v_str_755_);
v_it_739_ = v_pre_754_;
v_out_740_ = v___x_757_;
goto v___jp_738_;
}
default: 
{
lean_object* v_pre_758_; lean_object* v_i_759_; lean_object* v___x_760_; lean_object* v___x_761_; 
v_pre_758_ = lean_ctor_get(v_a_736_, 0);
lean_inc(v_pre_758_);
v_i_759_ = lean_ctor_get(v_a_736_, 1);
lean_inc(v_i_759_);
lean_dec_ref_known(v_a_736_, 2);
v___x_760_ = lean_box(0);
v___x_761_ = l_Lean_Name_num___override(v___x_760_, v_i_759_);
v_it_739_ = v_pre_758_;
v_out_740_ = v___x_761_;
goto v___jp_738_;
}
}
v___jp_738_:
{
if (lean_obj_tag(v_out_740_) == 1)
{
lean_object* v_pre_741_; 
v_pre_741_ = lean_ctor_get(v_out_740_, 0);
if (lean_obj_tag(v_pre_741_) == 0)
{
lean_object* v_str_742_; lean_object* v___x_743_; uint8_t v___x_744_; 
v_str_742_ = lean_ctor_get(v_out_740_, 1);
lean_inc_ref(v_str_742_);
lean_dec_ref_known(v_out_740_, 2);
v___x_743_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__0));
v___x_744_ = lean_string_dec_eq(v_str_742_, v___x_743_);
if (v___x_744_ == 0)
{
lean_object* v___x_745_; uint8_t v___x_746_; 
v___x_745_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__1));
v___x_746_ = lean_string_dec_eq(v_str_742_, v___x_745_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; uint8_t v___x_748_; 
v___x_747_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__2));
v___x_748_ = lean_string_dec_eq(v_str_742_, v___x_747_);
if (v___x_748_ == 0)
{
lean_object* v___x_749_; uint8_t v___x_750_; 
v___x_749_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___closed__3));
v___x_750_ = lean_string_dec_eq(v_str_742_, v___x_749_);
lean_dec_ref(v_str_742_);
if (v___x_750_ == 0)
{
{
lean_object* _tmp_1 = v_it_739_;
uint8_t _tmp_2 = v___x_735_;
v_a_736_ = _tmp_1;
v_b_737_ = _tmp_2;
}
goto _start;
}
else
{
lean_dec(v_it_739_);
return v___x_750_;
}
}
else
{
lean_dec_ref(v_str_742_);
lean_dec(v_it_739_);
return v___x_748_;
}
}
else
{
lean_dec_ref(v_str_742_);
lean_dec(v_it_739_);
return v___x_746_;
}
}
else
{
lean_dec_ref(v_str_742_);
lean_dec(v_it_739_);
return v___x_744_;
}
}
else
{
lean_dec_ref_known(v_out_740_, 2);
{
lean_object* _tmp_1 = v_it_739_;
uint8_t _tmp_2 = v___x_735_;
v_a_736_ = _tmp_1;
v_b_737_ = _tmp_2;
}
goto _start;
}
}
else
{
lean_dec(v_out_740_);
{
lean_object* _tmp_1 = v_it_739_;
uint8_t _tmp_2 = v___x_735_;
v_a_736_ = _tmp_1;
v_b_737_ = _tmp_2;
}
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg___boxed(lean_object* v___x_762_, lean_object* v_a_763_, lean_object* v_b_764_){
_start:
{
uint8_t v___x_701__boxed_765_; uint8_t v_b_boxed_766_; uint8_t v_res_767_; lean_object* v_r_768_; 
v___x_701__boxed_765_ = lean_unbox(v___x_762_);
v_b_boxed_766_ = lean_unbox(v_b_764_);
v_res_767_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg(v___x_701__boxed_765_, v_a_763_, v_b_boxed_766_);
v_r_768_ = lean_box(v_res_767_);
return v_r_768_;
}
}
LEAN_EXPORT uint8_t l_Lean_Name_isMetaprogramming(lean_object* v_n_772_){
_start:
{
lean_object* v___x_773_; lean_object* v___x_774_; uint8_t v___x_775_; 
v___x_773_ = l_Lean_Name_getRoot(v_n_772_);
v___x_774_ = ((lean_object*)(l_Lean_Name_isMetaprogramming___closed__1));
v___x_775_ = lean_name_eq(v___x_773_, v___x_774_);
lean_dec(v___x_773_);
if (v___x_775_ == 0)
{
uint8_t v___x_776_; 
v___x_776_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg(v___x_775_, v_n_772_, v___x_775_);
return v___x_776_;
}
else
{
lean_dec(v_n_772_);
return v___x_775_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Name_isMetaprogramming___boxed(lean_object* v_n_777_){
_start:
{
uint8_t v_res_778_; lean_object* v_r_779_; 
v_res_778_ = l_Lean_Name_isMetaprogramming(v_n_777_);
v_r_779_ = lean_box(v_res_778_);
return v_r_779_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0(uint8_t v___x_780_, lean_object* v_inst_781_, lean_object* v_R_782_, lean_object* v_a_783_, uint8_t v_b_784_, lean_object* v_c_785_){
_start:
{
uint8_t v___x_786_; 
v___x_786_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___redArg(v___x_780_, v_a_783_, v_b_784_);
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0___boxed(lean_object* v___x_787_, lean_object* v_inst_788_, lean_object* v_R_789_, lean_object* v_a_790_, lean_object* v_b_791_, lean_object* v_c_792_){
_start:
{
uint8_t v___x_778__boxed_793_; uint8_t v_b_boxed_794_; uint8_t v_res_795_; lean_object* v_r_796_; 
v___x_778__boxed_793_ = lean_unbox(v___x_787_);
v_b_boxed_794_ = lean_unbox(v_b_791_);
v_res_795_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Name_isMetaprogramming_spec__0(v___x_778__boxed_793_, v_inst_788_, v_R_789_, v_a_790_, v_b_boxed_794_, v_c_792_);
v_r_796_ = lean_box(v_res_795_);
return v_r_796_;
}
}
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Loop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_String(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_UInt(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Length(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Name(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_UInt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Name_instInhabitedRevComponentIterator_default = _init_l_Lean_Name_instInhabitedRevComponentIterator_default();
lean_mark_persistent(l_Lean_Name_instInhabitedRevComponentIterator_default);
l_Lean_Name_instInhabitedRevComponentIterator = _init_l_Lean_Name_instInhabitedRevComponentIterator();
lean_mark_persistent(l_Lean_Name_instInhabitedRevComponentIterator);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Name(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Loop(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_String(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_UInt(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_Length(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Name(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_UInt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Name(builtin);
}
#ifdef __cplusplus
}
#endif
