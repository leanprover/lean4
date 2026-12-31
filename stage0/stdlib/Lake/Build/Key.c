// Lean compiler output
// Module: Lake.Build.Key
// Imports: public import Init.Data.Order import Lake.Util.Name import Init.Data.String.Search import Init.Data.Iterators.Consumers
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
lean_object* l_String_Slice_toString(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Lake_stringToLegalOrSimpleName(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* l_Lake_Name_eraseHead(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_module_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_module_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_package_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_package_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_packageModule_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_packageModule_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_packageTarget_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_packageTarget_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_facet_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_facet_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lake_instInhabitedBuildKey_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_instInhabitedBuildKey_default___closed__0 = (const lean_object*)&l_Lake_instInhabitedBuildKey_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedBuildKey_default = (const lean_object*)&l_Lake_instInhabitedBuildKey_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instInhabitedBuildKey = (const lean_object*)&l_Lake_instInhabitedBuildKey_default___closed__0_value;
static const lean_string_object l_Lake_instReprBuildKey_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lake.BuildKey.module"};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__0 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__0_value;
static const lean_ctor_object l_Lake_instReprBuildKey_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprBuildKey_repr___closed__0_value)}};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__1 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__1_value;
static const lean_ctor_object l_Lake_instReprBuildKey_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprBuildKey_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__2 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__2_value;
static lean_once_cell_t l_Lake_instReprBuildKey_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprBuildKey_repr___closed__3;
static lean_once_cell_t l_Lake_instReprBuildKey_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_instReprBuildKey_repr___closed__4;
static const lean_string_object l_Lake_instReprBuildKey_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lake.BuildKey.package"};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__5 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__5_value;
static const lean_ctor_object l_Lake_instReprBuildKey_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprBuildKey_repr___closed__5_value)}};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__6 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__6_value;
static const lean_ctor_object l_Lake_instReprBuildKey_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprBuildKey_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__7 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__7_value;
static const lean_string_object l_Lake_instReprBuildKey_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lake.BuildKey.packageModule"};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__8 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__8_value;
static const lean_ctor_object l_Lake_instReprBuildKey_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprBuildKey_repr___closed__8_value)}};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__9 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__9_value;
static const lean_ctor_object l_Lake_instReprBuildKey_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprBuildKey_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__10 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__10_value;
static const lean_string_object l_Lake_instReprBuildKey_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lake.BuildKey.packageTarget"};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__11 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__11_value;
static const lean_ctor_object l_Lake_instReprBuildKey_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprBuildKey_repr___closed__11_value)}};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__12 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__12_value;
static const lean_ctor_object l_Lake_instReprBuildKey_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprBuildKey_repr___closed__12_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__13 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__13_value;
static const lean_string_object l_Lake_instReprBuildKey_repr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lake.BuildKey.facet"};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__14 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__14_value;
static const lean_ctor_object l_Lake_instReprBuildKey_repr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lake_instReprBuildKey_repr___closed__14_value)}};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__15 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__15_value;
static const lean_ctor_object l_Lake_instReprBuildKey_repr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lake_instReprBuildKey_repr___closed__15_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lake_instReprBuildKey_repr___closed__16 = (const lean_object*)&l_Lake_instReprBuildKey_repr___closed__16_value;
LEAN_EXPORT lean_object* l_Lake_instReprBuildKey_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instReprBuildKey_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instReprBuildKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instReprBuildKey_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instReprBuildKey___closed__0 = (const lean_object*)&l_Lake_instReprBuildKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instReprBuildKey = (const lean_object*)&l_Lake_instReprBuildKey___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_instDecidableEqBuildKey_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqBuildKey_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_instDecidableEqBuildKey(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instDecidableEqBuildKey___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lake_instHashableBuildKey_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instHashableBuildKey_hash___boxed(lean_object*);
static const lean_closure_object l_Lake_instHashableBuildKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instHashableBuildKey_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instHashableBuildKey___closed__0 = (const lean_object*)&l_Lake_instHashableBuildKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instHashableBuildKey = (const lean_object*)&l_Lake_instHashableBuildKey___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_PartialBuildKey_mk(lean_object*);
LEAN_EXPORT lean_object* l_Lake_PartialBuildKey_mk___boxed(lean_object*);
static const lean_closure_object l_Lake_PartialBuildKey_instCoeBuildKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_PartialBuildKey_mk___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_PartialBuildKey_instCoeBuildKey___closed__0 = (const lean_object*)&l_Lake_PartialBuildKey_instCoeBuildKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_PartialBuildKey_instCoeBuildKey = (const lean_object*)&l_Lake_PartialBuildKey_instCoeBuildKey___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_instRepr___aux__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_instRepr___aux__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_PartialBuildKey_instRepr___private__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Key_0__Lake_PartialBuildKey_instRepr___aux__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_PartialBuildKey_instRepr___private__1___closed__0 = (const lean_object*)&l_Lake_PartialBuildKey_instRepr___private__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_PartialBuildKey_instRepr___private__1 = (const lean_object*)&l_Lake_PartialBuildKey_instRepr___private__1___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_PartialBuildKey_instRepr = (const lean_object*)&l_Lake_PartialBuildKey_instRepr___private__1___closed__0_value;
static const lean_ctor_object l_Lake_PartialBuildKey_instInhabited___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lake_PartialBuildKey_instInhabited___closed__0 = (const lean_object*)&l_Lake_PartialBuildKey_instInhabited___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_PartialBuildKey_instInhabited = (const lean_object*)&l_Lake_PartialBuildKey_instInhabited___closed__0_value;
static const lean_string_object l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "+"};
static const lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__0 = (const lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__0_value;
static const lean_string_object l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 83, .m_capacity = 83, .m_length = 82, .m_data = "ill-formed target: default package targets are not supported in partial build keys"};
static const lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__1 = (const lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__1_value;
static const lean_ctor_object l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__1_value)}};
static const lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__2 = (const lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__2_value;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "ill-formed target: too many '/'"};
static const lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__0 = (const lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__0_value;
static const lean_ctor_object l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__0_value)}};
static const lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__1 = (const lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__1_value;
static const lean_array_object l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__2 = (const lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__2_value;
static const lean_string_object l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "ill-formed target: expected module name after '+'"};
static const lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__3 = (const lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__3_value;
static const lean_ctor_object l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__3_value)}};
static const lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__4 = (const lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__4_value;
static const lean_string_object l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "@"};
static const lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__5 = (const lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__5_value;
static const lean_ctor_object l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_PartialBuildKey_instInhabited___closed__0_value)}};
static const lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__6 = (const lean_object*)&l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___boxed(lean_object*);
static const lean_string_object l_panic___at___00Lake_PartialBuildKey_parse_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_panic___at___00Lake_PartialBuildKey_parse_spec__2___closed__0 = (const lean_object*)&l_panic___at___00Lake_PartialBuildKey_parse_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lake_PartialBuildKey_parse_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lake_PartialBuildKey_parse_spec__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_PartialBuildKey_parse_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_PartialBuildKey_parse_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "ill-formed target: empty facet"};
static const lean_object* l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3___closed__0 = (const lean_object*)&l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3___closed__0_value;
static const lean_ctor_object l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3___closed__0_value)}};
static const lean_object* l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3___closed__1 = (const lean_object*)&l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lake_PartialBuildKey_parse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_PartialBuildKey_parse___closed__0 = (const lean_object*)&l_Lake_PartialBuildKey_parse___closed__0_value;
static const lean_string_object l_Lake_PartialBuildKey_parse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lake.Build.Key"};
static const lean_object* l_Lake_PartialBuildKey_parse___closed__1 = (const lean_object*)&l_Lake_PartialBuildKey_parse___closed__1_value;
static const lean_string_object l_Lake_PartialBuildKey_parse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lake.PartialBuildKey.parse"};
static const lean_object* l_Lake_PartialBuildKey_parse___closed__2 = (const lean_object*)&l_Lake_PartialBuildKey_parse___closed__2_value;
static const lean_string_object l_Lake_PartialBuildKey_parse___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lake_PartialBuildKey_parse___closed__3 = (const lean_object*)&l_Lake_PartialBuildKey_parse___closed__3_value;
static lean_once_cell_t l_Lake_PartialBuildKey_parse___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_PartialBuildKey_parse___closed__4;
static const lean_string_object l_Lake_PartialBuildKey_parse___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "ill-formed target: empty string"};
static const lean_object* l_Lake_PartialBuildKey_parse___closed__5 = (const lean_object*)&l_Lake_PartialBuildKey_parse___closed__5_value;
static const lean_ctor_object l_Lake_PartialBuildKey_parse___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_PartialBuildKey_parse___closed__5_value)}};
static const lean_object* l_Lake_PartialBuildKey_parse___closed__6 = (const lean_object*)&l_Lake_PartialBuildKey_parse___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lake_PartialBuildKey_parse(lean_object*);
LEAN_EXPORT lean_object* l_Lake_PartialBuildKey_parse___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_PartialBuildKey_parse_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_PartialBuildKey_parse_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_toString_getPkgName(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_toString_getPkgName___boxed(lean_object*);
static const lean_string_object l_Lake_PartialBuildKey_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "/+"};
static const lean_object* l_Lake_PartialBuildKey_toString___closed__0 = (const lean_object*)&l_Lake_PartialBuildKey_toString___closed__0_value;
static const lean_string_object l_Lake_PartialBuildKey_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l_Lake_PartialBuildKey_toString___closed__1 = (const lean_object*)&l_Lake_PartialBuildKey_toString___closed__1_value;
static const lean_string_object l_Lake_PartialBuildKey_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lake_PartialBuildKey_toString___closed__2 = (const lean_object*)&l_Lake_PartialBuildKey_toString___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_PartialBuildKey_toString(lean_object*);
static const lean_closure_object l_Lake_PartialBuildKey_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_PartialBuildKey_toString, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_PartialBuildKey_instToString___closed__0 = (const lean_object*)&l_Lake_PartialBuildKey_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_PartialBuildKey_instToString = (const lean_object*)&l_Lake_PartialBuildKey_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_BuildKey_moduleFacet(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_packageFacet(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_packageModuleFacet(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_targetFacet(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_customTarget(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_toString(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_toSimpleString(lean_object*);
static const lean_closure_object l_Lake_BuildKey_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_BuildKey_toString, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_BuildKey_instToString___closed__0 = (const lean_object*)&l_Lake_BuildKey_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_BuildKey_instToString = (const lean_object*)&l_Lake_BuildKey_instToString___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_BuildKey_quickCmp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_quickCmp___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildKey_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lake_BuildKey_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_ptr_tag(v_t_5_))
{
case 2:
{
lean_object* v_package_7_; lean_object* v_module_8_; lean_object* v___x_9_; 
v_package_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_package_7_);
v_module_8_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_module_8_);
lean_dec_ref_known(v_t_5_, 2);
v___x_9_ = lean_apply_2(v_k_6_, v_package_7_, v_module_8_);
return v___x_9_;
}
case 3:
{
lean_object* v_package_10_; lean_object* v_target_11_; lean_object* v___x_12_; 
v_package_10_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_package_10_);
v_target_11_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_target_11_);
lean_dec_ref_known(v_t_5_, 2);
v___x_12_ = lean_apply_2(v_k_6_, v_package_10_, v_target_11_);
return v___x_12_;
}
case 4:
{
lean_object* v_target_13_; lean_object* v_facet_14_; lean_object* v___x_15_; 
v_target_13_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_target_13_);
v_facet_14_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_facet_14_);
lean_dec_ref_known(v_t_5_, 2);
v___x_15_ = lean_apply_2(v_k_6_, v_target_13_, v_facet_14_);
return v___x_15_;
}
default: 
{
lean_object* v_module_16_; lean_object* v___x_17_; 
v_module_16_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_module_16_);
lean_dec_ref(v_t_5_);
v___x_17_ = lean_apply_1(v_k_6_, v_module_16_);
return v___x_17_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_ctorElim(lean_object* v_motive_18_, lean_object* v_ctorIdx_19_, lean_object* v_t_20_, lean_object* v_h_21_, lean_object* v_k_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Lake_BuildKey_ctorElim___redArg(v_t_20_, v_k_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_ctorElim___boxed(lean_object* v_motive_24_, lean_object* v_ctorIdx_25_, lean_object* v_t_26_, lean_object* v_h_27_, lean_object* v_k_28_){
_start:
{
lean_object* v_res_29_; 
v_res_29_ = l_Lake_BuildKey_ctorElim(v_motive_24_, v_ctorIdx_25_, v_t_26_, v_h_27_, v_k_28_);
lean_dec(v_ctorIdx_25_);
return v_res_29_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_module_elim___redArg(lean_object* v_t_30_, lean_object* v_module_31_){
_start:
{
lean_object* v___x_32_; 
v___x_32_ = l_Lake_BuildKey_ctorElim___redArg(v_t_30_, v_module_31_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_module_elim(lean_object* v_motive_33_, lean_object* v_t_34_, lean_object* v_h_35_, lean_object* v_module_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Lake_BuildKey_ctorElim___redArg(v_t_34_, v_module_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_package_elim___redArg(lean_object* v_t_38_, lean_object* v_package_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = l_Lake_BuildKey_ctorElim___redArg(v_t_38_, v_package_39_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_package_elim(lean_object* v_motive_41_, lean_object* v_t_42_, lean_object* v_h_43_, lean_object* v_package_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l_Lake_BuildKey_ctorElim___redArg(v_t_42_, v_package_44_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_packageModule_elim___redArg(lean_object* v_t_46_, lean_object* v_packageModule_47_){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = l_Lake_BuildKey_ctorElim___redArg(v_t_46_, v_packageModule_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_packageModule_elim(lean_object* v_motive_49_, lean_object* v_t_50_, lean_object* v_h_51_, lean_object* v_packageModule_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l_Lake_BuildKey_ctorElim___redArg(v_t_50_, v_packageModule_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_packageTarget_elim___redArg(lean_object* v_t_54_, lean_object* v_packageTarget_55_){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_Lake_BuildKey_ctorElim___redArg(v_t_54_, v_packageTarget_55_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_packageTarget_elim(lean_object* v_motive_57_, lean_object* v_t_58_, lean_object* v_h_59_, lean_object* v_packageTarget_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = l_Lake_BuildKey_ctorElim___redArg(v_t_58_, v_packageTarget_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_facet_elim___redArg(lean_object* v_t_62_, lean_object* v_facet_63_){
_start:
{
lean_object* v___x_64_; 
v___x_64_ = l_Lake_BuildKey_ctorElim___redArg(v_t_62_, v_facet_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_facet_elim(lean_object* v_motive_65_, lean_object* v_t_66_, lean_object* v_h_67_, lean_object* v_facet_68_){
_start:
{
lean_object* v___x_69_; 
v___x_69_ = l_Lake_BuildKey_ctorElim___redArg(v_t_66_, v_facet_68_);
return v___x_69_;
}
}
static lean_object* _init_l_Lake_instReprBuildKey_repr___closed__3(void){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_80_ = lean_unsigned_to_nat(2u);
v___x_81_ = lean_nat_to_int(v___x_80_);
return v___x_81_;
}
}
static lean_object* _init_l_Lake_instReprBuildKey_repr___closed__4(void){
_start:
{
lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_82_ = lean_unsigned_to_nat(1u);
v___x_83_ = lean_nat_to_int(v___x_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lake_instReprBuildKey_repr(lean_object* v_x_108_, lean_object* v_prec_109_){
_start:
{
switch(lean_ptr_tag(v_x_108_))
{
case 0:
{
lean_object* v_module_110_; lean_object* v___y_112_; lean_object* v___x_121_; uint8_t v___x_122_; 
v_module_110_ = lean_ctor_get(v_x_108_, 0);
lean_inc(v_module_110_);
lean_dec_ref_known(v_x_108_, 1);
v___x_121_ = lean_unsigned_to_nat(1024u);
v___x_122_ = lean_nat_dec_le(v___x_121_, v_prec_109_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; 
v___x_123_ = lean_obj_once(&l_Lake_instReprBuildKey_repr___closed__3, &l_Lake_instReprBuildKey_repr___closed__3_once, _init_l_Lake_instReprBuildKey_repr___closed__3);
v___y_112_ = v___x_123_;
goto v___jp_111_;
}
else
{
lean_object* v___x_124_; 
v___x_124_ = lean_obj_once(&l_Lake_instReprBuildKey_repr___closed__4, &l_Lake_instReprBuildKey_repr___closed__4_once, _init_l_Lake_instReprBuildKey_repr___closed__4);
v___y_112_ = v___x_124_;
goto v___jp_111_;
}
v___jp_111_:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_113_ = ((lean_object*)(l_Lake_instReprBuildKey_repr___closed__2));
v___x_114_ = lean_unsigned_to_nat(1024u);
v___x_115_ = l_Lean_Name_reprPrec(v_module_110_, v___x_114_);
v___x_116_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_116_, 0, v___x_113_);
lean_ctor_set(v___x_116_, 1, v___x_115_);
lean_inc(v___y_112_);
v___x_117_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_117_, 0, v___y_112_);
lean_ctor_set(v___x_117_, 1, v___x_116_);
v___x_118_ = 0;
v___x_119_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_119_, 0, v___x_117_);
lean_ctor_set_uint8(v___x_119_, sizeof(void*)*1, v___x_118_);
v___x_120_ = l_Repr_addAppParen(v___x_119_, v_prec_109_);
return v___x_120_;
}
}
case 1:
{
lean_object* v_package_125_; lean_object* v___y_127_; lean_object* v___x_136_; uint8_t v___x_137_; 
v_package_125_ = lean_ctor_get(v_x_108_, 0);
lean_inc(v_package_125_);
lean_dec_ref_known(v_x_108_, 1);
v___x_136_ = lean_unsigned_to_nat(1024u);
v___x_137_ = lean_nat_dec_le(v___x_136_, v_prec_109_);
if (v___x_137_ == 0)
{
lean_object* v___x_138_; 
v___x_138_ = lean_obj_once(&l_Lake_instReprBuildKey_repr___closed__3, &l_Lake_instReprBuildKey_repr___closed__3_once, _init_l_Lake_instReprBuildKey_repr___closed__3);
v___y_127_ = v___x_138_;
goto v___jp_126_;
}
else
{
lean_object* v___x_139_; 
v___x_139_ = lean_obj_once(&l_Lake_instReprBuildKey_repr___closed__4, &l_Lake_instReprBuildKey_repr___closed__4_once, _init_l_Lake_instReprBuildKey_repr___closed__4);
v___y_127_ = v___x_139_;
goto v___jp_126_;
}
v___jp_126_:
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; uint8_t v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_128_ = ((lean_object*)(l_Lake_instReprBuildKey_repr___closed__7));
v___x_129_ = lean_unsigned_to_nat(1024u);
v___x_130_ = l_Lean_Name_reprPrec(v_package_125_, v___x_129_);
v___x_131_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_131_, 0, v___x_128_);
lean_ctor_set(v___x_131_, 1, v___x_130_);
lean_inc(v___y_127_);
v___x_132_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_132_, 0, v___y_127_);
lean_ctor_set(v___x_132_, 1, v___x_131_);
v___x_133_ = 0;
v___x_134_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_134_, 0, v___x_132_);
lean_ctor_set_uint8(v___x_134_, sizeof(void*)*1, v___x_133_);
v___x_135_ = l_Repr_addAppParen(v___x_134_, v_prec_109_);
return v___x_135_;
}
}
case 2:
{
lean_object* v_package_140_; lean_object* v_module_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_165_; 
v_package_140_ = lean_ctor_get(v_x_108_, 0);
v_module_141_ = lean_ctor_get(v_x_108_, 1);
v_isSharedCheck_165_ = !lean_is_exclusive(v_x_108_);
if (v_isSharedCheck_165_ == 0)
{
v___x_143_ = v_x_108_;
v_isShared_144_ = v_isSharedCheck_165_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_module_141_);
lean_inc(v_package_140_);
lean_dec(v_x_108_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_165_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___y_146_; lean_object* v___x_161_; uint8_t v___x_162_; 
v___x_161_ = lean_unsigned_to_nat(1024u);
v___x_162_ = lean_nat_dec_le(v___x_161_, v_prec_109_);
if (v___x_162_ == 0)
{
lean_object* v___x_163_; 
v___x_163_ = lean_obj_once(&l_Lake_instReprBuildKey_repr___closed__3, &l_Lake_instReprBuildKey_repr___closed__3_once, _init_l_Lake_instReprBuildKey_repr___closed__3);
v___y_146_ = v___x_163_;
goto v___jp_145_;
}
else
{
lean_object* v___x_164_; 
v___x_164_ = lean_obj_once(&l_Lake_instReprBuildKey_repr___closed__4, &l_Lake_instReprBuildKey_repr___closed__4_once, _init_l_Lake_instReprBuildKey_repr___closed__4);
v___y_146_ = v___x_164_;
goto v___jp_145_;
}
v___jp_145_:
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_152_; 
v___x_147_ = lean_box(1);
v___x_148_ = ((lean_object*)(l_Lake_instReprBuildKey_repr___closed__10));
v___x_149_ = lean_unsigned_to_nat(1024u);
v___x_150_ = l_Lean_Name_reprPrec(v_package_140_, v___x_149_);
if (v_isShared_144_ == 0)
{
lean_ctor_set_tag(v___x_143_, 5);
lean_ctor_set(v___x_143_, 1, v___x_150_);
lean_ctor_set(v___x_143_, 0, v___x_148_);
v___x_152_ = v___x_143_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v___x_148_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v___x_150_);
v___x_152_ = v_reuseFailAlloc_160_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; uint8_t v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_153_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_153_, 0, v___x_152_);
lean_ctor_set(v___x_153_, 1, v___x_147_);
v___x_154_ = l_Lean_Name_reprPrec(v_module_141_, v___x_149_);
v___x_155_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_155_, 0, v___x_153_);
lean_ctor_set(v___x_155_, 1, v___x_154_);
lean_inc(v___y_146_);
v___x_156_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_156_, 0, v___y_146_);
lean_ctor_set(v___x_156_, 1, v___x_155_);
v___x_157_ = 0;
v___x_158_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_158_, 0, v___x_156_);
lean_ctor_set_uint8(v___x_158_, sizeof(void*)*1, v___x_157_);
v___x_159_ = l_Repr_addAppParen(v___x_158_, v_prec_109_);
return v___x_159_;
}
}
}
}
case 3:
{
lean_object* v_package_166_; lean_object* v_target_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_191_; 
v_package_166_ = lean_ctor_get(v_x_108_, 0);
v_target_167_ = lean_ctor_get(v_x_108_, 1);
v_isSharedCheck_191_ = !lean_is_exclusive(v_x_108_);
if (v_isSharedCheck_191_ == 0)
{
v___x_169_ = v_x_108_;
v_isShared_170_ = v_isSharedCheck_191_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_target_167_);
lean_inc(v_package_166_);
lean_dec(v_x_108_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_191_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v___y_172_; lean_object* v___x_187_; uint8_t v___x_188_; 
v___x_187_ = lean_unsigned_to_nat(1024u);
v___x_188_ = lean_nat_dec_le(v___x_187_, v_prec_109_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; 
v___x_189_ = lean_obj_once(&l_Lake_instReprBuildKey_repr___closed__3, &l_Lake_instReprBuildKey_repr___closed__3_once, _init_l_Lake_instReprBuildKey_repr___closed__3);
v___y_172_ = v___x_189_;
goto v___jp_171_;
}
else
{
lean_object* v___x_190_; 
v___x_190_ = lean_obj_once(&l_Lake_instReprBuildKey_repr___closed__4, &l_Lake_instReprBuildKey_repr___closed__4_once, _init_l_Lake_instReprBuildKey_repr___closed__4);
v___y_172_ = v___x_190_;
goto v___jp_171_;
}
v___jp_171_:
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_178_; 
v___x_173_ = lean_box(1);
v___x_174_ = ((lean_object*)(l_Lake_instReprBuildKey_repr___closed__13));
v___x_175_ = lean_unsigned_to_nat(1024u);
v___x_176_ = l_Lean_Name_reprPrec(v_package_166_, v___x_175_);
if (v_isShared_170_ == 0)
{
lean_ctor_set_tag(v___x_169_, 5);
lean_ctor_set(v___x_169_, 1, v___x_176_);
lean_ctor_set(v___x_169_, 0, v___x_174_);
v___x_178_ = v___x_169_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v___x_174_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v___x_176_);
v___x_178_ = v_reuseFailAlloc_186_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; uint8_t v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_179_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_179_, 0, v___x_178_);
lean_ctor_set(v___x_179_, 1, v___x_173_);
v___x_180_ = l_Lean_Name_reprPrec(v_target_167_, v___x_175_);
v___x_181_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_181_, 0, v___x_179_);
lean_ctor_set(v___x_181_, 1, v___x_180_);
lean_inc(v___y_172_);
v___x_182_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_182_, 0, v___y_172_);
lean_ctor_set(v___x_182_, 1, v___x_181_);
v___x_183_ = 0;
v___x_184_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_184_, 0, v___x_182_);
lean_ctor_set_uint8(v___x_184_, sizeof(void*)*1, v___x_183_);
v___x_185_ = l_Repr_addAppParen(v___x_184_, v_prec_109_);
return v___x_185_;
}
}
}
}
case 4:
{
lean_object* v_target_192_; lean_object* v_facet_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_216_; 
v_target_192_ = lean_ctor_get(v_x_108_, 0);
v_facet_193_ = lean_ctor_get(v_x_108_, 1);
v_isSharedCheck_216_ = !lean_is_exclusive(v_x_108_);
if (v_isSharedCheck_216_ == 0)
{
v___x_195_ = v_x_108_;
v_isShared_196_ = v_isSharedCheck_216_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_facet_193_);
lean_inc(v_target_192_);
lean_dec(v_x_108_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_216_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v___y_199_; uint8_t v___x_213_; 
v___x_197_ = lean_unsigned_to_nat(1024u);
v___x_213_ = lean_nat_dec_le(v___x_197_, v_prec_109_);
if (v___x_213_ == 0)
{
lean_object* v___x_214_; 
v___x_214_ = lean_obj_once(&l_Lake_instReprBuildKey_repr___closed__3, &l_Lake_instReprBuildKey_repr___closed__3_once, _init_l_Lake_instReprBuildKey_repr___closed__3);
v___y_199_ = v___x_214_;
goto v___jp_198_;
}
else
{
lean_object* v___x_215_; 
v___x_215_ = lean_obj_once(&l_Lake_instReprBuildKey_repr___closed__4, &l_Lake_instReprBuildKey_repr___closed__4_once, _init_l_Lake_instReprBuildKey_repr___closed__4);
v___y_199_ = v___x_215_;
goto v___jp_198_;
}
v___jp_198_:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_204_; 
v___x_200_ = lean_box(1);
v___x_201_ = ((lean_object*)(l_Lake_instReprBuildKey_repr___closed__16));
v___x_202_ = l_Lake_instReprBuildKey_repr(v_target_192_, v___x_197_);
if (v_isShared_196_ == 0)
{
lean_ctor_set_tag(v___x_195_, 5);
lean_ctor_set(v___x_195_, 1, v___x_202_);
lean_ctor_set(v___x_195_, 0, v___x_201_);
v___x_204_ = v___x_195_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_212_, 1, v___x_202_);
v___x_204_ = v_reuseFailAlloc_212_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; uint8_t v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_205_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_204_);
lean_ctor_set(v___x_205_, 1, v___x_200_);
v___x_206_ = l_Lean_Name_reprPrec(v_facet_193_, v___x_197_);
v___x_207_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_207_, 0, v___x_205_);
lean_ctor_set(v___x_207_, 1, v___x_206_);
lean_inc(v___y_199_);
v___x_208_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_208_, 0, v___y_199_);
lean_ctor_set(v___x_208_, 1, v___x_207_);
v___x_209_ = 0;
v___x_210_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_210_, 0, v___x_208_);
lean_ctor_set_uint8(v___x_210_, sizeof(void*)*1, v___x_209_);
v___x_211_ = l_Repr_addAppParen(v___x_210_, v_prec_109_);
return v___x_211_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_instReprBuildKey_repr___boxed(lean_object* v_x_217_, lean_object* v_prec_218_){
_start:
{
lean_object* v_res_219_; 
v_res_219_ = l_Lake_instReprBuildKey_repr(v_x_217_, v_prec_218_);
lean_dec(v_prec_218_);
return v_res_219_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqBuildKey_decEq(lean_object* v_x_222_, lean_object* v_x_223_){
_start:
{
switch(lean_ptr_tag(v_x_222_))
{
case 0:
{
if (lean_ptr_tag(v_x_223_) == 0)
{
lean_object* v_module_224_; lean_object* v_module_225_; uint8_t v___x_226_; 
v_module_224_ = lean_ctor_get(v_x_222_, 0);
v_module_225_ = lean_ctor_get(v_x_223_, 0);
v___x_226_ = lean_name_eq(v_module_224_, v_module_225_);
return v___x_226_;
}
else
{
uint8_t v___x_227_; 
v___x_227_ = 0;
return v___x_227_;
}
}
case 1:
{
if (lean_ptr_tag(v_x_223_) == 1)
{
lean_object* v_package_228_; lean_object* v_package_229_; uint8_t v___x_230_; 
v_package_228_ = lean_ctor_get(v_x_222_, 0);
v_package_229_ = lean_ctor_get(v_x_223_, 0);
v___x_230_ = lean_name_eq(v_package_228_, v_package_229_);
return v___x_230_;
}
else
{
uint8_t v___x_231_; 
v___x_231_ = 0;
return v___x_231_;
}
}
case 2:
{
if (lean_ptr_tag(v_x_223_) == 2)
{
lean_object* v_package_232_; lean_object* v_module_233_; lean_object* v_package_234_; lean_object* v_module_235_; uint8_t v___x_236_; 
v_package_232_ = lean_ctor_get(v_x_222_, 0);
v_module_233_ = lean_ctor_get(v_x_222_, 1);
v_package_234_ = lean_ctor_get(v_x_223_, 0);
v_module_235_ = lean_ctor_get(v_x_223_, 1);
v___x_236_ = lean_name_eq(v_package_232_, v_package_234_);
if (v___x_236_ == 0)
{
return v___x_236_;
}
else
{
uint8_t v___x_237_; 
v___x_237_ = lean_name_eq(v_module_233_, v_module_235_);
return v___x_237_;
}
}
else
{
uint8_t v___x_238_; 
v___x_238_ = 0;
return v___x_238_;
}
}
case 3:
{
if (lean_ptr_tag(v_x_223_) == 3)
{
lean_object* v_package_239_; lean_object* v_target_240_; lean_object* v_package_241_; lean_object* v_target_242_; uint8_t v___x_243_; 
v_package_239_ = lean_ctor_get(v_x_222_, 0);
v_target_240_ = lean_ctor_get(v_x_222_, 1);
v_package_241_ = lean_ctor_get(v_x_223_, 0);
v_target_242_ = lean_ctor_get(v_x_223_, 1);
v___x_243_ = lean_name_eq(v_package_239_, v_package_241_);
if (v___x_243_ == 0)
{
return v___x_243_;
}
else
{
uint8_t v___x_244_; 
v___x_244_ = lean_name_eq(v_target_240_, v_target_242_);
return v___x_244_;
}
}
else
{
uint8_t v___x_245_; 
v___x_245_ = 0;
return v___x_245_;
}
}
case 4:
{
if (lean_ptr_tag(v_x_223_) == 4)
{
lean_object* v_target_246_; lean_object* v_facet_247_; lean_object* v_target_248_; lean_object* v_facet_249_; uint8_t v_inst_250_; 
v_target_246_ = lean_ctor_get(v_x_222_, 0);
v_facet_247_ = lean_ctor_get(v_x_222_, 1);
v_target_248_ = lean_ctor_get(v_x_223_, 0);
v_facet_249_ = lean_ctor_get(v_x_223_, 1);
v_inst_250_ = l_Lake_instDecidableEqBuildKey_decEq(v_target_246_, v_target_248_);
if (v_inst_250_ == 0)
{
return v_inst_250_;
}
else
{
uint8_t v___x_251_; 
v___x_251_ = lean_name_eq(v_facet_247_, v_facet_249_);
return v___x_251_;
}
}
else
{
uint8_t v___x_252_; 
v___x_252_ = 0;
return v___x_252_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqBuildKey_decEq___boxed(lean_object* v_x_253_, lean_object* v_x_254_){
_start:
{
uint8_t v_res_255_; lean_object* v_r_256_; 
v_res_255_ = l_Lake_instDecidableEqBuildKey_decEq(v_x_253_, v_x_254_);
lean_dec_ref(v_x_254_);
lean_dec_ref(v_x_253_);
v_r_256_ = lean_box(v_res_255_);
return v_r_256_;
}
}
LEAN_EXPORT uint8_t l_Lake_instDecidableEqBuildKey(lean_object* v_x_257_, lean_object* v_x_258_){
_start:
{
uint8_t v___x_259_; 
v___x_259_ = l_Lake_instDecidableEqBuildKey_decEq(v_x_257_, v_x_258_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l_Lake_instDecidableEqBuildKey___boxed(lean_object* v_x_260_, lean_object* v_x_261_){
_start:
{
uint8_t v_res_262_; lean_object* v_r_263_; 
v_res_262_ = l_Lake_instDecidableEqBuildKey(v_x_260_, v_x_261_);
lean_dec_ref(v_x_261_);
lean_dec_ref(v_x_260_);
v_r_263_ = lean_box(v_res_262_);
return v_r_263_;
}
}
LEAN_EXPORT uint64_t l_Lake_instHashableBuildKey_hash(lean_object* v_t_264_){
_start:
{
switch(lean_ptr_tag(v_t_264_))
{
case 0:
{
lean_object* v_module_265_; uint64_t v___x_266_; 
v_module_265_ = lean_ctor_get(v_t_264_, 0);
v___x_266_ = 0ULL;
if (lean_obj_tag(v_module_265_) == 0)
{
uint64_t v___x_267_; 
v___x_267_ = 8934034000889494153ULL;
return v___x_267_;
}
else
{
uint64_t v_hash_268_; uint64_t v___x_269_; 
v_hash_268_ = lean_ctor_get_uint64(v_module_265_, sizeof(void*)*2);
v___x_269_ = lean_uint64_mix_hash(v___x_266_, v_hash_268_);
return v___x_269_;
}
}
case 1:
{
lean_object* v_package_270_; uint64_t v___x_271_; 
v_package_270_ = lean_ctor_get(v_t_264_, 0);
v___x_271_ = 1ULL;
if (lean_obj_tag(v_package_270_) == 0)
{
uint64_t v___x_272_; 
v___x_272_ = 13067028307566252276ULL;
return v___x_272_;
}
else
{
uint64_t v_hash_273_; uint64_t v___x_274_; 
v_hash_273_ = lean_ctor_get_uint64(v_package_270_, sizeof(void*)*2);
v___x_274_ = lean_uint64_mix_hash(v___x_271_, v_hash_273_);
return v___x_274_;
}
}
case 2:
{
lean_object* v_package_275_; lean_object* v_module_276_; uint64_t v___x_277_; uint64_t v___y_279_; 
v_package_275_ = lean_ctor_get(v_t_264_, 0);
v_module_276_ = lean_ctor_get(v_t_264_, 1);
v___x_277_ = 2ULL;
if (lean_obj_tag(v_package_275_) == 0)
{
uint64_t v___x_285_; 
v___x_285_ = 1723ULL;
v___y_279_ = v___x_285_;
goto v___jp_278_;
}
else
{
uint64_t v_hash_286_; 
v_hash_286_ = lean_ctor_get_uint64(v_package_275_, sizeof(void*)*2);
v___y_279_ = v_hash_286_;
goto v___jp_278_;
}
v___jp_278_:
{
uint64_t v___x_280_; 
v___x_280_ = lean_uint64_mix_hash(v___x_277_, v___y_279_);
if (lean_obj_tag(v_module_276_) == 0)
{
uint64_t v___x_281_; uint64_t v___x_282_; 
v___x_281_ = 1723ULL;
v___x_282_ = lean_uint64_mix_hash(v___x_280_, v___x_281_);
return v___x_282_;
}
else
{
uint64_t v_hash_283_; uint64_t v___x_284_; 
v_hash_283_ = lean_ctor_get_uint64(v_module_276_, sizeof(void*)*2);
v___x_284_ = lean_uint64_mix_hash(v___x_280_, v_hash_283_);
return v___x_284_;
}
}
}
case 3:
{
lean_object* v_package_287_; lean_object* v_target_288_; uint64_t v___x_289_; uint64_t v___y_291_; 
v_package_287_ = lean_ctor_get(v_t_264_, 0);
v_target_288_ = lean_ctor_get(v_t_264_, 1);
v___x_289_ = 3ULL;
if (lean_obj_tag(v_package_287_) == 0)
{
uint64_t v___x_297_; 
v___x_297_ = 1723ULL;
v___y_291_ = v___x_297_;
goto v___jp_290_;
}
else
{
uint64_t v_hash_298_; 
v_hash_298_ = lean_ctor_get_uint64(v_package_287_, sizeof(void*)*2);
v___y_291_ = v_hash_298_;
goto v___jp_290_;
}
v___jp_290_:
{
uint64_t v___x_292_; 
v___x_292_ = lean_uint64_mix_hash(v___x_289_, v___y_291_);
if (lean_obj_tag(v_target_288_) == 0)
{
uint64_t v___x_293_; uint64_t v___x_294_; 
v___x_293_ = 1723ULL;
v___x_294_ = lean_uint64_mix_hash(v___x_292_, v___x_293_);
return v___x_294_;
}
else
{
uint64_t v_hash_295_; uint64_t v___x_296_; 
v_hash_295_ = lean_ctor_get_uint64(v_target_288_, sizeof(void*)*2);
v___x_296_ = lean_uint64_mix_hash(v___x_292_, v_hash_295_);
return v___x_296_;
}
}
}
case 4:
{
lean_object* v_target_299_; lean_object* v_facet_300_; uint64_t v___x_301_; uint64_t v___x_302_; uint64_t v___x_303_; 
v_target_299_ = lean_ctor_get(v_t_264_, 0);
v_facet_300_ = lean_ctor_get(v_t_264_, 1);
v___x_301_ = 4ULL;
v___x_302_ = l_Lake_instHashableBuildKey_hash(v_target_299_);
v___x_303_ = lean_uint64_mix_hash(v___x_301_, v___x_302_);
if (lean_obj_tag(v_facet_300_) == 0)
{
uint64_t v___x_304_; uint64_t v___x_305_; 
v___x_304_ = 1723ULL;
v___x_305_ = lean_uint64_mix_hash(v___x_303_, v___x_304_);
return v___x_305_;
}
else
{
uint64_t v_hash_306_; uint64_t v___x_307_; 
v_hash_306_ = lean_ctor_get_uint64(v_facet_300_, sizeof(void*)*2);
v___x_307_ = lean_uint64_mix_hash(v___x_303_, v_hash_306_);
return v___x_307_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_instHashableBuildKey_hash___boxed(lean_object* v_t_308_){
_start:
{
uint64_t v_res_309_; lean_object* v_r_310_; 
v_res_309_ = l_Lake_instHashableBuildKey_hash(v_t_308_);
lean_dec_ref(v_t_308_);
v_r_310_ = lean_box_uint64(v_res_309_);
return v_r_310_;
}
}
LEAN_EXPORT lean_object* l_Lake_PartialBuildKey_mk(lean_object* v_key_313_){
_start:
{
lean_inc_ref(v_key_313_);
return v_key_313_;
}
}
LEAN_EXPORT lean_object* l_Lake_PartialBuildKey_mk___boxed(lean_object* v_key_314_){
_start:
{
lean_object* v_res_315_; 
v_res_315_ = l_Lake_PartialBuildKey_mk(v_key_314_);
lean_dec_ref(v_key_314_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_instRepr___aux__1(lean_object* v_x_318_, lean_object* v_prec_319_){
_start:
{
lean_object* v___x_320_; 
v___x_320_ = l_Lake_instReprBuildKey_repr(v_x_318_, v_prec_319_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_instRepr___aux__1___boxed(lean_object* v_x_321_, lean_object* v_prec_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l___private_Lake_Build_Key_0__Lake_PartialBuildKey_instRepr___aux__1(v_x_321_, v_prec_322_);
lean_dec(v_prec_322_);
return v_res_323_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget(lean_object* v_pkg_334_, lean_object* v_target_335_){
_start:
{
lean_object* v_str_336_; lean_object* v_startInclusive_337_; lean_object* v_endExclusive_338_; lean_object* v___x_344_; lean_object* v___x_345_; uint8_t v___x_346_; 
v_str_336_ = lean_ctor_get(v_target_335_, 0);
v_startInclusive_337_ = lean_ctor_get(v_target_335_, 1);
v_endExclusive_338_ = lean_ctor_get(v_target_335_, 2);
v___x_344_ = lean_nat_sub(v_endExclusive_338_, v_startInclusive_337_);
v___x_345_ = lean_unsigned_to_nat(0u);
v___x_346_ = lean_nat_dec_eq(v___x_344_, v___x_345_);
if (v___x_346_ == 0)
{
lean_object* v___x_347_; uint8_t v___x_348_; 
v___x_347_ = lean_unsigned_to_nat(1u);
v___x_348_ = lean_nat_dec_le(v___x_347_, v___x_344_);
lean_dec(v___x_344_);
if (v___x_348_ == 0)
{
goto v___jp_339_;
}
else
{
lean_object* v___x_349_; uint8_t v___x_350_; 
v___x_349_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__0));
v___x_350_ = lean_string_memcmp(v_str_336_, v___x_349_, v_startInclusive_337_, v___x_345_, v___x_347_);
if (v___x_350_ == 0)
{
goto v___jp_339_;
}
else
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v_target_354_; lean_object* v___x_355_; uint8_t v_tag_356_; 
v___x_351_ = l_String_Slice_Pos_nextn(v_target_335_, v___x_345_, v___x_347_);
v___x_352_ = lean_nat_add(v_startInclusive_337_, v___x_351_);
lean_dec(v___x_351_);
v___x_353_ = lean_string_utf8_extract_fast(v_str_336_, v___x_352_, v_endExclusive_338_);
lean_dec(v___x_352_);
v_target_354_ = l_Lake_stringToLegalOrSimpleName(v___x_353_);
v___x_355_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_355_, 0, v_pkg_334_);
lean_ctor_set(v___x_355_, 1, v_target_354_);
v_tag_356_ = 1;
struct lean_results_1 _res = {v___x_355_, v_tag_356_};
return _res;
}
}
}
else
{
lean_object* v___x_357_; 
lean_dec(v___x_344_);
lean_dec(v_pkg_334_);
v___x_357_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__2));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_357_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_357_);
lean_dec_ref(v___x_357_);
return _res;
}
v___jp_339_:
{
lean_object* v___x_340_; lean_object* v_target_341_; lean_object* v___x_342_; uint8_t v_tag_343_; 
v___x_340_ = lean_string_utf8_extract_fast(v_str_336_, v_startInclusive_337_, v_endExclusive_338_);
v_target_341_ = l_Lake_stringToLegalOrSimpleName(v___x_340_);
v___x_342_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_342_, 0, v_pkg_334_);
lean_ctor_set(v___x_342_, 1, v_target_341_);
v_tag_343_ = 1;
struct lean_results_1 _res = {v___x_342_, v_tag_343_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___boxed(lean_object* v_pkg_358_, lean_object* v_target_359_){
_start:
{
lean_object* v_res_360_; 
{
struct lean_results_1 _res = l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget(v_pkg_358_, v_target_359_);
v_res_360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_360_, 0, _res.v0);
}
lean_dec_ref(v_target_359_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___redArg(){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___redArg___closed__0));
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___redArg___boxed(lean_object* v___dummy_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___redArg();
return v_res_366_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___closed__0(void){
_start:
{
lean_object* v___x_367_; 
v___x_367_ = l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___redArg();
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0(lean_object* v_s_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___closed__0);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___boxed(lean_object* v_s_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0(v_s_370_);
lean_dec_ref(v_s_370_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__1___redArg(lean_object* v_s_372_, lean_object* v___x_373_, lean_object* v___x_374_, lean_object* v_a_375_, lean_object* v_b_376_){
_start:
{
lean_object* v_it_378_; lean_object* v_startInclusive_379_; lean_object* v_endExclusive_380_; 
if (!lean_is_scalar(v_a_375_))
{
lean_object* v_currPos_384_; lean_object* v_searcher_385_; lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_408_; 
v_currPos_384_ = lean_ctor_get(v_a_375_, 0);
v_searcher_385_ = lean_ctor_get(v_a_375_, 1);
v_isSharedCheck_408_ = !lean_is_exclusive(v_a_375_);
if (v_isSharedCheck_408_ == 0)
{
v___x_387_ = v_a_375_;
v_isShared_388_ = v_isSharedCheck_408_;
goto v_resetjp_386_;
}
else
{
lean_inc(v_searcher_385_);
lean_inc(v_currPos_384_);
lean_dec(v_a_375_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_408_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
uint8_t v_decide_389_; 
v_decide_389_ = lean_nat_dec_eq(v_searcher_385_, v___x_374_);
if (v_decide_389_ == 0)
{
uint32_t v___x_390_; uint32_t v___x_391_; uint8_t v___x_392_; 
v___x_390_ = 47;
v___x_391_ = lean_string_utf8_get_fast(v_s_372_, v_searcher_385_);
v___x_392_ = lean_uint32_dec_eq(v___x_391_, v___x_390_);
if (v___x_392_ == 0)
{
lean_object* v___x_393_; lean_object* v___x_395_; 
v___x_393_ = lean_string_utf8_next_fast(v_s_372_, v_searcher_385_);
lean_dec(v_searcher_385_);
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 1, v___x_393_);
v___x_395_ = v___x_387_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_currPos_384_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v___x_393_);
v___x_395_ = v_reuseFailAlloc_397_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
v_a_375_ = v___x_395_;
goto _start;
}
}
else
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v_slice_401_; lean_object* v_nextIt_403_; 
v___x_398_ = lean_string_utf8_next_fast(v_s_372_, v_searcher_385_);
v___x_399_ = lean_nat_sub(v___x_398_, v_searcher_385_);
v___x_400_ = lean_nat_add(v_searcher_385_, v___x_399_);
lean_dec(v___x_399_);
v_slice_401_ = l_String_Slice_subslice_x21(v___x_373_, v_currPos_384_, v_searcher_385_);
lean_inc(v___x_400_);
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 1, v___x_400_);
lean_ctor_set(v___x_387_, 0, v___x_400_);
v_nextIt_403_ = v___x_387_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v___x_400_);
lean_ctor_set(v_reuseFailAlloc_406_, 1, v___x_400_);
v_nextIt_403_ = v_reuseFailAlloc_406_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
lean_object* v_startInclusive_404_; lean_object* v_endExclusive_405_; 
v_startInclusive_404_ = lean_ctor_get(v_slice_401_, 0);
lean_inc(v_startInclusive_404_);
v_endExclusive_405_ = lean_ctor_get(v_slice_401_, 1);
lean_inc(v_endExclusive_405_);
lean_dec_ref(v_slice_401_);
v_it_378_ = v_nextIt_403_;
v_startInclusive_379_ = v_startInclusive_404_;
v_endExclusive_380_ = v_endExclusive_405_;
goto v___jp_377_;
}
}
}
else
{
lean_object* v___x_407_; 
lean_del_object(v___x_387_);
lean_dec(v_searcher_385_);
v___x_407_ = lean_box(1);
lean_inc(v___x_374_);
v_it_378_ = v___x_407_;
v_startInclusive_379_ = v_currPos_384_;
v_endExclusive_380_ = v___x_374_;
goto v___jp_377_;
}
}
}
else
{
lean_dec(v___x_374_);
lean_dec_ref(v_s_372_);
return v_b_376_;
}
v___jp_377_:
{
lean_object* v___x_381_; lean_object* v___x_382_; 
lean_inc_ref(v_s_372_);
v___x_381_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_381_, 0, v_s_372_);
lean_ctor_set(v___x_381_, 1, v_startInclusive_379_);
lean_ctor_set(v___x_381_, 2, v_endExclusive_380_);
v___x_382_ = lean_array_push(v_b_376_, v___x_381_);
v_a_375_ = v_it_378_;
v_b_376_ = v___x_382_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__1___redArg___boxed(lean_object* v_s_409_, lean_object* v___x_410_, lean_object* v___x_411_, lean_object* v_a_412_, lean_object* v_b_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__1___redArg(v_s_409_, v___x_410_, v___x_411_, v_a_412_, v_b_413_);
lean_dec_ref(v___x_410_);
return v_res_414_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget(lean_object* v_s_426_){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_429_ = lean_unsigned_to_nat(0u);
v___x_430_ = lean_string_utf8_byte_size(v_s_426_);
lean_inc_ref(v_s_426_);
v___x_431_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_431_, 0, v_s_426_);
lean_ctor_set(v___x_431_, 1, v___x_429_);
lean_ctor_set(v___x_431_, 2, v___x_430_);
v___x_432_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___closed__0);
v___x_433_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__2));
v___x_434_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__1___redArg(v_s_426_, v___x_431_, v___x_430_, v___x_432_, v___x_433_);
lean_dec_ref_known(v___x_431_, 3);
v___x_435_ = lean_array_to_list(v___x_434_);
if (lean_obj_tag(v___x_435_) == 1)
{
lean_object* v_head_436_; lean_object* v_tail_437_; 
v_head_436_ = lean_ctor_get(v___x_435_, 0);
lean_inc(v_head_436_);
v_tail_437_ = lean_ctor_get(v___x_435_, 1);
lean_inc(v_tail_437_);
lean_dec_ref_known(v___x_435_, 2);
if (!lean_is_scalar(v_tail_437_))
{
lean_object* v_head_476_; lean_object* v_tail_477_; lean_object* v_str_479_; lean_object* v_startInclusive_480_; lean_object* v_endExclusive_481_; 
v_head_476_ = lean_ctor_get(v_tail_437_, 0);
lean_inc(v_head_476_);
v_tail_477_ = lean_ctor_get(v_tail_437_, 1);
lean_inc(v_tail_477_);
lean_dec_ref_known(v_tail_437_, 2);
if (lean_obj_tag(v_tail_477_) == 0)
{
lean_object* v_str_491_; lean_object* v_startInclusive_492_; lean_object* v_endExclusive_493_; lean_object* v___x_494_; lean_object* v___x_495_; uint8_t v___x_496_; 
v_str_491_ = lean_ctor_get(v_head_436_, 0);
lean_inc_ref(v_str_491_);
v_startInclusive_492_ = lean_ctor_get(v_head_436_, 1);
lean_inc(v_startInclusive_492_);
v_endExclusive_493_ = lean_ctor_get(v_head_436_, 2);
lean_inc(v_endExclusive_493_);
v___x_494_ = lean_unsigned_to_nat(1u);
v___x_495_ = lean_nat_sub(v_endExclusive_493_, v_startInclusive_492_);
v___x_496_ = lean_nat_dec_le(v___x_494_, v___x_495_);
lean_dec(v___x_495_);
if (v___x_496_ == 0)
{
lean_dec(v_head_436_);
v_str_479_ = v_str_491_;
v_startInclusive_480_ = v_startInclusive_492_;
v_endExclusive_481_ = v_endExclusive_493_;
goto v___jp_478_;
}
else
{
lean_object* v___x_497_; uint8_t v___x_498_; 
v___x_497_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__5));
v___x_498_ = lean_string_memcmp(v_str_491_, v___x_497_, v_startInclusive_492_, v___x_429_, v___x_494_);
if (v___x_498_ == 0)
{
lean_dec(v_head_436_);
v_str_479_ = v_str_491_;
v_startInclusive_480_ = v_startInclusive_492_;
v_endExclusive_481_ = v_endExclusive_493_;
goto v___jp_478_;
}
else
{
lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_499_ = l_String_Slice_Pos_nextn(v_head_436_, v___x_429_, v___x_494_);
lean_dec(v_head_436_);
v___x_500_ = lean_nat_add(v_startInclusive_492_, v___x_499_);
lean_dec(v___x_499_);
lean_dec(v_startInclusive_492_);
v_str_479_ = v_str_491_;
v_startInclusive_480_ = v___x_500_;
v_endExclusive_481_ = v_endExclusive_493_;
goto v___jp_478_;
}
}
}
else
{
lean_dec(v_tail_477_);
lean_dec(v_head_476_);
lean_dec(v_head_436_);
goto v___jp_427_;
}
v___jp_478_:
{
lean_object* v___x_482_; uint8_t v___x_483_; 
v___x_482_ = lean_nat_sub(v_endExclusive_481_, v_startInclusive_480_);
v___x_483_ = lean_nat_dec_eq(v___x_482_, v___x_429_);
lean_dec(v___x_482_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___y_486_; uint8_t v___y_487_; 
v___x_484_ = lean_string_utf8_extract_fast(v_str_479_, v_startInclusive_480_, v_endExclusive_481_);
lean_dec(v_endExclusive_481_);
lean_dec(v_startInclusive_480_);
lean_dec_ref(v_str_479_);
v___x_485_ = l_Lake_stringToLegalOrSimpleName(v___x_484_);
{
struct lean_results_1 _res = l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget(v___x_485_, v_head_476_);
v___y_486_ = _res.v0;
v___y_487_ = _res.v1;
}
lean_dec(v_head_476_);
struct lean_results_1 _res = {v___y_486_, v___y_487_};
return _res;
}
else
{
lean_object* v___x_488_; lean_object* v___y_489_; uint8_t v___y_490_; 
lean_dec(v_endExclusive_481_);
lean_dec(v_startInclusive_480_);
lean_dec_ref(v_str_479_);
v___x_488_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget(v___x_488_, v_head_476_);
v___y_489_ = _res.v0;
v___y_490_ = _res.v1;
}
lean_dec(v_head_476_);
struct lean_results_1 _res = {v___y_489_, v___y_490_};
return _res;
}
}
}
else
{
lean_object* v_str_442_; lean_object* v_startInclusive_443_; lean_object* v_endExclusive_444_; lean_object* v___x_460_; uint8_t v___x_461_; 
v_str_442_ = lean_ctor_get(v_head_436_, 0);
v_startInclusive_443_ = lean_ctor_get(v_head_436_, 1);
v_endExclusive_444_ = lean_ctor_get(v_head_436_, 2);
v___x_460_ = lean_nat_sub(v_endExclusive_444_, v_startInclusive_443_);
v___x_461_ = lean_nat_dec_eq(v___x_460_, v___x_429_);
if (v___x_461_ == 0)
{
lean_object* v___x_462_; uint8_t v___x_463_; 
v___x_462_ = lean_unsigned_to_nat(1u);
v___x_463_ = lean_nat_dec_le(v___x_462_, v___x_460_);
lean_dec(v___x_460_);
if (v___x_463_ == 0)
{
goto v___jp_445_;
}
else
{
lean_object* v___x_464_; uint8_t v___x_465_; 
v___x_464_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__5));
v___x_465_ = lean_string_memcmp(v_str_442_, v___x_464_, v_startInclusive_443_, v___x_429_, v___x_462_);
if (v___x_465_ == 0)
{
goto v___jp_445_;
}
else
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; uint8_t v___x_469_; 
lean_inc(v_endExclusive_444_);
lean_inc(v_startInclusive_443_);
lean_inc_ref(v_str_442_);
v___x_466_ = l_String_Slice_Pos_nextn(v_head_436_, v___x_429_, v___x_462_);
lean_dec(v_head_436_);
v___x_467_ = lean_nat_add(v_startInclusive_443_, v___x_466_);
lean_dec(v___x_466_);
lean_dec(v_startInclusive_443_);
v___x_468_ = lean_nat_sub(v_endExclusive_444_, v___x_467_);
v___x_469_ = lean_nat_dec_eq(v___x_468_, v___x_429_);
lean_dec(v___x_468_);
if (v___x_469_ == 0)
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; uint8_t v_tag_473_; 
v___x_470_ = lean_string_utf8_extract_fast(v_str_442_, v___x_467_, v_endExclusive_444_);
lean_dec(v_endExclusive_444_);
lean_dec(v___x_467_);
lean_dec_ref(v_str_442_);
v___x_471_ = l_Lake_stringToLegalOrSimpleName(v___x_470_);
v___x_472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
v_tag_473_ = 1;
struct lean_results_1 _res = {v___x_472_, v_tag_473_};
return _res;
}
else
{
lean_object* v___x_474_; 
lean_dec(v___x_467_);
lean_dec(v_endExclusive_444_);
lean_dec_ref(v_str_442_);
v___x_474_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__6));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_474_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_474_);
lean_dec_ref(v___x_474_);
return _res;
}
}
}
}
else
{
lean_object* v___x_475_; 
lean_dec(v___x_460_);
lean_dec(v_head_436_);
v___x_475_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__6));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_475_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_475_);
lean_dec_ref(v___x_475_);
return _res;
}
v___jp_445_:
{
lean_object* v___x_446_; lean_object* v___x_447_; uint8_t v___x_448_; 
v___x_446_ = lean_unsigned_to_nat(1u);
v___x_447_ = lean_nat_sub(v_endExclusive_444_, v_startInclusive_443_);
v___x_448_ = lean_nat_dec_le(v___x_446_, v___x_447_);
lean_dec(v___x_447_);
if (v___x_448_ == 0)
{
goto v___jp_438_;
}
else
{
lean_object* v___x_449_; uint8_t v___x_450_; 
v___x_449_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__0));
v___x_450_ = lean_string_memcmp(v_str_442_, v___x_449_, v_startInclusive_443_, v___x_429_, v___x_446_);
if (v___x_450_ == 0)
{
goto v___jp_438_;
}
else
{
lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; uint8_t v___x_454_; 
lean_inc(v_endExclusive_444_);
lean_inc(v_startInclusive_443_);
lean_inc_ref(v_str_442_);
v___x_451_ = l_String_Slice_Pos_nextn(v_head_436_, v___x_429_, v___x_446_);
lean_dec(v_head_436_);
v___x_452_ = lean_nat_add(v_startInclusive_443_, v___x_451_);
lean_dec(v___x_451_);
lean_dec(v_startInclusive_443_);
v___x_453_ = lean_nat_sub(v_endExclusive_444_, v___x_452_);
v___x_454_ = lean_nat_dec_eq(v___x_453_, v___x_429_);
lean_dec(v___x_453_);
if (v___x_454_ == 0)
{
lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; uint8_t v_tag_458_; 
v___x_455_ = lean_string_utf8_extract_fast(v_str_442_, v___x_452_, v_endExclusive_444_);
lean_dec(v_endExclusive_444_);
lean_dec(v___x_452_);
lean_dec_ref(v_str_442_);
v___x_456_ = l_Lake_stringToLegalOrSimpleName(v___x_455_);
v___x_457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_457_, 0, v___x_456_);
v_tag_458_ = 1;
struct lean_results_1 _res = {v___x_457_, v_tag_458_};
return _res;
}
else
{
lean_object* v___x_459_; 
lean_dec(v___x_452_);
lean_dec(v_endExclusive_444_);
lean_dec_ref(v_str_442_);
v___x_459_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__4));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_459_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_459_);
lean_dec_ref(v___x_459_);
return _res;
}
}
}
}
}
v___jp_438_:
{
lean_object* v___x_439_; lean_object* v___y_440_; uint8_t v___y_441_; 
v___x_439_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget(v___x_439_, v_head_436_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
lean_dec(v_head_436_);
struct lean_results_1 _res = {v___y_440_, v___y_441_};
return _res;
}
}
else
{
lean_dec(v___x_435_);
goto v___jp_427_;
}
v___jp_427_:
{
lean_object* v___x_428_; 
v___x_428_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_428_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_428_);
lean_dec_ref(v___x_428_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___boxed(lean_object* v_s_501_){
_start:
{
lean_object* v_res_502_; 
{
struct lean_results_1 _res = l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget(v_s_501_);
v_res_502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_502_, 0, _res.v0);
}
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__1(lean_object* v_s_503_, lean_object* v___x_504_, lean_object* v___x_505_, lean_object* v_inst_506_, lean_object* v_R_507_, lean_object* v_a_508_, lean_object* v_b_509_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__1___redArg(v_s_503_, v___x_504_, v___x_505_, v_a_508_, v_b_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__1___boxed(lean_object* v_s_511_, lean_object* v___x_512_, lean_object* v___x_513_, lean_object* v_inst_514_, lean_object* v_R_515_, lean_object* v_a_516_, lean_object* v_b_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__1(v_s_511_, v___x_512_, v___x_513_, v_inst_514_, v_R_515_, v_a_516_, v_b_517_);
lean_dec_ref(v___x_512_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___redArg(){
_start:
{
lean_object* v___x_520_; 
v___x_520_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget_spec__0___redArg___closed__0));
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___redArg___boxed(lean_object* v___dummy_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___redArg();
return v_res_522_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___closed__0(void){
_start:
{
lean_object* v___x_523_; 
v___x_523_ = l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___redArg();
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0(lean_object* v_s_524_){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___closed__0);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___boxed(lean_object* v_s_526_){
_start:
{
lean_object* v_res_527_; 
v_res_527_ = l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0(v_s_526_);
lean_dec_ref(v_s_526_);
return v_res_527_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lake_PartialBuildKey_parse_spec__2(lean_object* v_msg_529_){
_start:
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; 
v___x_530_ = ((lean_object*)(l_panic___at___00Lake_PartialBuildKey_parse_spec__2___closed__0));
v___x_531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_531_, 0, v___x_530_);
v___x_532_ = lean_panic_fn_borrowed(v___x_531_, v_msg_529_);
lean_dec_ref_known(v___x_531_, 1);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_532_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_532_);
lean_dec_ref(v___x_532_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lake_PartialBuildKey_parse_spec__2___boxed(lean_object* v_msg_533_){
_start:
{
lean_object* v_res_534_; 
{
struct lean_results_1 _res = l_panic___at___00Lake_PartialBuildKey_parse_spec__2(v_msg_533_);
v_res_534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_534_, 0, _res.v0);
}
return v_res_534_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_PartialBuildKey_parse_spec__1___redArg(lean_object* v_s_535_, lean_object* v___x_536_, lean_object* v___x_537_, lean_object* v_a_538_, lean_object* v_b_539_){
_start:
{
lean_object* v_it_541_; lean_object* v_startInclusive_542_; lean_object* v_endExclusive_543_; 
if (!lean_is_scalar(v_a_538_))
{
lean_object* v_currPos_548_; lean_object* v_searcher_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_572_; 
v_currPos_548_ = lean_ctor_get(v_a_538_, 0);
v_searcher_549_ = lean_ctor_get(v_a_538_, 1);
v_isSharedCheck_572_ = !lean_is_exclusive(v_a_538_);
if (v_isSharedCheck_572_ == 0)
{
v___x_551_ = v_a_538_;
v_isShared_552_ = v_isSharedCheck_572_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_searcher_549_);
lean_inc(v_currPos_548_);
lean_dec(v_a_538_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_572_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
uint8_t v_decide_553_; 
v_decide_553_ = lean_nat_dec_eq(v_searcher_549_, v___x_537_);
if (v_decide_553_ == 0)
{
uint32_t v___x_554_; uint32_t v___x_555_; uint8_t v___x_556_; 
v___x_554_ = 58;
v___x_555_ = lean_string_utf8_get_fast(v_s_535_, v_searcher_549_);
v___x_556_ = lean_uint32_dec_eq(v___x_555_, v___x_554_);
if (v___x_556_ == 0)
{
lean_object* v___x_557_; lean_object* v___x_559_; 
v___x_557_ = lean_string_utf8_next_fast(v_s_535_, v_searcher_549_);
lean_dec(v_searcher_549_);
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 1, v___x_557_);
v___x_559_ = v___x_551_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v_currPos_548_);
lean_ctor_set(v_reuseFailAlloc_561_, 1, v___x_557_);
v___x_559_ = v_reuseFailAlloc_561_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
v_a_538_ = v___x_559_;
goto _start;
}
}
else
{
lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v_slice_565_; lean_object* v_nextIt_567_; 
v___x_562_ = lean_string_utf8_next_fast(v_s_535_, v_searcher_549_);
v___x_563_ = lean_nat_sub(v___x_562_, v_searcher_549_);
v___x_564_ = lean_nat_add(v_searcher_549_, v___x_563_);
lean_dec(v___x_563_);
v_slice_565_ = l_String_Slice_subslice_x21(v___x_536_, v_currPos_548_, v_searcher_549_);
lean_inc(v___x_564_);
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 1, v___x_564_);
lean_ctor_set(v___x_551_, 0, v___x_564_);
v_nextIt_567_ = v___x_551_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v___x_564_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v___x_564_);
v_nextIt_567_ = v_reuseFailAlloc_570_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
lean_object* v_startInclusive_568_; lean_object* v_endExclusive_569_; 
v_startInclusive_568_ = lean_ctor_get(v_slice_565_, 0);
lean_inc(v_startInclusive_568_);
v_endExclusive_569_ = lean_ctor_get(v_slice_565_, 1);
lean_inc(v_endExclusive_569_);
lean_dec_ref(v_slice_565_);
v_it_541_ = v_nextIt_567_;
v_startInclusive_542_ = v_startInclusive_568_;
v_endExclusive_543_ = v_endExclusive_569_;
goto v___jp_540_;
}
}
}
else
{
lean_object* v___x_571_; 
lean_del_object(v___x_551_);
lean_dec(v_searcher_549_);
v___x_571_ = lean_box(1);
lean_inc(v___x_537_);
v_it_541_ = v___x_571_;
v_startInclusive_542_ = v_currPos_548_;
v_endExclusive_543_ = v___x_537_;
goto v___jp_540_;
}
}
}
else
{
lean_dec(v___x_537_);
lean_dec_ref(v_s_535_);
return v_b_539_;
}
v___jp_540_:
{
lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
lean_inc_ref(v_s_535_);
v___x_544_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_544_, 0, v_s_535_);
lean_ctor_set(v___x_544_, 1, v_startInclusive_542_);
lean_ctor_set(v___x_544_, 2, v_endExclusive_543_);
v___x_545_ = l_String_Slice_toString(v___x_544_);
lean_dec_ref_known(v___x_544_, 3);
v___x_546_ = lean_array_push(v_b_539_, v___x_545_);
v_a_538_ = v_it_541_;
v_b_539_ = v___x_546_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_PartialBuildKey_parse_spec__1___redArg___boxed(lean_object* v_s_573_, lean_object* v___x_574_, lean_object* v___x_575_, lean_object* v_a_576_, lean_object* v_b_577_){
_start:
{
lean_object* v_res_578_; 
v_res_578_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_PartialBuildKey_parse_spec__1___redArg(v_s_573_, v___x_574_, v___x_575_, v_a_576_, v_b_577_);
lean_dec_ref(v___x_574_);
return v_res_578_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3(lean_object* v_x_582_, lean_object* v_x_583_){
_start:
{
if (!lean_is_scalar(v_x_583_))
{
lean_object* v_head_585_; lean_object* v_tail_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_600_; 
v_head_585_ = lean_ctor_get(v_x_583_, 0);
v_tail_586_ = lean_ctor_get(v_x_583_, 1);
v_isSharedCheck_600_ = !lean_is_exclusive(v_x_583_);
if (v_isSharedCheck_600_ == 0)
{
v___x_588_ = v_x_583_;
v_isShared_589_ = v_isSharedCheck_600_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_tail_586_);
lean_inc(v_head_585_);
lean_dec(v_x_583_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_600_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v___x_590_; lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_590_ = lean_string_utf8_byte_size(v_head_585_);
v___x_591_ = lean_unsigned_to_nat(0u);
v___x_592_ = lean_nat_dec_eq(v___x_590_, v___x_591_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; lean_object* v___x_595_; 
v___x_593_ = l_Lake_stringToLegalOrSimpleName(v_head_585_);
if (v_isShared_589_ == 0)
{
lean_ctor_set_tag(v___x_588_, 4);
lean_ctor_set(v___x_588_, 1, v___x_593_);
lean_ctor_set(v___x_588_, 0, v_x_582_);
v___x_595_ = v___x_588_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_598_; 
v_reuseFailAlloc_598_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_598_, 0, v_x_582_);
lean_ctor_set(v_reuseFailAlloc_598_, 1, v___x_593_);
v___x_595_ = v_reuseFailAlloc_598_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
v_x_582_ = v___x_595_;
v_x_583_ = v_tail_586_;
goto _start;
}
}
else
{
lean_object* v___x_599_; 
lean_del_object(v___x_588_);
lean_dec(v_tail_586_);
lean_dec(v_head_585_);
lean_dec_ref(v_x_582_);
v___x_599_ = ((lean_object*)(l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_599_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_599_);
lean_dec_ref(v___x_599_);
return _res;
}
}
}
else
{
uint8_t v_tag_584_; 
v_tag_584_ = 1;
struct lean_results_1 _res = {v_x_582_, v_tag_584_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3___boxed(lean_object* v_x_601_, lean_object* v_x_602_){
_start:
{
lean_object* v_res_603_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3(v_x_601_, v_x_602_);
v_res_603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_603_, 0, _res.v0);
}
return v_res_603_;
}
}
static lean_object* _init_l_Lake_PartialBuildKey_parse___closed__4(void){
_start:
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_609_ = ((lean_object*)(l_Lake_PartialBuildKey_parse___closed__3));
v___x_610_ = lean_unsigned_to_nat(4u);
v___x_611_ = lean_unsigned_to_nat(65u);
v___x_612_ = ((lean_object*)(l_Lake_PartialBuildKey_parse___closed__2));
v___x_613_ = ((lean_object*)(l_Lake_PartialBuildKey_parse___closed__1));
v___x_614_ = l_mkPanicMessageWithDecl(v___x_613_, v___x_612_, v___x_611_, v___x_610_, v___x_609_);
return v___x_614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_PartialBuildKey_parse(lean_object* v_s_618_){
_start:
{
lean_object* v___x_619_; lean_object* v___x_620_; uint8_t v___x_621_; 
v___x_619_ = lean_string_utf8_byte_size(v_s_618_);
v___x_620_ = lean_unsigned_to_nat(0u);
v___x_621_ = lean_nat_dec_eq(v___x_619_, v___x_620_);
if (v___x_621_ == 0)
{
lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; 
lean_inc_ref(v_s_618_);
v___x_622_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_622_, 0, v_s_618_);
lean_ctor_set(v___x_622_, 1, v___x_620_);
lean_ctor_set(v___x_622_, 2, v___x_619_);
v___x_623_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_PartialBuildKey_parse_spec__0___closed__0);
v___x_624_ = ((lean_object*)(l_Lake_PartialBuildKey_parse___closed__0));
v___x_625_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_PartialBuildKey_parse_spec__1___redArg(v_s_618_, v___x_622_, v___x_619_, v___x_623_, v___x_624_);
lean_dec_ref_known(v___x_622_, 3);
v___x_626_ = lean_array_to_list(v___x_625_);
if (!lean_is_scalar(v___x_626_))
{
lean_object* v_head_630_; lean_object* v_tail_631_; lean_object* v___y_632_; uint8_t v___y_633_; 
v_head_630_ = lean_ctor_get(v___x_626_, 0);
lean_inc(v_head_630_);
v_tail_631_ = lean_ctor_get(v___x_626_, 1);
lean_inc(v_tail_631_);
lean_dec_ref_known(v___x_626_, 2);
{
struct lean_results_1 _res = l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget(v_head_630_);
v___y_632_ = _res.v0;
v___y_633_ = _res.v1;
}
if (v___y_633_ == 0)
{
lean_dec(v_tail_631_);
struct lean_results_1 _res = {v___y_632_, v___y_633_};
return _res;
}
else
{
return l_List_foldlM___at___00Lake_PartialBuildKey_parse_spec__3(v___y_632_, v_tail_631_);
}
}
else
{
lean_object* v___x_627_; 
v___x_627_ = lean_obj_once(&l_Lake_PartialBuildKey_parse___closed__4, &l_Lake_PartialBuildKey_parse___closed__4_once, _init_l_Lake_PartialBuildKey_parse___closed__4);
return l_panic___at___00Lake_PartialBuildKey_parse_spec__2(v___x_627_);
}
}
else
{
lean_object* v___x_636_; 
lean_dec_ref(v_s_618_);
v___x_636_ = ((lean_object*)(l_Lake_PartialBuildKey_parse___closed__6));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_636_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_636_);
lean_dec_ref(v___x_636_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_PartialBuildKey_parse___boxed(lean_object* v_s_637_){
_start:
{
lean_object* v_res_638_; 
{
struct lean_results_1 _res = l_Lake_PartialBuildKey_parse(v_s_637_);
v_res_638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_638_, 0, _res.v0);
}
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_PartialBuildKey_parse_spec__1(lean_object* v_s_639_, lean_object* v___x_640_, lean_object* v___x_641_, lean_object* v_inst_642_, lean_object* v_R_643_, lean_object* v_a_644_, lean_object* v_b_645_){
_start:
{
lean_object* v___x_646_; 
v___x_646_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_PartialBuildKey_parse_spec__1___redArg(v_s_639_, v___x_640_, v___x_641_, v_a_644_, v_b_645_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_PartialBuildKey_parse_spec__1___boxed(lean_object* v_s_647_, lean_object* v___x_648_, lean_object* v___x_649_, lean_object* v_inst_650_, lean_object* v_R_651_, lean_object* v_a_652_, lean_object* v_b_653_){
_start:
{
lean_object* v_res_654_; 
v_res_654_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_PartialBuildKey_parse_spec__1(v_s_647_, v___x_648_, v___x_649_, v_inst_650_, v_R_651_, v_a_652_, v_b_653_);
lean_dec_ref(v___x_648_);
return v_res_654_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_toString_getPkgName(lean_object* v_p_655_){
_start:
{
if (lean_obj_tag(v_p_655_) == 2)
{
lean_object* v_pre_656_; 
v_pre_656_ = lean_ctor_get(v_p_655_, 0);
lean_inc(v_pre_656_);
return v_pre_656_;
}
else
{
lean_inc(v_p_655_);
return v_p_655_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Key_0__Lake_PartialBuildKey_toString_getPkgName___boxed(lean_object* v_p_657_){
_start:
{
lean_object* v_res_658_; 
v_res_658_ = l___private_Lake_Build_Key_0__Lake_PartialBuildKey_toString_getPkgName(v_p_657_);
lean_dec(v_p_657_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l_Lake_PartialBuildKey_toString(lean_object* v_x_662_){
_start:
{
lean_object* v___y_664_; 
switch(lean_ptr_tag(v_x_662_))
{
case 0:
{
lean_object* v_module_670_; lean_object* v___x_671_; uint8_t v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; 
v_module_670_ = lean_ctor_get(v_x_662_, 0);
lean_inc(v_module_670_);
lean_dec_ref_known(v_x_662_, 1);
v___x_671_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__0));
v___x_672_ = 1;
v___x_673_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_670_, v___x_672_);
v___x_674_ = lean_string_append(v___x_671_, v___x_673_);
lean_dec_ref(v___x_673_);
return v___x_674_;
}
case 1:
{
lean_object* v_package_675_; 
v_package_675_ = lean_ctor_get(v_x_662_, 0);
lean_inc(v_package_675_);
lean_dec_ref_known(v_x_662_, 1);
if (lean_obj_tag(v_package_675_) == 2)
{
lean_object* v_pre_676_; 
v_pre_676_ = lean_ctor_get(v_package_675_, 0);
lean_inc(v_pre_676_);
lean_dec_ref_known(v_package_675_, 2);
v___y_664_ = v_pre_676_;
goto v___jp_663_;
}
else
{
v___y_664_ = v_package_675_;
goto v___jp_663_;
}
}
case 2:
{
lean_object* v_package_677_; lean_object* v_module_678_; lean_object* v___y_680_; 
v_package_677_ = lean_ctor_get(v_x_662_, 0);
lean_inc(v_package_677_);
v_module_678_ = lean_ctor_get(v_x_662_, 1);
lean_inc(v_module_678_);
lean_dec_ref_known(v_x_662_, 2);
if (lean_obj_tag(v_package_677_) == 2)
{
lean_object* v_pre_691_; 
v_pre_691_ = lean_ctor_get(v_package_677_, 0);
lean_inc(v_pre_691_);
lean_dec_ref_known(v_package_677_, 2);
v___y_680_ = v_pre_691_;
goto v___jp_679_;
}
else
{
v___y_680_ = v_package_677_;
goto v___jp_679_;
}
v___jp_679_:
{
if (lean_obj_tag(v___y_680_) == 0)
{
lean_object* v___x_681_; uint8_t v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_681_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__0));
v___x_682_ = 1;
v___x_683_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_678_, v___x_682_);
v___x_684_ = lean_string_append(v___x_681_, v___x_683_);
lean_dec_ref(v___x_683_);
return v___x_684_;
}
else
{
uint8_t v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_685_ = 1;
v___x_686_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_680_, v___x_685_);
v___x_687_ = ((lean_object*)(l_Lake_PartialBuildKey_toString___closed__0));
v___x_688_ = lean_string_append(v___x_686_, v___x_687_);
v___x_689_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_678_, v___x_685_);
v___x_690_ = lean_string_append(v___x_688_, v___x_689_);
lean_dec_ref(v___x_689_);
return v___x_690_;
}
}
}
case 3:
{
lean_object* v_package_692_; lean_object* v_target_693_; lean_object* v___y_695_; 
v_package_692_ = lean_ctor_get(v_x_662_, 0);
lean_inc(v_package_692_);
v_target_693_ = lean_ctor_get(v_x_662_, 1);
lean_inc(v_target_693_);
lean_dec_ref_known(v_x_662_, 2);
if (lean_obj_tag(v_package_692_) == 2)
{
lean_object* v_pre_704_; 
v_pre_704_ = lean_ctor_get(v_package_692_, 0);
lean_inc(v_pre_704_);
lean_dec_ref_known(v_package_692_, 2);
v___y_695_ = v_pre_704_;
goto v___jp_694_;
}
else
{
v___y_695_ = v_package_692_;
goto v___jp_694_;
}
v___jp_694_:
{
if (lean_obj_tag(v___y_695_) == 0)
{
uint8_t v___x_696_; lean_object* v___x_697_; 
v___x_696_ = 1;
v___x_697_ = l_Lean_Name_toString(v_target_693_, v___x_696_);
return v___x_697_;
}
else
{
uint8_t v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_698_ = 1;
v___x_699_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_695_, v___x_698_);
v___x_700_ = ((lean_object*)(l_Lake_PartialBuildKey_toString___closed__1));
v___x_701_ = lean_string_append(v___x_699_, v___x_700_);
v___x_702_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_target_693_, v___x_698_);
v___x_703_ = lean_string_append(v___x_701_, v___x_702_);
lean_dec_ref(v___x_702_);
return v___x_703_;
}
}
}
case 4:
{
lean_object* v_target_705_; lean_object* v_facet_706_; uint8_t v___x_707_; 
v_target_705_ = lean_ctor_get(v_x_662_, 0);
lean_inc_ref(v_target_705_);
v_facet_706_ = lean_ctor_get(v_x_662_, 1);
lean_inc(v_facet_706_);
lean_dec_ref_known(v_x_662_, 2);
v___x_707_ = l_Lean_Name_isAnonymous(v_facet_706_);
if (v___x_707_ == 0)
{
lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; uint8_t v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_708_ = l_Lake_PartialBuildKey_toString(v_target_705_);
v___x_709_ = ((lean_object*)(l_Lake_PartialBuildKey_toString___closed__2));
v___x_710_ = lean_string_append(v___x_708_, v___x_709_);
v___x_711_ = 1;
v___x_712_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_facet_706_, v___x_711_);
v___x_713_ = lean_string_append(v___x_710_, v___x_712_);
lean_dec_ref(v___x_712_);
return v___x_713_;
}
else
{
lean_dec(v_facet_706_);
v_x_662_ = v_target_705_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_663_:
{
if (lean_obj_tag(v___y_664_) == 0)
{
lean_object* v___x_665_; 
v___x_665_ = ((lean_object*)(l_panic___at___00Lake_PartialBuildKey_parse_spec__2___closed__0));
return v___x_665_;
}
else
{
lean_object* v___x_666_; uint8_t v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_666_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__5));
v___x_667_ = 1;
v___x_668_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_664_, v___x_667_);
v___x_669_ = lean_string_append(v___x_666_, v___x_668_);
lean_dec_ref(v___x_668_);
return v___x_669_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_moduleFacet(lean_object* v_module_717_, lean_object* v_facet_718_){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_719_, 0, v_module_717_);
v___x_720_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_720_, 0, v___x_719_);
lean_ctor_set(v___x_720_, 1, v_facet_718_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_packageFacet(lean_object* v_package_721_, lean_object* v_facet_722_){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_723_, 0, v_package_721_);
v___x_724_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
lean_ctor_set(v___x_724_, 1, v_facet_722_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_packageModuleFacet(lean_object* v_package_725_, lean_object* v_module_726_, lean_object* v_facet_727_){
_start:
{
lean_object* v___x_728_; lean_object* v___x_729_; 
v___x_728_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_728_, 0, v_package_725_);
lean_ctor_set(v___x_728_, 1, v_module_726_);
v___x_729_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_729_, 0, v___x_728_);
lean_ctor_set(v___x_729_, 1, v_facet_727_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_targetFacet(lean_object* v_package_730_, lean_object* v_target_731_, lean_object* v_facet_732_){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_733_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_733_, 0, v_package_730_);
lean_ctor_set(v___x_733_, 1, v_target_731_);
v___x_734_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_734_, 0, v___x_733_);
lean_ctor_set(v___x_734_, 1, v_facet_732_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_customTarget(lean_object* v_package_735_, lean_object* v_target_736_){
_start:
{
lean_object* v___x_737_; 
v___x_737_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_737_, 0, v_package_735_);
lean_ctor_set(v___x_737_, 1, v_target_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_toString(lean_object* v_x_738_){
_start:
{
switch(lean_ptr_tag(v_x_738_))
{
case 0:
{
lean_object* v_module_739_; lean_object* v___x_740_; uint8_t v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v_module_739_ = lean_ctor_get(v_x_738_, 0);
lean_inc(v_module_739_);
lean_dec_ref_known(v_x_738_, 1);
v___x_740_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parsePackageTarget___closed__0));
v___x_741_ = 1;
v___x_742_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_739_, v___x_741_);
v___x_743_ = lean_string_append(v___x_740_, v___x_742_);
lean_dec_ref(v___x_742_);
return v___x_743_;
}
case 1:
{
lean_object* v_package_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v_package_744_ = lean_ctor_get(v_x_738_, 0);
lean_inc(v_package_744_);
lean_dec_ref_known(v_x_738_, 1);
v___x_745_ = ((lean_object*)(l___private_Lake_Build_Key_0__Lake_PartialBuildKey_parse_parseTarget___closed__5));
v___x_746_ = l_Lean_Name_getPrefix(v_package_744_);
lean_dec(v_package_744_);
v___x_747_ = 1;
v___x_748_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_746_, v___x_747_);
v___x_749_ = lean_string_append(v___x_745_, v___x_748_);
lean_dec_ref(v___x_748_);
return v___x_749_;
}
case 2:
{
lean_object* v_package_750_; lean_object* v_module_751_; lean_object* v___x_752_; uint8_t v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; 
v_package_750_ = lean_ctor_get(v_x_738_, 0);
lean_inc(v_package_750_);
v_module_751_ = lean_ctor_get(v_x_738_, 1);
lean_inc(v_module_751_);
lean_dec_ref_known(v_x_738_, 2);
v___x_752_ = l_Lean_Name_getPrefix(v_package_750_);
lean_dec(v_package_750_);
v___x_753_ = 1;
v___x_754_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_752_, v___x_753_);
v___x_755_ = ((lean_object*)(l_Lake_PartialBuildKey_toString___closed__0));
v___x_756_ = lean_string_append(v___x_754_, v___x_755_);
v___x_757_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_751_, v___x_753_);
v___x_758_ = lean_string_append(v___x_756_, v___x_757_);
lean_dec_ref(v___x_757_);
return v___x_758_;
}
case 3:
{
lean_object* v_package_759_; lean_object* v_target_760_; lean_object* v___x_761_; uint8_t v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
v_package_759_ = lean_ctor_get(v_x_738_, 0);
lean_inc(v_package_759_);
v_target_760_ = lean_ctor_get(v_x_738_, 1);
lean_inc(v_target_760_);
lean_dec_ref_known(v_x_738_, 2);
v___x_761_ = l_Lean_Name_getPrefix(v_package_759_);
lean_dec(v_package_759_);
v___x_762_ = 1;
v___x_763_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_761_, v___x_762_);
v___x_764_ = ((lean_object*)(l_Lake_PartialBuildKey_toString___closed__1));
v___x_765_ = lean_string_append(v___x_763_, v___x_764_);
v___x_766_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_target_760_, v___x_762_);
v___x_767_ = lean_string_append(v___x_765_, v___x_766_);
lean_dec_ref(v___x_766_);
return v___x_767_;
}
case 4:
{
lean_object* v_target_768_; lean_object* v_facet_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; uint8_t v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; 
v_target_768_ = lean_ctor_get(v_x_738_, 0);
lean_inc_ref(v_target_768_);
v_facet_769_ = lean_ctor_get(v_x_738_, 1);
lean_inc(v_facet_769_);
lean_dec_ref_known(v_x_738_, 2);
v___x_770_ = l_Lake_BuildKey_toString(v_target_768_);
v___x_771_ = ((lean_object*)(l_Lake_PartialBuildKey_toString___closed__2));
v___x_772_ = lean_string_append(v___x_770_, v___x_771_);
v___x_773_ = l_Lake_Name_eraseHead(v_facet_769_);
v___x_774_ = 1;
v___x_775_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_773_, v___x_774_);
v___x_776_ = lean_string_append(v___x_772_, v___x_775_);
lean_dec_ref(v___x_775_);
return v___x_776_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_toSimpleString(lean_object* v_x_777_){
_start:
{
lean_object* v_p_779_; lean_object* v_m_780_; 
switch(lean_ptr_tag(v_x_777_))
{
case 0:
{
lean_object* v_module_788_; uint8_t v___x_789_; lean_object* v___x_790_; 
v_module_788_ = lean_ctor_get(v_x_777_, 0);
lean_inc(v_module_788_);
lean_dec_ref_known(v_x_777_, 1);
v___x_789_ = 1;
v___x_790_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_module_788_, v___x_789_);
return v___x_790_;
}
case 1:
{
lean_object* v_package_791_; lean_object* v___x_792_; uint8_t v___x_793_; lean_object* v___x_794_; 
v_package_791_ = lean_ctor_get(v_x_777_, 0);
lean_inc(v_package_791_);
lean_dec_ref_known(v_x_777_, 1);
v___x_792_ = l_Lean_Name_getPrefix(v_package_791_);
lean_dec(v_package_791_);
v___x_793_ = 1;
v___x_794_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_792_, v___x_793_);
return v___x_794_;
}
case 4:
{
lean_object* v_target_795_; lean_object* v_facet_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; uint8_t v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
v_target_795_ = lean_ctor_get(v_x_777_, 0);
lean_inc_ref(v_target_795_);
v_facet_796_ = lean_ctor_get(v_x_777_, 1);
lean_inc(v_facet_796_);
lean_dec_ref_known(v_x_777_, 2);
v___x_797_ = l_Lake_BuildKey_toSimpleString(v_target_795_);
v___x_798_ = ((lean_object*)(l_Lake_PartialBuildKey_toString___closed__2));
v___x_799_ = lean_string_append(v___x_797_, v___x_798_);
v___x_800_ = l_Lake_Name_eraseHead(v_facet_796_);
v___x_801_ = 1;
v___x_802_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_800_, v___x_801_);
v___x_803_ = lean_string_append(v___x_799_, v___x_802_);
lean_dec_ref(v___x_802_);
return v___x_803_;
}
default: 
{
lean_object* v_package_804_; lean_object* v_module_805_; 
v_package_804_ = lean_ctor_get(v_x_777_, 0);
lean_inc(v_package_804_);
v_module_805_ = lean_ctor_get(v_x_777_, 1);
lean_inc(v_module_805_);
lean_dec_ref(v_x_777_);
v_p_779_ = v_package_804_;
v_m_780_ = v_module_805_;
goto v___jp_778_;
}
}
v___jp_778_:
{
lean_object* v___x_781_; uint8_t v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_781_ = l_Lean_Name_getPrefix(v_p_779_);
lean_dec(v_p_779_);
v___x_782_ = 1;
v___x_783_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_781_, v___x_782_);
v___x_784_ = ((lean_object*)(l_Lake_PartialBuildKey_toString___closed__1));
v___x_785_ = lean_string_append(v___x_783_, v___x_784_);
v___x_786_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_m_780_, v___x_782_);
v___x_787_ = lean_string_append(v___x_785_, v___x_786_);
lean_dec_ref(v___x_786_);
return v___x_787_;
}
}
}
LEAN_EXPORT uint8_t l_Lake_BuildKey_quickCmp(lean_object* v_k_808_, lean_object* v_k_x27_809_){
_start:
{
switch(lean_ptr_tag(v_k_808_))
{
case 0:
{
if (lean_ptr_tag(v_k_x27_809_) == 0)
{
lean_object* v_module_810_; lean_object* v_module_811_; uint8_t v___x_812_; 
v_module_810_ = lean_ctor_get(v_k_808_, 0);
v_module_811_ = lean_ctor_get(v_k_x27_809_, 0);
v___x_812_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_module_810_, v_module_811_);
return v___x_812_;
}
else
{
uint8_t v___x_813_; 
v___x_813_ = 0;
return v___x_813_;
}
}
case 1:
{
switch(lean_ptr_tag(v_k_x27_809_))
{
case 0:
{
uint8_t v___x_814_; 
v___x_814_ = 2;
return v___x_814_;
}
case 1:
{
lean_object* v_package_815_; lean_object* v_package_816_; uint8_t v___x_817_; 
v_package_815_ = lean_ctor_get(v_k_808_, 0);
v_package_816_ = lean_ctor_get(v_k_x27_809_, 0);
v___x_817_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_package_815_, v_package_816_);
return v___x_817_;
}
default: 
{
uint8_t v___x_818_; 
v___x_818_ = 0;
return v___x_818_;
}
}
}
case 2:
{
switch(lean_ptr_tag(v_k_x27_809_))
{
case 4:
{
uint8_t v___x_819_; 
v___x_819_ = 0;
return v___x_819_;
}
case 3:
{
uint8_t v___x_820_; 
v___x_820_ = 0;
return v___x_820_;
}
case 2:
{
lean_object* v_package_821_; lean_object* v_module_822_; lean_object* v_package_823_; lean_object* v_module_824_; uint8_t v___x_825_; 
v_package_821_ = lean_ctor_get(v_k_808_, 0);
v_module_822_ = lean_ctor_get(v_k_808_, 1);
v_package_823_ = lean_ctor_get(v_k_x27_809_, 0);
v_module_824_ = lean_ctor_get(v_k_x27_809_, 1);
v___x_825_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_module_822_, v_module_824_);
if (v___x_825_ == 1)
{
uint8_t v___x_826_; 
v___x_826_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_package_821_, v_package_823_);
return v___x_826_;
}
else
{
return v___x_825_;
}
}
default: 
{
uint8_t v___x_827_; 
v___x_827_ = 2;
return v___x_827_;
}
}
}
case 3:
{
switch(lean_ptr_tag(v_k_x27_809_))
{
case 4:
{
uint8_t v___x_828_; 
v___x_828_ = 0;
return v___x_828_;
}
case 3:
{
lean_object* v_package_829_; lean_object* v_target_830_; lean_object* v_package_831_; lean_object* v_target_832_; uint8_t v___x_833_; 
v_package_829_ = lean_ctor_get(v_k_808_, 0);
v_target_830_ = lean_ctor_get(v_k_808_, 1);
v_package_831_ = lean_ctor_get(v_k_x27_809_, 0);
v_target_832_ = lean_ctor_get(v_k_x27_809_, 1);
v___x_833_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_package_829_, v_package_831_);
if (v___x_833_ == 1)
{
uint8_t v___x_834_; 
v___x_834_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_target_830_, v_target_832_);
return v___x_834_;
}
else
{
return v___x_833_;
}
}
default: 
{
uint8_t v___x_835_; 
v___x_835_ = 2;
return v___x_835_;
}
}
}
case 4:
{
if (lean_ptr_tag(v_k_x27_809_) == 4)
{
lean_object* v_target_836_; lean_object* v_facet_837_; lean_object* v_target_838_; lean_object* v_facet_839_; uint8_t v___x_840_; 
v_target_836_ = lean_ctor_get(v_k_808_, 0);
v_facet_837_ = lean_ctor_get(v_k_808_, 1);
v_target_838_ = lean_ctor_get(v_k_x27_809_, 0);
v_facet_839_ = lean_ctor_get(v_k_x27_809_, 1);
v___x_840_ = l_Lake_BuildKey_quickCmp(v_target_836_, v_target_838_);
if (v___x_840_ == 1)
{
uint8_t v___x_841_; 
v___x_841_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_facet_837_, v_facet_839_);
return v___x_841_;
}
else
{
return v___x_840_;
}
}
else
{
uint8_t v___x_842_; 
v___x_842_ = 2;
return v___x_842_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildKey_quickCmp___boxed(lean_object* v_k_843_, lean_object* v_k_x27_844_){
_start:
{
uint8_t v_res_845_; lean_object* v_r_846_; 
v_res_845_ = l_Lake_BuildKey_quickCmp(v_k_843_, v_k_x27_844_);
lean_dec_ref(v_k_x27_844_);
lean_dec_ref(v_k_843_);
v_r_846_ = lean_box(v_res_845_);
return v_r_846_;
}
}
lean_object* runtime_initialize_Init_Data_Order(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Name(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_Key(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Init_Data_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_Key(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Order(uint8_t builtin);
lean_object* initialize_Lake_Util_Name(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_Key(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Key(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_Key(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_Key(builtin);
}
#ifdef __cplusplus
}
#endif
