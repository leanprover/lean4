// Lean compiler output
// Module: Lean.Message
// Imports: public import Init.Data.Slice.Array public import Lean.Util.PPExt public import Lean.Util.Sorry import Init.Data.String.Search import Init.Data.Format.Macro import Init.Data.Iterators.Consumers.Collect import Init.Data.String.Length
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
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
extern lean_object* l_Lean_NameSet_empty;
uint8_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_object*, lean_object*);
lean_object* l_Lean_formatRawGoal(lean_object*);
lean_object* l_Lean_ppGoal(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
uint8_t lean_float_beq(double, double);
double lean_float_sub(double, double);
lean_object* lean_float_to_string(double);
lean_object* l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(lean_object*, lean_object*);
lean_object* l___private_Init_Dynamic_0__Dynamic_typeNameImpl(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_instMonadBaseIO;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Function_comp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Syntax_copyHeadTailInfoFrom(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ppTerm(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_instantiateMVarsCore(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
lean_object* lean_expr_dbg_to_string(lean_object*);
lean_object* l_Lean_ppExprWithInfos(lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
struct lean_results_1 l_Lean_instFromJsonPosition_fromJson(lean_object*);
struct lean_results_1 l_Lean_Json_getBool_x3f(lean_object*);
lean_object* l_Lean_Json_getTag_x3f(lean_object*);
struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* l_Lean_LocalContext_findFromUserName_x3f(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_PersistentArray_forM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Lean_instToJsonPosition_toJson(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Name_simpMacroScopes(lean_object*);
lean_object* l_Lean_ppConstNameWithInfos(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Option_toJson___redArg(lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_balance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_expandInterpolatedStr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_ofKernelEnv(lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Level_format(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_ppLevel(lean_object*, lean_object*);
lean_object* l_Lean_instFromJsonPosition_fromJson___boxed(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_toList___redArg(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_List_getLast_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Option_fromJson_x3f___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getStr_x3f___boxed(lean_object*);
struct lean_results_1 l_Lean_Json_getObjValAs_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getBool_x3f___boxed(lean_object*);
extern lean_object* l_Lean_instInhabitedPosition_default;
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
static const lean_string_object l_Lean_mkErrorStringWithPos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lean_mkErrorStringWithPos___closed__0 = (const lean_object*)&l_Lean_mkErrorStringWithPos___closed__0_value;
static const lean_string_object l_Lean_mkErrorStringWithPos___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_mkErrorStringWithPos___closed__1 = (const lean_object*)&l_Lean_mkErrorStringWithPos___closed__1_value;
static const lean_string_object l_Lean_mkErrorStringWithPos___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_mkErrorStringWithPos___closed__2 = (const lean_object*)&l_Lean_mkErrorStringWithPos___closed__2_value;
static const lean_string_object l_Lean_mkErrorStringWithPos___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_mkErrorStringWithPos___closed__3 = (const lean_object*)&l_Lean_mkErrorStringWithPos___closed__3_value;
static const lean_string_object l_Lean_mkErrorStringWithPos___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_mkErrorStringWithPos___closed__4 = (const lean_object*)&l_Lean_mkErrorStringWithPos___closed__4_value;
static const lean_string_object l_Lean_mkErrorStringWithPos___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_Lean_mkErrorStringWithPos___closed__5 = (const lean_object*)&l_Lean_mkErrorStringWithPos___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_mkErrorStringWithPos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkErrorStringWithPos___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_information_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_information_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_information_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_information_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_warning_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_warning_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_warning_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_warning_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_error_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_error_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_error_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_error_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instInhabitedMessageSeverity_default;
LEAN_EXPORT uint8_t l_Lean_instInhabitedMessageSeverity;
LEAN_EXPORT uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_instBEqMessageSeverity_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqMessageSeverity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqMessageSeverity_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqMessageSeverity___closed__0 = (const lean_object*)&l_Lean_instBEqMessageSeverity___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqMessageSeverity = (const lean_object*)&l_Lean_instBEqMessageSeverity___closed__0_value;
static const lean_string_object l_Lean_instToJsonMessageSeverity_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "information"};
static const lean_object* l_Lean_instToJsonMessageSeverity_toJson___closed__0 = (const lean_object*)&l_Lean_instToJsonMessageSeverity_toJson___closed__0_value;
static const lean_ctor_object l_Lean_instToJsonMessageSeverity_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instToJsonMessageSeverity_toJson___closed__0_value)}};
static const lean_object* l_Lean_instToJsonMessageSeverity_toJson___closed__1 = (const lean_object*)&l_Lean_instToJsonMessageSeverity_toJson___closed__1_value;
static const lean_string_object l_Lean_instToJsonMessageSeverity_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "warning"};
static const lean_object* l_Lean_instToJsonMessageSeverity_toJson___closed__2 = (const lean_object*)&l_Lean_instToJsonMessageSeverity_toJson___closed__2_value;
static const lean_ctor_object l_Lean_instToJsonMessageSeverity_toJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instToJsonMessageSeverity_toJson___closed__2_value)}};
static const lean_object* l_Lean_instToJsonMessageSeverity_toJson___closed__3 = (const lean_object*)&l_Lean_instToJsonMessageSeverity_toJson___closed__3_value;
static const lean_string_object l_Lean_instToJsonMessageSeverity_toJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "error"};
static const lean_object* l_Lean_instToJsonMessageSeverity_toJson___closed__4 = (const lean_object*)&l_Lean_instToJsonMessageSeverity_toJson___closed__4_value;
static const lean_ctor_object l_Lean_instToJsonMessageSeverity_toJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instToJsonMessageSeverity_toJson___closed__4_value)}};
static const lean_object* l_Lean_instToJsonMessageSeverity_toJson___closed__5 = (const lean_object*)&l_Lean_instToJsonMessageSeverity_toJson___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonMessageSeverity_toJson(uint8_t);
LEAN_EXPORT lean_object* l_Lean_instToJsonMessageSeverity_toJson___boxed(lean_object*);
static const lean_closure_object l_Lean_instToJsonMessageSeverity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonMessageSeverity_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonMessageSeverity___closed__0 = (const lean_object*)&l_Lean_instToJsonMessageSeverity___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonMessageSeverity = (const lean_object*)&l_Lean_instToJsonMessageSeverity___closed__0_value;
static const lean_string_object l_Lean_instFromJsonMessageSeverity_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "no inductive tag found"};
static const lean_object* l_Lean_instFromJsonMessageSeverity_fromJson___closed__0 = (const lean_object*)&l_Lean_instFromJsonMessageSeverity_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_instFromJsonMessageSeverity_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instFromJsonMessageSeverity_fromJson___closed__0_value)}};
static const lean_object* l_Lean_instFromJsonMessageSeverity_fromJson___closed__1 = (const lean_object*)&l_Lean_instFromJsonMessageSeverity_fromJson___closed__1_value;
static const lean_string_object l_Lean_instFromJsonMessageSeverity_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "no inductive constructor matched"};
static const lean_object* l_Lean_instFromJsonMessageSeverity_fromJson___closed__2 = (const lean_object*)&l_Lean_instFromJsonMessageSeverity_fromJson___closed__2_value;
static const lean_ctor_object l_Lean_instFromJsonMessageSeverity_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instFromJsonMessageSeverity_fromJson___closed__2_value)}};
static const lean_object* l_Lean_instFromJsonMessageSeverity_fromJson___closed__3 = (const lean_object*)&l_Lean_instFromJsonMessageSeverity_fromJson___closed__3_value;
static const lean_ctor_object l_Lean_instFromJsonMessageSeverity_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instFromJsonMessageSeverity_fromJson___closed__4 = (const lean_object*)&l_Lean_instFromJsonMessageSeverity_fromJson___closed__4_value;
static const lean_ctor_object l_Lean_instFromJsonMessageSeverity_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_instFromJsonMessageSeverity_fromJson___closed__5 = (const lean_object*)&l_Lean_instFromJsonMessageSeverity_fromJson___closed__5_value;
static const lean_ctor_object l_Lean_instFromJsonMessageSeverity_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_instFromJsonMessageSeverity_fromJson___closed__6 = (const lean_object*)&l_Lean_instFromJsonMessageSeverity_fromJson___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonMessageSeverity_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonMessageSeverity_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonMessageSeverity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonMessageSeverity_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonMessageSeverity___closed__0 = (const lean_object*)&l_Lean_instFromJsonMessageSeverity___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonMessageSeverity = (const lean_object*)&l_Lean_instFromJsonMessageSeverity___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_toString(uint8_t);
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_toString___boxed(lean_object*);
static const lean_closure_object l_Lean_instToStringMessageSeverity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageSeverity_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToStringMessageSeverity___closed__0 = (const lean_object*)&l_Lean_instToStringMessageSeverity___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToStringMessageSeverity = (const lean_object*)&l_Lean_instToStringMessageSeverity___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_success_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_success_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_success_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_success_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_failure_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_failure_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_failure_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_failure_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_error_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_error_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_error_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TraceResult_error_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instInhabitedTraceResult_default;
LEAN_EXPORT uint8_t l_Lean_instInhabitedTraceResult;
LEAN_EXPORT uint8_t l_Lean_instBEqTraceResult_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_instBEqTraceResult_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqTraceResult___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqTraceResult_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqTraceResult___closed__0 = (const lean_object*)&l_Lean_instBEqTraceResult___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqTraceResult = (const lean_object*)&l_Lean_instBEqTraceResult___closed__0_value;
static const lean_string_object l_Lean_instReprTraceResult_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.TraceResult.success"};
static const lean_object* l_Lean_instReprTraceResult_repr___closed__0 = (const lean_object*)&l_Lean_instReprTraceResult_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprTraceResult_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprTraceResult_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprTraceResult_repr___closed__1 = (const lean_object*)&l_Lean_instReprTraceResult_repr___closed__1_value;
static const lean_string_object l_Lean_instReprTraceResult_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.TraceResult.failure"};
static const lean_object* l_Lean_instReprTraceResult_repr___closed__2 = (const lean_object*)&l_Lean_instReprTraceResult_repr___closed__2_value;
static const lean_ctor_object l_Lean_instReprTraceResult_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprTraceResult_repr___closed__2_value)}};
static const lean_object* l_Lean_instReprTraceResult_repr___closed__3 = (const lean_object*)&l_Lean_instReprTraceResult_repr___closed__3_value;
static const lean_string_object l_Lean_instReprTraceResult_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.TraceResult.error"};
static const lean_object* l_Lean_instReprTraceResult_repr___closed__4 = (const lean_object*)&l_Lean_instReprTraceResult_repr___closed__4_value;
static const lean_ctor_object l_Lean_instReprTraceResult_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprTraceResult_repr___closed__4_value)}};
static const lean_object* l_Lean_instReprTraceResult_repr___closed__5 = (const lean_object*)&l_Lean_instReprTraceResult_repr___closed__5_value;
static lean_once_cell_t l_Lean_instReprTraceResult_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprTraceResult_repr___closed__6;
static lean_once_cell_t l_Lean_instReprTraceResult_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprTraceResult_repr___closed__7;
LEAN_EXPORT lean_object* l_Lean_instReprTraceResult_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprTraceResult_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprTraceResult___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprTraceResult_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprTraceResult___closed__0 = (const lean_object*)&l_Lean_instReprTraceResult___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprTraceResult = (const lean_object*)&l_Lean_instReprTraceResult___closed__0_value;
static const lean_string_object l_Lean_TraceResult_toEmoji___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 2, .m_data = "✅️"};
static const lean_object* l_Lean_TraceResult_toEmoji___closed__0 = (const lean_object*)&l_Lean_TraceResult_toEmoji___closed__0_value;
static const lean_string_object l_Lean_TraceResult_toEmoji___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 2, .m_data = "❌️"};
static const lean_object* l_Lean_TraceResult_toEmoji___closed__1 = (const lean_object*)&l_Lean_TraceResult_toEmoji___closed__1_value;
static const lean_string_object l_Lean_TraceResult_toEmoji___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 2, .m_data = "💥️"};
static const lean_object* l_Lean_TraceResult_toEmoji___closed__2 = (const lean_object*)&l_Lean_TraceResult_toEmoji___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_TraceResult_toEmoji(uint8_t);
LEAN_EXPORT lean_object* l_Lean_TraceResult_toEmoji___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofFormat_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofFormat_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofFormatWithInfos_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofFormatWithInfos_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofGoal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofGoal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofWidget_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofWidget_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_withContext_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_withContext_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_withNamingContext_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_withNamingContext_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_nest_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_nest_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_group_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_group_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_compose_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_compose_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_tagged_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_tagged_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_trace_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_trace_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLazy_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLazy_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofOriginatingSyntax_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofOriginatingSyntax_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_instInhabitedMessageData_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_instInhabitedMessageData_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedMessageData_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedMessageData_default = (const lean_object*)&l_Lean_instInhabitedMessageData_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedMessageData = (const lean_object*)&l_Lean_instInhabitedMessageData_default___closed__0_value;
static const lean_string_object l_Lean_instImpl___closed__0_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_instImpl___closed__0_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_ = (const lean_object*)&l_Lean_instImpl___closed__0_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value;
static const lean_string_object l_Lean_instImpl___closed__1_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "MessageData"};
static const lean_object* l_Lean_instImpl___closed__1_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_ = (const lean_object*)&l_Lean_instImpl___closed__1_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value;
static const lean_ctor_object l_Lean_instImpl___closed__2_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instImpl___closed__0_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_instImpl___closed__2_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instImpl___closed__2_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value_aux_0),((lean_object*)&l_Lean_instImpl___closed__1_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value),LEAN_SCALAR_PTR_LITERAL(204, 233, 154, 112, 39, 152, 210, 6)}};
static const lean_object* l_Lean_instImpl___closed__2_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_ = (const lean_object*)&l_Lean_instImpl___closed__2_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value;
LEAN_EXPORT const lean_object* l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_ = (const lean_object*)&l_Lean_instImpl___closed__2_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value;
LEAN_EXPORT const lean_object* l_Lean_instTypeNameMessageData = (const lean_object*)&l_Lean_instImpl___closed__2_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value;
LEAN_EXPORT lean_object* l_Lean_MessageData_lazy___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_lazy___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_lazy(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MessageData_hasTag_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MessageData_hasTag_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_hasTag___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_kind(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_kind___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_originatingSyntax_x3f(lean_object*);
LEAN_EXPORT uint8_t l_Lean_MessageData_isTrace(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_isTrace___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_composePreservingKind(lean_object*, lean_object*);
LEAN_EXPORT const lean_object* l_Lean_MessageData_nil = (const lean_object*)&l_Lean_instInhabitedMessageData_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_mkPPContext(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_mkPPContext___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_MessageData_ofSyntax___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofSyntax___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofSyntax___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofSyntax___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_MessageData_ofSyntax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_ofSyntax___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_ofSyntax___closed__0 = (const lean_object*)&l_Lean_MessageData_ofSyntax___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
LEAN_EXPORT uint8_t l_Lean_MessageData_ofExpr___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofExpr___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofExpr___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofExpr___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofExpr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_MessageData_ofLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_ofLevel___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_ofLevel___closed__0 = (const lean_object*)&l_Lean_MessageData_ofLevel___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofName(lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MessageData_ofConstName___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "pp"};
static const lean_object* l_Lean_MessageData_ofConstName___lam__1___closed__0 = (const lean_object*)&l_Lean_MessageData_ofConstName___lam__1___closed__0_value;
static const lean_string_object l_Lean_MessageData_ofConstName___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fullNames"};
static const lean_object* l_Lean_MessageData_ofConstName___lam__1___closed__1 = (const lean_object*)&l_Lean_MessageData_ofConstName___lam__1___closed__1_value;
static const lean_ctor_object l_Lean_MessageData_ofConstName___lam__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MessageData_ofConstName___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 51, 192, 169, 230, 180, 160, 93)}};
static const lean_ctor_object l_Lean_MessageData_ofConstName___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MessageData_ofConstName___lam__1___closed__2_value_aux_0),((lean_object*)&l_Lean_MessageData_ofConstName___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(26, 29, 178, 193, 83, 135, 18, 31)}};
static const lean_object* l_Lean_MessageData_ofConstName___lam__1___closed__2 = (const lean_object*)&l_Lean_MessageData_ofConstName___lam__1___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_ofConstName___lam__1(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofConstName___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofConstName___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MessageData_withExprHover___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHover___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_MessageData_withExprHover___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Delab"};
static const lean_object* l_Lean_MessageData_withExprHover___closed__0 = (const lean_object*)&l_Lean_MessageData_withExprHover___closed__0_value;
static const lean_string_object l_Lean_MessageData_withExprHover___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "withExprHover"};
static const lean_object* l_Lean_MessageData_withExprHover___closed__1 = (const lean_object*)&l_Lean_MessageData_withExprHover___closed__1_value;
static const lean_ctor_object l_Lean_MessageData_withExprHover___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MessageData_withExprHover___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 78, 224, 2, 255, 4, 162, 217)}};
static const lean_ctor_object l_Lean_MessageData_withExprHover___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MessageData_withExprHover___closed__2_value_aux_0),((lean_object*)&l_Lean_MessageData_withExprHover___closed__1_value),LEAN_SCALAR_PTR_LITERAL(183, 205, 246, 77, 218, 147, 213, 253)}};
static const lean_object* l_Lean_MessageData_withExprHover___closed__2 = (const lean_object*)&l_Lean_MessageData_withExprHover___closed__2_value;
static const lean_ctor_object l_Lean_MessageData_withExprHover___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_withExprHover___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_MessageData_withExprHover___closed__3 = (const lean_object*)&l_Lean_MessageData_withExprHover___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHover(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHover___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofUserName___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofUserName___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofUserName___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofUserName(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0;
static lean_once_cell_t l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1;
static lean_once_cell_t l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2;
LEAN_EXPORT uint8_t l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_hasSyntheticSorry___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Message_0__Lean_MessageData_initFn___closed__0_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "maxTraceChildren"};
static const lean_object* l___private_Lean_Message_0__Lean_MessageData_initFn___closed__0_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Message_0__Lean_MessageData_initFn___closed__0_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Message_0__Lean_MessageData_initFn___closed__1_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Message_0__Lean_MessageData_initFn___closed__0_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(148, 113, 99, 32, 64, 25, 169, 239)}};
static const lean_object* l___private_Lean_Message_0__Lean_MessageData_initFn___closed__1_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Message_0__Lean_MessageData_initFn___closed__1_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Message_0__Lean_MessageData_initFn___closed__2_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "Maximum number of trace node children to display"};
static const lean_object* l___private_Lean_Message_0__Lean_MessageData_initFn___closed__2_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Message_0__Lean_MessageData_initFn___closed__2_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Message_0__Lean_MessageData_initFn___closed__3_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l___private_Lean_Message_0__Lean_MessageData_initFn___closed__2_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Message_0__Lean_MessageData_initFn___closed__3_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Message_0__Lean_MessageData_initFn___closed__3_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Message_0__Lean_MessageData_initFn___closed__4_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instImpl___closed__0_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Message_0__Lean_MessageData_initFn___closed__4_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Message_0__Lean_MessageData_initFn___closed__4_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value_aux_0),((lean_object*)&l_Lean_instImpl___closed__1_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value),LEAN_SCALAR_PTR_LITERAL(204, 233, 154, 112, 39, 152, 210, 6)}};
static const lean_ctor_object l___private_Lean_Message_0__Lean_MessageData_initFn___closed__4_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Message_0__Lean_MessageData_initFn___closed__4_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Message_0__Lean_MessageData_initFn___closed__0_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(175, 61, 140, 215, 80, 247, 40, 222)}};
static const lean_object* l___private_Lean_Message_0__Lean_MessageData_initFn___closed__4_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Message_0__Lean_MessageData_initFn___closed__4_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_maxTraceChildren;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_MessageData_formatAux_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_MessageData_formatAux_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_MessageData_formatAux_spec__3___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_MessageData_formatAux_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_MessageData_formatAux_spec__4___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_MessageData_formatAux_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_MessageData_formatAux_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_MessageData_formatAux_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_MessageData_formatAux_spec__2(lean_object*, lean_object*);
static const lean_string_object l_Lean_MessageData_formatAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lean_MessageData_formatAux___closed__0 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__0_value;
static const lean_ctor_object l_Lean_MessageData_formatAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_formatAux___closed__0_value)}};
static const lean_object* l_Lean_MessageData_formatAux___closed__1 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__1_value;
static const lean_ctor_object l_Lean_MessageData_formatAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_mkErrorStringWithPos___closed__1_value)}};
static const lean_object* l_Lean_MessageData_formatAux___closed__2 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__2_value;
static const lean_string_object l_Lean_MessageData_formatAux___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = " more entries... (increase `maxTraceChildren` to see more)"};
static const lean_object* l_Lean_MessageData_formatAux___closed__3 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__3_value;
static const lean_ctor_object l_Lean_MessageData_formatAux___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_formatAux___closed__3_value)}};
static const lean_object* l_Lean_MessageData_formatAux___closed__4 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__4_value;
static const lean_string_object l_Lean_MessageData_formatAux___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Lean_MessageData_formatAux___closed__5 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__5_value;
static const lean_ctor_object l_Lean_MessageData_formatAux___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_formatAux___closed__5_value)}};
static const lean_object* l_Lean_MessageData_formatAux___closed__6 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__6_value;
static const lean_string_object l_Lean_MessageData_formatAux___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_MessageData_formatAux___closed__7 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__7_value;
static const lean_ctor_object l_Lean_MessageData_formatAux___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_formatAux___closed__7_value)}};
static const lean_object* l_Lean_MessageData_formatAux___closed__8 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__8_value;
static const lean_string_object l_Lean_MessageData_formatAux___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " ["};
static const lean_object* l_Lean_MessageData_formatAux___closed__9 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__9_value;
static const lean_ctor_object l_Lean_MessageData_formatAux___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_formatAux___closed__9_value)}};
static const lean_object* l_Lean_MessageData_formatAux___closed__10 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__10_value;
static const lean_string_object l_Lean_MessageData_formatAux___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.Message"};
static const lean_object* l_Lean_MessageData_formatAux___closed__11 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__11_value;
static const lean_string_object l_Lean_MessageData_formatAux___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.MessageData.formatAux"};
static const lean_object* l_Lean_MessageData_formatAux___closed__12 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__12_value;
static const lean_string_object l_Lean_MessageData_formatAux___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "MessageData.ofLazy: expected MessageData in Dynamic, got "};
static const lean_object* l_Lean_MessageData_formatAux___closed__13 = (const lean_object*)&l_Lean_MessageData_formatAux___closed__13_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_formatAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageData_formatAux_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageData_formatAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_formatAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_MessageData_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_MessageData_format___closed__0 = (const lean_object*)&l_Lean_MessageData_format___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_format(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_format___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_toString(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_toString___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_instAppend___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_MessageData_instAppend___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_instAppend___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_instAppend___closed__0 = (const lean_object*)&l_Lean_MessageData_instAppend___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_MessageData_instAppend = (const lean_object*)&l_Lean_MessageData_instAppend___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeString___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeString___lam__1(lean_object*);
static const lean_closure_object l_Lean_MessageData_instCoeString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_instCoeString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_instCoeString___closed__0 = (const lean_object*)&l_Lean_MessageData_instCoeString___closed__0_value;
static const lean_closure_object l_Lean_MessageData_instCoeString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_instCoeString___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_instCoeString___closed__1 = (const lean_object*)&l_Lean_MessageData_instCoeString___closed__1_value;
static const lean_closure_object l_Lean_MessageData_instCoeString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Function_comp, .m_arity = 6, .m_num_fixed = 5, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MessageData_instCoeString___closed__0_value),((lean_object*)&l_Lean_MessageData_instCoeString___closed__1_value)} };
static const lean_object* l_Lean_MessageData_instCoeString___closed__2 = (const lean_object*)&l_Lean_MessageData_instCoeString___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_MessageData_instCoeString = (const lean_object*)&l_Lean_MessageData_instCoeString___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_MessageData_instCoeFormat = (const lean_object*)&l_Lean_MessageData_instCoeString___closed__0_value;
static const lean_closure_object l_Lean_MessageData_instCoeLevel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_ofLevel, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_instCoeLevel___closed__0 = (const lean_object*)&l_Lean_MessageData_instCoeLevel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_MessageData_instCoeLevel = (const lean_object*)&l_Lean_MessageData_instCoeLevel___closed__0_value;
static const lean_closure_object l_Lean_MessageData_instCoeExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_ofExpr, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_instCoeExpr___closed__0 = (const lean_object*)&l_Lean_MessageData_instCoeExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_MessageData_instCoeExpr = (const lean_object*)&l_Lean_MessageData_instCoeExpr___closed__0_value;
static const lean_closure_object l_Lean_MessageData_instCoeName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_ofName, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_instCoeName___closed__0 = (const lean_object*)&l_Lean_MessageData_instCoeName___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_MessageData_instCoeName = (const lean_object*)&l_Lean_MessageData_instCoeName___closed__0_value;
static const lean_closure_object l_Lean_MessageData_instCoeSyntax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_ofSyntax, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_instCoeSyntax___closed__0 = (const lean_object*)&l_Lean_MessageData_instCoeSyntax___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_MessageData_instCoeSyntax = (const lean_object*)&l_Lean_MessageData_instCoeSyntax___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeMVarId___lam__0(lean_object*);
static const lean_closure_object l_Lean_MessageData_instCoeMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_instCoeMVarId___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_instCoeMVarId___closed__0 = (const lean_object*)&l_Lean_MessageData_instCoeMVarId___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_MessageData_instCoeMVarId = (const lean_object*)&l_Lean_MessageData_instCoeMVarId___closed__0_value;
static const lean_string_object l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__0 = (const lean_object*)&l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__0_value)}};
static const lean_object* l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__1 = (const lean_object*)&l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__1_value)}};
static const lean_object* l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__2 = (const lean_object*)&l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeOptionExpr___lam__0(lean_object*);
static const lean_closure_object l_Lean_MessageData_instCoeOptionExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_instCoeOptionExpr___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_instCoeOptionExpr___closed__0 = (const lean_object*)&l_Lean_MessageData_instCoeOptionExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_MessageData_instCoeOptionExpr = (const lean_object*)&l_Lean_MessageData_instCoeOptionExpr___closed__0_value;
static const lean_ctor_object l_Lean_MessageData_arrayExpr_toMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_formatAux___closed__8_value)}};
static const lean_object* l_Lean_MessageData_arrayExpr_toMessageData___closed__0 = (const lean_object*)&l_Lean_MessageData_arrayExpr_toMessageData___closed__0_value;
static const lean_string_object l_Lean_MessageData_arrayExpr_toMessageData___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_MessageData_arrayExpr_toMessageData___closed__1 = (const lean_object*)&l_Lean_MessageData_arrayExpr_toMessageData___closed__1_value;
static const lean_ctor_object l_Lean_MessageData_arrayExpr_toMessageData___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_arrayExpr_toMessageData___closed__1_value)}};
static const lean_object* l_Lean_MessageData_arrayExpr_toMessageData___closed__2 = (const lean_object*)&l_Lean_MessageData_arrayExpr_toMessageData___closed__2_value;
static const lean_ctor_object l_Lean_MessageData_arrayExpr_toMessageData___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_arrayExpr_toMessageData___closed__2_value)}};
static const lean_object* l_Lean_MessageData_arrayExpr_toMessageData___closed__3 = (const lean_object*)&l_Lean_MessageData_arrayExpr_toMessageData___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_arrayExpr_toMessageData(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_arrayExpr_toMessageData___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__0 = (const lean_object*)&l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__0_value)}};
static const lean_object* l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__1 = (const lean_object*)&l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__1_value)}};
static const lean_object* l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__2 = (const lean_object*)&l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeArrayExpr___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeArrayExpr___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_MessageData_instCoeArrayExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_instCoeArrayExpr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_instCoeArrayExpr___closed__0 = (const lean_object*)&l_Lean_MessageData_instCoeArrayExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_MessageData_instCoeArrayExpr = (const lean_object*)&l_Lean_MessageData_instCoeArrayExpr___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_bracket(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_paren(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_sbracket(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_joinSep(lean_object*, lean_object*);
static const lean_string_object l_Lean_MessageData_ofList___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_Lean_MessageData_ofList___closed__0 = (const lean_object*)&l_Lean_MessageData_ofList___closed__0_value;
static const lean_ctor_object l_Lean_MessageData_ofList___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_ofList___closed__0_value)}};
static const lean_object* l_Lean_MessageData_ofList___closed__1 = (const lean_object*)&l_Lean_MessageData_ofList___closed__1_value;
static const lean_ctor_object l_Lean_MessageData_ofList___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_ofList___closed__1_value)}};
static const lean_object* l_Lean_MessageData_ofList___closed__2 = (const lean_object*)&l_Lean_MessageData_ofList___closed__2_value;
static const lean_string_object l_Lean_MessageData_ofList___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_MessageData_ofList___closed__3 = (const lean_object*)&l_Lean_MessageData_ofList___closed__3_value;
static const lean_ctor_object l_Lean_MessageData_ofList___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_ofList___closed__3_value)}};
static const lean_object* l_Lean_MessageData_ofList___closed__4 = (const lean_object*)&l_Lean_MessageData_ofList___closed__4_value;
static const lean_ctor_object l_Lean_MessageData_ofList___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_ofList___closed__4_value)}};
static const lean_object* l_Lean_MessageData_ofList___closed__5 = (const lean_object*)&l_Lean_MessageData_ofList___closed__5_value;
static const lean_ctor_object l_Lean_MessageData_ofList___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_MessageData_ofList___closed__6 = (const lean_object*)&l_Lean_MessageData_ofList___closed__6_value;
static const lean_ctor_object l_Lean_MessageData_ofList___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 8}, .m_objs = {((lean_object*)&l_Lean_MessageData_ofList___closed__5_value),((lean_object*)&l_Lean_MessageData_ofList___closed__6_value)}};
static const lean_object* l_Lean_MessageData_ofList___closed__7 = (const lean_object*)&l_Lean_MessageData_ofList___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_ofList(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_ofArray(lean_object*);
static const lean_string_object l_Lean_MessageData_orList___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 8, .m_data = "– none –"};
static const lean_object* l_Lean_MessageData_orList___closed__0 = (const lean_object*)&l_Lean_MessageData_orList___closed__0_value;
static const lean_ctor_object l_Lean_MessageData_orList___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_orList___closed__0_value)}};
static const lean_object* l_Lean_MessageData_orList___closed__1 = (const lean_object*)&l_Lean_MessageData_orList___closed__1_value;
static const lean_ctor_object l_Lean_MessageData_orList___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_orList___closed__1_value)}};
static const lean_object* l_Lean_MessageData_orList___closed__2 = (const lean_object*)&l_Lean_MessageData_orList___closed__2_value;
static const lean_string_object l_Lean_MessageData_orList___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " or "};
static const lean_object* l_Lean_MessageData_orList___closed__3 = (const lean_object*)&l_Lean_MessageData_orList___closed__3_value;
static const lean_ctor_object l_Lean_MessageData_orList___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_orList___closed__3_value)}};
static const lean_object* l_Lean_MessageData_orList___closed__4 = (const lean_object*)&l_Lean_MessageData_orList___closed__4_value;
static const lean_ctor_object l_Lean_MessageData_orList___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_orList___closed__4_value)}};
static const lean_object* l_Lean_MessageData_orList___closed__5 = (const lean_object*)&l_Lean_MessageData_orList___closed__5_value;
static const lean_string_object l_Lean_MessageData_orList___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ", or "};
static const lean_object* l_Lean_MessageData_orList___closed__6 = (const lean_object*)&l_Lean_MessageData_orList___closed__6_value;
static const lean_ctor_object l_Lean_MessageData_orList___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_orList___closed__6_value)}};
static const lean_object* l_Lean_MessageData_orList___closed__7 = (const lean_object*)&l_Lean_MessageData_orList___closed__7_value;
static const lean_ctor_object l_Lean_MessageData_orList___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_orList___closed__7_value)}};
static const lean_object* l_Lean_MessageData_orList___closed__8 = (const lean_object*)&l_Lean_MessageData_orList___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_orList(lean_object*);
static const lean_string_object l_Lean_MessageData_andList___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " and "};
static const lean_object* l_Lean_MessageData_andList___closed__0 = (const lean_object*)&l_Lean_MessageData_andList___closed__0_value;
static const lean_ctor_object l_Lean_MessageData_andList___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_andList___closed__0_value)}};
static const lean_object* l_Lean_MessageData_andList___closed__1 = (const lean_object*)&l_Lean_MessageData_andList___closed__1_value;
static const lean_ctor_object l_Lean_MessageData_andList___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_andList___closed__1_value)}};
static const lean_object* l_Lean_MessageData_andList___closed__2 = (const lean_object*)&l_Lean_MessageData_andList___closed__2_value;
static const lean_string_object l_Lean_MessageData_andList___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = ", and "};
static const lean_object* l_Lean_MessageData_andList___closed__3 = (const lean_object*)&l_Lean_MessageData_andList___closed__3_value;
static const lean_ctor_object l_Lean_MessageData_andList___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_andList___closed__3_value)}};
static const lean_object* l_Lean_MessageData_andList___closed__4 = (const lean_object*)&l_Lean_MessageData_andList___closed__4_value;
static const lean_ctor_object l_Lean_MessageData_andList___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_andList___closed__4_value)}};
static const lean_object* l_Lean_MessageData_andList___closed__5 = (const lean_object*)&l_Lean_MessageData_andList___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_andList(lean_object*);
static const lean_ctor_object l_Lean_MessageData_note___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 8}, .m_objs = {((lean_object*)&l_Lean_MessageData_ofList___closed__6_value),((lean_object*)&l_Lean_MessageData_ofList___closed__6_value)}};
static const lean_object* l_Lean_MessageData_note___closed__0 = (const lean_object*)&l_Lean_MessageData_note___closed__0_value;
static const lean_string_object l_Lean_MessageData_note___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Note: "};
static const lean_object* l_Lean_MessageData_note___closed__1 = (const lean_object*)&l_Lean_MessageData_note___closed__1_value;
static const lean_ctor_object l_Lean_MessageData_note___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_note___closed__1_value)}};
static const lean_object* l_Lean_MessageData_note___closed__2 = (const lean_object*)&l_Lean_MessageData_note___closed__2_value;
static const lean_ctor_object l_Lean_MessageData_note___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_note___closed__2_value)}};
static const lean_object* l_Lean_MessageData_note___closed__3 = (const lean_object*)&l_Lean_MessageData_note___closed__3_value;
static const lean_ctor_object l_Lean_MessageData_note___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 8}, .m_objs = {((lean_object*)&l_Lean_MessageData_note___closed__0_value),((lean_object*)&l_Lean_MessageData_note___closed__3_value)}};
static const lean_object* l_Lean_MessageData_note___closed__4 = (const lean_object*)&l_Lean_MessageData_note___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_note(lean_object*);
static const lean_string_object l_Lean_MessageData_hint_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Hint: "};
static const lean_object* l_Lean_MessageData_hint_x27___closed__0 = (const lean_object*)&l_Lean_MessageData_hint_x27___closed__0_value;
static const lean_ctor_object l_Lean_MessageData_hint_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MessageData_hint_x27___closed__0_value)}};
static const lean_object* l_Lean_MessageData_hint_x27___closed__1 = (const lean_object*)&l_Lean_MessageData_hint_x27___closed__1_value;
static const lean_ctor_object l_Lean_MessageData_hint_x27___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_hint_x27___closed__1_value)}};
static const lean_object* l_Lean_MessageData_hint_x27___closed__2 = (const lean_object*)&l_Lean_MessageData_hint_x27___closed__2_value;
static const lean_ctor_object l_Lean_MessageData_hint_x27___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 8}, .m_objs = {((lean_object*)&l_Lean_MessageData_note___closed__0_value),((lean_object*)&l_Lean_MessageData_hint_x27___closed__2_value)}};
static const lean_object* l_Lean_MessageData_hint_x27___closed__3 = (const lean_object*)&l_Lean_MessageData_hint_x27___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_hint_x27(lean_object*);
static const lean_closure_object l_Lean_MessageData_instCoeList___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_ofList, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_instCoeList___closed__0 = (const lean_object*)&l_Lean_MessageData_instCoeList___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_MessageData_instCoeList = (const lean_object*)&l_Lean_MessageData_instCoeList___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeListExpr___lam__0(lean_object*);
static const lean_closure_object l_Lean_MessageData_instCoeListExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_instCoeListExpr___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageData_instCoeListExpr___closed__0 = (const lean_object*)&l_Lean_MessageData_instCoeListExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_MessageData_instCoeListExpr = (const lean_object*)&l_Lean_MessageData_instCoeListExpr___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedBaseMessage_default___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBaseMessage_default(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBaseMessage___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBaseMessage(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instToJsonBaseMessage_toJson___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonPosition_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg___closed__0 = (const lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__0_value;
static const lean_string_object l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fileName"};
static const lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1 = (const lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1_value;
static const lean_string_object l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "pos"};
static const lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2 = (const lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2_value;
static const lean_string_object l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "endPos"};
static const lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3 = (const lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3_value;
static const lean_string_object l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "keepFullRange"};
static const lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4 = (const lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4_value;
static const lean_string_object l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "severity"};
static const lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5 = (const lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5_value;
static const lean_string_object l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "isSilent"};
static const lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6 = (const lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6_value;
static const lean_string_object l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "caption"};
static const lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7 = (const lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7_value;
static const lean_string_object l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "data"};
static const lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8 = (const lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8_value;
static const lean_closure_object l_Lean_instToJsonBaseMessage_toJson___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg___closed__9 = (const lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__9_value;
static const lean_array_object l_Lean_instToJsonBaseMessage_toJson___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg___closed__10 = (const lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonBaseMessage_toJson(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonBaseMessage___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToJsonBaseMessage(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_getStr_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__0 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__0_value;
static const lean_string_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "BaseMessage"};
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__1 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__1_value;
static const lean_ctor_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instImpl___closed__0_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(135, 105, 232, 242, 0, 63, 252, 70)}};
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__2 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__2_value;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__3;
static const lean_string_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__4 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__4_value;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5;
static const lean_ctor_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(67, 201, 140, 230, 1, 55, 95, 217)}};
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__6 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__6_value;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__8;
static const lean_string_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9_value;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__10;
static const lean_closure_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonPosition_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__11 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__11_value;
static const lean_closure_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Option_fromJson_x3f___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__11_value)} };
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__12 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__12_value;
static const lean_ctor_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(175, 67, 188, 228, 198, 126, 180, 88)}};
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__13 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__13_value;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__15;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__16;
static const lean_ctor_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(230, 71, 4, 163, 123, 133, 137, 84)}};
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__17 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__17_value;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__19;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__20;
static const lean_closure_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_getBool_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__21 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__21_value;
static const lean_ctor_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(98, 109, 20, 206, 1, 23, 246, 165)}};
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__22 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__22_value;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__24;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__25;
static const lean_ctor_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(220, 87, 21, 107, 78, 188, 130, 35)}};
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__26 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__26_value;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__28;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__29;
static const lean_ctor_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(6, 63, 220, 237, 219, 125, 166, 5)}};
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__30 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__30_value;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__32;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__33;
static const lean_ctor_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(42, 121, 35, 234, 39, 185, 10, 205)}};
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__34 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__34_value;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__36;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__37;
static const lean_ctor_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(157, 185, 242, 82, 251, 25, 14, 198)}};
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__38 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__38_value;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__40;
static lean_once_cell_t l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__41;
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonBaseMessage_fromJson___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonBaseMessage_fromJson(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage_fromJson___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_instToJsonSerialMessage_toJson_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonSerialMessage_toJson_spec__1(lean_object*, lean_object*);
static const lean_string_object l_Lean_instToJsonSerialMessage_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "kind"};
static const lean_object* l_Lean_instToJsonSerialMessage_toJson___closed__0 = (const lean_object*)&l_Lean_instToJsonSerialMessage_toJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToJsonSerialMessage_toJson(lean_object*);
static const lean_closure_object l_Lean_instToJsonSerialMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonSerialMessage_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToJsonSerialMessage___closed__0 = (const lean_object*)&l_Lean_instToJsonSerialMessage___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToJsonSerialMessage = (const lean_object*)&l_Lean_instToJsonSerialMessage___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__5___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_instFromJsonSerialMessage_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "SerialMessage"};
static const lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__0 = (const lean_object*)&l_Lean_instFromJsonSerialMessage_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_instFromJsonSerialMessage_fromJson___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instImpl___closed__0_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_instFromJsonSerialMessage_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instFromJsonSerialMessage_fromJson___closed__1_value_aux_0),((lean_object*)&l_Lean_instFromJsonSerialMessage_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(35, 10, 29, 109, 171, 11, 228, 164)}};
static const lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__1 = (const lean_object*)&l_Lean_instFromJsonSerialMessage_fromJson___closed__1_value;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__2;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__3;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__4;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__5;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__6;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__7;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__8;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__9;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__10;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__11;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__12;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__13;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__14;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__15;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__16;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__17;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__18;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__19;
static const lean_ctor_object l_Lean_instFromJsonSerialMessage_fromJson___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instToJsonSerialMessage_toJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 186, 66, 236, 16, 221, 215, 158)}};
static const lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__20 = (const lean_object*)&l_Lean_instFromJsonSerialMessage_fromJson___closed__20_value;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__21;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__22;
static lean_once_cell_t l_Lean_instFromJsonSerialMessage_fromJson___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instFromJsonSerialMessage_fromJson___closed__23;
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonSerialMessage_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonSerialMessage_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_instFromJsonSerialMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonSerialMessage_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonSerialMessage___closed__0 = (const lean_object*)&l_Lean_instFromJsonSerialMessage___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instFromJsonSerialMessage = (const lean_object*)&l_Lean_instFromJsonSerialMessage___closed__0_value;
static const lean_string_object l_Lean_errorNameSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_errorNameSuffix___closed__0 = (const lean_object*)&l_Lean_errorNameSuffix___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_errorNameSuffix = (const lean_object*)&l_Lean_errorNameSuffix___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_kindOfErrorName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_tagWithErrorName(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "nested"};
static const lean_object* l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix___closed__0 = (const lean_object*)&l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_stripNestedTags(lean_object*);
LEAN_EXPORT lean_object* l_Lean_errorNameOfKind_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_errorNameOfKind_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_errorName_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_errorName_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Message_errorName_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Message_errorName_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SerialMessage_toMessage(lean_object*);
static const lean_ctor_object l_Lean_SerialMessage_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instToJsonMessageSeverity_toJson___closed__2_value)}};
static const lean_object* l_Lean_SerialMessage_toString___closed__0 = (const lean_object*)&l_Lean_SerialMessage_toString___closed__0_value;
static const lean_ctor_object l_Lean_SerialMessage_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instToJsonMessageSeverity_toJson___closed__4_value)}};
static const lean_object* l_Lean_SerialMessage_toString___closed__1 = (const lean_object*)&l_Lean_SerialMessage_toString___closed__1_value;
static const lean_string_object l_Lean_SerialMessage_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":\n"};
static const lean_object* l_Lean_SerialMessage_toString___closed__2 = (const lean_object*)&l_Lean_SerialMessage_toString___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_SerialMessage_toString(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_SerialMessage_toString___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SerialMessage_instToString___lam__0(lean_object*);
static const lean_closure_object l_Lean_SerialMessage_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_SerialMessage_instToString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_SerialMessage_instToString___closed__0 = (const lean_object*)&l_Lean_SerialMessage_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_SerialMessage_instToString = (const lean_object*)&l_Lean_SerialMessage_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Message_kind(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Message_kind___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Message_isTrace(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Message_isTrace___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Message_serialize(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Message_serialize___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Message_toString(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Message_toString___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Message_toJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Message_toJson___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instInhabitedMessageLog_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedMessageLog_default___closed__0;
static lean_once_cell_t l_Lean_instInhabitedMessageLog_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedMessageLog_default___closed__1;
static lean_once_cell_t l_Lean_instInhabitedMessageLog_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedMessageLog_default___closed__2;
LEAN_EXPORT lean_object* l_Lean_instInhabitedMessageLog_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedMessageLog;
LEAN_EXPORT lean_object* l_Lean_MessageLog_empty;
LEAN_EXPORT lean_object* l_Lean_MessageLog_msgs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_msgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_reportedPlusUnreported(lean_object*);
LEAN_EXPORT uint8_t l_Lean_MessageLog_hasUnreported(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_hasUnreported___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_MessageLog_append_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_append(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_MessageLog_append_spec__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_MessageLog_instAppend___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageLog_append, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MessageLog_instAppend___closed__0 = (const lean_object*)&l_Lean_MessageLog_instAppend___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_MessageLog_instAppend = (const lean_object*)&l_Lean_MessageLog_instAppend___closed__0_value;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__1(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0_spec__1(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__4(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3(uint8_t, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3_spec__5(uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_MessageLog_hasErrors(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_hasErrors___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_markAllReported(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_MessageLog_errorsToWarnings___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_MessageLog_errorsToWarnings___closed__0 = (const lean_object*)&l_Lean_MessageLog_errorsToWarnings___closed__0_value;
static const lean_ctor_object l_Lean_MessageLog_errorsToWarnings___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageLog_errorsToWarnings___closed__0_value)}};
static const lean_object* l_Lean_MessageLog_errorsToWarnings___closed__1 = (const lean_object*)&l_Lean_MessageLog_errorsToWarnings___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_MessageLog_errorsToWarnings(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_errorsToInfos(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__2___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_getInfoMessages(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_getWarningMessages(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_toList(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_toList___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_toArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageLog_toArray___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_MessageData_nestD(lean_object*);
LEAN_EXPORT lean_object* l_Lean_indentD(lean_object*);
LEAN_EXPORT lean_object* l_Lean_indentExpr(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_formatExpensively(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_formatExpensively___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_inlineExpr_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_inlineExpr_spec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_inlineExpr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MessageData_formatAux___closed__1_value)}};
static const lean_object* l_Lean_inlineExpr___lam__0___closed__0 = (const lean_object*)&l_Lean_inlineExpr___lam__0___closed__0_value;
static const lean_string_object l_Lean_inlineExpr___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " `"};
static const lean_object* l_Lean_inlineExpr___lam__0___closed__1 = (const lean_object*)&l_Lean_inlineExpr___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_inlineExpr___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_inlineExpr___lam__0___closed__1_value)}};
static const lean_object* l_Lean_inlineExpr___lam__0___closed__2 = (const lean_object*)&l_Lean_inlineExpr___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_inlineExpr___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_inlineExpr___lam__0___closed__2_value)}};
static const lean_object* l_Lean_inlineExpr___lam__0___closed__3 = (const lean_object*)&l_Lean_inlineExpr___lam__0___closed__3_value;
static const lean_string_object l_Lean_inlineExpr___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "` "};
static const lean_object* l_Lean_inlineExpr___lam__0___closed__4 = (const lean_object*)&l_Lean_inlineExpr___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_inlineExpr___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_inlineExpr___lam__0___closed__4_value)}};
static const lean_object* l_Lean_inlineExpr___lam__0___closed__5 = (const lean_object*)&l_Lean_inlineExpr___lam__0___closed__5_value;
static const lean_ctor_object l_Lean_inlineExpr___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_inlineExpr___lam__0___closed__5_value)}};
static const lean_object* l_Lean_inlineExpr___lam__0___closed__6 = (const lean_object*)&l_Lean_inlineExpr___lam__0___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_inlineExpr___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_inlineExpr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_inlineExpr___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_inlineExpr___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_inlineExpr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_inlineExprTrailing___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_inlineExprTrailing___lam__0___closed__0 = (const lean_object*)&l_Lean_inlineExprTrailing___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_inlineExprTrailing___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_inlineExprTrailing___lam__0___closed__0_value)}};
static const lean_object* l_Lean_inlineExprTrailing___lam__0___closed__1 = (const lean_object*)&l_Lean_inlineExprTrailing___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_inlineExprTrailing___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_inlineExprTrailing___lam__0___closed__1_value)}};
static const lean_object* l_Lean_inlineExprTrailing___lam__0___closed__2 = (const lean_object*)&l_Lean_inlineExprTrailing___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing(lean_object*, lean_object*);
static const lean_string_object l_Lean_aquote___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "「"};
static const lean_object* l_Lean_aquote___closed__0 = (const lean_object*)&l_Lean_aquote___closed__0_value;
static const lean_ctor_object l_Lean_aquote___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_aquote___closed__0_value)}};
static const lean_object* l_Lean_aquote___closed__1 = (const lean_object*)&l_Lean_aquote___closed__1_value;
static const lean_ctor_object l_Lean_aquote___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_aquote___closed__1_value)}};
static const lean_object* l_Lean_aquote___closed__2 = (const lean_object*)&l_Lean_aquote___closed__2_value;
static const lean_string_object l_Lean_aquote___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "」"};
static const lean_object* l_Lean_aquote___closed__3 = (const lean_object*)&l_Lean_aquote___closed__3_value;
static const lean_ctor_object l_Lean_aquote___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_aquote___closed__3_value)}};
static const lean_object* l_Lean_aquote___closed__4 = (const lean_object*)&l_Lean_aquote___closed__4_value;
static const lean_ctor_object l_Lean_aquote___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_aquote___closed__4_value)}};
static const lean_object* l_Lean_aquote___closed__5 = (const lean_object*)&l_Lean_aquote___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_aquote(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instAddMessageContextOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___redArg___lam__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___redArg___lam__0___closed__2;
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_stringToMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_stringToMessageData___closed__0 = (const lean_object*)&l_Lean_stringToMessageData___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_stringToMessageData(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOfToFormat___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOfToFormat(lean_object*, lean_object*);
LEAN_EXPORT const lean_object* l_Lean_instToMessageDataExpr = (const lean_object*)&l_Lean_MessageData_instCoeExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToMessageDataLevel = (const lean_object*)&l_Lean_MessageData_instCoeLevel___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToMessageDataName = (const lean_object*)&l_Lean_MessageData_instCoeName___closed__0_value;
static const lean_closure_object l_Lean_instToMessageDataString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_stringToMessageData, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToMessageDataString___closed__0 = (const lean_object*)&l_Lean_instToMessageDataString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToMessageDataString = (const lean_object*)&l_Lean_instToMessageDataString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToMessageDataSyntax = (const lean_object*)&l_Lean_MessageData_instCoeSyntax___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToMessageDataTSyntax___redArg();
LEAN_EXPORT lean_object* l_Lean_instToMessageDataTSyntax___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataTSyntax(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataTSyntax___boxed(lean_object*);
LEAN_EXPORT const lean_object* l_Lean_instToMessageDataFormat = (const lean_object*)&l_Lean_MessageData_instCoeString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToMessageDataMVarId = (const lean_object*)&l_Lean_MessageData_instCoeMVarId___closed__0_value;
static const lean_closure_object l_Lean_instToMessageDataMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_instToMessageDataMessageData___closed__0 = (const lean_object*)&l_Lean_instToMessageDataMessageData___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToMessageDataMessageData = (const lean_object*)&l_Lean_instToMessageDataMessageData___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToMessageDataList___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataList(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataArray___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataSubarray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_instToMessageDataSubarray___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instToMessageDataSubarray___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_instToMessageDataSubarray___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToMessageDataSubarray___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_instToMessageDataSubarray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToMessageDataSubarray___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToMessageDataSubarray___redArg___closed__0 = (const lean_object*)&l_Lean_instToMessageDataSubarray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instToMessageDataSubarray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataSubarray(lean_object*, lean_object*);
static const lean_string_object l_Lean_instToMessageDataOption___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "some ("};
static const lean_object* l_Lean_instToMessageDataOption___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_instToMessageDataOption___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_instToMessageDataOption___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instToMessageDataOption___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Lean_instToMessageDataOption___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_instToMessageDataOption___redArg___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_instToMessageDataOption___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instToMessageDataOption___redArg___lam__0___closed__1_value)}};
static const lean_object* l_Lean_instToMessageDataOption___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_instToMessageDataOption___redArg___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_instToMessageDataOption___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_mkErrorStringWithPos___closed__4_value)}};
static const lean_object* l_Lean_instToMessageDataOption___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_instToMessageDataOption___redArg___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_instToMessageDataOption___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instToMessageDataOption___redArg___lam__0___closed__3_value)}};
static const lean_object* l_Lean_instToMessageDataOption___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_instToMessageDataOption___redArg___lam__0___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOption___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataProd___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataProd___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToMessageDataProd(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instToMessageDataOptionExpr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "<not-available>"};
static const lean_object* l_Lean_instToMessageDataOptionExpr___lam__0___closed__0 = (const lean_object*)&l_Lean_instToMessageDataOptionExpr___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_instToMessageDataOptionExpr___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instToMessageDataOptionExpr___lam__0___closed__0_value)}};
static const lean_object* l_Lean_instToMessageDataOptionExpr___lam__0___closed__1 = (const lean_object*)&l_Lean_instToMessageDataOptionExpr___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_instToMessageDataOptionExpr___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instToMessageDataOptionExpr___lam__0___closed__1_value)}};
static const lean_object* l_Lean_instToMessageDataOptionExpr___lam__0___closed__2 = (const lean_object*)&l_Lean_instToMessageDataOptionExpr___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOptionExpr___lam__0(lean_object*);
static const lean_closure_object l_Lean_instToMessageDataOptionExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToMessageDataOptionExpr___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToMessageDataOptionExpr___closed__0 = (const lean_object*)&l_Lean_instToMessageDataOptionExpr___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToMessageDataOptionExpr = (const lean_object*)&l_Lean_instToMessageDataOptionExpr___closed__0_value;
static const lean_string_object l_Lean_termM_x21___00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "termM!_"};
static const lean_object* l_Lean_termM_x21___00__closed__0 = (const lean_object*)&l_Lean_termM_x21___00__closed__0_value;
static const lean_ctor_object l_Lean_termM_x21___00__closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instImpl___closed__0_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_termM_x21___00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_termM_x21___00__closed__1_value_aux_0),((lean_object*)&l_Lean_termM_x21___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 254, 249, 246, 41, 222, 210, 184)}};
static const lean_object* l_Lean_termM_x21___00__closed__1 = (const lean_object*)&l_Lean_termM_x21___00__closed__1_value;
static const lean_string_object l_Lean_termM_x21___00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_Lean_termM_x21___00__closed__2 = (const lean_object*)&l_Lean_termM_x21___00__closed__2_value;
static const lean_ctor_object l_Lean_termM_x21___00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_termM_x21___00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_Lean_termM_x21___00__closed__3 = (const lean_object*)&l_Lean_termM_x21___00__closed__3_value;
static const lean_string_object l_Lean_termM_x21___00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "m!"};
static const lean_object* l_Lean_termM_x21___00__closed__4 = (const lean_object*)&l_Lean_termM_x21___00__closed__4_value;
static const lean_ctor_object l_Lean_termM_x21___00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_termM_x21___00__closed__4_value)}};
static const lean_object* l_Lean_termM_x21___00__closed__5 = (const lean_object*)&l_Lean_termM_x21___00__closed__5_value;
static const lean_string_object l_Lean_termM_x21___00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "interpolatedStr"};
static const lean_object* l_Lean_termM_x21___00__closed__6 = (const lean_object*)&l_Lean_termM_x21___00__closed__6_value;
static const lean_ctor_object l_Lean_termM_x21___00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_termM_x21___00__closed__6_value),LEAN_SCALAR_PTR_LITERAL(156, 58, 177, 246, 99, 11, 16, 252)}};
static const lean_object* l_Lean_termM_x21___00__closed__7 = (const lean_object*)&l_Lean_termM_x21___00__closed__7_value;
static const lean_string_object l_Lean_termM_x21___00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Lean_termM_x21___00__closed__8 = (const lean_object*)&l_Lean_termM_x21___00__closed__8_value;
static const lean_ctor_object l_Lean_termM_x21___00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_termM_x21___00__closed__8_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Lean_termM_x21___00__closed__9 = (const lean_object*)&l_Lean_termM_x21___00__closed__9_value;
static const lean_ctor_object l_Lean_termM_x21___00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Lean_termM_x21___00__closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_termM_x21___00__closed__10 = (const lean_object*)&l_Lean_termM_x21___00__closed__10_value;
static const lean_ctor_object l_Lean_termM_x21___00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_termM_x21___00__closed__7_value),((lean_object*)&l_Lean_termM_x21___00__closed__10_value)}};
static const lean_object* l_Lean_termM_x21___00__closed__11 = (const lean_object*)&l_Lean_termM_x21___00__closed__11_value;
static const lean_ctor_object l_Lean_termM_x21___00__closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Lean_termM_x21___00__closed__3_value),((lean_object*)&l_Lean_termM_x21___00__closed__5_value),((lean_object*)&l_Lean_termM_x21___00__closed__11_value)}};
static const lean_object* l_Lean_termM_x21___00__closed__12 = (const lean_object*)&l_Lean_termM_x21___00__closed__12_value;
static const lean_ctor_object l_Lean_termM_x21___00__closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_termM_x21___00__closed__1_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_Lean_termM_x21___00__closed__12_value)}};
static const lean_object* l_Lean_termM_x21___00__closed__13 = (const lean_object*)&l_Lean_termM_x21___00__closed__13_value;
LEAN_EXPORT const lean_object* l_Lean_termM_x21__ = (const lean_object*)&l_Lean_termM_x21___00__closed__13_value;
static lean_once_cell_t l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__0;
static const lean_ctor_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instImpl___closed__1_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value),LEAN_SCALAR_PTR_LITERAL(117, 193, 162, 252, 67, 31, 191, 159)}};
static const lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__1 = (const lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__1_value;
static const lean_ctor_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instImpl___closed__2_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__2 = (const lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__2_value;
static const lean_ctor_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instImpl___closed__2_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value)}};
static const lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__3 = (const lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__3_value;
static const lean_ctor_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__4 = (const lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__4_value;
static const lean_ctor_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__2_value),((lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__4_value)}};
static const lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__5 = (const lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__5_value;
static const lean_string_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "toMessageData"};
static const lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__6 = (const lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__6_value;
static lean_once_cell_t l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__7;
static const lean_ctor_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(214, 4, 57, 33, 167, 136, 170, 64)}};
static const lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__8 = (const lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__8_value;
static const lean_string_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "ToMessageData"};
static const lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__9 = (const lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__9_value;
static const lean_ctor_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instImpl___closed__0_00___x40_Lean_Message_4238524789____hygCtx___hyg_134__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__10_value_aux_0),((lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__9_value),LEAN_SCALAR_PTR_LITERAL(14, 83, 41, 225, 154, 14, 42, 20)}};
static const lean_ctor_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__10_value_aux_1),((lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(167, 56, 87, 160, 191, 253, 244, 156)}};
static const lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__10 = (const lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__10_value;
static const lean_ctor_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__11 = (const lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__11_value;
static const lean_ctor_object l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__12 = (const lean_object*)&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__12_value;
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_toMessageList___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\n\n"};
static const lean_object* l_Lean_toMessageList___closed__0 = (const lean_object*)&l_Lean_toMessageList___closed__0_value;
static lean_once_cell_t l_Lean_toMessageList___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_toMessageList___closed__1;
LEAN_EXPORT lean_object* l_Lean_toMessageList(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "(kernel) declaration type mismatch, '"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___lam__0___closed__0 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___lam__0___closed__1;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "' has type"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___lam__0___closed__2 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___lam__0___closed__3;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "\nbut it is expected to have type"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___lam__0___closed__4 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___lam__0___closed__5;
LEAN_EXPORT lean_object* l_Lean_Kernel_Exception_toMessageData___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__0;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__1;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "(kernel) unknown constant '"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__2 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__2_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__3;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__4 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__4_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__5;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "(kernel) constant has already been declared '"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__6 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__6_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__7;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "(kernel) declaration type mismatch"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__8 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__8_value;
static const lean_ctor_object l_Lean_Kernel_Exception_toMessageData___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__8_value)}};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__9 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__9_value;
static const lean_ctor_object l_Lean_Kernel_Exception_toMessageData___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__9_value)}};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__10 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__10_value;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "(kernel) declaration has metavariables '"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__11 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__11_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__12;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "(kernel) declaration has free variables '"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__13 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__13_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__14;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "', expression: "};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__15 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__15_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__16;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "(kernel) function expected"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__17 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__17_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__18;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "(kernel) type expected"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__19 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__19_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__20;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "(kernel) let-declaration type mismatch '"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__21 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__21_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__22;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "(kernel) type mismatch at"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__23 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__23_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__24;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "(kernel) application type mismatch"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__25 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__25_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__26;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "\nargument has type"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__27 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__27_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__28;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "\nbut function has type"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__29 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__29_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__30;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "(kernel) invalid projection"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__31 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__31_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__32;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "(kernel) type of theorem '"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__33 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__33_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__34;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "' is not a proposition"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__35 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__35_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__36;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "(kernel) "};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__37 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__37_value;
static lean_once_cell_t l_Lean_Kernel_Exception_toMessageData___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Kernel_Exception_toMessageData___closed__38;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "(kernel) deterministic timeout"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__39 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__39_value;
static const lean_ctor_object l_Lean_Kernel_Exception_toMessageData___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__39_value)}};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__40 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__40_value;
static const lean_ctor_object l_Lean_Kernel_Exception_toMessageData___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__40_value)}};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__41 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__41_value;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "(kernel) excessive memory consumption detected"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__42 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__42_value;
static const lean_ctor_object l_Lean_Kernel_Exception_toMessageData___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__42_value)}};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__43 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__43_value;
static const lean_ctor_object l_Lean_Kernel_Exception_toMessageData___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__43_value)}};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__44 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__44_value;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 91, .m_capacity = 91, .m_length = 90, .m_data = "(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__45 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__45_value;
static const lean_ctor_object l_Lean_Kernel_Exception_toMessageData___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__45_value)}};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__46 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__46_value;
static const lean_ctor_object l_Lean_Kernel_Exception_toMessageData___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__46_value)}};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__47 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__47_value;
static const lean_string_object l_Lean_Kernel_Exception_toMessageData___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "(kernel) interrupted"};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__48 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__48_value;
static const lean_ctor_object l_Lean_Kernel_Exception_toMessageData___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__48_value)}};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__49 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__49_value;
static const lean_ctor_object l_Lean_Kernel_Exception_toMessageData___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__49_value)}};
static const lean_object* l_Lean_Kernel_Exception_toMessageData___closed__50 = (const lean_object*)&l_Lean_Kernel_Exception_toMessageData___closed__50_value;
LEAN_EXPORT lean_object* l_Lean_Kernel_Exception_toMessageData(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_toTraceElem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_toTraceElem(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkErrorStringWithPos(lean_object* v_fileName_7_, lean_object* v_pos_8_, lean_object* v_msg_9_, lean_object* v_endPos_10_, lean_object* v_kind_11_, lean_object* v_name_12_){
_start:
{
lean_object* v___y_14_; lean_object* v___y_15_; lean_object* v___y_32_; lean_object* v___y_33_; lean_object* v___y_34_; lean_object* v___y_39_; lean_object* v___y_40_; lean_object* v___y_41_; lean_object* v___y_42_; lean_object* v___y_47_; lean_object* v___y_48_; lean_object* v___y_53_; uint8_t v___y_54_; lean_object* v___y_70_; 
if (!lean_is_scalar(v_endPos_10_))
{
lean_object* v_val_75_; lean_object* v_line_76_; lean_object* v_column_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v_val_75_ = lean_ctor_get(v_endPos_10_, 0);
v_line_76_ = lean_ctor_get(v_val_75_, 0);
v_column_77_ = lean_ctor_get(v_val_75_, 1);
v___x_78_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__5));
v___x_79_ = l_Nat_reprFast(v_line_76_);
v___x_80_ = lean_string_append(v___x_78_, v___x_79_);
lean_dec_ref(v___x_79_);
v___x_81_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__0));
v___x_82_ = lean_string_append(v___x_80_, v___x_81_);
v___x_83_ = l_Nat_reprFast(v_column_77_);
v___x_84_ = lean_string_append(v___x_82_, v___x_83_);
lean_dec_ref(v___x_83_);
v___y_70_ = v___x_84_;
goto v___jp_69_;
}
else
{
lean_object* v___x_74_; 
v___x_74_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__2));
v___y_70_ = v___x_74_;
goto v___jp_69_;
}
v___jp_13_:
{
lean_object* v_line_16_; lean_object* v_column_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v_line_16_ = lean_ctor_get(v_pos_8_, 0);
v_column_17_ = lean_ctor_get(v_pos_8_, 1);
v___x_18_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__0));
v___x_19_ = lean_string_append(v_fileName_7_, v___x_18_);
v___x_20_ = l_Nat_reprFast(v_line_16_);
v___x_21_ = lean_string_append(v___x_19_, v___x_20_);
lean_dec_ref(v___x_20_);
v___x_22_ = lean_string_append(v___x_21_, v___x_18_);
v___x_23_ = l_Nat_reprFast(v_column_17_);
v___x_24_ = lean_string_append(v___x_22_, v___x_23_);
lean_dec_ref(v___x_23_);
v___x_25_ = lean_string_append(v___x_24_, v___y_14_);
lean_dec_ref(v___y_14_);
v___x_26_ = lean_string_append(v___x_25_, v___x_18_);
v___x_27_ = lean_string_append(v___x_26_, v___y_15_);
lean_dec_ref(v___y_15_);
v___x_28_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__1));
v___x_29_ = lean_string_append(v___x_27_, v___x_28_);
v___x_30_ = lean_string_append(v___x_29_, v_msg_9_);
return v___x_30_;
}
v___jp_31_:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_35_ = lean_string_append(v___y_32_, v___y_34_);
lean_dec_ref(v___y_34_);
v___x_36_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__0));
v___x_37_ = lean_string_append(v___x_35_, v___x_36_);
v___y_14_ = v___y_33_;
v___y_15_ = v___x_37_;
goto v___jp_13_;
}
v___jp_38_:
{
lean_object* v___x_43_; 
lean_inc_ref(v___y_41_);
v___x_43_ = lean_string_append(v___y_41_, v___y_42_);
if (!lean_is_scalar(v___y_39_))
{
lean_object* v_val_45_; 
v_val_45_ = lean_ctor_get(v___y_39_, 0);
lean_inc(v_val_45_);
lean_dec_ref_known(v___y_39_, 1);
v___y_32_ = v___x_43_;
v___y_33_ = v___y_40_;
v___y_34_ = v_val_45_;
goto v___jp_31_;
}
else
{
lean_object* v___x_44_; 
v___x_44_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__2));
v___y_32_ = v___x_43_;
v___y_33_ = v___y_40_;
v___y_34_ = v___x_44_;
goto v___jp_31_;
}
}
v___jp_46_:
{
lean_object* v___x_49_; 
v___x_49_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__1));
if (!lean_is_scalar(v_kind_11_))
{
lean_object* v_val_51_; 
v_val_51_ = lean_ctor_get(v_kind_11_, 0);
v___y_39_ = v___y_48_;
v___y_40_ = v___y_47_;
v___y_41_ = v___x_49_;
v___y_42_ = v_val_51_;
goto v___jp_38_;
}
else
{
lean_object* v___x_50_; 
v___x_50_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__2));
v___y_39_ = v___y_48_;
v___y_40_ = v___y_47_;
v___y_41_ = v___x_49_;
v___y_42_ = v___x_50_;
goto v___jp_38_;
}
}
v___jp_52_:
{
if (!lean_is_scalar(v_name_12_))
{
lean_object* v_val_56_; lean_object* v___x_58_; uint8_t v_isShared_59_; uint8_t v_isSharedCheck_68_; 
v_val_56_ = lean_ctor_get(v_name_12_, 0);
v_isSharedCheck_68_ = !lean_is_exclusive(v_name_12_);
if (v_isSharedCheck_68_ == 0)
{
v___x_58_ = v_name_12_;
v_isShared_59_ = v_isSharedCheck_68_;
goto v_resetjp_57_;
}
else
{
lean_inc(v_val_56_);
lean_dec(v_name_12_);
v___x_58_ = lean_box(0);
v_isShared_59_ = v_isSharedCheck_68_;
goto v_resetjp_57_;
}
v_resetjp_57_:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_66_; 
v___x_60_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__3));
v___x_61_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_56_, v___y_54_);
v___x_62_ = lean_string_append(v___x_60_, v___x_61_);
lean_dec_ref(v___x_61_);
v___x_63_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__4));
v___x_64_ = lean_string_append(v___x_62_, v___x_63_);
if (v_isShared_59_ == 0)
{
lean_ctor_set(v___x_58_, 0, v___x_64_);
v___x_66_ = v___x_58_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v___x_64_);
v___x_66_ = v_reuseFailAlloc_67_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
v___y_47_ = v___y_53_;
v___y_48_ = v___x_66_;
goto v___jp_46_;
}
}
}
else
{
lean_object* v___x_55_; 
v___x_55_ = lean_box(0);
v___y_47_ = v___y_53_;
v___y_48_ = v___x_55_;
goto v___jp_46_;
}
}
v___jp_69_:
{
if (!lean_is_scalar(v_name_12_))
{
uint8_t v___x_73_; 
v___x_73_ = 1;
v___y_53_ = v___y_70_;
v___y_54_ = v___x_73_;
goto v___jp_52_;
}
else
{
if (!lean_is_scalar(v_kind_11_))
{
uint8_t v___x_72_; 
v___x_72_ = 1;
v___y_53_ = v___y_70_;
v___y_54_ = v___x_72_;
goto v___jp_52_;
}
else
{
lean_object* v___x_71_; 
v___x_71_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__2));
v___y_14_ = v___y_70_;
v___y_15_ = v___x_71_;
goto v___jp_13_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkErrorStringWithPos___boxed(lean_object* v_fileName_85_, lean_object* v_pos_86_, lean_object* v_msg_87_, lean_object* v_endPos_88_, lean_object* v_kind_89_, lean_object* v_name_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l_Lean_mkErrorStringWithPos(v_fileName_85_, v_pos_86_, v_msg_87_, v_endPos_88_, v_kind_89_, v_name_90_);
lean_dec(v_kind_89_);
lean_dec(v_endPos_88_);
lean_dec_ref(v_msg_87_);
lean_dec_ref(v_pos_86_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_ctorIdx___impl(uint8_t v_x_92_){
_start:
{
lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_93_ = lean_box(v_x_92_);
v___x_94_ = lean_obj_tag_nat(v___x_93_);
lean_dec(v___x_93_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_ctorIdx___impl___boxed(lean_object* v_x_95_){
_start:
{
uint8_t v_x_4__boxed_96_; lean_object* v_res_97_; 
v_x_4__boxed_96_ = lean_unbox(v_x_95_);
v_res_97_ = l_Lean_MessageSeverity_ctorIdx___impl(v_x_4__boxed_96_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_ctorElim___redArg(lean_object* v_k_98_){
_start:
{
lean_inc(v_k_98_);
return v_k_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_ctorElim___redArg___boxed(lean_object* v_k_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Lean_MessageSeverity_ctorElim___redArg(v_k_99_);
lean_dec(v_k_99_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_ctorElim(lean_object* v_motive_101_, lean_object* v_ctorIdx_102_, uint8_t v_t_103_, lean_object* v_h_104_, lean_object* v_k_105_){
_start:
{
lean_inc(v_k_105_);
return v_k_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_ctorElim___boxed(lean_object* v_motive_106_, lean_object* v_ctorIdx_107_, lean_object* v_t_108_, lean_object* v_h_109_, lean_object* v_k_110_){
_start:
{
uint8_t v_t_boxed_111_; lean_object* v_res_112_; 
v_t_boxed_111_ = lean_unbox(v_t_108_);
v_res_112_ = l_Lean_MessageSeverity_ctorElim(v_motive_106_, v_ctorIdx_107_, v_t_boxed_111_, v_h_109_, v_k_110_);
lean_dec(v_k_110_);
lean_dec(v_ctorIdx_107_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_information_elim___redArg(lean_object* v_information_113_){
_start:
{
lean_inc(v_information_113_);
return v_information_113_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_information_elim___redArg___boxed(lean_object* v_information_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l_Lean_MessageSeverity_information_elim___redArg(v_information_114_);
lean_dec(v_information_114_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_information_elim(lean_object* v_motive_116_, uint8_t v_t_117_, lean_object* v_h_118_, lean_object* v_information_119_){
_start:
{
lean_inc(v_information_119_);
return v_information_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_information_elim___boxed(lean_object* v_motive_120_, lean_object* v_t_121_, lean_object* v_h_122_, lean_object* v_information_123_){
_start:
{
uint8_t v_t_boxed_124_; lean_object* v_res_125_; 
v_t_boxed_124_ = lean_unbox(v_t_121_);
v_res_125_ = l_Lean_MessageSeverity_information_elim(v_motive_120_, v_t_boxed_124_, v_h_122_, v_information_123_);
lean_dec(v_information_123_);
return v_res_125_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_warning_elim___redArg(lean_object* v_warning_126_){
_start:
{
lean_inc(v_warning_126_);
return v_warning_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_warning_elim___redArg___boxed(lean_object* v_warning_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l_Lean_MessageSeverity_warning_elim___redArg(v_warning_127_);
lean_dec(v_warning_127_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_warning_elim(lean_object* v_motive_129_, uint8_t v_t_130_, lean_object* v_h_131_, lean_object* v_warning_132_){
_start:
{
lean_inc(v_warning_132_);
return v_warning_132_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_warning_elim___boxed(lean_object* v_motive_133_, lean_object* v_t_134_, lean_object* v_h_135_, lean_object* v_warning_136_){
_start:
{
uint8_t v_t_boxed_137_; lean_object* v_res_138_; 
v_t_boxed_137_ = lean_unbox(v_t_134_);
v_res_138_ = l_Lean_MessageSeverity_warning_elim(v_motive_133_, v_t_boxed_137_, v_h_135_, v_warning_136_);
lean_dec(v_warning_136_);
return v_res_138_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_error_elim___redArg(lean_object* v_error_139_){
_start:
{
lean_inc(v_error_139_);
return v_error_139_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_error_elim___redArg___boxed(lean_object* v_error_140_){
_start:
{
lean_object* v_res_141_; 
v_res_141_ = l_Lean_MessageSeverity_error_elim___redArg(v_error_140_);
lean_dec(v_error_140_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_error_elim(lean_object* v_motive_142_, uint8_t v_t_143_, lean_object* v_h_144_, lean_object* v_error_145_){
_start:
{
lean_inc(v_error_145_);
return v_error_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_error_elim___boxed(lean_object* v_motive_146_, lean_object* v_t_147_, lean_object* v_h_148_, lean_object* v_error_149_){
_start:
{
uint8_t v_t_boxed_150_; lean_object* v_res_151_; 
v_t_boxed_150_ = lean_unbox(v_t_147_);
v_res_151_ = l_Lean_MessageSeverity_error_elim(v_motive_146_, v_t_boxed_150_, v_h_148_, v_error_149_);
lean_dec(v_error_149_);
return v_res_151_;
}
}
static uint8_t _init_l_Lean_instInhabitedMessageSeverity_default(void){
_start:
{
uint8_t v___x_152_; 
v___x_152_ = 0;
return v___x_152_;
}
}
static uint8_t _init_l_Lean_instInhabitedMessageSeverity(void){
_start:
{
uint8_t v___x_153_; 
v___x_153_ = 0;
return v___x_153_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t v_x_154_, uint8_t v_y_155_){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; uint8_t v___x_160_; 
v___x_156_ = lean_box(v_x_154_);
v___x_157_ = lean_obj_tag_nat(v___x_156_);
lean_dec(v___x_156_);
v___x_158_ = lean_box(v_y_155_);
v___x_159_ = lean_obj_tag_nat(v___x_158_);
lean_dec(v___x_158_);
v___x_160_ = lean_nat_dec_eq(v___x_157_, v___x_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqMessageSeverity_beq___boxed(lean_object* v_x_161_, lean_object* v_y_162_){
_start:
{
uint8_t v_x_24__boxed_163_; uint8_t v_y_25__boxed_164_; uint8_t v_res_165_; lean_object* v_r_166_; 
v_x_24__boxed_163_ = lean_unbox(v_x_161_);
v_y_25__boxed_164_ = lean_unbox(v_y_162_);
v_res_165_ = l_Lean_instBEqMessageSeverity_beq(v_x_24__boxed_163_, v_y_25__boxed_164_);
v_r_166_ = lean_box(v_res_165_);
return v_r_166_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonMessageSeverity_toJson(uint8_t v_x_178_){
_start:
{
switch(v_x_178_)
{
case 0:
{
lean_object* v___x_179_; 
v___x_179_ = ((lean_object*)(l_Lean_instToJsonMessageSeverity_toJson___closed__1));
return v___x_179_;
}
case 1:
{
lean_object* v___x_180_; 
v___x_180_ = ((lean_object*)(l_Lean_instToJsonMessageSeverity_toJson___closed__3));
return v___x_180_;
}
case 2:
{
lean_object* v___x_181_; 
v___x_181_ = ((lean_object*)(l_Lean_instToJsonMessageSeverity_toJson___closed__5));
return v___x_181_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonMessageSeverity_toJson___boxed(lean_object* v_x_182_){
_start:
{
uint8_t v_x_67__boxed_183_; lean_object* v_res_184_; 
v_x_67__boxed_183_ = lean_unbox(v_x_182_);
v_res_184_ = l_Lean_instToJsonMessageSeverity_toJson(v_x_67__boxed_183_);
return v_res_184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonMessageSeverity_fromJson(lean_object* v_json_202_){
_start:
{
lean_object* v___x_203_; 
v___x_203_ = l_Lean_Json_getTag_x3f(v_json_202_);
if (!lean_is_scalar(v___x_203_))
{
lean_object* v_val_205_; lean_object* v___x_206_; uint8_t v___x_207_; 
v_val_205_ = lean_ctor_get(v___x_203_, 0);
lean_inc(v_val_205_);
lean_dec_ref_known(v___x_203_, 1);
v___x_206_ = ((lean_object*)(l_Lean_instToJsonMessageSeverity_toJson___closed__4));
v___x_207_ = lean_string_dec_eq(v_val_205_, v___x_206_);
if (v___x_207_ == 0)
{
lean_object* v___x_208_; uint8_t v___x_209_; 
v___x_208_ = ((lean_object*)(l_Lean_instToJsonMessageSeverity_toJson___closed__0));
v___x_209_ = lean_string_dec_eq(v_val_205_, v___x_208_);
if (v___x_209_ == 0)
{
lean_object* v___x_210_; uint8_t v___x_211_; 
v___x_210_ = ((lean_object*)(l_Lean_instToJsonMessageSeverity_toJson___closed__2));
v___x_211_ = lean_string_dec_eq(v_val_205_, v___x_210_);
lean_dec(v_val_205_);
if (v___x_211_ == 0)
{
lean_object* v___x_212_; 
v___x_212_ = ((lean_object*)(l_Lean_instFromJsonMessageSeverity_fromJson___closed__3));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_212_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_212_);
lean_dec_ref(v___x_212_);
return _res;
}
else
{
lean_object* v___x_213_; 
v___x_213_ = ((lean_object*)(l_Lean_instFromJsonMessageSeverity_fromJson___closed__4));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_213_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_213_);
lean_dec_ref(v___x_213_);
return _res;
}
}
else
{
lean_object* v___x_214_; 
lean_dec(v_val_205_);
v___x_214_ = ((lean_object*)(l_Lean_instFromJsonMessageSeverity_fromJson___closed__5));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_214_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_214_);
lean_dec_ref(v___x_214_);
return _res;
}
}
else
{
lean_object* v___x_215_; 
lean_dec(v_val_205_);
v___x_215_ = ((lean_object*)(l_Lean_instFromJsonMessageSeverity_fromJson___closed__6));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_215_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_215_);
lean_dec_ref(v___x_215_);
return _res;
}
}
else
{
lean_object* v___x_204_; 
v___x_204_ = ((lean_object*)(l_Lean_instFromJsonMessageSeverity_fromJson___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_204_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_204_);
lean_dec_ref(v___x_204_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonMessageSeverity_fromJson___boxed(lean_object* v_json_216_){
_start:
{
lean_object* v_res_217_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonMessageSeverity_fromJson(v_json_216_);
v_res_217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_217_, 0, _res.v0);
}
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_toString(uint8_t v_x_220_){
_start:
{
switch(v_x_220_)
{
case 0:
{
lean_object* v___x_221_; 
v___x_221_ = ((lean_object*)(l_Lean_instToJsonMessageSeverity_toJson___closed__0));
return v___x_221_;
}
case 1:
{
lean_object* v___x_222_; 
v___x_222_ = ((lean_object*)(l_Lean_instToJsonMessageSeverity_toJson___closed__2));
return v___x_222_;
}
case 2:
{
lean_object* v___x_223_; 
v___x_223_ = ((lean_object*)(l_Lean_instToJsonMessageSeverity_toJson___closed__4));
return v___x_223_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_toString___boxed(lean_object* v_x_224_){
_start:
{
uint8_t v_x_28__boxed_225_; lean_object* v_res_226_; 
v_x_28__boxed_225_ = lean_unbox(v_x_224_);
v_res_226_ = l_Lean_MessageSeverity_toString(v_x_28__boxed_225_);
return v_res_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorIdx___impl(uint8_t v_x_229_){
_start:
{
lean_object* v___x_230_; lean_object* v___x_231_; 
v___x_230_ = lean_box(v_x_229_);
v___x_231_ = lean_obj_tag_nat(v___x_230_);
lean_dec(v___x_230_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorIdx___impl___boxed(lean_object* v_x_232_){
_start:
{
uint8_t v_x_4__boxed_233_; lean_object* v_res_234_; 
v_x_4__boxed_233_ = lean_unbox(v_x_232_);
v_res_234_ = l_Lean_TraceResult_ctorIdx___impl(v_x_4__boxed_233_);
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorElim___redArg(lean_object* v_k_235_){
_start:
{
lean_inc(v_k_235_);
return v_k_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorElim___redArg___boxed(lean_object* v_k_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l_Lean_TraceResult_ctorElim___redArg(v_k_236_);
lean_dec(v_k_236_);
return v_res_237_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorElim(lean_object* v_motive_238_, lean_object* v_ctorIdx_239_, uint8_t v_t_240_, lean_object* v_h_241_, lean_object* v_k_242_){
_start:
{
lean_inc(v_k_242_);
return v_k_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorElim___boxed(lean_object* v_motive_243_, lean_object* v_ctorIdx_244_, lean_object* v_t_245_, lean_object* v_h_246_, lean_object* v_k_247_){
_start:
{
uint8_t v_t_boxed_248_; lean_object* v_res_249_; 
v_t_boxed_248_ = lean_unbox(v_t_245_);
v_res_249_ = l_Lean_TraceResult_ctorElim(v_motive_243_, v_ctorIdx_244_, v_t_boxed_248_, v_h_246_, v_k_247_);
lean_dec(v_k_247_);
lean_dec(v_ctorIdx_244_);
return v_res_249_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_success_elim___redArg(lean_object* v_success_250_){
_start:
{
lean_inc(v_success_250_);
return v_success_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_success_elim___redArg___boxed(lean_object* v_success_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l_Lean_TraceResult_success_elim___redArg(v_success_251_);
lean_dec(v_success_251_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_success_elim(lean_object* v_motive_253_, uint8_t v_t_254_, lean_object* v_h_255_, lean_object* v_success_256_){
_start:
{
lean_inc(v_success_256_);
return v_success_256_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_success_elim___boxed(lean_object* v_motive_257_, lean_object* v_t_258_, lean_object* v_h_259_, lean_object* v_success_260_){
_start:
{
uint8_t v_t_boxed_261_; lean_object* v_res_262_; 
v_t_boxed_261_ = lean_unbox(v_t_258_);
v_res_262_ = l_Lean_TraceResult_success_elim(v_motive_257_, v_t_boxed_261_, v_h_259_, v_success_260_);
lean_dec(v_success_260_);
return v_res_262_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_failure_elim___redArg(lean_object* v_failure_263_){
_start:
{
lean_inc(v_failure_263_);
return v_failure_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_failure_elim___redArg___boxed(lean_object* v_failure_264_){
_start:
{
lean_object* v_res_265_; 
v_res_265_ = l_Lean_TraceResult_failure_elim___redArg(v_failure_264_);
lean_dec(v_failure_264_);
return v_res_265_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_failure_elim(lean_object* v_motive_266_, uint8_t v_t_267_, lean_object* v_h_268_, lean_object* v_failure_269_){
_start:
{
lean_inc(v_failure_269_);
return v_failure_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_failure_elim___boxed(lean_object* v_motive_270_, lean_object* v_t_271_, lean_object* v_h_272_, lean_object* v_failure_273_){
_start:
{
uint8_t v_t_boxed_274_; lean_object* v_res_275_; 
v_t_boxed_274_ = lean_unbox(v_t_271_);
v_res_275_ = l_Lean_TraceResult_failure_elim(v_motive_270_, v_t_boxed_274_, v_h_272_, v_failure_273_);
lean_dec(v_failure_273_);
return v_res_275_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_error_elim___redArg(lean_object* v_error_276_){
_start:
{
lean_inc(v_error_276_);
return v_error_276_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_error_elim___redArg___boxed(lean_object* v_error_277_){
_start:
{
lean_object* v_res_278_; 
v_res_278_ = l_Lean_TraceResult_error_elim___redArg(v_error_277_);
lean_dec(v_error_277_);
return v_res_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_error_elim(lean_object* v_motive_279_, uint8_t v_t_280_, lean_object* v_h_281_, lean_object* v_error_282_){
_start:
{
lean_inc(v_error_282_);
return v_error_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_error_elim___boxed(lean_object* v_motive_283_, lean_object* v_t_284_, lean_object* v_h_285_, lean_object* v_error_286_){
_start:
{
uint8_t v_t_boxed_287_; lean_object* v_res_288_; 
v_t_boxed_287_ = lean_unbox(v_t_284_);
v_res_288_ = l_Lean_TraceResult_error_elim(v_motive_283_, v_t_boxed_287_, v_h_285_, v_error_286_);
lean_dec(v_error_286_);
return v_res_288_;
}
}
static uint8_t _init_l_Lean_instInhabitedTraceResult_default(void){
_start:
{
uint8_t v___x_289_; 
v___x_289_ = 0;
return v___x_289_;
}
}
static uint8_t _init_l_Lean_instInhabitedTraceResult(void){
_start:
{
uint8_t v___x_290_; 
v___x_290_ = 0;
return v___x_290_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqTraceResult_beq(uint8_t v_x_291_, uint8_t v_y_292_){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_293_ = lean_box(v_x_291_);
v___x_294_ = lean_obj_tag_nat(v___x_293_);
lean_dec(v___x_293_);
v___x_295_ = lean_box(v_y_292_);
v___x_296_ = lean_obj_tag_nat(v___x_295_);
lean_dec(v___x_295_);
v___x_297_ = lean_nat_dec_eq(v___x_294_, v___x_296_);
return v___x_297_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqTraceResult_beq___boxed(lean_object* v_x_298_, lean_object* v_y_299_){
_start:
{
uint8_t v_x_24__boxed_300_; uint8_t v_y_25__boxed_301_; uint8_t v_res_302_; lean_object* v_r_303_; 
v_x_24__boxed_300_ = lean_unbox(v_x_298_);
v_y_25__boxed_301_ = lean_unbox(v_y_299_);
v_res_302_ = l_Lean_instBEqTraceResult_beq(v_x_24__boxed_300_, v_y_25__boxed_301_);
v_r_303_ = lean_box(v_res_302_);
return v_r_303_;
}
}
static lean_object* _init_l_Lean_instReprTraceResult_repr___closed__6(void){
_start:
{
lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_315_ = lean_unsigned_to_nat(2u);
v___x_316_ = lean_nat_to_int(v___x_315_);
return v___x_316_;
}
}
static lean_object* _init_l_Lean_instReprTraceResult_repr___closed__7(void){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = lean_unsigned_to_nat(1u);
v___x_318_ = lean_nat_to_int(v___x_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprTraceResult_repr(uint8_t v_x_319_, lean_object* v_prec_320_){
_start:
{
lean_object* v___y_322_; lean_object* v___y_329_; lean_object* v___y_336_; 
switch(v_x_319_)
{
case 0:
{
lean_object* v___x_342_; uint8_t v___x_343_; 
v___x_342_ = lean_unsigned_to_nat(1024u);
v___x_343_ = lean_nat_dec_le(v___x_342_, v_prec_320_);
if (v___x_343_ == 0)
{
lean_object* v___x_344_; 
v___x_344_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__6, &l_Lean_instReprTraceResult_repr___closed__6_once, _init_l_Lean_instReprTraceResult_repr___closed__6);
v___y_322_ = v___x_344_;
goto v___jp_321_;
}
else
{
lean_object* v___x_345_; 
v___x_345_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__7, &l_Lean_instReprTraceResult_repr___closed__7_once, _init_l_Lean_instReprTraceResult_repr___closed__7);
v___y_322_ = v___x_345_;
goto v___jp_321_;
}
}
case 1:
{
lean_object* v___x_346_; uint8_t v___x_347_; 
v___x_346_ = lean_unsigned_to_nat(1024u);
v___x_347_ = lean_nat_dec_le(v___x_346_, v_prec_320_);
if (v___x_347_ == 0)
{
lean_object* v___x_348_; 
v___x_348_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__6, &l_Lean_instReprTraceResult_repr___closed__6_once, _init_l_Lean_instReprTraceResult_repr___closed__6);
v___y_329_ = v___x_348_;
goto v___jp_328_;
}
else
{
lean_object* v___x_349_; 
v___x_349_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__7, &l_Lean_instReprTraceResult_repr___closed__7_once, _init_l_Lean_instReprTraceResult_repr___closed__7);
v___y_329_ = v___x_349_;
goto v___jp_328_;
}
}
case 2:
{
lean_object* v___x_350_; uint8_t v___x_351_; 
v___x_350_ = lean_unsigned_to_nat(1024u);
v___x_351_ = lean_nat_dec_le(v___x_350_, v_prec_320_);
if (v___x_351_ == 0)
{
lean_object* v___x_352_; 
v___x_352_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__6, &l_Lean_instReprTraceResult_repr___closed__6_once, _init_l_Lean_instReprTraceResult_repr___closed__6);
v___y_336_ = v___x_352_;
goto v___jp_335_;
}
else
{
lean_object* v___x_353_; 
v___x_353_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__7, &l_Lean_instReprTraceResult_repr___closed__7_once, _init_l_Lean_instReprTraceResult_repr___closed__7);
v___y_336_ = v___x_353_;
goto v___jp_335_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_321_:
{
lean_object* v___x_323_; lean_object* v___x_324_; uint8_t v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_323_ = ((lean_object*)(l_Lean_instReprTraceResult_repr___closed__1));
lean_inc(v___y_322_);
v___x_324_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_324_, 0, v___y_322_);
lean_ctor_set(v___x_324_, 1, v___x_323_);
v___x_325_ = 0;
v___x_326_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_326_, 0, v___x_324_);
lean_ctor_set_uint8(v___x_326_, sizeof(void*)*1, v___x_325_);
v___x_327_ = l_Repr_addAppParen(v___x_326_, v_prec_320_);
return v___x_327_;
}
v___jp_328_:
{
lean_object* v___x_330_; lean_object* v___x_331_; uint8_t v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_330_ = ((lean_object*)(l_Lean_instReprTraceResult_repr___closed__3));
lean_inc(v___y_329_);
v___x_331_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_331_, 0, v___y_329_);
lean_ctor_set(v___x_331_, 1, v___x_330_);
v___x_332_ = 0;
v___x_333_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_333_, 0, v___x_331_);
lean_ctor_set_uint8(v___x_333_, sizeof(void*)*1, v___x_332_);
v___x_334_ = l_Repr_addAppParen(v___x_333_, v_prec_320_);
return v___x_334_;
}
v___jp_335_:
{
lean_object* v___x_337_; lean_object* v___x_338_; uint8_t v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_337_ = ((lean_object*)(l_Lean_instReprTraceResult_repr___closed__5));
lean_inc(v___y_336_);
v___x_338_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_338_, 0, v___y_336_);
lean_ctor_set(v___x_338_, 1, v___x_337_);
v___x_339_ = 0;
v___x_340_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_340_, 0, v___x_338_);
lean_ctor_set_uint8(v___x_340_, sizeof(void*)*1, v___x_339_);
v___x_341_ = l_Repr_addAppParen(v___x_340_, v_prec_320_);
return v___x_341_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprTraceResult_repr___boxed(lean_object* v_x_354_, lean_object* v_prec_355_){
_start:
{
uint8_t v_x_171__boxed_356_; lean_object* v_res_357_; 
v_x_171__boxed_356_ = lean_unbox(v_x_354_);
v_res_357_ = l_Lean_instReprTraceResult_repr(v_x_171__boxed_356_, v_prec_355_);
lean_dec(v_prec_355_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_toEmoji(uint8_t v_x_363_){
_start:
{
switch(v_x_363_)
{
case 0:
{
lean_object* v___x_364_; 
v___x_364_ = ((lean_object*)(l_Lean_TraceResult_toEmoji___closed__0));
return v___x_364_;
}
case 1:
{
lean_object* v___x_365_; 
v___x_365_ = ((lean_object*)(l_Lean_TraceResult_toEmoji___closed__1));
return v___x_365_;
}
case 2:
{
lean_object* v___x_366_; 
v___x_366_ = ((lean_object*)(l_Lean_TraceResult_toEmoji___closed__2));
return v___x_366_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_toEmoji___boxed(lean_object* v_x_367_){
_start:
{
uint8_t v_x_31__boxed_368_; lean_object* v_res_369_; 
v_x_31__boxed_368_ = lean_unbox(v_x_367_);
v_res_369_ = l_Lean_TraceResult_toEmoji(v_x_31__boxed_368_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorIdx___impl(lean_object* v_x_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = lean_obj_tag_nat(v_x_370_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorIdx___impl___boxed(lean_object* v_x_372_){
_start:
{
lean_object* v_res_373_; 
v_res_373_ = l_Lean_MessageData_ctorIdx___impl(v_x_372_);
lean_dec_ref(v_x_372_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorElim___redArg(lean_object* v_t_374_, lean_object* v_k_375_){
_start:
{
switch(lean_ptr_tag(v_t_374_))
{
case 0:
{
lean_object* v_a_376_; lean_object* v___x_377_; 
v_a_376_ = lean_ctor_get(v_t_374_, 0);
lean_inc(v_a_376_);
lean_dec_ref_known(v_t_374_, 1);
v___x_377_ = lean_apply_1(v_k_375_, v_a_376_);
return v___x_377_;
}
case 1:
{
lean_object* v_a_378_; lean_object* v___x_379_; 
v_a_378_ = lean_ctor_get(v_t_374_, 0);
lean_inc_ref(v_a_378_);
lean_dec_ref_known(v_t_374_, 1);
v___x_379_ = lean_apply_1(v_k_375_, v_a_378_);
return v___x_379_;
}
case 2:
{
lean_object* v_a_380_; lean_object* v___x_381_; 
v_a_380_ = lean_ctor_get(v_t_374_, 0);
lean_inc(v_a_380_);
lean_dec_ref_known(v_t_374_, 1);
v___x_381_ = lean_apply_1(v_k_375_, v_a_380_);
return v___x_381_;
}
case 6:
{
lean_object* v_a_382_; lean_object* v_a_383_; lean_object* v___x_384_; 
v_a_382_ = lean_ctor_get(v_t_374_, 0);
lean_inc(v_a_382_);
v_a_383_ = lean_ctor_get(v_t_374_, 1);
lean_inc_ref(v_a_383_);
lean_dec_ref_known(v_t_374_, 2);
v___x_384_ = lean_apply_2(v_k_375_, v_a_382_, v_a_383_);
return v___x_384_;
}
case 7:
{
lean_object* v_a_385_; lean_object* v___x_386_; 
v_a_385_ = lean_ctor_get(v_t_374_, 0);
lean_inc_ref(v_a_385_);
lean_dec_ref_known(v_t_374_, 1);
v___x_386_ = lean_apply_1(v_k_375_, v_a_385_);
return v___x_386_;
}
case 9:
{
lean_object* v_a_387_; lean_object* v_a_388_; lean_object* v___x_389_; 
v_a_387_ = lean_ctor_get(v_t_374_, 0);
lean_inc(v_a_387_);
v_a_388_ = lean_ctor_get(v_t_374_, 1);
lean_inc_ref(v_a_388_);
lean_dec_ref_known(v_t_374_, 2);
v___x_389_ = lean_apply_2(v_k_375_, v_a_387_, v_a_388_);
return v___x_389_;
}
case 10:
{
lean_object* v_data_390_; lean_object* v_msg_391_; lean_object* v_children_392_; lean_object* v___x_393_; 
v_data_390_ = lean_ctor_get(v_t_374_, 0);
lean_inc_ref(v_data_390_);
v_msg_391_ = lean_ctor_get(v_t_374_, 1);
lean_inc_ref(v_msg_391_);
v_children_392_ = lean_ctor_get(v_t_374_, 2);
lean_inc_ref(v_children_392_);
lean_dec_ref_known(v_t_374_, 3);
v___x_393_ = lean_apply_3(v_k_375_, v_data_390_, v_msg_391_, v_children_392_);
return v___x_393_;
}
case 12:
{
lean_object* v_a_394_; lean_object* v_a_395_; lean_object* v___x_396_; 
v_a_394_ = lean_ctor_get(v_t_374_, 0);
lean_inc(v_a_394_);
v_a_395_ = lean_ctor_get(v_t_374_, 1);
lean_inc_ref(v_a_395_);
lean_dec_ref_known(v_t_374_, 2);
v___x_396_ = lean_apply_2(v_k_375_, v_a_394_, v_a_395_);
return v___x_396_;
}
default: 
{
lean_object* v_a_397_; lean_object* v_a_398_; lean_object* v___x_399_; 
v_a_397_ = lean_ctor_get(v_t_374_, 0);
lean_inc_ref(v_a_397_);
v_a_398_ = lean_ctor_get(v_t_374_, 1);
lean_inc_ref(v_a_398_);
lean_dec_ref(v_t_374_);
v___x_399_ = lean_apply_2(v_k_375_, v_a_397_, v_a_398_);
return v___x_399_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorElim(lean_object* v_motive__1_400_, lean_object* v_ctorIdx_401_, lean_object* v_t_402_, lean_object* v_h_403_, lean_object* v_k_404_){
_start:
{
lean_object* v___x_405_; 
v___x_405_ = l_Lean_MessageData_ctorElim___redArg(v_t_402_, v_k_404_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorElim___boxed(lean_object* v_motive__1_406_, lean_object* v_ctorIdx_407_, lean_object* v_t_408_, lean_object* v_h_409_, lean_object* v_k_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l_Lean_MessageData_ctorElim(v_motive__1_406_, v_ctorIdx_407_, v_t_408_, v_h_409_, v_k_410_);
lean_dec(v_ctorIdx_407_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofFormat_elim___redArg(lean_object* v_t_412_, lean_object* v_ofFormat_413_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l_Lean_MessageData_ctorElim___redArg(v_t_412_, v_ofFormat_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofFormat_elim(lean_object* v_motive__1_415_, lean_object* v_t_416_, lean_object* v_h_417_, lean_object* v_ofFormat_418_){
_start:
{
lean_object* v___x_419_; 
v___x_419_ = l_Lean_MessageData_ctorElim___redArg(v_t_416_, v_ofFormat_418_);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofFormatWithInfos_elim___redArg(lean_object* v_t_420_, lean_object* v_ofFormatWithInfos_421_){
_start:
{
lean_object* v___x_422_; 
v___x_422_ = l_Lean_MessageData_ctorElim___redArg(v_t_420_, v_ofFormatWithInfos_421_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofFormatWithInfos_elim(lean_object* v_motive__1_423_, lean_object* v_t_424_, lean_object* v_h_425_, lean_object* v_ofFormatWithInfos_426_){
_start:
{
lean_object* v___x_427_; 
v___x_427_ = l_Lean_MessageData_ctorElim___redArg(v_t_424_, v_ofFormatWithInfos_426_);
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofGoal_elim___redArg(lean_object* v_t_428_, lean_object* v_ofGoal_429_){
_start:
{
lean_object* v___x_430_; 
v___x_430_ = l_Lean_MessageData_ctorElim___redArg(v_t_428_, v_ofGoal_429_);
return v___x_430_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofGoal_elim(lean_object* v_motive__1_431_, lean_object* v_t_432_, lean_object* v_h_433_, lean_object* v_ofGoal_434_){
_start:
{
lean_object* v___x_435_; 
v___x_435_ = l_Lean_MessageData_ctorElim___redArg(v_t_432_, v_ofGoal_434_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofWidget_elim___redArg(lean_object* v_t_436_, lean_object* v_ofWidget_437_){
_start:
{
lean_object* v___x_438_; 
v___x_438_ = l_Lean_MessageData_ctorElim___redArg(v_t_436_, v_ofWidget_437_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofWidget_elim(lean_object* v_motive__1_439_, lean_object* v_t_440_, lean_object* v_h_441_, lean_object* v_ofWidget_442_){
_start:
{
lean_object* v___x_443_; 
v___x_443_ = l_Lean_MessageData_ctorElim___redArg(v_t_440_, v_ofWidget_442_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withContext_elim___redArg(lean_object* v_t_444_, lean_object* v_withContext_445_){
_start:
{
lean_object* v___x_446_; 
v___x_446_ = l_Lean_MessageData_ctorElim___redArg(v_t_444_, v_withContext_445_);
return v___x_446_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withContext_elim(lean_object* v_motive__1_447_, lean_object* v_t_448_, lean_object* v_h_449_, lean_object* v_withContext_450_){
_start:
{
lean_object* v___x_451_; 
v___x_451_ = l_Lean_MessageData_ctorElim___redArg(v_t_448_, v_withContext_450_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withNamingContext_elim___redArg(lean_object* v_t_452_, lean_object* v_withNamingContext_453_){
_start:
{
lean_object* v___x_454_; 
v___x_454_ = l_Lean_MessageData_ctorElim___redArg(v_t_452_, v_withNamingContext_453_);
return v___x_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withNamingContext_elim(lean_object* v_motive__1_455_, lean_object* v_t_456_, lean_object* v_h_457_, lean_object* v_withNamingContext_458_){
_start:
{
lean_object* v___x_459_; 
v___x_459_ = l_Lean_MessageData_ctorElim___redArg(v_t_456_, v_withNamingContext_458_);
return v___x_459_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_nest_elim___redArg(lean_object* v_t_460_, lean_object* v_nest_461_){
_start:
{
lean_object* v___x_462_; 
v___x_462_ = l_Lean_MessageData_ctorElim___redArg(v_t_460_, v_nest_461_);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_nest_elim(lean_object* v_motive__1_463_, lean_object* v_t_464_, lean_object* v_h_465_, lean_object* v_nest_466_){
_start:
{
lean_object* v___x_467_; 
v___x_467_ = l_Lean_MessageData_ctorElim___redArg(v_t_464_, v_nest_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_group_elim___redArg(lean_object* v_t_468_, lean_object* v_group_469_){
_start:
{
lean_object* v___x_470_; 
v___x_470_ = l_Lean_MessageData_ctorElim___redArg(v_t_468_, v_group_469_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_group_elim(lean_object* v_motive__1_471_, lean_object* v_t_472_, lean_object* v_h_473_, lean_object* v_group_474_){
_start:
{
lean_object* v___x_475_; 
v___x_475_ = l_Lean_MessageData_ctorElim___redArg(v_t_472_, v_group_474_);
return v___x_475_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_compose_elim___redArg(lean_object* v_t_476_, lean_object* v_compose_477_){
_start:
{
lean_object* v___x_478_; 
v___x_478_ = l_Lean_MessageData_ctorElim___redArg(v_t_476_, v_compose_477_);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_compose_elim(lean_object* v_motive__1_479_, lean_object* v_t_480_, lean_object* v_h_481_, lean_object* v_compose_482_){
_start:
{
lean_object* v___x_483_; 
v___x_483_ = l_Lean_MessageData_ctorElim___redArg(v_t_480_, v_compose_482_);
return v___x_483_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_tagged_elim___redArg(lean_object* v_t_484_, lean_object* v_tagged_485_){
_start:
{
lean_object* v___x_486_; 
v___x_486_ = l_Lean_MessageData_ctorElim___redArg(v_t_484_, v_tagged_485_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_tagged_elim(lean_object* v_motive__1_487_, lean_object* v_t_488_, lean_object* v_h_489_, lean_object* v_tagged_490_){
_start:
{
lean_object* v___x_491_; 
v___x_491_ = l_Lean_MessageData_ctorElim___redArg(v_t_488_, v_tagged_490_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_trace_elim___redArg(lean_object* v_t_492_, lean_object* v_trace_493_){
_start:
{
lean_object* v___x_494_; 
v___x_494_ = l_Lean_MessageData_ctorElim___redArg(v_t_492_, v_trace_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_trace_elim(lean_object* v_motive__1_495_, lean_object* v_t_496_, lean_object* v_h_497_, lean_object* v_trace_498_){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = l_Lean_MessageData_ctorElim___redArg(v_t_496_, v_trace_498_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLazy_elim___redArg(lean_object* v_t_500_, lean_object* v_ofLazy_501_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l_Lean_MessageData_ctorElim___redArg(v_t_500_, v_ofLazy_501_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLazy_elim(lean_object* v_motive__1_503_, lean_object* v_t_504_, lean_object* v_h_505_, lean_object* v_ofLazy_506_){
_start:
{
lean_object* v___x_507_; 
v___x_507_ = l_Lean_MessageData_ctorElim___redArg(v_t_504_, v_ofLazy_506_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofOriginatingSyntax_elim___redArg(lean_object* v_t_508_, lean_object* v_ofOriginatingSyntax_509_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = l_Lean_MessageData_ctorElim___redArg(v_t_508_, v_ofOriginatingSyntax_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofOriginatingSyntax_elim(lean_object* v_motive__1_511_, lean_object* v_t_512_, lean_object* v_h_513_, lean_object* v_ofOriginatingSyntax_514_){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = l_Lean_MessageData_ctorElim___redArg(v_t_512_, v_ofOriginatingSyntax_514_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_lazy___lam__0(lean_object* v___x_527_, lean_object* v_onMissingContext_528_, lean_object* v_f_529_, lean_object* v_ctx_x3f_530_){
_start:
{
lean_object* v_msg_533_; 
if (!lean_is_scalar(v_ctx_x3f_530_))
{
lean_object* v_val_537_; lean_object* v___x_538_; 
lean_dec_ref(v_onMissingContext_528_);
v_val_537_ = lean_ctor_get(v_ctx_x3f_530_, 0);
lean_inc(v_val_537_);
lean_dec_ref_known(v_ctx_x3f_530_, 1);
v___x_538_ = lean_apply_2(v_f_529_, v_val_537_, lean_box(0));
v_msg_533_ = v___x_538_;
goto v___jp_532_;
}
else
{
lean_object* v___x_535_; lean_object* v___x_536_; 
lean_dec_ref(v_f_529_);
v___x_535_ = lean_box(0);
v___x_536_ = lean_apply_2(v_onMissingContext_528_, v___x_535_, lean_box(0));
v_msg_533_ = v___x_536_;
goto v___jp_532_;
}
v___jp_532_:
{
lean_object* v___x_534_; 
v___x_534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_534_, 0, v___x_527_);
lean_ctor_set(v___x_534_, 1, v_msg_533_);
return v___x_534_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_lazy___lam__0___boxed(lean_object* v___x_539_, lean_object* v_onMissingContext_540_, lean_object* v_f_541_, lean_object* v_ctx_x3f_542_, lean_object* v___y_543_){
_start:
{
lean_object* v_res_544_; 
v_res_544_ = l_Lean_MessageData_lazy___lam__0(v___x_539_, v_onMissingContext_540_, v_f_541_, v_ctx_x3f_542_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_lazy(lean_object* v_f_545_, lean_object* v_hasSyntheticSorry_546_, lean_object* v_onMissingContext_547_){
_start:
{
lean_object* v___x_548_; lean_object* v___f_549_; lean_object* v___x_550_; 
v___x_548_ = ((lean_object*)(l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
v___f_549_ = lean_alloc_closure((void*)(l_Lean_MessageData_lazy___lam__0___boxed), 5, 3);
lean_closure_set(v___f_549_, 0, v___x_548_);
lean_closure_set(v___f_549_, 1, v_onMissingContext_547_);
lean_closure_set(v___f_549_, 2, v_f_545_);
v___x_550_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_550_, 0, v___f_549_);
lean_ctor_set(v___x_550_, 1, v_hasSyntheticSorry_546_);
return v___x_550_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_hasTag(lean_object* v_p_551_, lean_object* v_x_552_){
_start:
{
switch(lean_ptr_tag(v_x_552_))
{
case 4:
{
lean_object* v_a_553_; 
v_a_553_ = lean_ctor_get(v_x_552_, 1);
lean_inc_ref(v_a_553_);
lean_dec_ref_known(v_x_552_, 2);
v_x_552_ = v_a_553_;
goto _start;
}
case 5:
{
lean_object* v_a_555_; 
v_a_555_ = lean_ctor_get(v_x_552_, 1);
lean_inc_ref(v_a_555_);
lean_dec_ref_known(v_x_552_, 2);
v_x_552_ = v_a_555_;
goto _start;
}
case 6:
{
lean_object* v_a_557_; 
v_a_557_ = lean_ctor_get(v_x_552_, 1);
lean_inc_ref(v_a_557_);
lean_dec_ref_known(v_x_552_, 2);
v_x_552_ = v_a_557_;
goto _start;
}
case 7:
{
lean_object* v_a_559_; 
v_a_559_ = lean_ctor_get(v_x_552_, 0);
lean_inc_ref(v_a_559_);
lean_dec_ref_known(v_x_552_, 1);
v_x_552_ = v_a_559_;
goto _start;
}
case 8:
{
lean_object* v_a_561_; lean_object* v_a_562_; uint8_t v___x_563_; 
v_a_561_ = lean_ctor_get(v_x_552_, 0);
lean_inc_ref(v_a_561_);
v_a_562_ = lean_ctor_get(v_x_552_, 1);
lean_inc_ref(v_a_562_);
lean_dec_ref_known(v_x_552_, 2);
lean_inc_ref(v_p_551_);
v___x_563_ = l_Lean_MessageData_hasTag(v_p_551_, v_a_561_);
if (v___x_563_ == 0)
{
v_x_552_ = v_a_562_;
goto _start;
}
else
{
lean_dec_ref(v_a_562_);
lean_dec_ref(v_p_551_);
return v___x_563_;
}
}
case 9:
{
lean_object* v_a_565_; lean_object* v_a_566_; lean_object* v___x_567_; uint8_t v___x_568_; 
v_a_565_ = lean_ctor_get(v_x_552_, 0);
lean_inc(v_a_565_);
v_a_566_ = lean_ctor_get(v_x_552_, 1);
lean_inc_ref(v_a_566_);
lean_dec_ref_known(v_x_552_, 2);
lean_inc_ref(v_p_551_);
v___x_567_ = lean_apply_1(v_p_551_, v_a_565_);
v___x_568_ = lean_unbox(v___x_567_);
if (v___x_568_ == 0)
{
v_x_552_ = v_a_566_;
goto _start;
}
else
{
uint8_t v___x_570_; 
lean_dec_ref(v_a_566_);
lean_dec_ref(v_p_551_);
v___x_570_ = lean_unbox(v___x_567_);
return v___x_570_;
}
}
case 10:
{
lean_object* v_data_571_; lean_object* v_msg_572_; lean_object* v_children_573_; lean_object* v_cls_574_; lean_object* v___x_575_; uint8_t v___x_576_; 
v_data_571_ = lean_ctor_get(v_x_552_, 0);
lean_inc_ref(v_data_571_);
v_msg_572_ = lean_ctor_get(v_x_552_, 1);
lean_inc_ref(v_msg_572_);
v_children_573_ = lean_ctor_get(v_x_552_, 2);
lean_inc_ref(v_children_573_);
lean_dec_ref_known(v_x_552_, 3);
v_cls_574_ = lean_ctor_get(v_data_571_, 0);
lean_inc(v_cls_574_);
lean_dec_ref(v_data_571_);
lean_inc_ref(v_p_551_);
v___x_575_ = lean_apply_1(v_p_551_, v_cls_574_);
v___x_576_ = lean_unbox(v___x_575_);
if (v___x_576_ == 0)
{
uint8_t v___x_577_; 
lean_inc_ref(v_p_551_);
v___x_577_ = l_Lean_MessageData_hasTag(v_p_551_, v_msg_572_);
if (v___x_577_ == 0)
{
lean_object* v___x_578_; lean_object* v___x_579_; uint8_t v___x_580_; 
v___x_578_ = lean_unsigned_to_nat(0u);
v___x_579_ = lean_array_get_size(v_children_573_);
v___x_580_ = lean_nat_dec_lt(v___x_578_, v___x_579_);
if (v___x_580_ == 0)
{
lean_dec_ref(v_children_573_);
lean_dec_ref(v_p_551_);
return v___x_580_;
}
else
{
if (v___x_580_ == 0)
{
lean_dec_ref(v_children_573_);
lean_dec_ref(v_p_551_);
return v___x_580_;
}
else
{
size_t v___x_581_; size_t v___x_582_; uint8_t v___x_583_; 
v___x_581_ = ((size_t)0ULL);
v___x_582_ = lean_usize_of_nat(v___x_579_);
v___x_583_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MessageData_hasTag_spec__0(v_p_551_, v_children_573_, v___x_581_, v___x_582_);
lean_dec_ref(v_children_573_);
return v___x_583_;
}
}
}
else
{
lean_dec_ref(v_children_573_);
lean_dec_ref(v_p_551_);
return v___x_577_;
}
}
else
{
uint8_t v___x_584_; 
lean_dec_ref(v_children_573_);
lean_dec_ref(v_msg_572_);
lean_dec_ref(v_p_551_);
v___x_584_ = lean_unbox(v___x_575_);
return v___x_584_;
}
}
case 12:
{
lean_object* v_a_585_; 
v_a_585_ = lean_ctor_get(v_x_552_, 1);
lean_inc_ref(v_a_585_);
lean_dec_ref_known(v_x_552_, 2);
v_x_552_ = v_a_585_;
goto _start;
}
default: 
{
uint8_t v___x_587_; 
lean_dec_ref(v_x_552_);
lean_dec_ref(v_p_551_);
v___x_587_ = 0;
return v___x_587_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MessageData_hasTag_spec__0(lean_object* v_p_588_, lean_object* v_as_589_, size_t v_i_590_, size_t v_stop_591_){
_start:
{
uint8_t v___x_592_; 
v___x_592_ = lean_usize_dec_eq(v_i_590_, v_stop_591_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; uint8_t v___x_594_; 
v___x_593_ = lean_array_uget_borrowed(v_as_589_, v_i_590_);
lean_inc(v___x_593_);
lean_inc_ref(v_p_588_);
v___x_594_ = l_Lean_MessageData_hasTag(v_p_588_, v___x_593_);
if (v___x_594_ == 0)
{
size_t v___x_595_; size_t v___x_596_; 
v___x_595_ = ((size_t)1ULL);
v___x_596_ = lean_usize_add(v_i_590_, v___x_595_);
v_i_590_ = v___x_596_;
goto _start;
}
else
{
lean_dec_ref(v_p_588_);
return v___x_594_;
}
}
else
{
uint8_t v___x_598_; 
lean_dec_ref(v_p_588_);
v___x_598_ = 0;
return v___x_598_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MessageData_hasTag_spec__0___boxed(lean_object* v_p_599_, lean_object* v_as_600_, lean_object* v_i_601_, lean_object* v_stop_602_){
_start:
{
size_t v_i_boxed_603_; size_t v_stop_boxed_604_; uint8_t v_res_605_; lean_object* v_r_606_; 
v_i_boxed_603_ = lean_unbox_usize(v_i_601_);
lean_dec(v_i_601_);
v_stop_boxed_604_ = lean_unbox_usize(v_stop_602_);
lean_dec(v_stop_602_);
v_res_605_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MessageData_hasTag_spec__0(v_p_599_, v_as_600_, v_i_boxed_603_, v_stop_boxed_604_);
lean_dec_ref(v_as_600_);
v_r_606_ = lean_box(v_res_605_);
return v_r_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_hasTag___boxed(lean_object* v_p_607_, lean_object* v_x_608_){
_start:
{
uint8_t v_res_609_; lean_object* v_r_610_; 
v_res_609_ = l_Lean_MessageData_hasTag(v_p_607_, v_x_608_);
v_r_610_ = lean_box(v_res_609_);
return v_r_610_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_kind(lean_object* v_x_611_){
_start:
{
switch(lean_ptr_tag(v_x_611_))
{
case 4:
{
lean_object* v_a_612_; 
v_a_612_ = lean_ctor_get(v_x_611_, 1);
v_x_611_ = v_a_612_;
goto _start;
}
case 5:
{
lean_object* v_a_614_; 
v_a_614_ = lean_ctor_get(v_x_611_, 1);
v_x_611_ = v_a_614_;
goto _start;
}
case 9:
{
lean_object* v_a_616_; 
v_a_616_ = lean_ctor_get(v_x_611_, 0);
lean_inc(v_a_616_);
return v_a_616_;
}
case 10:
{
lean_object* v_data_617_; lean_object* v_cls_618_; 
v_data_617_ = lean_ctor_get(v_x_611_, 0);
v_cls_618_ = lean_ctor_get(v_data_617_, 0);
lean_inc(v_cls_618_);
return v_cls_618_;
}
case 12:
{
lean_object* v_a_619_; 
v_a_619_ = lean_ctor_get(v_x_611_, 1);
v_x_611_ = v_a_619_;
goto _start;
}
default: 
{
lean_object* v___x_621_; 
v___x_621_ = lean_box(0);
return v___x_621_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_kind___boxed(lean_object* v_x_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Lean_MessageData_kind(v_x_622_);
lean_dec_ref(v_x_622_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_originatingSyntax_x3f(lean_object* v_x_624_){
_start:
{
if (lean_ptr_tag(v_x_624_) == 12)
{
lean_object* v_a_625_; lean_object* v_a_626_; lean_object* v___x_628_; uint8_t v_isShared_629_; uint8_t v_isSharedCheck_634_; 
v_a_625_ = lean_ctor_get(v_x_624_, 0);
v_a_626_ = lean_ctor_get(v_x_624_, 1);
v_isSharedCheck_634_ = !lean_is_exclusive(v_x_624_);
if (v_isSharedCheck_634_ == 0)
{
v___x_628_ = v_x_624_;
v_isShared_629_ = v_isSharedCheck_634_;
goto v_resetjp_627_;
}
else
{
lean_inc(v_a_626_);
lean_inc(v_a_625_);
lean_dec(v_x_624_);
v___x_628_ = lean_box(0);
v_isShared_629_ = v_isSharedCheck_634_;
goto v_resetjp_627_;
}
v_resetjp_627_:
{
lean_object* v___x_630_; lean_object* v___x_632_; 
v___x_630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_630_, 0, v_a_625_);
if (v_isShared_629_ == 0)
{
lean_ctor_set_tag(v___x_628_, 0);
lean_ctor_set(v___x_628_, 0, v___x_630_);
v___x_632_ = v___x_628_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v___x_630_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v_a_626_);
v___x_632_ = v_reuseFailAlloc_633_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
return v___x_632_;
}
}
}
else
{
lean_object* v___x_635_; lean_object* v___x_636_; 
v___x_635_ = lean_box(0);
v___x_636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_635_);
lean_ctor_set(v___x_636_, 1, v_x_624_);
return v___x_636_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_isTrace(lean_object* v_x_637_){
_start:
{
switch(lean_ptr_tag(v_x_637_))
{
case 4:
{
lean_object* v_a_638_; 
v_a_638_ = lean_ctor_get(v_x_637_, 1);
v_x_637_ = v_a_638_;
goto _start;
}
case 5:
{
lean_object* v_a_640_; 
v_a_640_ = lean_ctor_get(v_x_637_, 1);
v_x_637_ = v_a_640_;
goto _start;
}
case 9:
{
lean_object* v_a_642_; 
v_a_642_ = lean_ctor_get(v_x_637_, 1);
v_x_637_ = v_a_642_;
goto _start;
}
case 10:
{
uint8_t v___x_644_; 
v___x_644_ = 1;
return v___x_644_;
}
case 12:
{
lean_object* v_a_645_; 
v_a_645_ = lean_ctor_get(v_x_637_, 1);
v_x_637_ = v_a_645_;
goto _start;
}
default: 
{
uint8_t v___x_647_; 
v___x_647_ = 0;
return v___x_647_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_isTrace___boxed(lean_object* v_x_648_){
_start:
{
uint8_t v_res_649_; lean_object* v_r_650_; 
v_res_649_ = l_Lean_MessageData_isTrace(v_x_648_);
lean_dec_ref(v_x_648_);
v_r_650_ = lean_box(v_res_649_);
return v_r_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_composePreservingKind(lean_object* v_x_651_, lean_object* v_x_652_){
_start:
{
switch(lean_ptr_tag(v_x_651_))
{
case 4:
{
lean_object* v_a_653_; lean_object* v_a_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_662_; 
v_a_653_ = lean_ctor_get(v_x_651_, 0);
v_a_654_ = lean_ctor_get(v_x_651_, 1);
v_isSharedCheck_662_ = !lean_is_exclusive(v_x_651_);
if (v_isSharedCheck_662_ == 0)
{
v___x_656_ = v_x_651_;
v_isShared_657_ = v_isSharedCheck_662_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_a_654_);
lean_inc(v_a_653_);
lean_dec(v_x_651_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_662_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v___x_658_; lean_object* v___x_660_; 
v___x_658_ = l_Lean_MessageData_composePreservingKind(v_a_654_, v_x_652_);
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 1, v___x_658_);
v___x_660_ = v___x_656_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v_a_653_);
lean_ctor_set(v_reuseFailAlloc_661_, 1, v___x_658_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
}
case 5:
{
lean_object* v_a_663_; lean_object* v_a_664_; lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_672_; 
v_a_663_ = lean_ctor_get(v_x_651_, 0);
v_a_664_ = lean_ctor_get(v_x_651_, 1);
v_isSharedCheck_672_ = !lean_is_exclusive(v_x_651_);
if (v_isSharedCheck_672_ == 0)
{
v___x_666_ = v_x_651_;
v_isShared_667_ = v_isSharedCheck_672_;
goto v_resetjp_665_;
}
else
{
lean_inc(v_a_664_);
lean_inc(v_a_663_);
lean_dec(v_x_651_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_672_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
lean_object* v___x_668_; lean_object* v___x_670_; 
v___x_668_ = l_Lean_MessageData_composePreservingKind(v_a_664_, v_x_652_);
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 1, v___x_668_);
v___x_670_ = v___x_666_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v_a_663_);
lean_ctor_set(v_reuseFailAlloc_671_, 1, v___x_668_);
v___x_670_ = v_reuseFailAlloc_671_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
return v___x_670_;
}
}
}
case 9:
{
lean_object* v_a_673_; lean_object* v_a_674_; lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_682_; 
v_a_673_ = lean_ctor_get(v_x_651_, 0);
v_a_674_ = lean_ctor_get(v_x_651_, 1);
v_isSharedCheck_682_ = !lean_is_exclusive(v_x_651_);
if (v_isSharedCheck_682_ == 0)
{
v___x_676_ = v_x_651_;
v_isShared_677_ = v_isSharedCheck_682_;
goto v_resetjp_675_;
}
else
{
lean_inc(v_a_674_);
lean_inc(v_a_673_);
lean_dec(v_x_651_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_682_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v___x_679_; 
if (v_isShared_677_ == 0)
{
lean_ctor_set_tag(v___x_676_, 8);
lean_ctor_set(v___x_676_, 1, v_x_652_);
lean_ctor_set(v___x_676_, 0, v_a_674_);
v___x_679_ = v___x_676_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v_a_674_);
lean_ctor_set(v_reuseFailAlloc_681_, 1, v_x_652_);
v___x_679_ = v_reuseFailAlloc_681_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
lean_object* v___x_680_; 
v___x_680_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_680_, 0, v_a_673_);
lean_ctor_set(v___x_680_, 1, v___x_679_);
return v___x_680_;
}
}
}
case 12:
{
lean_object* v_a_683_; lean_object* v_a_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_692_; 
v_a_683_ = lean_ctor_get(v_x_651_, 0);
v_a_684_ = lean_ctor_get(v_x_651_, 1);
v_isSharedCheck_692_ = !lean_is_exclusive(v_x_651_);
if (v_isSharedCheck_692_ == 0)
{
v___x_686_ = v_x_651_;
v_isShared_687_ = v_isSharedCheck_692_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_a_684_);
lean_inc(v_a_683_);
lean_dec(v_x_651_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_692_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___x_688_; lean_object* v___x_690_; 
v___x_688_ = l_Lean_MessageData_composePreservingKind(v_a_684_, v_x_652_);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 1, v___x_688_);
v___x_690_ = v___x_686_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v_a_683_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v___x_688_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
default: 
{
lean_object* v___x_693_; 
v___x_693_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_693_, 0, v_x_651_);
lean_ctor_set(v___x_693_, 1, v_x_652_);
return v___x_693_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_mkPPContext(lean_object* v_nCtx_695_, lean_object* v_ctx_696_){
_start:
{
lean_object* v_env_697_; lean_object* v_mctx_698_; lean_object* v_lctx_699_; lean_object* v_opts_700_; lean_object* v_currNamespace_701_; lean_object* v_openDecls_702_; lean_object* v___x_703_; 
v_env_697_ = lean_ctor_get(v_ctx_696_, 0);
v_mctx_698_ = lean_ctor_get(v_ctx_696_, 1);
v_lctx_699_ = lean_ctor_get(v_ctx_696_, 2);
v_opts_700_ = lean_ctor_get(v_ctx_696_, 3);
v_currNamespace_701_ = lean_ctor_get(v_nCtx_695_, 0);
v_openDecls_702_ = lean_ctor_get(v_nCtx_695_, 1);
lean_inc(v_openDecls_702_);
lean_inc(v_currNamespace_701_);
lean_inc_ref(v_opts_700_);
lean_inc_ref(v_lctx_699_);
lean_inc_ref(v_mctx_698_);
lean_inc_ref(v_env_697_);
v___x_703_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_703_, 0, v_env_697_);
lean_ctor_set(v___x_703_, 1, v_mctx_698_);
lean_ctor_set(v___x_703_, 2, v_lctx_699_);
lean_ctor_set(v___x_703_, 3, v_opts_700_);
lean_ctor_set(v___x_703_, 4, v_currNamespace_701_);
lean_ctor_set(v___x_703_, 5, v_openDecls_702_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_mkPPContext___boxed(lean_object* v_nCtx_704_, lean_object* v_ctx_705_){
_start:
{
lean_object* v_res_706_; 
v_res_706_ = l_Lean_MessageData_mkPPContext(v_nCtx_704_, v_ctx_705_);
lean_dec_ref(v_ctx_705_);
lean_dec_ref(v_nCtx_704_);
return v_res_706_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_ofSyntax___lam__0(lean_object* v_x_707_){
_start:
{
uint8_t v___x_708_; 
v___x_708_ = 0;
return v___x_708_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofSyntax___lam__0___boxed(lean_object* v_x_709_){
_start:
{
uint8_t v_res_710_; lean_object* v_r_711_; 
v_res_710_ = l_Lean_MessageData_ofSyntax___lam__0(v_x_709_);
lean_dec_ref(v_x_709_);
v_r_711_ = lean_box(v_res_710_);
return v_r_711_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofSyntax___lam__1(lean_object* v___x_712_, lean_object* v_stx_713_, lean_object* v_ctx_x3f_714_){
_start:
{
lean_object* v_fmt_717_; 
if (!lean_is_scalar(v_ctx_x3f_714_))
{
lean_object* v_val_725_; lean_object* v___x_726_; 
v_val_725_ = lean_ctor_get(v_ctx_x3f_714_, 0);
lean_inc(v_val_725_);
lean_dec_ref_known(v_ctx_x3f_714_, 1);
v___x_726_ = l_Lean_ppTerm(v_val_725_, v_stx_713_);
v_fmt_717_ = v___x_726_;
goto v___jp_716_;
}
else
{
lean_object* v___x_722_; uint8_t v___x_723_; lean_object* v___x_724_; 
v___x_722_ = lean_box(0);
v___x_723_ = 0;
v___x_724_ = l_Lean_Syntax_formatStx(v_stx_713_, v___x_722_, v___x_723_);
v_fmt_717_ = v___x_724_;
goto v___jp_716_;
}
v___jp_716_:
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v_msg_720_; lean_object* v___x_721_; 
v___x_718_ = lean_box(1);
v___x_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_719_, 0, v_fmt_717_);
lean_ctor_set(v___x_719_, 1, v___x_718_);
v_msg_720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_msg_720_, 0, v___x_719_);
v___x_721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_721_, 0, v___x_712_);
lean_ctor_set(v___x_721_, 1, v_msg_720_);
return v___x_721_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofSyntax___lam__1___boxed(lean_object* v___x_727_, lean_object* v_stx_728_, lean_object* v_ctx_x3f_729_, lean_object* v___y_730_){
_start:
{
lean_object* v_res_731_; 
v_res_731_ = l_Lean_MessageData_ofSyntax___lam__1(v___x_727_, v_stx_728_, v_ctx_x3f_729_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofSyntax(lean_object* v_stx_733_){
_start:
{
lean_object* v___f_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v_stx_737_; lean_object* v___f_738_; lean_object* v___x_739_; 
v___f_734_ = ((lean_object*)(l_Lean_MessageData_ofSyntax___closed__0));
v___x_735_ = ((lean_object*)(l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
v___x_736_ = lean_box(0);
v_stx_737_ = l_Lean_Syntax_copyHeadTailInfoFrom(v_stx_733_, v___x_736_);
v___f_738_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofSyntax___lam__1___boxed), 4, 2);
lean_closure_set(v___f_738_, 0, v___x_735_);
lean_closure_set(v___f_738_, 1, v_stx_737_);
v___x_739_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_739_, 0, v___f_738_);
lean_ctor_set(v___x_739_, 1, v___f_734_);
return v___x_739_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_ofExpr___lam__0(lean_object* v_e_740_, lean_object* v_mctx_741_){
_start:
{
lean_object* v___x_742_; lean_object* v_fst_743_; uint8_t v___x_744_; 
v___x_742_ = l_Lean_instantiateMVarsCore(v_mctx_741_, v_e_740_);
v_fst_743_ = lean_ctor_get(v___x_742_, 0);
lean_inc(v_fst_743_);
lean_dec_ref(v___x_742_);
v___x_744_ = l_Lean_Expr_hasSyntheticSorry(v_fst_743_);
lean_dec(v_fst_743_);
return v___x_744_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofExpr___lam__0___boxed(lean_object* v_e_745_, lean_object* v_mctx_746_){
_start:
{
uint8_t v_res_747_; lean_object* v_r_748_; 
v_res_747_ = l_Lean_MessageData_ofExpr___lam__0(v_e_745_, v_mctx_746_);
v_r_748_ = lean_box(v_res_747_);
return v_r_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofExpr___lam__1(lean_object* v___x_749_, lean_object* v_e_750_, lean_object* v_ctx_x3f_751_){
_start:
{
lean_object* v_val_754_; 
if (!lean_is_scalar(v_ctx_x3f_751_))
{
lean_object* v_val_761_; lean_object* v___x_762_; 
v_val_761_ = lean_ctor_get(v_ctx_x3f_751_, 0);
lean_inc(v_val_761_);
lean_dec_ref_known(v_ctx_x3f_751_, 1);
v___x_762_ = l_Lean_ppExprWithInfos(v_val_761_, v_e_750_);
v_val_754_ = v___x_762_;
goto v___jp_753_;
}
else
{
lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; 
v___x_757_ = lean_expr_dbg_to_string(v_e_750_);
lean_dec_ref(v_e_750_);
v___x_758_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_758_, 0, v___x_757_);
v___x_759_ = lean_box(1);
v___x_760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_760_, 0, v___x_758_);
lean_ctor_set(v___x_760_, 1, v___x_759_);
v_val_754_ = v___x_760_;
goto v___jp_753_;
}
v___jp_753_:
{
lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_755_, 0, v_val_754_);
v___x_756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_756_, 0, v___x_749_);
lean_ctor_set(v___x_756_, 1, v___x_755_);
return v___x_756_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofExpr___lam__1___boxed(lean_object* v___x_763_, lean_object* v_e_764_, lean_object* v_ctx_x3f_765_, lean_object* v___y_766_){
_start:
{
lean_object* v_res_767_; 
v_res_767_ = l_Lean_MessageData_ofExpr___lam__1(v___x_763_, v_e_764_, v_ctx_x3f_765_);
return v_res_767_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofExpr(lean_object* v_e_768_){
_start:
{
lean_object* v___f_769_; lean_object* v___x_770_; lean_object* v___f_771_; lean_object* v___x_772_; 
lean_inc_ref(v_e_768_);
v___f_769_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofExpr___lam__0___boxed), 2, 1);
lean_closure_set(v___f_769_, 0, v_e_768_);
v___x_770_ = ((lean_object*)(l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
v___f_771_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofExpr___lam__1___boxed), 4, 2);
lean_closure_set(v___f_771_, 0, v___x_770_);
lean_closure_set(v___f_771_, 1, v_e_768_);
v___x_772_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_772_, 0, v___f_771_);
lean_ctor_set(v___x_772_, 1, v___f_769_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel___lam__0(lean_object* v_x_773_){
_start:
{
lean_object* v___x_774_; 
v___x_774_ = lean_box(0);
return v___x_774_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel___lam__0___boxed(lean_object* v_x_775_){
_start:
{
lean_object* v_res_776_; 
v_res_776_ = l_Lean_MessageData_ofLevel___lam__0(v_x_775_);
lean_dec(v_x_775_);
return v_res_776_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel___lam__2(lean_object* v___x_777_, lean_object* v_l_778_, lean_object* v___f_779_, lean_object* v_ctx_x3f_780_){
_start:
{
lean_object* v_fmt_783_; 
if (!lean_is_scalar(v_ctx_x3f_780_))
{
lean_object* v_val_790_; lean_object* v___x_791_; 
lean_dec_ref(v___f_779_);
v_val_790_ = lean_ctor_get(v_ctx_x3f_780_, 0);
lean_inc(v_val_790_);
lean_dec_ref_known(v_ctx_x3f_780_, 1);
v___x_791_ = l_Lean_ppLevel(v_val_790_, v_l_778_);
v_fmt_783_ = v___x_791_;
goto v___jp_782_;
}
else
{
uint8_t v___x_788_; lean_object* v___x_789_; 
v___x_788_ = 1;
v___x_789_ = l_Lean_Level_format(v_l_778_, v___x_788_, v___f_779_);
v_fmt_783_ = v___x_789_;
goto v___jp_782_;
}
v___jp_782_:
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v_msg_786_; lean_object* v___x_787_; 
v___x_784_ = lean_box(1);
v___x_785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_785_, 0, v_fmt_783_);
lean_ctor_set(v___x_785_, 1, v___x_784_);
v_msg_786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_msg_786_, 0, v___x_785_);
v___x_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_787_, 0, v___x_777_);
lean_ctor_set(v___x_787_, 1, v_msg_786_);
return v___x_787_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel___lam__2___boxed(lean_object* v___x_792_, lean_object* v_l_793_, lean_object* v___f_794_, lean_object* v_ctx_x3f_795_, lean_object* v___y_796_){
_start:
{
lean_object* v_res_797_; 
v_res_797_ = l_Lean_MessageData_ofLevel___lam__2(v___x_792_, v_l_793_, v___f_794_, v_ctx_x3f_795_);
return v_res_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel(lean_object* v_l_799_){
_start:
{
lean_object* v___f_800_; lean_object* v___f_801_; lean_object* v___x_802_; lean_object* v___f_803_; lean_object* v___x_804_; 
v___f_800_ = ((lean_object*)(l_Lean_MessageData_ofLevel___closed__0));
v___f_801_ = ((lean_object*)(l_Lean_MessageData_ofSyntax___closed__0));
v___x_802_ = ((lean_object*)(l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
v___f_803_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofLevel___lam__2___boxed), 5, 3);
lean_closure_set(v___f_803_, 0, v___x_802_);
lean_closure_set(v___f_803_, 1, v_l_799_);
lean_closure_set(v___f_803_, 2, v___f_800_);
v___x_804_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_804_, 0, v___f_803_);
lean_ctor_set(v___x_804_, 1, v___f_801_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofName(lean_object* v_n_805_){
_start:
{
uint8_t v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_806_ = 1;
v___x_807_ = l_Lean_Name_toString(v_n_805_, v___x_806_);
v___x_808_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_808_, 0, v___x_807_);
v___x_809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_809_, 0, v___x_808_);
return v___x_809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0(lean_object* v_o_813_, lean_object* v_k_814_, uint8_t v_v_815_){
_start:
{
lean_object* v_map_816_; uint8_t v_hasTrace_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_831_; 
v_map_816_ = lean_ctor_get(v_o_813_, 0);
v_hasTrace_817_ = lean_ctor_get_uint8(v_o_813_, sizeof(void*)*1);
v_isSharedCheck_831_ = !lean_is_exclusive(v_o_813_);
if (v_isSharedCheck_831_ == 0)
{
v___x_819_ = v_o_813_;
v_isShared_820_ = v_isSharedCheck_831_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_map_816_);
lean_dec(v_o_813_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_831_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_821_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_821_, 0, v_v_815_);
lean_inc(v_k_814_);
v___x_822_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_814_, v___x_821_, v_map_816_);
if (v_hasTrace_817_ == 0)
{
lean_object* v___x_823_; uint8_t v___x_824_; lean_object* v___x_826_; 
v___x_823_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0___closed__1));
v___x_824_ = l_Lean_Name_isPrefixOf(v___x_823_, v_k_814_);
lean_dec(v_k_814_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 0, v___x_822_);
v___x_826_ = v___x_819_;
goto v_reusejp_825_;
}
else
{
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v___x_822_);
v___x_826_ = v_reuseFailAlloc_827_;
goto v_reusejp_825_;
}
v_reusejp_825_:
{
lean_ctor_set_uint8(v___x_826_, sizeof(void*)*1, v___x_824_);
return v___x_826_;
}
}
else
{
lean_object* v___x_829_; 
lean_dec(v_k_814_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 0, v___x_822_);
v___x_829_ = v___x_819_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v___x_822_);
lean_ctor_set_uint8(v_reuseFailAlloc_830_, sizeof(void*)*1, v_hasTrace_817_);
v___x_829_ = v_reuseFailAlloc_830_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
return v___x_829_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0___boxed(lean_object* v_o_832_, lean_object* v_k_833_, lean_object* v_v_834_){
_start:
{
uint8_t v_v_boxed_835_; lean_object* v_res_836_; 
v_v_boxed_835_ = lean_unbox(v_v_834_);
v_res_836_ = l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0(v_o_832_, v_k_833_, v_v_boxed_835_);
return v_res_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofConstName___lam__1(lean_object* v___x_842_, lean_object* v_constName_843_, uint8_t v_fullNames_844_, lean_object* v_ctx_x3f_845_){
_start:
{
lean_object* v_val_848_; lean_object* v___y_852_; 
if (!lean_is_scalar(v_ctx_x3f_845_))
{
if (v_fullNames_844_ == 0)
{
lean_object* v_val_858_; lean_object* v___x_859_; 
v_val_858_ = lean_ctor_get(v_ctx_x3f_845_, 0);
lean_inc(v_val_858_);
lean_dec_ref_known(v_ctx_x3f_845_, 1);
v___x_859_ = l_Lean_ppConstNameWithInfos(v_val_858_, v_constName_843_);
v___y_852_ = v___x_859_;
goto v___jp_851_;
}
else
{
lean_object* v_val_860_; lean_object* v_env_861_; lean_object* v_mctx_862_; lean_object* v_lctx_863_; lean_object* v_opts_864_; lean_object* v_currNamespace_865_; lean_object* v_openDecls_866_; lean_object* v___x_868_; uint8_t v_isShared_869_; uint8_t v_isSharedCheck_876_; 
v_val_860_ = lean_ctor_get(v_ctx_x3f_845_, 0);
lean_inc(v_val_860_);
lean_dec_ref_known(v_ctx_x3f_845_, 1);
v_env_861_ = lean_ctor_get(v_val_860_, 0);
v_mctx_862_ = lean_ctor_get(v_val_860_, 1);
v_lctx_863_ = lean_ctor_get(v_val_860_, 2);
v_opts_864_ = lean_ctor_get(v_val_860_, 3);
v_currNamespace_865_ = lean_ctor_get(v_val_860_, 4);
v_openDecls_866_ = lean_ctor_get(v_val_860_, 5);
v_isSharedCheck_876_ = !lean_is_exclusive(v_val_860_);
if (v_isSharedCheck_876_ == 0)
{
v___x_868_ = v_val_860_;
v_isShared_869_ = v_isSharedCheck_876_;
goto v_resetjp_867_;
}
else
{
lean_inc(v_openDecls_866_);
lean_inc(v_currNamespace_865_);
lean_inc(v_opts_864_);
lean_inc(v_lctx_863_);
lean_inc(v_mctx_862_);
lean_inc(v_env_861_);
lean_dec(v_val_860_);
v___x_868_ = lean_box(0);
v_isShared_869_ = v_isSharedCheck_876_;
goto v_resetjp_867_;
}
v_resetjp_867_:
{
lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_873_; 
v___x_870_ = ((lean_object*)(l_Lean_MessageData_ofConstName___lam__1___closed__2));
v___x_871_ = l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0(v_opts_864_, v___x_870_, v_fullNames_844_);
if (v_isShared_869_ == 0)
{
lean_ctor_set(v___x_868_, 3, v___x_871_);
v___x_873_ = v___x_868_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v_env_861_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v_mctx_862_);
lean_ctor_set(v_reuseFailAlloc_875_, 2, v_lctx_863_);
lean_ctor_set(v_reuseFailAlloc_875_, 3, v___x_871_);
lean_ctor_set(v_reuseFailAlloc_875_, 4, v_currNamespace_865_);
lean_ctor_set(v_reuseFailAlloc_875_, 5, v_openDecls_866_);
v___x_873_ = v_reuseFailAlloc_875_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
lean_object* v___x_874_; 
v___x_874_ = l_Lean_ppConstNameWithInfos(v___x_873_, v_constName_843_);
v___y_852_ = v___x_874_;
goto v___jp_851_;
}
}
}
}
else
{
uint8_t v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_853_ = 1;
v___x_854_ = l_Lean_Name_toString(v_constName_843_, v___x_853_);
v___x_855_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_855_, 0, v___x_854_);
v___x_856_ = lean_box(1);
v___x_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_857_, 0, v___x_855_);
lean_ctor_set(v___x_857_, 1, v___x_856_);
v_val_848_ = v___x_857_;
goto v___jp_847_;
}
v___jp_847_:
{
lean_object* v___x_849_; lean_object* v___x_850_; 
v___x_849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_849_, 0, v_val_848_);
v___x_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_850_, 0, v___x_842_);
lean_ctor_set(v___x_850_, 1, v___x_849_);
return v___x_850_;
}
v___jp_851_:
{
v_val_848_ = v___y_852_;
goto v___jp_847_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofConstName___lam__1___boxed(lean_object* v___x_877_, lean_object* v_constName_878_, lean_object* v_fullNames_879_, lean_object* v_ctx_x3f_880_, lean_object* v___y_881_){
_start:
{
uint8_t v_fullNames_boxed_882_; lean_object* v_res_883_; 
v_fullNames_boxed_882_ = lean_unbox(v_fullNames_879_);
v_res_883_ = l_Lean_MessageData_ofConstName___lam__1(v___x_877_, v_constName_878_, v_fullNames_boxed_882_, v_ctx_x3f_880_);
return v_res_883_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofConstName(lean_object* v_constName_884_, uint8_t v_fullNames_885_){
_start:
{
lean_object* v___f_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___f_889_; lean_object* v___x_890_; 
v___f_886_ = ((lean_object*)(l_Lean_MessageData_ofSyntax___closed__0));
v___x_887_ = ((lean_object*)(l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
v___x_888_ = lean_box(v_fullNames_885_);
v___f_889_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofConstName___lam__1___boxed), 5, 3);
lean_closure_set(v___f_889_, 0, v___x_887_);
lean_closure_set(v___f_889_, 1, v_constName_884_);
lean_closure_set(v___f_889_, 2, v___x_888_);
v___x_890_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_890_, 0, v___f_889_);
lean_ctor_set(v___x_890_, 1, v___f_886_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofConstName___boxed(lean_object* v_constName_891_, lean_object* v_fullNames_892_){
_start:
{
uint8_t v_fullNames_boxed_893_; lean_object* v_res_894_; 
v_fullNames_boxed_893_ = lean_unbox(v_fullNames_892_);
v_res_894_ = l_Lean_MessageData_ofConstName(v_constName_891_, v_fullNames_boxed_893_);
return v_res_894_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MessageData_withExprHover___lam__0(lean_object* v_val_895_, lean_object* v___y_896_){
_start:
{
uint8_t v_tag_898_; 
v_tag_898_ = 0;
struct lean_results_1 _res = {v_val_895_, v_tag_898_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHover___lam__0___boxed(lean_object* v_val_899_, lean_object* v___y_900_, lean_object* v___y_901_){
_start:
{
lean_object* v_res_902_; 
{
struct lean_results_1 _res = l_Lean_MessageData_withExprHover___lam__0(v_val_899_, v___y_900_);
v_res_902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_902_, 0, _res.v0);
}
lean_dec_ref(v___y_900_);
return v_res_902_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0___redArg(lean_object* v_k_903_, lean_object* v_v_904_, lean_object* v_t_905_){
_start:
{
if (!lean_is_scalar(v_t_905_))
{
lean_object* v_size_906_; lean_object* v_k_907_; lean_object* v_v_908_; lean_object* v_l_909_; lean_object* v_r_910_; lean_object* v___x_912_; uint8_t v_isShared_913_; uint8_t v_isSharedCheck_1173_; 
v_size_906_ = lean_ctor_get(v_t_905_, 0);
v_k_907_ = lean_ctor_get(v_t_905_, 1);
v_v_908_ = lean_ctor_get(v_t_905_, 2);
v_l_909_ = lean_ctor_get(v_t_905_, 3);
v_r_910_ = lean_ctor_get(v_t_905_, 4);
v_isSharedCheck_1173_ = !lean_is_exclusive(v_t_905_);
if (v_isSharedCheck_1173_ == 0)
{
v___x_912_ = v_t_905_;
v_isShared_913_ = v_isSharedCheck_1173_;
goto v_resetjp_911_;
}
else
{
lean_inc(v_r_910_);
lean_inc(v_l_909_);
lean_inc(v_v_908_);
lean_inc(v_k_907_);
lean_inc(v_size_906_);
lean_dec(v_t_905_);
v___x_912_ = lean_box(0);
v_isShared_913_ = v_isSharedCheck_1173_;
goto v_resetjp_911_;
}
v_resetjp_911_:
{
uint8_t v___x_914_; 
v___x_914_ = lean_nat_dec_lt(v_k_903_, v_k_907_);
if (v___x_914_ == 0)
{
uint8_t v___x_915_; 
v___x_915_ = lean_nat_dec_eq(v_k_903_, v_k_907_);
if (v___x_915_ == 0)
{
lean_object* v_impl_916_; lean_object* v___x_917_; 
lean_dec(v_size_906_);
v_impl_916_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0___redArg(v_k_903_, v_v_904_, v_r_910_);
v___x_917_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_909_))
{
lean_object* v_size_918_; lean_object* v_size_919_; lean_object* v_k_920_; lean_object* v_v_921_; lean_object* v_l_922_; lean_object* v_r_923_; lean_object* v___x_924_; lean_object* v___x_925_; uint8_t v___x_926_; 
v_size_918_ = lean_ctor_get(v_l_909_, 0);
v_size_919_ = lean_ctor_get(v_impl_916_, 0);
v_k_920_ = lean_ctor_get(v_impl_916_, 1);
v_v_921_ = lean_ctor_get(v_impl_916_, 2);
v_l_922_ = lean_ctor_get(v_impl_916_, 3);
lean_inc(v_l_922_);
v_r_923_ = lean_ctor_get(v_impl_916_, 4);
v___x_924_ = lean_unsigned_to_nat(3u);
v___x_925_ = lean_nat_mul(v___x_924_, v_size_918_);
v___x_926_ = lean_nat_dec_lt(v___x_925_, v_size_919_);
lean_dec(v___x_925_);
if (v___x_926_ == 0)
{
lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_930_; 
lean_dec(v_l_922_);
v___x_927_ = lean_nat_add(v___x_917_, v_size_918_);
v___x_928_ = lean_nat_add(v___x_927_, v_size_919_);
lean_dec(v___x_927_);
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 4, v_impl_916_);
lean_ctor_set(v___x_912_, 0, v___x_928_);
v___x_930_ = v___x_912_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v___x_928_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v_k_907_);
lean_ctor_set(v_reuseFailAlloc_931_, 2, v_v_908_);
lean_ctor_set(v_reuseFailAlloc_931_, 3, v_l_909_);
lean_ctor_set(v_reuseFailAlloc_931_, 4, v_impl_916_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
return v___x_930_;
}
}
else
{
lean_object* v___x_933_; uint8_t v_isShared_934_; uint8_t v_isSharedCheck_986_; 
lean_inc(v_r_923_);
lean_inc(v_v_921_);
lean_inc(v_k_920_);
lean_inc(v_size_919_);
v_isSharedCheck_986_ = !lean_is_exclusive(v_impl_916_);
if (v_isSharedCheck_986_ == 0)
{
lean_object* v_unused_987_; lean_object* v_unused_988_; lean_object* v_unused_989_; lean_object* v_unused_990_; lean_object* v_unused_991_; 
v_unused_987_ = lean_ctor_get(v_impl_916_, 4);
lean_dec(v_unused_987_);
v_unused_988_ = lean_ctor_get(v_impl_916_, 3);
lean_dec(v_unused_988_);
v_unused_989_ = lean_ctor_get(v_impl_916_, 2);
lean_dec(v_unused_989_);
v_unused_990_ = lean_ctor_get(v_impl_916_, 1);
lean_dec(v_unused_990_);
v_unused_991_ = lean_ctor_get(v_impl_916_, 0);
lean_dec(v_unused_991_);
v___x_933_ = v_impl_916_;
v_isShared_934_ = v_isSharedCheck_986_;
goto v_resetjp_932_;
}
else
{
lean_dec(v_impl_916_);
v___x_933_ = lean_box(0);
v_isShared_934_ = v_isSharedCheck_986_;
goto v_resetjp_932_;
}
v_resetjp_932_:
{
lean_object* v_size_935_; lean_object* v_k_936_; lean_object* v_v_937_; lean_object* v_l_938_; lean_object* v_r_939_; lean_object* v_size_940_; lean_object* v___x_941_; lean_object* v___x_942_; uint8_t v___x_943_; 
v_size_935_ = lean_ctor_get(v_l_922_, 0);
v_k_936_ = lean_ctor_get(v_l_922_, 1);
v_v_937_ = lean_ctor_get(v_l_922_, 2);
v_l_938_ = lean_ctor_get(v_l_922_, 3);
v_r_939_ = lean_ctor_get(v_l_922_, 4);
v_size_940_ = lean_ctor_get(v_r_923_, 0);
v___x_941_ = lean_unsigned_to_nat(2u);
v___x_942_ = lean_nat_mul(v___x_941_, v_size_940_);
v___x_943_ = lean_nat_dec_lt(v_size_935_, v___x_942_);
lean_dec(v___x_942_);
if (v___x_943_ == 0)
{
lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_971_; 
lean_inc(v_r_939_);
lean_inc(v_l_938_);
lean_inc(v_v_937_);
lean_inc(v_k_936_);
v_isSharedCheck_971_ = !lean_is_exclusive(v_l_922_);
if (v_isSharedCheck_971_ == 0)
{
lean_object* v_unused_972_; lean_object* v_unused_973_; lean_object* v_unused_974_; lean_object* v_unused_975_; lean_object* v_unused_976_; 
v_unused_972_ = lean_ctor_get(v_l_922_, 4);
lean_dec(v_unused_972_);
v_unused_973_ = lean_ctor_get(v_l_922_, 3);
lean_dec(v_unused_973_);
v_unused_974_ = lean_ctor_get(v_l_922_, 2);
lean_dec(v_unused_974_);
v_unused_975_ = lean_ctor_get(v_l_922_, 1);
lean_dec(v_unused_975_);
v_unused_976_ = lean_ctor_get(v_l_922_, 0);
lean_dec(v_unused_976_);
v___x_945_ = v_l_922_;
v_isShared_946_ = v_isSharedCheck_971_;
goto v_resetjp_944_;
}
else
{
lean_dec(v_l_922_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_971_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___y_950_; lean_object* v___y_951_; lean_object* v___y_952_; lean_object* v___y_961_; 
v___x_947_ = lean_nat_add(v___x_917_, v_size_918_);
v___x_948_ = lean_nat_add(v___x_947_, v_size_919_);
lean_dec(v_size_919_);
if (!lean_is_scalar(v_l_938_))
{
lean_object* v_size_969_; 
v_size_969_ = lean_ctor_get(v_l_938_, 0);
lean_inc(v_size_969_);
v___y_961_ = v_size_969_;
goto v___jp_960_;
}
else
{
lean_object* v___x_970_; 
v___x_970_ = lean_unsigned_to_nat(0u);
v___y_961_ = v___x_970_;
goto v___jp_960_;
}
v___jp_949_:
{
lean_object* v___x_953_; lean_object* v___x_955_; 
v___x_953_ = lean_nat_add(v___y_951_, v___y_952_);
lean_dec(v___y_952_);
lean_dec(v___y_951_);
if (v_isShared_946_ == 0)
{
lean_ctor_set(v___x_945_, 4, v_r_923_);
lean_ctor_set(v___x_945_, 3, v_r_939_);
lean_ctor_set(v___x_945_, 2, v_v_921_);
lean_ctor_set(v___x_945_, 1, v_k_920_);
lean_ctor_set(v___x_945_, 0, v___x_953_);
v___x_955_ = v___x_945_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v___x_953_);
lean_ctor_set(v_reuseFailAlloc_959_, 1, v_k_920_);
lean_ctor_set(v_reuseFailAlloc_959_, 2, v_v_921_);
lean_ctor_set(v_reuseFailAlloc_959_, 3, v_r_939_);
lean_ctor_set(v_reuseFailAlloc_959_, 4, v_r_923_);
v___x_955_ = v_reuseFailAlloc_959_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
lean_object* v___x_957_; 
if (v_isShared_934_ == 0)
{
lean_ctor_set(v___x_933_, 4, v___x_955_);
lean_ctor_set(v___x_933_, 3, v___y_950_);
lean_ctor_set(v___x_933_, 2, v_v_937_);
lean_ctor_set(v___x_933_, 1, v_k_936_);
lean_ctor_set(v___x_933_, 0, v___x_948_);
v___x_957_ = v___x_933_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v___x_948_);
lean_ctor_set(v_reuseFailAlloc_958_, 1, v_k_936_);
lean_ctor_set(v_reuseFailAlloc_958_, 2, v_v_937_);
lean_ctor_set(v_reuseFailAlloc_958_, 3, v___y_950_);
lean_ctor_set(v_reuseFailAlloc_958_, 4, v___x_955_);
v___x_957_ = v_reuseFailAlloc_958_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
return v___x_957_;
}
}
}
v___jp_960_:
{
lean_object* v___x_962_; lean_object* v___x_964_; 
v___x_962_ = lean_nat_add(v___x_947_, v___y_961_);
lean_dec(v___y_961_);
lean_dec(v___x_947_);
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 4, v_l_938_);
lean_ctor_set(v___x_912_, 0, v___x_962_);
v___x_964_ = v___x_912_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v___x_962_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v_k_907_);
lean_ctor_set(v_reuseFailAlloc_968_, 2, v_v_908_);
lean_ctor_set(v_reuseFailAlloc_968_, 3, v_l_909_);
lean_ctor_set(v_reuseFailAlloc_968_, 4, v_l_938_);
v___x_964_ = v_reuseFailAlloc_968_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
lean_object* v___x_965_; 
v___x_965_ = lean_nat_add(v___x_917_, v_size_940_);
if (!lean_is_scalar(v_r_939_))
{
lean_object* v_size_966_; 
v_size_966_ = lean_ctor_get(v_r_939_, 0);
lean_inc(v_size_966_);
v___y_950_ = v___x_964_;
v___y_951_ = v___x_965_;
v___y_952_ = v_size_966_;
goto v___jp_949_;
}
else
{
lean_object* v___x_967_; 
v___x_967_ = lean_unsigned_to_nat(0u);
v___y_950_ = v___x_964_;
v___y_951_ = v___x_965_;
v___y_952_ = v___x_967_;
goto v___jp_949_;
}
}
}
}
}
else
{
lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_981_; 
v___x_977_ = lean_nat_add(v___x_917_, v_size_918_);
v___x_978_ = lean_nat_add(v___x_977_, v_size_919_);
lean_dec(v_size_919_);
v___x_979_ = lean_nat_add(v___x_977_, v_size_935_);
lean_dec(v___x_977_);
if (v_isShared_934_ == 0)
{
lean_ctor_set(v___x_933_, 4, v_l_922_);
lean_ctor_set(v___x_933_, 3, v_l_909_);
lean_ctor_set(v___x_933_, 2, v_v_908_);
lean_ctor_set(v___x_933_, 1, v_k_907_);
lean_ctor_set(v___x_933_, 0, v___x_979_);
v___x_981_ = v___x_933_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v___x_979_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v_k_907_);
lean_ctor_set(v_reuseFailAlloc_985_, 2, v_v_908_);
lean_ctor_set(v_reuseFailAlloc_985_, 3, v_l_909_);
lean_ctor_set(v_reuseFailAlloc_985_, 4, v_l_922_);
v___x_981_ = v_reuseFailAlloc_985_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
lean_object* v___x_983_; 
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 4, v_r_923_);
lean_ctor_set(v___x_912_, 3, v___x_981_);
lean_ctor_set(v___x_912_, 2, v_v_921_);
lean_ctor_set(v___x_912_, 1, v_k_920_);
lean_ctor_set(v___x_912_, 0, v___x_978_);
v___x_983_ = v___x_912_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v___x_978_);
lean_ctor_set(v_reuseFailAlloc_984_, 1, v_k_920_);
lean_ctor_set(v_reuseFailAlloc_984_, 2, v_v_921_);
lean_ctor_set(v_reuseFailAlloc_984_, 3, v___x_981_);
lean_ctor_set(v_reuseFailAlloc_984_, 4, v_r_923_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
}
}
}
else
{
lean_object* v_l_992_; 
v_l_992_ = lean_ctor_get(v_impl_916_, 3);
lean_inc(v_l_992_);
if (!lean_is_scalar(v_l_992_))
{
lean_object* v_r_993_; lean_object* v_k_994_; lean_object* v_v_995_; lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1018_; 
v_r_993_ = lean_ctor_get(v_impl_916_, 4);
v_k_994_ = lean_ctor_get(v_impl_916_, 1);
v_v_995_ = lean_ctor_get(v_impl_916_, 2);
v_isSharedCheck_1018_ = !lean_is_exclusive(v_impl_916_);
if (v_isSharedCheck_1018_ == 0)
{
lean_object* v_unused_1019_; lean_object* v_unused_1020_; 
v_unused_1019_ = lean_ctor_get(v_impl_916_, 3);
lean_dec(v_unused_1019_);
v_unused_1020_ = lean_ctor_get(v_impl_916_, 0);
lean_dec(v_unused_1020_);
v___x_997_ = v_impl_916_;
v_isShared_998_ = v_isSharedCheck_1018_;
goto v_resetjp_996_;
}
else
{
lean_inc(v_r_993_);
lean_inc(v_v_995_);
lean_inc(v_k_994_);
lean_dec(v_impl_916_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1018_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
lean_object* v_k_999_; lean_object* v_v_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1014_; 
v_k_999_ = lean_ctor_get(v_l_992_, 1);
v_v_1000_ = lean_ctor_get(v_l_992_, 2);
v_isSharedCheck_1014_ = !lean_is_exclusive(v_l_992_);
if (v_isSharedCheck_1014_ == 0)
{
lean_object* v_unused_1015_; lean_object* v_unused_1016_; lean_object* v_unused_1017_; 
v_unused_1015_ = lean_ctor_get(v_l_992_, 4);
lean_dec(v_unused_1015_);
v_unused_1016_ = lean_ctor_get(v_l_992_, 3);
lean_dec(v_unused_1016_);
v_unused_1017_ = lean_ctor_get(v_l_992_, 0);
lean_dec(v_unused_1017_);
v___x_1002_ = v_l_992_;
v_isShared_1003_ = v_isSharedCheck_1014_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_v_1000_);
lean_inc(v_k_999_);
lean_dec(v_l_992_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1014_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1004_; lean_object* v___x_1006_; 
v___x_1004_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_993_, 2);
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 4, v_r_993_);
lean_ctor_set(v___x_1002_, 3, v_r_993_);
lean_ctor_set(v___x_1002_, 2, v_v_908_);
lean_ctor_set(v___x_1002_, 1, v_k_907_);
lean_ctor_set(v___x_1002_, 0, v___x_917_);
v___x_1006_ = v___x_1002_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1013_; 
v_reuseFailAlloc_1013_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1013_, 0, v___x_917_);
lean_ctor_set(v_reuseFailAlloc_1013_, 1, v_k_907_);
lean_ctor_set(v_reuseFailAlloc_1013_, 2, v_v_908_);
lean_ctor_set(v_reuseFailAlloc_1013_, 3, v_r_993_);
lean_ctor_set(v_reuseFailAlloc_1013_, 4, v_r_993_);
v___x_1006_ = v_reuseFailAlloc_1013_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
lean_object* v___x_1008_; 
lean_inc(v_r_993_);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 3, v_r_993_);
lean_ctor_set(v___x_997_, 0, v___x_917_);
v___x_1008_ = v___x_997_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v___x_917_);
lean_ctor_set(v_reuseFailAlloc_1012_, 1, v_k_994_);
lean_ctor_set(v_reuseFailAlloc_1012_, 2, v_v_995_);
lean_ctor_set(v_reuseFailAlloc_1012_, 3, v_r_993_);
lean_ctor_set(v_reuseFailAlloc_1012_, 4, v_r_993_);
v___x_1008_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
lean_object* v___x_1010_; 
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 4, v___x_1008_);
lean_ctor_set(v___x_912_, 3, v___x_1006_);
lean_ctor_set(v___x_912_, 2, v_v_1000_);
lean_ctor_set(v___x_912_, 1, v_k_999_);
lean_ctor_set(v___x_912_, 0, v___x_1004_);
v___x_1010_ = v___x_912_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v___x_1004_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v_k_999_);
lean_ctor_set(v_reuseFailAlloc_1011_, 2, v_v_1000_);
lean_ctor_set(v_reuseFailAlloc_1011_, 3, v___x_1006_);
lean_ctor_set(v_reuseFailAlloc_1011_, 4, v___x_1008_);
v___x_1010_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
return v___x_1010_;
}
}
}
}
}
}
else
{
lean_object* v_r_1021_; 
v_r_1021_ = lean_ctor_get(v_impl_916_, 4);
lean_inc(v_r_1021_);
if (!lean_is_scalar(v_r_1021_))
{
lean_object* v_k_1022_; lean_object* v_v_1023_; lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1034_; 
v_k_1022_ = lean_ctor_get(v_impl_916_, 1);
v_v_1023_ = lean_ctor_get(v_impl_916_, 2);
v_isSharedCheck_1034_ = !lean_is_exclusive(v_impl_916_);
if (v_isSharedCheck_1034_ == 0)
{
lean_object* v_unused_1035_; lean_object* v_unused_1036_; lean_object* v_unused_1037_; 
v_unused_1035_ = lean_ctor_get(v_impl_916_, 4);
lean_dec(v_unused_1035_);
v_unused_1036_ = lean_ctor_get(v_impl_916_, 3);
lean_dec(v_unused_1036_);
v_unused_1037_ = lean_ctor_get(v_impl_916_, 0);
lean_dec(v_unused_1037_);
v___x_1025_ = v_impl_916_;
v_isShared_1026_ = v_isSharedCheck_1034_;
goto v_resetjp_1024_;
}
else
{
lean_inc(v_v_1023_);
lean_inc(v_k_1022_);
lean_dec(v_impl_916_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1034_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
lean_object* v___x_1027_; lean_object* v___x_1029_; 
v___x_1027_ = lean_unsigned_to_nat(3u);
if (v_isShared_1026_ == 0)
{
lean_ctor_set(v___x_1025_, 4, v_l_992_);
lean_ctor_set(v___x_1025_, 2, v_v_908_);
lean_ctor_set(v___x_1025_, 1, v_k_907_);
lean_ctor_set(v___x_1025_, 0, v___x_917_);
v___x_1029_ = v___x_1025_;
goto v_reusejp_1028_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v___x_917_);
lean_ctor_set(v_reuseFailAlloc_1033_, 1, v_k_907_);
lean_ctor_set(v_reuseFailAlloc_1033_, 2, v_v_908_);
lean_ctor_set(v_reuseFailAlloc_1033_, 3, v_l_992_);
lean_ctor_set(v_reuseFailAlloc_1033_, 4, v_l_992_);
v___x_1029_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1028_;
}
v_reusejp_1028_:
{
lean_object* v___x_1031_; 
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 4, v_r_1021_);
lean_ctor_set(v___x_912_, 3, v___x_1029_);
lean_ctor_set(v___x_912_, 2, v_v_1023_);
lean_ctor_set(v___x_912_, 1, v_k_1022_);
lean_ctor_set(v___x_912_, 0, v___x_1027_);
v___x_1031_ = v___x_912_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v___x_1027_);
lean_ctor_set(v_reuseFailAlloc_1032_, 1, v_k_1022_);
lean_ctor_set(v_reuseFailAlloc_1032_, 2, v_v_1023_);
lean_ctor_set(v_reuseFailAlloc_1032_, 3, v___x_1029_);
lean_ctor_set(v_reuseFailAlloc_1032_, 4, v_r_1021_);
v___x_1031_ = v_reuseFailAlloc_1032_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
return v___x_1031_;
}
}
}
}
else
{
lean_object* v___x_1038_; lean_object* v___x_1040_; 
v___x_1038_ = lean_unsigned_to_nat(2u);
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 4, v_impl_916_);
lean_ctor_set(v___x_912_, 3, v_r_1021_);
lean_ctor_set(v___x_912_, 0, v___x_1038_);
v___x_1040_ = v___x_912_;
goto v_reusejp_1039_;
}
else
{
lean_object* v_reuseFailAlloc_1041_; 
v_reuseFailAlloc_1041_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1041_, 0, v___x_1038_);
lean_ctor_set(v_reuseFailAlloc_1041_, 1, v_k_907_);
lean_ctor_set(v_reuseFailAlloc_1041_, 2, v_v_908_);
lean_ctor_set(v_reuseFailAlloc_1041_, 3, v_r_1021_);
lean_ctor_set(v_reuseFailAlloc_1041_, 4, v_impl_916_);
v___x_1040_ = v_reuseFailAlloc_1041_;
goto v_reusejp_1039_;
}
v_reusejp_1039_:
{
return v___x_1040_;
}
}
}
}
}
else
{
lean_object* v___x_1043_; 
lean_dec(v_v_908_);
lean_dec(v_k_907_);
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 2, v_v_904_);
lean_ctor_set(v___x_912_, 1, v_k_903_);
v___x_1043_ = v___x_912_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v_size_906_);
lean_ctor_set(v_reuseFailAlloc_1044_, 1, v_k_903_);
lean_ctor_set(v_reuseFailAlloc_1044_, 2, v_v_904_);
lean_ctor_set(v_reuseFailAlloc_1044_, 3, v_l_909_);
lean_ctor_set(v_reuseFailAlloc_1044_, 4, v_r_910_);
v___x_1043_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
return v___x_1043_;
}
}
}
else
{
lean_object* v_impl_1045_; lean_object* v___x_1046_; 
lean_dec(v_size_906_);
v_impl_1045_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0___redArg(v_k_903_, v_v_904_, v_l_909_);
v___x_1046_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_910_))
{
lean_object* v_size_1047_; lean_object* v_size_1048_; lean_object* v_k_1049_; lean_object* v_v_1050_; lean_object* v_l_1051_; lean_object* v_r_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; uint8_t v___x_1055_; 
v_size_1047_ = lean_ctor_get(v_r_910_, 0);
v_size_1048_ = lean_ctor_get(v_impl_1045_, 0);
v_k_1049_ = lean_ctor_get(v_impl_1045_, 1);
v_v_1050_ = lean_ctor_get(v_impl_1045_, 2);
v_l_1051_ = lean_ctor_get(v_impl_1045_, 3);
v_r_1052_ = lean_ctor_get(v_impl_1045_, 4);
lean_inc(v_r_1052_);
v___x_1053_ = lean_unsigned_to_nat(3u);
v___x_1054_ = lean_nat_mul(v___x_1053_, v_size_1047_);
v___x_1055_ = lean_nat_dec_lt(v___x_1054_, v_size_1048_);
lean_dec(v___x_1054_);
if (v___x_1055_ == 0)
{
lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1059_; 
lean_dec(v_r_1052_);
v___x_1056_ = lean_nat_add(v___x_1046_, v_size_1048_);
v___x_1057_ = lean_nat_add(v___x_1056_, v_size_1047_);
lean_dec(v___x_1056_);
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 3, v_impl_1045_);
lean_ctor_set(v___x_912_, 0, v___x_1057_);
v___x_1059_ = v___x_912_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v___x_1057_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v_k_907_);
lean_ctor_set(v_reuseFailAlloc_1060_, 2, v_v_908_);
lean_ctor_set(v_reuseFailAlloc_1060_, 3, v_impl_1045_);
lean_ctor_set(v_reuseFailAlloc_1060_, 4, v_r_910_);
v___x_1059_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
return v___x_1059_;
}
}
else
{
lean_object* v___x_1062_; uint8_t v_isShared_1063_; uint8_t v_isSharedCheck_1117_; 
lean_inc(v_l_1051_);
lean_inc(v_v_1050_);
lean_inc(v_k_1049_);
lean_inc(v_size_1048_);
v_isSharedCheck_1117_ = !lean_is_exclusive(v_impl_1045_);
if (v_isSharedCheck_1117_ == 0)
{
lean_object* v_unused_1118_; lean_object* v_unused_1119_; lean_object* v_unused_1120_; lean_object* v_unused_1121_; lean_object* v_unused_1122_; 
v_unused_1118_ = lean_ctor_get(v_impl_1045_, 4);
lean_dec(v_unused_1118_);
v_unused_1119_ = lean_ctor_get(v_impl_1045_, 3);
lean_dec(v_unused_1119_);
v_unused_1120_ = lean_ctor_get(v_impl_1045_, 2);
lean_dec(v_unused_1120_);
v_unused_1121_ = lean_ctor_get(v_impl_1045_, 1);
lean_dec(v_unused_1121_);
v_unused_1122_ = lean_ctor_get(v_impl_1045_, 0);
lean_dec(v_unused_1122_);
v___x_1062_ = v_impl_1045_;
v_isShared_1063_ = v_isSharedCheck_1117_;
goto v_resetjp_1061_;
}
else
{
lean_dec(v_impl_1045_);
v___x_1062_ = lean_box(0);
v_isShared_1063_ = v_isSharedCheck_1117_;
goto v_resetjp_1061_;
}
v_resetjp_1061_:
{
lean_object* v_size_1064_; lean_object* v_size_1065_; lean_object* v_k_1066_; lean_object* v_v_1067_; lean_object* v_l_1068_; lean_object* v_r_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; uint8_t v___x_1072_; 
v_size_1064_ = lean_ctor_get(v_l_1051_, 0);
v_size_1065_ = lean_ctor_get(v_r_1052_, 0);
v_k_1066_ = lean_ctor_get(v_r_1052_, 1);
v_v_1067_ = lean_ctor_get(v_r_1052_, 2);
v_l_1068_ = lean_ctor_get(v_r_1052_, 3);
v_r_1069_ = lean_ctor_get(v_r_1052_, 4);
v___x_1070_ = lean_unsigned_to_nat(2u);
v___x_1071_ = lean_nat_mul(v___x_1070_, v_size_1064_);
v___x_1072_ = lean_nat_dec_lt(v_size_1065_, v___x_1071_);
lean_dec(v___x_1071_);
if (v___x_1072_ == 0)
{
lean_object* v___x_1074_; uint8_t v_isShared_1075_; uint8_t v_isSharedCheck_1101_; 
lean_inc(v_r_1069_);
lean_inc(v_l_1068_);
lean_inc(v_v_1067_);
lean_inc(v_k_1066_);
v_isSharedCheck_1101_ = !lean_is_exclusive(v_r_1052_);
if (v_isSharedCheck_1101_ == 0)
{
lean_object* v_unused_1102_; lean_object* v_unused_1103_; lean_object* v_unused_1104_; lean_object* v_unused_1105_; lean_object* v_unused_1106_; 
v_unused_1102_ = lean_ctor_get(v_r_1052_, 4);
lean_dec(v_unused_1102_);
v_unused_1103_ = lean_ctor_get(v_r_1052_, 3);
lean_dec(v_unused_1103_);
v_unused_1104_ = lean_ctor_get(v_r_1052_, 2);
lean_dec(v_unused_1104_);
v_unused_1105_ = lean_ctor_get(v_r_1052_, 1);
lean_dec(v_unused_1105_);
v_unused_1106_ = lean_ctor_get(v_r_1052_, 0);
lean_dec(v_unused_1106_);
v___x_1074_ = v_r_1052_;
v_isShared_1075_ = v_isSharedCheck_1101_;
goto v_resetjp_1073_;
}
else
{
lean_dec(v_r_1052_);
v___x_1074_ = lean_box(0);
v_isShared_1075_ = v_isSharedCheck_1101_;
goto v_resetjp_1073_;
}
v_resetjp_1073_:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___y_1079_; lean_object* v___y_1080_; lean_object* v___y_1081_; lean_object* v___x_1089_; lean_object* v___y_1091_; 
v___x_1076_ = lean_nat_add(v___x_1046_, v_size_1048_);
lean_dec(v_size_1048_);
v___x_1077_ = lean_nat_add(v___x_1076_, v_size_1047_);
lean_dec(v___x_1076_);
v___x_1089_ = lean_nat_add(v___x_1046_, v_size_1064_);
if (!lean_is_scalar(v_l_1068_))
{
lean_object* v_size_1099_; 
v_size_1099_ = lean_ctor_get(v_l_1068_, 0);
lean_inc(v_size_1099_);
v___y_1091_ = v_size_1099_;
goto v___jp_1090_;
}
else
{
lean_object* v___x_1100_; 
v___x_1100_ = lean_unsigned_to_nat(0u);
v___y_1091_ = v___x_1100_;
goto v___jp_1090_;
}
v___jp_1078_:
{
lean_object* v___x_1082_; lean_object* v___x_1084_; 
v___x_1082_ = lean_nat_add(v___y_1080_, v___y_1081_);
lean_dec(v___y_1081_);
lean_dec(v___y_1080_);
if (v_isShared_1075_ == 0)
{
lean_ctor_set(v___x_1074_, 4, v_r_910_);
lean_ctor_set(v___x_1074_, 3, v_r_1069_);
lean_ctor_set(v___x_1074_, 2, v_v_908_);
lean_ctor_set(v___x_1074_, 1, v_k_907_);
lean_ctor_set(v___x_1074_, 0, v___x_1082_);
v___x_1084_ = v___x_1074_;
goto v_reusejp_1083_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v___x_1082_);
lean_ctor_set(v_reuseFailAlloc_1088_, 1, v_k_907_);
lean_ctor_set(v_reuseFailAlloc_1088_, 2, v_v_908_);
lean_ctor_set(v_reuseFailAlloc_1088_, 3, v_r_1069_);
lean_ctor_set(v_reuseFailAlloc_1088_, 4, v_r_910_);
v___x_1084_ = v_reuseFailAlloc_1088_;
goto v_reusejp_1083_;
}
v_reusejp_1083_:
{
lean_object* v___x_1086_; 
if (v_isShared_1063_ == 0)
{
lean_ctor_set(v___x_1062_, 4, v___x_1084_);
lean_ctor_set(v___x_1062_, 3, v___y_1079_);
lean_ctor_set(v___x_1062_, 2, v_v_1067_);
lean_ctor_set(v___x_1062_, 1, v_k_1066_);
lean_ctor_set(v___x_1062_, 0, v___x_1077_);
v___x_1086_ = v___x_1062_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v___x_1077_);
lean_ctor_set(v_reuseFailAlloc_1087_, 1, v_k_1066_);
lean_ctor_set(v_reuseFailAlloc_1087_, 2, v_v_1067_);
lean_ctor_set(v_reuseFailAlloc_1087_, 3, v___y_1079_);
lean_ctor_set(v_reuseFailAlloc_1087_, 4, v___x_1084_);
v___x_1086_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
return v___x_1086_;
}
}
}
v___jp_1090_:
{
lean_object* v___x_1092_; lean_object* v___x_1094_; 
v___x_1092_ = lean_nat_add(v___x_1089_, v___y_1091_);
lean_dec(v___y_1091_);
lean_dec(v___x_1089_);
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 4, v_l_1068_);
lean_ctor_set(v___x_912_, 3, v_l_1051_);
lean_ctor_set(v___x_912_, 2, v_v_1050_);
lean_ctor_set(v___x_912_, 1, v_k_1049_);
lean_ctor_set(v___x_912_, 0, v___x_1092_);
v___x_1094_ = v___x_912_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v___x_1092_);
lean_ctor_set(v_reuseFailAlloc_1098_, 1, v_k_1049_);
lean_ctor_set(v_reuseFailAlloc_1098_, 2, v_v_1050_);
lean_ctor_set(v_reuseFailAlloc_1098_, 3, v_l_1051_);
lean_ctor_set(v_reuseFailAlloc_1098_, 4, v_l_1068_);
v___x_1094_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
lean_object* v___x_1095_; 
v___x_1095_ = lean_nat_add(v___x_1046_, v_size_1047_);
if (!lean_is_scalar(v_r_1069_))
{
lean_object* v_size_1096_; 
v_size_1096_ = lean_ctor_get(v_r_1069_, 0);
lean_inc(v_size_1096_);
v___y_1079_ = v___x_1094_;
v___y_1080_ = v___x_1095_;
v___y_1081_ = v_size_1096_;
goto v___jp_1078_;
}
else
{
lean_object* v___x_1097_; 
v___x_1097_ = lean_unsigned_to_nat(0u);
v___y_1079_ = v___x_1094_;
v___y_1080_ = v___x_1095_;
v___y_1081_ = v___x_1097_;
goto v___jp_1078_;
}
}
}
}
}
else
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1112_; 
v___x_1107_ = lean_nat_add(v___x_1046_, v_size_1048_);
lean_dec(v_size_1048_);
v___x_1108_ = lean_nat_add(v___x_1107_, v_size_1047_);
lean_dec(v___x_1107_);
v___x_1109_ = lean_nat_add(v___x_1046_, v_size_1047_);
v___x_1110_ = lean_nat_add(v___x_1109_, v_size_1065_);
lean_dec(v___x_1109_);
if (v_isShared_1063_ == 0)
{
lean_ctor_set(v___x_1062_, 4, v_r_910_);
lean_ctor_set(v___x_1062_, 3, v_r_1052_);
lean_ctor_set(v___x_1062_, 2, v_v_908_);
lean_ctor_set(v___x_1062_, 1, v_k_907_);
lean_ctor_set(v___x_1062_, 0, v___x_1110_);
v___x_1112_ = v___x_1062_;
goto v_reusejp_1111_;
}
else
{
lean_object* v_reuseFailAlloc_1116_; 
v_reuseFailAlloc_1116_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1116_, 0, v___x_1110_);
lean_ctor_set(v_reuseFailAlloc_1116_, 1, v_k_907_);
lean_ctor_set(v_reuseFailAlloc_1116_, 2, v_v_908_);
lean_ctor_set(v_reuseFailAlloc_1116_, 3, v_r_1052_);
lean_ctor_set(v_reuseFailAlloc_1116_, 4, v_r_910_);
v___x_1112_ = v_reuseFailAlloc_1116_;
goto v_reusejp_1111_;
}
v_reusejp_1111_:
{
lean_object* v___x_1114_; 
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 4, v___x_1112_);
lean_ctor_set(v___x_912_, 3, v_l_1051_);
lean_ctor_set(v___x_912_, 2, v_v_1050_);
lean_ctor_set(v___x_912_, 1, v_k_1049_);
lean_ctor_set(v___x_912_, 0, v___x_1108_);
v___x_1114_ = v___x_912_;
goto v_reusejp_1113_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v___x_1108_);
lean_ctor_set(v_reuseFailAlloc_1115_, 1, v_k_1049_);
lean_ctor_set(v_reuseFailAlloc_1115_, 2, v_v_1050_);
lean_ctor_set(v_reuseFailAlloc_1115_, 3, v_l_1051_);
lean_ctor_set(v_reuseFailAlloc_1115_, 4, v___x_1112_);
v___x_1114_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
return v___x_1114_;
}
}
}
}
}
}
else
{
lean_object* v_l_1123_; 
v_l_1123_ = lean_ctor_get(v_impl_1045_, 3);
if (!lean_is_scalar(v_l_1123_))
{
lean_object* v_r_1124_; lean_object* v_k_1125_; lean_object* v_v_1126_; lean_object* v___x_1128_; uint8_t v_isShared_1129_; uint8_t v_isSharedCheck_1137_; 
lean_inc_ref(v_l_1123_);
v_r_1124_ = lean_ctor_get(v_impl_1045_, 4);
v_k_1125_ = lean_ctor_get(v_impl_1045_, 1);
v_v_1126_ = lean_ctor_get(v_impl_1045_, 2);
v_isSharedCheck_1137_ = !lean_is_exclusive(v_impl_1045_);
if (v_isSharedCheck_1137_ == 0)
{
lean_object* v_unused_1138_; lean_object* v_unused_1139_; 
v_unused_1138_ = lean_ctor_get(v_impl_1045_, 3);
lean_dec(v_unused_1138_);
v_unused_1139_ = lean_ctor_get(v_impl_1045_, 0);
lean_dec(v_unused_1139_);
v___x_1128_ = v_impl_1045_;
v_isShared_1129_ = v_isSharedCheck_1137_;
goto v_resetjp_1127_;
}
else
{
lean_inc(v_r_1124_);
lean_inc(v_v_1126_);
lean_inc(v_k_1125_);
lean_dec(v_impl_1045_);
v___x_1128_ = lean_box(0);
v_isShared_1129_ = v_isSharedCheck_1137_;
goto v_resetjp_1127_;
}
v_resetjp_1127_:
{
lean_object* v___x_1130_; lean_object* v___x_1132_; 
v___x_1130_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1124_);
if (v_isShared_1129_ == 0)
{
lean_ctor_set(v___x_1128_, 3, v_r_1124_);
lean_ctor_set(v___x_1128_, 2, v_v_908_);
lean_ctor_set(v___x_1128_, 1, v_k_907_);
lean_ctor_set(v___x_1128_, 0, v___x_1046_);
v___x_1132_ = v___x_1128_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1136_; 
v_reuseFailAlloc_1136_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1136_, 0, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1136_, 1, v_k_907_);
lean_ctor_set(v_reuseFailAlloc_1136_, 2, v_v_908_);
lean_ctor_set(v_reuseFailAlloc_1136_, 3, v_r_1124_);
lean_ctor_set(v_reuseFailAlloc_1136_, 4, v_r_1124_);
v___x_1132_ = v_reuseFailAlloc_1136_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
lean_object* v___x_1134_; 
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 4, v___x_1132_);
lean_ctor_set(v___x_912_, 3, v_l_1123_);
lean_ctor_set(v___x_912_, 2, v_v_1126_);
lean_ctor_set(v___x_912_, 1, v_k_1125_);
lean_ctor_set(v___x_912_, 0, v___x_1130_);
v___x_1134_ = v___x_912_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v___x_1130_);
lean_ctor_set(v_reuseFailAlloc_1135_, 1, v_k_1125_);
lean_ctor_set(v_reuseFailAlloc_1135_, 2, v_v_1126_);
lean_ctor_set(v_reuseFailAlloc_1135_, 3, v_l_1123_);
lean_ctor_set(v_reuseFailAlloc_1135_, 4, v___x_1132_);
v___x_1134_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
return v___x_1134_;
}
}
}
}
else
{
lean_object* v_r_1140_; 
v_r_1140_ = lean_ctor_get(v_impl_1045_, 4);
lean_inc(v_r_1140_);
if (!lean_is_scalar(v_r_1140_))
{
lean_object* v_k_1141_; lean_object* v_v_1142_; lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1165_; 
lean_inc(v_l_1123_);
v_k_1141_ = lean_ctor_get(v_impl_1045_, 1);
v_v_1142_ = lean_ctor_get(v_impl_1045_, 2);
v_isSharedCheck_1165_ = !lean_is_exclusive(v_impl_1045_);
if (v_isSharedCheck_1165_ == 0)
{
lean_object* v_unused_1166_; lean_object* v_unused_1167_; lean_object* v_unused_1168_; 
v_unused_1166_ = lean_ctor_get(v_impl_1045_, 4);
lean_dec(v_unused_1166_);
v_unused_1167_ = lean_ctor_get(v_impl_1045_, 3);
lean_dec(v_unused_1167_);
v_unused_1168_ = lean_ctor_get(v_impl_1045_, 0);
lean_dec(v_unused_1168_);
v___x_1144_ = v_impl_1045_;
v_isShared_1145_ = v_isSharedCheck_1165_;
goto v_resetjp_1143_;
}
else
{
lean_inc(v_v_1142_);
lean_inc(v_k_1141_);
lean_dec(v_impl_1045_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1165_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
lean_object* v_k_1146_; lean_object* v_v_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1161_; 
v_k_1146_ = lean_ctor_get(v_r_1140_, 1);
v_v_1147_ = lean_ctor_get(v_r_1140_, 2);
v_isSharedCheck_1161_ = !lean_is_exclusive(v_r_1140_);
if (v_isSharedCheck_1161_ == 0)
{
lean_object* v_unused_1162_; lean_object* v_unused_1163_; lean_object* v_unused_1164_; 
v_unused_1162_ = lean_ctor_get(v_r_1140_, 4);
lean_dec(v_unused_1162_);
v_unused_1163_ = lean_ctor_get(v_r_1140_, 3);
lean_dec(v_unused_1163_);
v_unused_1164_ = lean_ctor_get(v_r_1140_, 0);
lean_dec(v_unused_1164_);
v___x_1149_ = v_r_1140_;
v_isShared_1150_ = v_isSharedCheck_1161_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_v_1147_);
lean_inc(v_k_1146_);
lean_dec(v_r_1140_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1161_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v___x_1151_; lean_object* v___x_1153_; 
v___x_1151_ = lean_unsigned_to_nat(3u);
if (v_isShared_1150_ == 0)
{
lean_ctor_set(v___x_1149_, 4, v_l_1123_);
lean_ctor_set(v___x_1149_, 3, v_l_1123_);
lean_ctor_set(v___x_1149_, 2, v_v_1142_);
lean_ctor_set(v___x_1149_, 1, v_k_1141_);
lean_ctor_set(v___x_1149_, 0, v___x_1046_);
v___x_1153_ = v___x_1149_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1160_, 1, v_k_1141_);
lean_ctor_set(v_reuseFailAlloc_1160_, 2, v_v_1142_);
lean_ctor_set(v_reuseFailAlloc_1160_, 3, v_l_1123_);
lean_ctor_set(v_reuseFailAlloc_1160_, 4, v_l_1123_);
v___x_1153_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
lean_object* v___x_1155_; 
if (v_isShared_1145_ == 0)
{
lean_ctor_set(v___x_1144_, 4, v_l_1123_);
lean_ctor_set(v___x_1144_, 2, v_v_908_);
lean_ctor_set(v___x_1144_, 1, v_k_907_);
lean_ctor_set(v___x_1144_, 0, v___x_1046_);
v___x_1155_ = v___x_1144_;
goto v_reusejp_1154_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1159_, 1, v_k_907_);
lean_ctor_set(v_reuseFailAlloc_1159_, 2, v_v_908_);
lean_ctor_set(v_reuseFailAlloc_1159_, 3, v_l_1123_);
lean_ctor_set(v_reuseFailAlloc_1159_, 4, v_l_1123_);
v___x_1155_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1154_;
}
v_reusejp_1154_:
{
lean_object* v___x_1157_; 
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 4, v___x_1155_);
lean_ctor_set(v___x_912_, 3, v___x_1153_);
lean_ctor_set(v___x_912_, 2, v_v_1147_);
lean_ctor_set(v___x_912_, 1, v_k_1146_);
lean_ctor_set(v___x_912_, 0, v___x_1151_);
v___x_1157_ = v___x_912_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v___x_1151_);
lean_ctor_set(v_reuseFailAlloc_1158_, 1, v_k_1146_);
lean_ctor_set(v_reuseFailAlloc_1158_, 2, v_v_1147_);
lean_ctor_set(v_reuseFailAlloc_1158_, 3, v___x_1153_);
lean_ctor_set(v_reuseFailAlloc_1158_, 4, v___x_1155_);
v___x_1157_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
return v___x_1157_;
}
}
}
}
}
}
else
{
lean_object* v___x_1169_; lean_object* v___x_1171_; 
v___x_1169_ = lean_unsigned_to_nat(2u);
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 4, v_r_1140_);
lean_ctor_set(v___x_912_, 3, v_impl_1045_);
lean_ctor_set(v___x_912_, 0, v___x_1169_);
v___x_1171_ = v___x_912_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v___x_1169_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v_k_907_);
lean_ctor_set(v_reuseFailAlloc_1172_, 2, v_v_908_);
lean_ctor_set(v_reuseFailAlloc_1172_, 3, v_impl_1045_);
lean_ctor_set(v_reuseFailAlloc_1172_, 4, v_r_1140_);
v___x_1171_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
return v___x_1171_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1174_ = lean_unsigned_to_nat(1u);
v___x_1175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1174_);
lean_ctor_set(v___x_1175_, 1, v_k_903_);
lean_ctor_set(v___x_1175_, 2, v_v_904_);
lean_ctor_set(v___x_1175_, 3, v_t_905_);
lean_ctor_set(v___x_1175_, 4, v_t_905_);
return v___x_1175_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___redArg(lean_object* v_as_x27_1176_, lean_object* v_b_1177_){
_start:
{
if (!lean_is_scalar(v_as_x27_1176_))
{
lean_object* v_head_1178_; lean_object* v_tail_1179_; lean_object* v_fst_1180_; lean_object* v_snd_1181_; lean_object* v_r_1182_; 
v_head_1178_ = lean_ctor_get(v_as_x27_1176_, 0);
v_tail_1179_ = lean_ctor_get(v_as_x27_1176_, 1);
v_fst_1180_ = lean_ctor_get(v_head_1178_, 0);
v_snd_1181_ = lean_ctor_get(v_head_1178_, 1);
lean_inc(v_snd_1181_);
lean_inc(v_fst_1180_);
v_r_1182_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0___redArg(v_fst_1180_, v_snd_1181_, v_b_1177_);
v_as_x27_1176_ = v_tail_1179_;
v_b_1177_ = v_r_1182_;
goto _start;
}
else
{
return v_b_1177_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___redArg___boxed(lean_object* v_as_x27_1184_, lean_object* v_b_1185_){
_start:
{
lean_object* v_res_1186_; 
v_res_1186_ = l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___redArg(v_as_x27_1184_, v_b_1185_);
lean_dec(v_as_x27_1184_);
return v_res_1186_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHover(lean_object* v_fmt_1195_, lean_object* v_expr_1196_, lean_object* v_lctx_1197_, lean_object* v_location_x3f_1198_, lean_object* v_docString_x3f_1199_, lean_object* v_mkDocString_x3f_1200_, uint8_t v_explicit_1201_){
_start:
{
lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; lean_object* v___x_1207_; lean_object* v___y_1209_; 
v___x_1202_ = lean_unsigned_to_nat(0u);
v___x_1203_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1203_, 0, v___x_1202_);
lean_ctor_set(v___x_1203_, 1, v_fmt_1195_);
v___x_1204_ = ((lean_object*)(l_Lean_MessageData_withExprHover___closed__3));
v___x_1205_ = lean_box(0);
v___x_1206_ = 0;
v___x_1207_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1207_, 0, v___x_1204_);
lean_ctor_set(v___x_1207_, 1, v_lctx_1197_);
lean_ctor_set(v___x_1207_, 2, v___x_1205_);
lean_ctor_set(v___x_1207_, 3, v_expr_1196_);
lean_ctor_set_uint8(v___x_1207_, sizeof(void*)*4, v___x_1206_);
lean_ctor_set_uint8(v___x_1207_, sizeof(void*)*4 + 1, v___x_1206_);
if (!lean_is_scalar(v_mkDocString_x3f_1200_))
{
lean_dec(v_docString_x3f_1199_);
v___y_1209_ = v_mkDocString_x3f_1200_;
goto v___jp_1208_;
}
else
{
if (!lean_is_scalar(v_docString_x3f_1199_))
{
lean_object* v_val_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1227_; 
v_val_1219_ = lean_ctor_get(v_docString_x3f_1199_, 0);
v_isSharedCheck_1227_ = !lean_is_exclusive(v_docString_x3f_1199_);
if (v_isSharedCheck_1227_ == 0)
{
v___x_1221_ = v_docString_x3f_1199_;
v_isShared_1222_ = v_isSharedCheck_1227_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_val_1219_);
lean_dec(v_docString_x3f_1199_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1227_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v___f_1223_; lean_object* v___x_1225_; 
v___f_1223_ = lean_alloc_closure((void*)(l_Lean_MessageData_withExprHover___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1223_, 0, v_val_1219_);
if (v_isShared_1222_ == 0)
{
lean_ctor_set(v___x_1221_, 0, v___f_1223_);
v___x_1225_ = v___x_1221_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1226_; 
v_reuseFailAlloc_1226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1226_, 0, v___f_1223_);
v___x_1225_ = v_reuseFailAlloc_1226_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
v___y_1209_ = v___x_1225_;
goto v___jp_1208_;
}
}
}
else
{
v___y_1209_ = v_mkDocString_x3f_1200_;
goto v___jp_1208_;
}
}
v___jp_1208_:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v_r_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1210_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1210_, 0, v___x_1207_);
lean_ctor_set(v___x_1210_, 1, v_location_x3f_1198_);
lean_ctor_set(v___x_1210_, 2, v___y_1209_);
lean_ctor_set_uint8(v___x_1210_, sizeof(void*)*3, v_explicit_1201_);
v___x_1211_ = lean_alloc_ctor(13, 1, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1210_);
v___x_1212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1212_, 0, v___x_1202_);
lean_ctor_set(v___x_1212_, 1, v___x_1211_);
v___x_1213_ = lean_box(0);
v___x_1214_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1214_, 0, v___x_1212_);
lean_ctor_set(v___x_1214_, 1, v___x_1213_);
v_r_1215_ = lean_box(1);
v___x_1216_ = l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___redArg(v___x_1214_, v_r_1215_);
lean_dec_ref_known(v___x_1214_, 2);
v___x_1217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1217_, 0, v___x_1203_);
lean_ctor_set(v___x_1217_, 1, v___x_1216_);
v___x_1218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1218_, 0, v___x_1217_);
return v___x_1218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHover___boxed(lean_object* v_fmt_1228_, lean_object* v_expr_1229_, lean_object* v_lctx_1230_, lean_object* v_location_x3f_1231_, lean_object* v_docString_x3f_1232_, lean_object* v_mkDocString_x3f_1233_, lean_object* v_explicit_1234_){
_start:
{
uint8_t v_explicit_boxed_1235_; lean_object* v_res_1236_; 
v_explicit_boxed_1235_ = lean_unbox(v_explicit_1234_);
v_res_1236_ = l_Lean_MessageData_withExprHover(v_fmt_1228_, v_expr_1229_, v_lctx_1230_, v_location_x3f_1231_, v_docString_x3f_1232_, v_mkDocString_x3f_1233_, v_explicit_boxed_1235_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0(lean_object* v_00_u03b2_1237_, lean_object* v_k_1238_, lean_object* v_v_1239_, lean_object* v_t_1240_, lean_object* v_hl_1241_){
_start:
{
lean_object* v___x_1242_; 
v___x_1242_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0___redArg(v_k_1238_, v_v_1239_, v_t_1240_);
return v___x_1242_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1(lean_object* v_as_1243_, lean_object* v_as_x27_1244_, lean_object* v_b_1245_, lean_object* v_a_1246_){
_start:
{
lean_object* v___x_1247_; 
v___x_1247_ = l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___redArg(v_as_x27_1244_, v_b_1245_);
return v___x_1247_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___boxed(lean_object* v_as_1248_, lean_object* v_as_x27_1249_, lean_object* v_b_1250_, lean_object* v_a_1251_){
_start:
{
lean_object* v_res_1252_; 
v_res_1252_ = l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1(v_as_1248_, v_as_x27_1249_, v_b_1250_, v_a_1251_);
lean_dec(v_as_x27_1249_);
lean_dec(v_as_1248_);
return v_res_1252_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___redArg___lam__0(lean_object* v_fmt_1253_, lean_object* v_expr_1254_, lean_object* v_location_x3f_1255_, lean_object* v_docString_x3f_1256_, lean_object* v_mkDocString_x3f_1257_, uint8_t v_explicit_1258_, lean_object* v_toPure_1259_, lean_object* v_lctx_1260_){
_start:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1261_ = l_Lean_MessageData_withExprHover(v_fmt_1253_, v_expr_1254_, v_lctx_1260_, v_location_x3f_1255_, v_docString_x3f_1256_, v_mkDocString_x3f_1257_, v_explicit_1258_);
v___x_1262_ = lean_apply_2(v_toPure_1259_, lean_box(0), v___x_1261_);
return v___x_1262_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___redArg___lam__0___boxed(lean_object* v_fmt_1263_, lean_object* v_expr_1264_, lean_object* v_location_x3f_1265_, lean_object* v_docString_x3f_1266_, lean_object* v_mkDocString_x3f_1267_, lean_object* v_explicit_1268_, lean_object* v_toPure_1269_, lean_object* v_lctx_1270_){
_start:
{
uint8_t v_explicit_boxed_1271_; lean_object* v_res_1272_; 
v_explicit_boxed_1271_ = lean_unbox(v_explicit_1268_);
v_res_1272_ = l_Lean_MessageData_withExprHoverM___redArg___lam__0(v_fmt_1263_, v_expr_1264_, v_location_x3f_1265_, v_docString_x3f_1266_, v_mkDocString_x3f_1267_, v_explicit_boxed_1271_, v_toPure_1269_, v_lctx_1270_);
return v_res_1272_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___redArg(lean_object* v_inst_1273_, lean_object* v_inst_1274_, lean_object* v_fmt_1275_, lean_object* v_expr_1276_, lean_object* v_lctx_x3f_1277_, lean_object* v_location_x3f_1278_, lean_object* v_docString_x3f_1279_, lean_object* v_mkDocString_x3f_1280_, uint8_t v_explicit_1281_){
_start:
{
lean_object* v_toApplicative_1282_; lean_object* v_toBind_1283_; lean_object* v_toPure_1284_; lean_object* v___x_1285_; lean_object* v___f_1286_; 
v_toApplicative_1282_ = lean_ctor_get(v_inst_1273_, 0);
lean_inc_ref(v_toApplicative_1282_);
v_toBind_1283_ = lean_ctor_get(v_inst_1273_, 1);
lean_inc(v_toBind_1283_);
lean_dec_ref(v_inst_1273_);
v_toPure_1284_ = lean_ctor_get(v_toApplicative_1282_, 1);
lean_inc_n(v_toPure_1284_, 2);
lean_dec_ref(v_toApplicative_1282_);
v___x_1285_ = lean_box(v_explicit_1281_);
v___f_1286_ = lean_alloc_closure((void*)(l_Lean_MessageData_withExprHoverM___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_1286_, 0, v_fmt_1275_);
lean_closure_set(v___f_1286_, 1, v_expr_1276_);
lean_closure_set(v___f_1286_, 2, v_location_x3f_1278_);
lean_closure_set(v___f_1286_, 3, v_docString_x3f_1279_);
lean_closure_set(v___f_1286_, 4, v_mkDocString_x3f_1280_);
lean_closure_set(v___f_1286_, 5, v___x_1285_);
lean_closure_set(v___f_1286_, 6, v_toPure_1284_);
if (!lean_is_scalar(v_lctx_x3f_1277_))
{
lean_object* v_val_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; 
lean_dec(v_inst_1274_);
v_val_1288_ = lean_ctor_get(v_lctx_x3f_1277_, 0);
lean_inc(v_val_1288_);
lean_dec_ref_known(v_lctx_x3f_1277_, 1);
v___x_1289_ = lean_apply_2(v_toPure_1284_, lean_box(0), v_val_1288_);
v___x_1290_ = lean_apply_4(v_toBind_1283_, lean_box(0), lean_box(0), v___x_1289_, v___f_1286_);
return v___x_1290_;
}
else
{
lean_object* v___x_1287_; 
lean_dec(v_toPure_1284_);
v___x_1287_ = lean_apply_4(v_toBind_1283_, lean_box(0), lean_box(0), v_inst_1274_, v___f_1286_);
return v___x_1287_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___redArg___boxed(lean_object* v_inst_1291_, lean_object* v_inst_1292_, lean_object* v_fmt_1293_, lean_object* v_expr_1294_, lean_object* v_lctx_x3f_1295_, lean_object* v_location_x3f_1296_, lean_object* v_docString_x3f_1297_, lean_object* v_mkDocString_x3f_1298_, lean_object* v_explicit_1299_){
_start:
{
uint8_t v_explicit_boxed_1300_; lean_object* v_res_1301_; 
v_explicit_boxed_1300_ = lean_unbox(v_explicit_1299_);
v_res_1301_ = l_Lean_MessageData_withExprHoverM___redArg(v_inst_1291_, v_inst_1292_, v_fmt_1293_, v_expr_1294_, v_lctx_x3f_1295_, v_location_x3f_1296_, v_docString_x3f_1297_, v_mkDocString_x3f_1298_, v_explicit_boxed_1300_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM(lean_object* v_m_1302_, lean_object* v_inst_1303_, lean_object* v_inst_1304_, lean_object* v_fmt_1305_, lean_object* v_expr_1306_, lean_object* v_lctx_x3f_1307_, lean_object* v_location_x3f_1308_, lean_object* v_docString_x3f_1309_, lean_object* v_mkDocString_x3f_1310_, uint8_t v_explicit_1311_){
_start:
{
lean_object* v___x_1312_; 
v___x_1312_ = l_Lean_MessageData_withExprHoverM___redArg(v_inst_1303_, v_inst_1304_, v_fmt_1305_, v_expr_1306_, v_lctx_x3f_1307_, v_location_x3f_1308_, v_docString_x3f_1309_, v_mkDocString_x3f_1310_, v_explicit_1311_);
return v___x_1312_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___boxed(lean_object* v_m_1313_, lean_object* v_inst_1314_, lean_object* v_inst_1315_, lean_object* v_fmt_1316_, lean_object* v_expr_1317_, lean_object* v_lctx_x3f_1318_, lean_object* v_location_x3f_1319_, lean_object* v_docString_x3f_1320_, lean_object* v_mkDocString_x3f_1321_, lean_object* v_explicit_1322_){
_start:
{
uint8_t v_explicit_boxed_1323_; lean_object* v_res_1324_; 
v_explicit_boxed_1323_ = lean_unbox(v_explicit_1322_);
v_res_1324_ = l_Lean_MessageData_withExprHoverM(v_m_1313_, v_inst_1314_, v_inst_1315_, v_fmt_1316_, v_expr_1317_, v_lctx_x3f_1318_, v_location_x3f_1319_, v_docString_x3f_1320_, v_mkDocString_x3f_1321_, v_explicit_boxed_1323_);
return v_res_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofUserName___redArg___lam__0(lean_object* v_userName_1325_, lean_object* v_display_1326_, lean_object* v_toPure_1327_, lean_object* v_inst_1328_, lean_object* v_inst_1329_, lean_object* v_____do__lift_1330_){
_start:
{
lean_object* v___x_1331_; 
v___x_1331_ = l_Lean_LocalContext_findFromUserName_x3f(v_____do__lift_1330_, v_userName_1325_);
if (!lean_is_scalar(v___x_1331_))
{
lean_object* v_val_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1348_; 
lean_dec(v_toPure_1327_);
v_val_1334_ = lean_ctor_get(v___x_1331_, 0);
v_isSharedCheck_1348_ = !lean_is_exclusive(v___x_1331_);
if (v_isSharedCheck_1348_ == 0)
{
v___x_1336_ = v___x_1331_;
v_isShared_1337_ = v_isSharedCheck_1348_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_val_1334_);
lean_dec(v___x_1331_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1348_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
uint8_t v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1341_; 
v___x_1338_ = 1;
v___x_1339_ = l_Lean_Name_toString(v_display_1326_, v___x_1338_);
if (v_isShared_1337_ == 0)
{
lean_ctor_set_tag(v___x_1336_, 3);
lean_ctor_set(v___x_1336_, 0, v___x_1339_);
v___x_1341_ = v___x_1336_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v___x_1339_);
v___x_1341_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; uint8_t v___x_1345_; lean_object* v___x_1346_; 
v___x_1342_ = l_Lean_LocalDecl_fvarId(v_val_1334_);
lean_dec(v_val_1334_);
v___x_1343_ = l_Lean_Expr_fvar___override(v___x_1342_);
v___x_1344_ = lean_box(0);
v___x_1345_ = 0;
v___x_1346_ = l_Lean_MessageData_withExprHoverM___redArg(v_inst_1328_, v_inst_1329_, v___x_1341_, v___x_1343_, v___x_1344_, v___x_1344_, v___x_1344_, v___x_1344_, v___x_1345_);
return v___x_1346_;
}
}
}
else
{
lean_object* v___x_1332_; lean_object* v___x_1333_; 
lean_dec(v_inst_1329_);
lean_dec_ref(v_inst_1328_);
v___x_1332_ = l_Lean_MessageData_ofName(v_display_1326_);
v___x_1333_ = lean_apply_2(v_toPure_1327_, lean_box(0), v___x_1332_);
return v___x_1333_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofUserName___redArg___lam__0___boxed(lean_object* v_userName_1349_, lean_object* v_display_1350_, lean_object* v_toPure_1351_, lean_object* v_inst_1352_, lean_object* v_inst_1353_, lean_object* v_____do__lift_1354_){
_start:
{
lean_object* v_res_1355_; 
v_res_1355_ = l_Lean_MessageData_ofUserName___redArg___lam__0(v_userName_1349_, v_display_1350_, v_toPure_1351_, v_inst_1352_, v_inst_1353_, v_____do__lift_1354_);
lean_dec_ref(v_____do__lift_1354_);
lean_dec(v_userName_1349_);
return v_res_1355_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofUserName___redArg(lean_object* v_inst_1356_, lean_object* v_inst_1357_, lean_object* v_userName_1358_){
_start:
{
lean_object* v_toApplicative_1359_; lean_object* v_toBind_1360_; lean_object* v_toPure_1361_; lean_object* v_display_1362_; lean_object* v___f_1363_; lean_object* v___x_1364_; 
v_toApplicative_1359_ = lean_ctor_get(v_inst_1356_, 0);
v_toBind_1360_ = lean_ctor_get(v_inst_1356_, 1);
lean_inc(v_toBind_1360_);
v_toPure_1361_ = lean_ctor_get(v_toApplicative_1359_, 1);
lean_inc(v_toPure_1361_);
lean_inc(v_userName_1358_);
v_display_1362_ = l_Lean_Name_simpMacroScopes(v_userName_1358_);
lean_inc(v_inst_1357_);
v___f_1363_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofUserName___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1363_, 0, v_userName_1358_);
lean_closure_set(v___f_1363_, 1, v_display_1362_);
lean_closure_set(v___f_1363_, 2, v_toPure_1361_);
lean_closure_set(v___f_1363_, 3, v_inst_1356_);
lean_closure_set(v___f_1363_, 4, v_inst_1357_);
v___x_1364_ = lean_apply_4(v_toBind_1360_, lean_box(0), lean_box(0), v_inst_1357_, v___f_1363_);
return v___x_1364_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofUserName(lean_object* v_m_1365_, lean_object* v_inst_1366_, lean_object* v_inst_1367_, lean_object* v_userName_1368_){
_start:
{
lean_object* v___x_1369_; 
v___x_1369_ = l_Lean_MessageData_ofUserName___redArg(v_inst_1366_, v_inst_1367_, v_userName_1368_);
return v___x_1369_;
}
}
static lean_object* _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0(void){
_start:
{
lean_object* v___x_1370_; 
v___x_1370_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1370_;
}
}
static lean_object* _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1(void){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1371_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0);
v___x_1372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1371_);
return v___x_1372_;
}
}
static lean_object* _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2(void){
_start:
{
lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; 
v___x_1373_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1);
v___x_1374_ = lean_unsigned_to_nat(0u);
v___x_1375_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1375_, 0, v___x_1374_);
lean_ctor_set(v___x_1375_, 1, v___x_1374_);
lean_ctor_set(v___x_1375_, 2, v___x_1374_);
lean_ctor_set(v___x_1375_, 3, v___x_1374_);
lean_ctor_set(v___x_1375_, 4, v___x_1373_);
lean_ctor_set(v___x_1375_, 5, v___x_1373_);
lean_ctor_set(v___x_1375_, 6, v___x_1373_);
lean_ctor_set(v___x_1375_, 7, v___x_1373_);
lean_ctor_set(v___x_1375_, 8, v___x_1373_);
lean_ctor_set(v___x_1375_, 9, v___x_1373_);
lean_ctor_set(v___x_1375_, 10, v___x_1373_);
return v___x_1375_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(lean_object* v_mctx_x3f_1376_, lean_object* v_a_1377_){
_start:
{
switch(lean_ptr_tag(v_a_1377_))
{
case 11:
{
if (!lean_is_scalar(v_mctx_x3f_1376_))
{
lean_object* v_hasSyntheticSorry_1382_; lean_object* v_val_1383_; lean_object* v___x_1384_; uint8_t v___x_1385_; 
v_hasSyntheticSorry_1382_ = lean_ctor_get(v_a_1377_, 1);
lean_inc_ref(v_hasSyntheticSorry_1382_);
lean_dec_ref_known(v_a_1377_, 2);
v_val_1383_ = lean_ctor_get(v_mctx_x3f_1376_, 0);
lean_inc(v_val_1383_);
lean_dec_ref_known(v_mctx_x3f_1376_, 1);
v___x_1384_ = lean_apply_1(v_hasSyntheticSorry_1382_, v_val_1383_);
v___x_1385_ = lean_unbox(v___x_1384_);
return v___x_1385_;
}
else
{
lean_object* v_hasSyntheticSorry_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; uint8_t v___x_1381_; 
v_hasSyntheticSorry_1378_ = lean_ctor_get(v_a_1377_, 1);
lean_inc_ref(v_hasSyntheticSorry_1378_);
lean_dec_ref_known(v_a_1377_, 2);
v___x_1379_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2);
v___x_1380_ = lean_apply_1(v_hasSyntheticSorry_1378_, v___x_1379_);
v___x_1381_ = lean_unbox(v___x_1380_);
return v___x_1381_;
}
}
case 4:
{
lean_object* v_a_1386_; lean_object* v_a_1387_; lean_object* v_mctx_1388_; lean_object* v___x_1389_; 
lean_dec(v_mctx_x3f_1376_);
v_a_1386_ = lean_ctor_get(v_a_1377_, 0);
lean_inc_ref(v_a_1386_);
v_a_1387_ = lean_ctor_get(v_a_1377_, 1);
lean_inc_ref(v_a_1387_);
lean_dec_ref_known(v_a_1377_, 2);
v_mctx_1388_ = lean_ctor_get(v_a_1386_, 1);
lean_inc_ref(v_mctx_1388_);
lean_dec_ref(v_a_1386_);
v___x_1389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1389_, 0, v_mctx_1388_);
v_mctx_x3f_1376_ = v___x_1389_;
v_a_1377_ = v_a_1387_;
goto _start;
}
case 5:
{
lean_object* v_a_1391_; 
v_a_1391_ = lean_ctor_get(v_a_1377_, 1);
lean_inc_ref(v_a_1391_);
lean_dec_ref_known(v_a_1377_, 2);
v_a_1377_ = v_a_1391_;
goto _start;
}
case 6:
{
lean_object* v_a_1393_; 
v_a_1393_ = lean_ctor_get(v_a_1377_, 1);
lean_inc_ref(v_a_1393_);
lean_dec_ref_known(v_a_1377_, 2);
v_a_1377_ = v_a_1393_;
goto _start;
}
case 7:
{
lean_object* v_a_1395_; 
v_a_1395_ = lean_ctor_get(v_a_1377_, 0);
lean_inc_ref(v_a_1395_);
lean_dec_ref_known(v_a_1377_, 1);
v_a_1377_ = v_a_1395_;
goto _start;
}
case 8:
{
lean_object* v_a_1397_; lean_object* v_a_1398_; uint8_t v___x_1399_; 
v_a_1397_ = lean_ctor_get(v_a_1377_, 0);
lean_inc_ref(v_a_1397_);
v_a_1398_ = lean_ctor_get(v_a_1377_, 1);
lean_inc_ref(v_a_1398_);
lean_dec_ref_known(v_a_1377_, 2);
lean_inc(v_mctx_x3f_1376_);
v___x_1399_ = l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(v_mctx_x3f_1376_, v_a_1397_);
if (v___x_1399_ == 0)
{
v_a_1377_ = v_a_1398_;
goto _start;
}
else
{
lean_dec_ref(v_a_1398_);
lean_dec(v_mctx_x3f_1376_);
return v___x_1399_;
}
}
case 9:
{
lean_object* v_a_1401_; 
v_a_1401_ = lean_ctor_get(v_a_1377_, 1);
lean_inc_ref(v_a_1401_);
lean_dec_ref_known(v_a_1377_, 2);
v_a_1377_ = v_a_1401_;
goto _start;
}
case 12:
{
lean_object* v_a_1403_; 
v_a_1403_ = lean_ctor_get(v_a_1377_, 1);
lean_inc_ref(v_a_1403_);
lean_dec_ref_known(v_a_1377_, 2);
v_a_1377_ = v_a_1403_;
goto _start;
}
case 10:
{
lean_object* v_msg_1405_; lean_object* v_children_1406_; uint8_t v___x_1407_; 
v_msg_1405_ = lean_ctor_get(v_a_1377_, 1);
lean_inc_ref(v_msg_1405_);
v_children_1406_ = lean_ctor_get(v_a_1377_, 2);
lean_inc_ref(v_children_1406_);
lean_dec_ref_known(v_a_1377_, 3);
lean_inc(v_mctx_x3f_1376_);
v___x_1407_ = l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(v_mctx_x3f_1376_, v_msg_1405_);
if (v___x_1407_ == 0)
{
lean_object* v___x_1408_; lean_object* v___x_1409_; uint8_t v___x_1410_; 
v___x_1408_ = lean_unsigned_to_nat(0u);
v___x_1409_ = lean_array_get_size(v_children_1406_);
v___x_1410_ = lean_nat_dec_lt(v___x_1408_, v___x_1409_);
if (v___x_1410_ == 0)
{
lean_dec_ref(v_children_1406_);
lean_dec(v_mctx_x3f_1376_);
return v___x_1410_;
}
else
{
if (v___x_1410_ == 0)
{
lean_dec_ref(v_children_1406_);
lean_dec(v_mctx_x3f_1376_);
return v___x_1410_;
}
else
{
size_t v___x_1411_; size_t v___x_1412_; uint8_t v___x_1413_; 
v___x_1411_ = ((size_t)0ULL);
v___x_1412_ = lean_usize_of_nat(v___x_1409_);
v___x_1413_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit_spec__0(v_mctx_x3f_1376_, v_children_1406_, v___x_1411_, v___x_1412_);
lean_dec_ref(v_children_1406_);
return v___x_1413_;
}
}
}
else
{
lean_dec_ref(v_children_1406_);
lean_dec(v_mctx_x3f_1376_);
return v___x_1407_;
}
}
default: 
{
uint8_t v___x_1414_; 
lean_dec_ref(v_a_1377_);
lean_dec(v_mctx_x3f_1376_);
v___x_1414_ = 0;
return v___x_1414_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit_spec__0(lean_object* v_mctx_x3f_1415_, lean_object* v_as_1416_, size_t v_i_1417_, size_t v_stop_1418_){
_start:
{
uint8_t v___x_1419_; 
v___x_1419_ = lean_usize_dec_eq(v_i_1417_, v_stop_1418_);
if (v___x_1419_ == 0)
{
lean_object* v___x_1420_; uint8_t v___x_1421_; 
v___x_1420_ = lean_array_uget_borrowed(v_as_1416_, v_i_1417_);
lean_inc(v___x_1420_);
lean_inc(v_mctx_x3f_1415_);
v___x_1421_ = l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(v_mctx_x3f_1415_, v___x_1420_);
if (v___x_1421_ == 0)
{
size_t v___x_1422_; size_t v___x_1423_; 
v___x_1422_ = ((size_t)1ULL);
v___x_1423_ = lean_usize_add(v_i_1417_, v___x_1422_);
v_i_1417_ = v___x_1423_;
goto _start;
}
else
{
lean_dec(v_mctx_x3f_1415_);
return v___x_1421_;
}
}
else
{
uint8_t v___x_1425_; 
lean_dec(v_mctx_x3f_1415_);
v___x_1425_ = 0;
return v___x_1425_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit_spec__0___boxed(lean_object* v_mctx_x3f_1426_, lean_object* v_as_1427_, lean_object* v_i_1428_, lean_object* v_stop_1429_){
_start:
{
size_t v_i_boxed_1430_; size_t v_stop_boxed_1431_; uint8_t v_res_1432_; lean_object* v_r_1433_; 
v_i_boxed_1430_ = lean_unbox_usize(v_i_1428_);
lean_dec(v_i_1428_);
v_stop_boxed_1431_ = lean_unbox_usize(v_stop_1429_);
lean_dec(v_stop_1429_);
v_res_1432_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit_spec__0(v_mctx_x3f_1426_, v_as_1427_, v_i_boxed_1430_, v_stop_boxed_1431_);
lean_dec_ref(v_as_1427_);
v_r_1433_ = lean_box(v_res_1432_);
return v_r_1433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___boxed(lean_object* v_mctx_x3f_1434_, lean_object* v_a_1435_){
_start:
{
uint8_t v_res_1436_; lean_object* v_r_1437_; 
v_res_1436_ = l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(v_mctx_x3f_1434_, v_a_1435_);
v_r_1437_ = lean_box(v_res_1436_);
return v_r_1437_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object* v_msg_1438_){
_start:
{
lean_object* v___x_1439_; uint8_t v___x_1440_; 
v___x_1439_ = lean_box(0);
v___x_1440_ = l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(v___x_1439_, v_msg_1438_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_hasSyntheticSorry___boxed(lean_object* v_msg_1441_){
_start:
{
uint8_t v_res_1442_; lean_object* v_r_1443_; 
v_res_1442_ = l_Lean_MessageData_hasSyntheticSorry(v_msg_1441_);
v_r_1443_ = lean_box(v_res_1442_);
return v_r_1443_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__spec__0(lean_object* v_name_1444_, lean_object* v_decl_1445_, lean_object* v_ref_1446_){
_start:
{
lean_object* v_defValue_1448_; lean_object* v_descr_1449_; lean_object* v_deprecation_x3f_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; 
v_defValue_1448_ = lean_ctor_get(v_decl_1445_, 0);
v_descr_1449_ = lean_ctor_get(v_decl_1445_, 1);
v_deprecation_x3f_1450_ = lean_ctor_get(v_decl_1445_, 2);
lean_inc(v_defValue_1448_);
v___x_1451_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1451_, 0, v_defValue_1448_);
lean_inc(v_deprecation_x3f_1450_);
lean_inc_ref(v_descr_1449_);
lean_inc_n(v_name_1444_, 2);
v___x_1452_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1452_, 0, v_name_1444_);
lean_ctor_set(v___x_1452_, 1, v_ref_1446_);
lean_ctor_set(v___x_1452_, 2, v___x_1451_);
lean_ctor_set(v___x_1452_, 3, v_descr_1449_);
lean_ctor_set(v___x_1452_, 4, v_deprecation_x3f_1450_);
v___x_1453_ = lean_register_option(v_name_1444_, v___x_1452_);
if (lean_ptr_tag(v___x_1453_) == 0)
{
lean_object* v___x_1454_; uint8_t v_tag_1455_; 
lean_dec_ref_known(v___x_1453_, 1);
lean_inc(v_defValue_1448_);
v___x_1454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1454_, 0, v_name_1444_);
lean_ctor_set(v___x_1454_, 1, v_defValue_1448_);
v_tag_1455_ = 0;
struct lean_results_1 _res = {v___x_1454_, v_tag_1455_};
return _res;
}
else
{
lean_object* v_a_1456_; uint8_t v_tag_1457_; 
lean_dec(v_name_1444_);
v_a_1456_ = lean_ctor_get(v___x_1453_, 0);
lean_inc(v_a_1456_);
lean_dec_ref_known(v___x_1453_, 1);
v_tag_1457_ = 1;
struct lean_results_1 _res = {v_a_1456_, v_tag_1457_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_1458_, lean_object* v_decl_1459_, lean_object* v_ref_1460_, lean_object* v_a_1461_){
_start:
{
lean_object* v_res_1462_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__spec__0(v_name_1458_, v_decl_1459_, v_ref_1460_);
v_res_1462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1462_, 0, _res.v0);
}
lean_dec_ref(v_decl_1459_);
return v_res_1462_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1476_ = ((lean_object*)(l___private_Lean_Message_0__Lean_MessageData_initFn___closed__1_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_));
v___x_1477_ = ((lean_object*)(l___private_Lean_Message_0__Lean_MessageData_initFn___closed__3_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_));
v___x_1478_ = ((lean_object*)(l___private_Lean_Message_0__Lean_MessageData_initFn___closed__4_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__spec__0(v___x_1476_, v___x_1477_, v___x_1478_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4____boxed(lean_object* v_a_1481_){
_start:
{
lean_object* v_res_1482_; 
{
struct lean_results_1 _res = l___private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_();
v_res_1482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1482_, 0, _res.v0);
}
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_MessageData_formatAux_spec__0(lean_object* v_a_1483_){
_start:
{
lean_object* v___x_1484_; 
v___x_1484_ = lean_nat_to_int(v_a_1483_);
return v___x_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_MessageData_formatAux_spec__3(lean_object* v_opts_1485_, lean_object* v_opt_1486_){
_start:
{
lean_object* v_name_1487_; lean_object* v_defValue_1488_; lean_object* v_map_1489_; lean_object* v___x_1490_; 
v_name_1487_ = lean_ctor_get(v_opt_1486_, 0);
v_defValue_1488_ = lean_ctor_get(v_opt_1486_, 1);
v_map_1489_ = lean_ctor_get(v_opts_1485_, 0);
v___x_1490_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1489_, v_name_1487_);
if (!lean_is_scalar(v___x_1490_))
{
lean_object* v_val_1491_; 
v_val_1491_ = lean_ctor_get(v___x_1490_, 0);
lean_inc(v_val_1491_);
lean_dec_ref_known(v___x_1490_, 1);
if (lean_obj_tag(v_val_1491_) == 3)
{
lean_object* v_v_1492_; 
v_v_1492_ = lean_ctor_get(v_val_1491_, 0);
lean_inc(v_v_1492_);
lean_dec_ref_known(v_val_1491_, 1);
return v_v_1492_;
}
else
{
lean_dec(v_val_1491_);
lean_inc(v_defValue_1488_);
return v_defValue_1488_;
}
}
else
{
lean_inc(v_defValue_1488_);
return v_defValue_1488_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_MessageData_formatAux_spec__3___boxed(lean_object* v_opts_1493_, lean_object* v_opt_1494_){
_start:
{
lean_object* v_res_1495_; 
v_res_1495_ = l_Lean_Option_get___at___00Lean_MessageData_formatAux_spec__3(v_opts_1493_, v_opt_1494_);
lean_dec_ref(v_opt_1494_);
lean_dec_ref(v_opts_1493_);
return v_res_1495_;
}
}
static lean_object* _init_l_panic___at___00Lean_MessageData_formatAux_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; 
v___x_1496_ = lean_box(0);
v___x_1497_ = l_instMonadBaseIO;
v___x_1498_ = l_instInhabitedOfMonad___redArg(v___x_1497_, v___x_1496_);
return v___x_1498_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_MessageData_formatAux_spec__4(lean_object* v_msg_1499_){
_start:
{
lean_object* v___x_1501_; lean_object* v___x_1471__overap_1502_; lean_object* v___x_1503_; 
v___x_1501_ = lean_obj_once(&l_panic___at___00Lean_MessageData_formatAux_spec__4___closed__0, &l_panic___at___00Lean_MessageData_formatAux_spec__4___closed__0_once, _init_l_panic___at___00Lean_MessageData_formatAux_spec__4___closed__0);
v___x_1471__overap_1502_ = lean_panic_fn_borrowed(v___x_1501_, v_msg_1499_);
v___x_1503_ = lean_apply_1(v___x_1471__overap_1502_, lean_box(0));
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_MessageData_formatAux_spec__4___boxed(lean_object* v_msg_1504_, lean_object* v___y_1505_){
_start:
{
lean_object* v_res_1506_; 
v_res_1506_ = l_panic___at___00Lean_MessageData_formatAux_spec__4(v_msg_1504_);
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_MessageData_formatAux_spec__2_spec__2(lean_object* v_x_1507_, lean_object* v_x_1508_, lean_object* v_x_1509_){
_start:
{
if (!lean_is_scalar(v_x_1509_))
{
lean_object* v_head_1510_; lean_object* v_tail_1511_; lean_object* v___x_1513_; uint8_t v_isShared_1514_; uint8_t v_isSharedCheck_1520_; 
v_head_1510_ = lean_ctor_get(v_x_1509_, 0);
v_tail_1511_ = lean_ctor_get(v_x_1509_, 1);
v_isSharedCheck_1520_ = !lean_is_exclusive(v_x_1509_);
if (v_isSharedCheck_1520_ == 0)
{
v___x_1513_ = v_x_1509_;
v_isShared_1514_ = v_isSharedCheck_1520_;
goto v_resetjp_1512_;
}
else
{
lean_inc(v_tail_1511_);
lean_inc(v_head_1510_);
lean_dec(v_x_1509_);
v___x_1513_ = lean_box(0);
v_isShared_1514_ = v_isSharedCheck_1520_;
goto v_resetjp_1512_;
}
v_resetjp_1512_:
{
lean_object* v___x_1516_; 
lean_inc(v_x_1507_);
if (v_isShared_1514_ == 0)
{
lean_ctor_set_tag(v___x_1513_, 5);
lean_ctor_set(v___x_1513_, 1, v_x_1507_);
lean_ctor_set(v___x_1513_, 0, v_x_1508_);
v___x_1516_ = v___x_1513_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1519_; 
v_reuseFailAlloc_1519_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1519_, 0, v_x_1508_);
lean_ctor_set(v_reuseFailAlloc_1519_, 1, v_x_1507_);
v___x_1516_ = v_reuseFailAlloc_1519_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
lean_object* v___x_1517_; 
v___x_1517_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1517_, 0, v___x_1516_);
lean_ctor_set(v___x_1517_, 1, v_head_1510_);
v_x_1508_ = v___x_1517_;
v_x_1509_ = v_tail_1511_;
goto _start;
}
}
}
else
{
lean_dec(v_x_1507_);
return v_x_1508_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_MessageData_formatAux_spec__2(lean_object* v_x_1521_, lean_object* v_x_1522_){
_start:
{
if (!lean_is_scalar(v_x_1521_))
{
lean_object* v_tail_1524_; 
v_tail_1524_ = lean_ctor_get(v_x_1521_, 1);
if (!lean_is_scalar(v_tail_1524_))
{
lean_object* v_head_1526_; lean_object* v___x_1527_; 
lean_inc_ref(v_tail_1524_);
v_head_1526_ = lean_ctor_get(v_x_1521_, 0);
lean_inc(v_head_1526_);
lean_dec_ref_known(v_x_1521_, 2);
v___x_1527_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_MessageData_formatAux_spec__2_spec__2(v_x_1522_, v_head_1526_, v_tail_1524_);
return v___x_1527_;
}
else
{
lean_object* v_head_1525_; 
lean_dec(v_x_1522_);
v_head_1525_ = lean_ctor_get(v_x_1521_, 0);
lean_inc(v_head_1525_);
lean_dec_ref_known(v_x_1521_, 2);
return v_head_1525_;
}
}
else
{
lean_object* v___x_1523_; 
lean_dec(v_x_1522_);
v___x_1523_ = lean_box(0);
return v___x_1523_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_formatAux(lean_object* v_x_1548_, lean_object* v_x_1549_, lean_object* v_x_1550_){
_start:
{
lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v_children_1555_; 
switch(lean_ptr_tag(v_x_1550_))
{
case 0:
{
lean_object* v_a_1564_; 
lean_dec(v_x_1549_);
lean_dec_ref(v_x_1548_);
v_a_1564_ = lean_ctor_get(v_x_1550_, 0);
lean_inc(v_a_1564_);
lean_dec_ref_known(v_x_1550_, 1);
return v_a_1564_;
}
case 1:
{
lean_object* v_a_1565_; lean_object* v_fmt_1566_; 
lean_dec(v_x_1549_);
lean_dec_ref(v_x_1548_);
v_a_1565_ = lean_ctor_get(v_x_1550_, 0);
lean_inc_ref(v_a_1565_);
lean_dec_ref_known(v_x_1550_, 1);
v_fmt_1566_ = lean_ctor_get(v_a_1565_, 0);
lean_inc(v_fmt_1566_);
lean_dec_ref(v_a_1565_);
return v_fmt_1566_;
}
case 2:
{
if (!lean_is_scalar(v_x_1549_))
{
lean_object* v_a_1569_; lean_object* v_val_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; 
v_a_1569_ = lean_ctor_get(v_x_1550_, 0);
lean_inc(v_a_1569_);
lean_dec_ref_known(v_x_1550_, 1);
v_val_1570_ = lean_ctor_get(v_x_1549_, 0);
lean_inc(v_val_1570_);
lean_dec_ref_known(v_x_1549_, 1);
v___x_1571_ = l_Lean_MessageData_mkPPContext(v_x_1548_, v_val_1570_);
lean_dec(v_val_1570_);
lean_dec_ref(v_x_1548_);
v___x_1572_ = l_Lean_ppGoal(v___x_1571_, v_a_1569_);
return v___x_1572_;
}
else
{
lean_object* v_a_1567_; lean_object* v___x_1568_; 
lean_dec_ref(v_x_1548_);
v_a_1567_ = lean_ctor_get(v_x_1550_, 0);
lean_inc(v_a_1567_);
lean_dec_ref_known(v_x_1550_, 1);
v___x_1568_ = l_Lean_formatRawGoal(v_a_1567_);
return v___x_1568_;
}
}
case 4:
{
lean_object* v_a_1573_; lean_object* v_a_1574_; lean_object* v___x_1575_; 
lean_dec(v_x_1549_);
v_a_1573_ = lean_ctor_get(v_x_1550_, 0);
lean_inc_ref(v_a_1573_);
v_a_1574_ = lean_ctor_get(v_x_1550_, 1);
lean_inc_ref(v_a_1574_);
lean_dec_ref_known(v_x_1550_, 2);
v___x_1575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1575_, 0, v_a_1573_);
v_x_1549_ = v___x_1575_;
v_x_1550_ = v_a_1574_;
goto _start;
}
case 5:
{
lean_object* v_a_1577_; lean_object* v_a_1578_; 
lean_dec_ref(v_x_1548_);
v_a_1577_ = lean_ctor_get(v_x_1550_, 0);
lean_inc_ref(v_a_1577_);
v_a_1578_ = lean_ctor_get(v_x_1550_, 1);
lean_inc_ref(v_a_1578_);
lean_dec_ref_known(v_x_1550_, 2);
v_x_1548_ = v_a_1577_;
v_x_1550_ = v_a_1578_;
goto _start;
}
case 6:
{
lean_object* v_a_1580_; lean_object* v_a_1581_; lean_object* v___x_1583_; uint8_t v_isShared_1584_; uint8_t v_isSharedCheck_1590_; 
v_a_1580_ = lean_ctor_get(v_x_1550_, 0);
v_a_1581_ = lean_ctor_get(v_x_1550_, 1);
v_isSharedCheck_1590_ = !lean_is_exclusive(v_x_1550_);
if (v_isSharedCheck_1590_ == 0)
{
v___x_1583_ = v_x_1550_;
v_isShared_1584_ = v_isSharedCheck_1590_;
goto v_resetjp_1582_;
}
else
{
lean_inc(v_a_1581_);
lean_inc(v_a_1580_);
lean_dec(v_x_1550_);
v___x_1583_ = lean_box(0);
v_isShared_1584_ = v_isSharedCheck_1590_;
goto v_resetjp_1582_;
}
v_resetjp_1582_:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1588_; 
v___x_1585_ = l_Lean_MessageData_formatAux(v_x_1548_, v_x_1549_, v_a_1581_);
v___x_1586_ = lean_nat_to_int(v_a_1580_);
if (v_isShared_1584_ == 0)
{
lean_ctor_set_tag(v___x_1583_, 4);
lean_ctor_set(v___x_1583_, 1, v___x_1585_);
lean_ctor_set(v___x_1583_, 0, v___x_1586_);
v___x_1588_ = v___x_1583_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v___x_1586_);
lean_ctor_set(v_reuseFailAlloc_1589_, 1, v___x_1585_);
v___x_1588_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
return v___x_1588_;
}
}
}
case 7:
{
lean_object* v_a_1591_; lean_object* v___x_1592_; uint8_t v___x_1593_; lean_object* v___x_1594_; 
v_a_1591_ = lean_ctor_get(v_x_1550_, 0);
lean_inc_ref(v_a_1591_);
lean_dec_ref_known(v_x_1550_, 1);
v___x_1592_ = l_Lean_MessageData_formatAux(v_x_1548_, v_x_1549_, v_a_1591_);
v___x_1593_ = 0;
v___x_1594_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1594_, 0, v___x_1592_);
lean_ctor_set_uint8(v___x_1594_, sizeof(void*)*1, v___x_1593_);
return v___x_1594_;
}
case 8:
{
lean_object* v_a_1595_; lean_object* v_a_1596_; lean_object* v___x_1598_; uint8_t v_isShared_1599_; uint8_t v_isSharedCheck_1605_; 
v_a_1595_ = lean_ctor_get(v_x_1550_, 0);
v_a_1596_ = lean_ctor_get(v_x_1550_, 1);
v_isSharedCheck_1605_ = !lean_is_exclusive(v_x_1550_);
if (v_isSharedCheck_1605_ == 0)
{
v___x_1598_ = v_x_1550_;
v_isShared_1599_ = v_isSharedCheck_1605_;
goto v_resetjp_1597_;
}
else
{
lean_inc(v_a_1596_);
lean_inc(v_a_1595_);
lean_dec(v_x_1550_);
v___x_1598_ = lean_box(0);
v_isShared_1599_ = v_isSharedCheck_1605_;
goto v_resetjp_1597_;
}
v_resetjp_1597_:
{
lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1603_; 
lean_inc(v_x_1549_);
lean_inc_ref(v_x_1548_);
v___x_1600_ = l_Lean_MessageData_formatAux(v_x_1548_, v_x_1549_, v_a_1595_);
v___x_1601_ = l_Lean_MessageData_formatAux(v_x_1548_, v_x_1549_, v_a_1596_);
if (v_isShared_1599_ == 0)
{
lean_ctor_set_tag(v___x_1598_, 5);
lean_ctor_set(v___x_1598_, 1, v___x_1601_);
lean_ctor_set(v___x_1598_, 0, v___x_1600_);
v___x_1603_ = v___x_1598_;
goto v_reusejp_1602_;
}
else
{
lean_object* v_reuseFailAlloc_1604_; 
v_reuseFailAlloc_1604_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1604_, 0, v___x_1600_);
lean_ctor_set(v_reuseFailAlloc_1604_, 1, v___x_1601_);
v___x_1603_ = v_reuseFailAlloc_1604_;
goto v_reusejp_1602_;
}
v_reusejp_1602_:
{
return v___x_1603_;
}
}
}
case 10:
{
lean_object* v_data_1606_; lean_object* v_msg_1607_; lean_object* v_children_1608_; lean_object* v___y_1610_; lean_object* v___y_1611_; lean_object* v_cls_1633_; lean_object* v_result_x3f_1634_; double v_startTime_1635_; double v_stopTime_1636_; lean_object* v_msg_1638_; uint8_t v___x_1653_; 
v_data_1606_ = lean_ctor_get(v_x_1550_, 0);
lean_inc_ref(v_data_1606_);
v_msg_1607_ = lean_ctor_get(v_x_1550_, 1);
lean_inc_ref(v_msg_1607_);
v_children_1608_ = lean_ctor_get(v_x_1550_, 2);
lean_inc_ref(v_children_1608_);
lean_dec_ref_known(v_x_1550_, 3);
v_cls_1633_ = lean_ctor_get(v_data_1606_, 0);
lean_inc(v_cls_1633_);
v_result_x3f_1634_ = lean_ctor_get(v_data_1606_, 1);
lean_inc(v_result_x3f_1634_);
v_startTime_1635_ = lean_ctor_get_float(v_data_1606_, sizeof(void*)*3);
v_stopTime_1636_ = lean_ctor_get_float(v_data_1606_, sizeof(void*)*3 + 8);
lean_dec_ref(v_data_1606_);
v___x_1653_ = l_Lean_Name_isAnonymous(v_cls_1633_);
if (v___x_1653_ == 0)
{
lean_object* v___x_1654_; uint8_t v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v_msg_1660_; double v___x_1661_; uint8_t v___x_1662_; 
v___x_1654_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__6));
v___x_1655_ = 1;
v___x_1656_ = l_Lean_Name_toString(v_cls_1633_, v___x_1655_);
v___x_1657_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1657_, 0, v___x_1656_);
v___x_1658_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1654_);
lean_ctor_set(v___x_1658_, 1, v___x_1657_);
v___x_1659_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__8));
v_msg_1660_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_msg_1660_, 0, v___x_1658_);
lean_ctor_set(v_msg_1660_, 1, v___x_1659_);
v___x_1661_ = lean_float_of_bits(0ULL);
v___x_1662_ = lean_float_beq(v_startTime_1635_, v___x_1661_);
if (v___x_1662_ == 0)
{
lean_object* v___x_1663_; lean_object* v___x_1664_; double v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v_msg_1669_; 
v___x_1663_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__10));
v___x_1664_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1664_, 0, v_msg_1660_);
lean_ctor_set(v___x_1664_, 1, v___x_1663_);
v___x_1665_ = lean_float_sub(v_stopTime_1636_, v_startTime_1635_);
v___x_1666_ = lean_float_to_string(v___x_1665_);
v___x_1667_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1666_);
v___x_1668_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1664_);
lean_ctor_set(v___x_1668_, 1, v___x_1667_);
v_msg_1669_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_msg_1669_, 0, v___x_1668_);
lean_ctor_set(v_msg_1669_, 1, v___x_1659_);
v_msg_1638_ = v_msg_1669_;
goto v___jp_1637_;
}
else
{
v_msg_1638_ = v_msg_1660_;
goto v___jp_1637_;
}
}
else
{
size_t v_sz_1670_; size_t v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; 
lean_dec(v_result_x3f_1634_);
lean_dec(v_cls_1633_);
lean_dec_ref(v_msg_1607_);
v_sz_1670_ = lean_array_size(v_children_1608_);
v___x_1671_ = ((size_t)0ULL);
v___x_1672_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageData_formatAux_spec__1(v_x_1548_, v_x_1549_, v_sz_1670_, v___x_1671_, v_children_1608_);
v___x_1673_ = lean_array_to_list(v___x_1672_);
v___x_1674_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__1));
v___x_1675_ = l_Std_Format_joinSep___at___00Lean_MessageData_formatAux_spec__2(v___x_1673_, v___x_1674_);
return v___x_1675_;
}
v___jp_1609_:
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; 
v___x_1612_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__2));
v___x_1613_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1613_, 0, v___y_1610_);
lean_ctor_set(v___x_1613_, 1, v___x_1612_);
v___x_1614_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__6, &l_Lean_instReprTraceResult_repr___closed__6_once, _init_l_Lean_instReprTraceResult_repr___closed__6);
v___x_1615_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1615_, 0, v___x_1614_);
lean_ctor_set(v___x_1615_, 1, v___y_1611_);
v___x_1616_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1616_, 0, v___x_1613_);
lean_ctor_set(v___x_1616_, 1, v___x_1615_);
if (!lean_is_scalar(v_x_1549_))
{
lean_object* v_val_1617_; lean_object* v_opts_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; uint8_t v___x_1622_; 
v_val_1617_ = lean_ctor_get(v_x_1549_, 0);
v_opts_1618_ = lean_ctor_get(v_val_1617_, 3);
v___x_1619_ = l_Lean_MessageData_maxTraceChildren;
v___x_1620_ = l_Lean_Option_get___at___00Lean_MessageData_formatAux_spec__3(v_opts_1618_, v___x_1619_);
v___x_1621_ = lean_unsigned_to_nat(0u);
v___x_1622_ = lean_nat_dec_lt(v___x_1621_, v___x_1620_);
if (v___x_1622_ == 0)
{
lean_dec(v___x_1620_);
v___y_1553_ = v___x_1614_;
v___y_1554_ = v___x_1616_;
v_children_1555_ = v_children_1608_;
goto v___jp_1552_;
}
else
{
lean_object* v___x_1623_; uint8_t v___x_1624_; 
v___x_1623_ = lean_array_get_size(v_children_1608_);
v___x_1624_ = lean_nat_dec_lt(v___x_1620_, v___x_1623_);
if (v___x_1624_ == 0)
{
lean_dec(v___x_1620_);
v___y_1553_ = v___x_1614_;
v___y_1554_ = v___x_1616_;
v_children_1555_ = v_children_1608_;
goto v___jp_1552_;
}
else
{
lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; 
lean_inc(v___x_1620_);
v___x_1625_ = l_Array_extract___redArg(v_children_1608_, v___x_1621_, v___x_1620_);
lean_dec_ref(v_children_1608_);
v___x_1626_ = lean_nat_sub(v___x_1623_, v___x_1620_);
lean_dec(v___x_1620_);
v___x_1627_ = l_Nat_reprFast(v___x_1626_);
lean_dec(v___x_1626_);
v___x_1628_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1628_, 0, v___x_1627_);
v___x_1629_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__4));
v___x_1630_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1630_, 0, v___x_1628_);
lean_ctor_set(v___x_1630_, 1, v___x_1629_);
v___x_1631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1630_);
v___x_1632_ = lean_array_push(v___x_1625_, v___x_1631_);
v___y_1553_ = v___x_1614_;
v___y_1554_ = v___x_1616_;
v_children_1555_ = v___x_1632_;
goto v___jp_1552_;
}
}
}
else
{
v___y_1553_ = v___x_1614_;
v___y_1554_ = v___x_1616_;
v_children_1555_ = v_children_1608_;
goto v___jp_1552_;
}
}
v___jp_1637_:
{
lean_object* v___x_1639_; 
lean_inc(v_x_1549_);
lean_inc_ref(v_x_1548_);
v___x_1639_ = l_Lean_MessageData_formatAux(v_x_1548_, v_x_1549_, v_msg_1607_);
if (!lean_is_scalar(v_result_x3f_1634_))
{
lean_object* v_val_1640_; lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1652_; 
v_val_1640_ = lean_ctor_get(v_result_x3f_1634_, 0);
v_isSharedCheck_1652_ = !lean_is_exclusive(v_result_x3f_1634_);
if (v_isSharedCheck_1652_ == 0)
{
v___x_1642_ = v_result_x3f_1634_;
v_isShared_1643_ = v_isSharedCheck_1652_;
goto v_resetjp_1641_;
}
else
{
lean_inc(v_val_1640_);
lean_dec(v_result_x3f_1634_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1652_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
uint8_t v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1647_; 
v___x_1644_ = lean_unbox(v_val_1640_);
lean_dec(v_val_1640_);
v___x_1645_ = l_Lean_TraceResult_toEmoji(v___x_1644_);
if (v_isShared_1643_ == 0)
{
lean_ctor_set_tag(v___x_1642_, 3);
lean_ctor_set(v___x_1642_, 0, v___x_1645_);
v___x_1647_ = v___x_1642_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1651_; 
v_reuseFailAlloc_1651_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1651_, 0, v___x_1645_);
v___x_1647_ = v_reuseFailAlloc_1651_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1648_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__2));
v___x_1649_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1647_);
lean_ctor_set(v___x_1649_, 1, v___x_1648_);
v___x_1650_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1650_, 0, v___x_1649_);
lean_ctor_set(v___x_1650_, 1, v___x_1639_);
v___y_1610_ = v_msg_1638_;
v___y_1611_ = v___x_1650_;
goto v___jp_1609_;
}
}
}
else
{
v___y_1610_ = v_msg_1638_;
v___y_1611_ = v___x_1639_;
goto v___jp_1609_;
}
}
}
case 11:
{
lean_object* v_f_1676_; lean_object* v___x_1677_; lean_object* v___y_1679_; 
v_f_1676_ = lean_ctor_get(v_x_1550_, 0);
lean_inc_ref(v_f_1676_);
lean_dec_ref_known(v_x_1550_, 2);
v___x_1677_ = ((lean_object*)(l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
if (!lean_is_scalar(v_x_1549_))
{
lean_object* v_val_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v_val_1696_ = lean_ctor_get(v_x_1549_, 0);
v___x_1697_ = l_Lean_MessageData_mkPPContext(v_x_1548_, v_val_1696_);
v___x_1698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1698_, 0, v___x_1697_);
v___y_1679_ = v___x_1698_;
goto v___jp_1678_;
}
else
{
lean_object* v___x_1695_; 
v___x_1695_ = lean_box(0);
v___y_1679_ = v___x_1695_;
goto v___jp_1678_;
}
v___jp_1678_:
{
lean_object* v___x_1680_; lean_object* v___x_1681_; 
v___x_1680_ = lean_apply_2(v_f_1676_, v___y_1679_, lean_box(0));
v___x_1681_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v___x_1680_, v___x_1677_);
if (lean_obj_tag(v___x_1681_) == 1)
{
lean_object* v_val_1682_; 
lean_dec(v___x_1680_);
v_val_1682_ = lean_ctor_get(v___x_1681_, 0);
lean_inc(v_val_1682_);
lean_dec_ref_known(v___x_1681_, 1);
v_x_1550_ = v_val_1682_;
goto _start;
}
else
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; uint8_t v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; 
lean_dec(v___x_1681_);
lean_dec(v_x_1549_);
lean_dec_ref(v_x_1548_);
v___x_1684_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__11));
v___x_1685_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__12));
v___x_1686_ = lean_unsigned_to_nat(412u);
v___x_1687_ = lean_unsigned_to_nat(8u);
v___x_1688_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__13));
v___x_1689_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v___x_1680_);
lean_dec(v___x_1680_);
v___x_1690_ = 1;
v___x_1691_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1689_, v___x_1690_);
v___x_1692_ = lean_string_append(v___x_1688_, v___x_1691_);
lean_dec_ref(v___x_1691_);
v___x_1693_ = l_mkPanicMessageWithDecl(v___x_1684_, v___x_1685_, v___x_1686_, v___x_1687_, v___x_1692_);
lean_dec_ref(v___x_1692_);
v___x_1694_ = l_panic___at___00Lean_MessageData_formatAux_spec__4(v___x_1693_);
return v___x_1694_;
}
}
}
default: 
{
lean_object* v_a_1699_; 
v_a_1699_ = lean_ctor_get(v_x_1550_, 1);
lean_inc_ref(v_a_1699_);
lean_dec_ref(v_x_1550_);
v_x_1550_ = v_a_1699_;
goto _start;
}
}
v___jp_1552_:
{
size_t v_sz_1556_; size_t v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; 
v_sz_1556_ = lean_array_size(v_children_1555_);
v___x_1557_ = ((size_t)0ULL);
v___x_1558_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageData_formatAux_spec__1(v_x_1548_, v_x_1549_, v_sz_1556_, v___x_1557_, v_children_1555_);
v___x_1559_ = lean_array_to_list(v___x_1558_);
v___x_1560_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1560_, 0, v___y_1554_);
lean_ctor_set(v___x_1560_, 1, v___x_1559_);
v___x_1561_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__1));
v___x_1562_ = l_Std_Format_joinSep___at___00Lean_MessageData_formatAux_spec__2(v___x_1560_, v___x_1561_);
lean_inc(v___y_1553_);
v___x_1563_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___y_1553_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
return v___x_1563_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageData_formatAux_spec__1(lean_object* v_x_1701_, lean_object* v_x_1702_, size_t v_sz_1703_, size_t v_i_1704_, lean_object* v_bs_1705_){
_start:
{
uint8_t v___x_1707_; 
v___x_1707_ = lean_usize_dec_lt(v_i_1704_, v_sz_1703_);
if (v___x_1707_ == 0)
{
lean_dec(v_x_1702_);
lean_dec_ref(v_x_1701_);
return v_bs_1705_;
}
else
{
lean_object* v_v_1708_; lean_object* v___x_1709_; lean_object* v_bs_x27_1710_; lean_object* v___x_1711_; size_t v___x_1712_; size_t v___x_1713_; lean_object* v___x_1714_; 
v_v_1708_ = lean_array_uget(v_bs_1705_, v_i_1704_);
v___x_1709_ = lean_unsigned_to_nat(0u);
v_bs_x27_1710_ = lean_array_uset(v_bs_1705_, v_i_1704_, v___x_1709_);
lean_inc(v_x_1702_);
lean_inc_ref(v_x_1701_);
v___x_1711_ = l_Lean_MessageData_formatAux(v_x_1701_, v_x_1702_, v_v_1708_);
v___x_1712_ = ((size_t)1ULL);
v___x_1713_ = lean_usize_add(v_i_1704_, v___x_1712_);
v___x_1714_ = lean_array_uset(v_bs_x27_1710_, v_i_1704_, v___x_1711_);
v_i_1704_ = v___x_1713_;
v_bs_1705_ = v___x_1714_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageData_formatAux_spec__1___boxed(lean_object* v_x_1716_, lean_object* v_x_1717_, lean_object* v_sz_1718_, lean_object* v_i_1719_, lean_object* v_bs_1720_, lean_object* v___y_1721_){
_start:
{
size_t v_sz_boxed_1722_; size_t v_i_boxed_1723_; lean_object* v_res_1724_; 
v_sz_boxed_1722_ = lean_unbox_usize(v_sz_1718_);
lean_dec(v_sz_1718_);
v_i_boxed_1723_ = lean_unbox_usize(v_i_1719_);
lean_dec(v_i_1719_);
v_res_1724_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageData_formatAux_spec__1(v_x_1716_, v_x_1717_, v_sz_boxed_1722_, v_i_boxed_1723_, v_bs_1720_);
return v_res_1724_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_formatAux___boxed(lean_object* v_x_1725_, lean_object* v_x_1726_, lean_object* v_x_1727_, lean_object* v_a_1728_){
_start:
{
lean_object* v_res_1729_; 
v_res_1729_ = l_Lean_MessageData_formatAux(v_x_1725_, v_x_1726_, v_x_1727_);
return v_res_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_format(lean_object* v_msgData_1733_, lean_object* v_ctx_x3f_1734_){
_start:
{
lean_object* v___x_1736_; lean_object* v___x_1737_; 
v___x_1736_ = ((lean_object*)(l_Lean_MessageData_format___closed__0));
v___x_1737_ = l_Lean_MessageData_formatAux(v___x_1736_, v_ctx_x3f_1734_, v_msgData_1733_);
return v___x_1737_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_format___boxed(lean_object* v_msgData_1738_, lean_object* v_ctx_x3f_1739_, lean_object* v_a_1740_){
_start:
{
lean_object* v_res_1741_; 
v_res_1741_ = l_Lean_MessageData_format(v_msgData_1738_, v_ctx_x3f_1739_);
return v_res_1741_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_toString(lean_object* v_msgData_1742_){
_start:
{
lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1744_ = lean_box(0);
v___x_1745_ = l_Lean_MessageData_format(v_msgData_1742_, v___x_1744_);
v___x_1746_ = l_Std_Format_defWidth;
v___x_1747_ = lean_unsigned_to_nat(0u);
v___x_1748_ = l_Std_Format_pretty(v___x_1745_, v___x_1746_, v___x_1747_, v___x_1747_);
return v___x_1748_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_toString___boxed(lean_object* v_msgData_1749_, lean_object* v_a_1750_){
_start:
{
lean_object* v_res_1751_; 
v_res_1751_ = l_Lean_MessageData_toString(v_msgData_1749_);
return v_res_1751_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instAppend___lam__0(lean_object* v_a_1752_, lean_object* v_a_1753_){
_start:
{
lean_object* v___x_1754_; 
v___x_1754_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1754_, 0, v_a_1752_);
lean_ctor_set(v___x_1754_, 1, v_a_1753_);
return v___x_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeString___lam__0(lean_object* v_a_1757_){
_start:
{
lean_object* v___x_1758_; 
v___x_1758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1758_, 0, v_a_1757_);
return v___x_1758_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeString___lam__1(lean_object* v_s_1759_){
_start:
{
lean_object* v___x_1760_; 
v___x_1760_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1760_, 0, v_s_1759_);
return v___x_1760_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeMVarId___lam__0(lean_object* v_a_1776_){
_start:
{
lean_object* v___x_1777_; 
v___x_1777_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1777_, 0, v_a_1776_);
return v___x_1777_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeOptionExpr___lam__0(lean_object* v_o_1785_){
_start:
{
if (!lean_is_scalar(v_o_1785_))
{
lean_object* v_val_1787_; lean_object* v___x_1788_; 
v_val_1787_ = lean_ctor_get(v_o_1785_, 0);
lean_inc(v_val_1787_);
lean_dec_ref_known(v_o_1785_, 1);
v___x_1788_ = l_Lean_MessageData_ofExpr(v_val_1787_);
return v___x_1788_;
}
else
{
lean_object* v___x_1786_; 
v___x_1786_ = ((lean_object*)(l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__2));
return v___x_1786_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_arrayExpr_toMessageData(lean_object* v_es_1798_, lean_object* v_i_1799_, lean_object* v_acc_1800_){
_start:
{
lean_object* v___y_1802_; lean_object* v___x_1806_; uint8_t v___x_1807_; 
v___x_1806_ = lean_array_get_size(v_es_1798_);
v___x_1807_ = lean_nat_dec_lt(v_i_1799_, v___x_1806_);
if (v___x_1807_ == 0)
{
lean_object* v___x_1808_; lean_object* v___x_1809_; 
lean_dec(v_i_1799_);
v___x_1808_ = ((lean_object*)(l_Lean_MessageData_arrayExpr_toMessageData___closed__0));
v___x_1809_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1809_, 0, v_acc_1800_);
lean_ctor_set(v___x_1809_, 1, v___x_1808_);
return v___x_1809_;
}
else
{
lean_object* v_e_1810_; lean_object* v___x_1811_; uint8_t v___x_1812_; 
v_e_1810_ = lean_array_fget_borrowed(v_es_1798_, v_i_1799_);
v___x_1811_ = lean_unsigned_to_nat(0u);
v___x_1812_ = lean_nat_dec_eq(v_i_1799_, v___x_1811_);
if (v___x_1812_ == 0)
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; 
v___x_1813_ = ((lean_object*)(l_Lean_MessageData_arrayExpr_toMessageData___closed__3));
v___x_1814_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1814_, 0, v_acc_1800_);
lean_ctor_set(v___x_1814_, 1, v___x_1813_);
lean_inc(v_e_1810_);
v___x_1815_ = l_Lean_MessageData_ofExpr(v_e_1810_);
v___x_1816_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1814_);
lean_ctor_set(v___x_1816_, 1, v___x_1815_);
v___y_1802_ = v___x_1816_;
goto v___jp_1801_;
}
else
{
lean_object* v___x_1817_; lean_object* v___x_1818_; 
lean_inc(v_e_1810_);
v___x_1817_ = l_Lean_MessageData_ofExpr(v_e_1810_);
v___x_1818_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1818_, 0, v_acc_1800_);
lean_ctor_set(v___x_1818_, 1, v___x_1817_);
v___y_1802_ = v___x_1818_;
goto v___jp_1801_;
}
}
v___jp_1801_:
{
lean_object* v___x_1803_; lean_object* v___x_1804_; 
v___x_1803_ = lean_unsigned_to_nat(1u);
v___x_1804_ = lean_nat_add(v_i_1799_, v___x_1803_);
lean_dec(v_i_1799_);
v_i_1799_ = v___x_1804_;
v_acc_1800_ = v___y_1802_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_arrayExpr_toMessageData___boxed(lean_object* v_es_1819_, lean_object* v_i_1820_, lean_object* v_acc_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = l_Lean_MessageData_arrayExpr_toMessageData(v_es_1819_, v_i_1820_, v_acc_1821_);
lean_dec_ref(v_es_1819_);
return v_res_1822_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeArrayExpr___lam__0(lean_object* v_es_1828_){
_start:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1829_ = lean_unsigned_to_nat(0u);
v___x_1830_ = ((lean_object*)(l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__2));
v___x_1831_ = l_Lean_MessageData_arrayExpr_toMessageData(v_es_1828_, v___x_1829_, v___x_1830_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeArrayExpr___lam__0___boxed(lean_object* v_es_1832_){
_start:
{
lean_object* v_res_1833_; 
v_res_1833_ = l_Lean_MessageData_instCoeArrayExpr___lam__0(v_es_1832_);
lean_dec_ref(v_es_1832_);
return v_res_1833_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_bracket(lean_object* v_l_1836_, lean_object* v_f_1837_, lean_object* v_r_1838_){
_start:
{
lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; 
v___x_1839_ = lean_string_length(v_l_1836_);
v___x_1840_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1840_, 0, v_l_1836_);
v___x_1841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1841_, 0, v___x_1840_);
v___x_1842_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1842_, 0, v___x_1841_);
lean_ctor_set(v___x_1842_, 1, v_f_1837_);
v___x_1843_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1843_, 0, v_r_1838_);
v___x_1844_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1843_);
v___x_1845_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1845_, 0, v___x_1842_);
lean_ctor_set(v___x_1845_, 1, v___x_1844_);
v___x_1846_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1846_, 0, v___x_1839_);
lean_ctor_set(v___x_1846_, 1, v___x_1845_);
v___x_1847_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1846_);
return v___x_1847_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_paren(lean_object* v_f_1848_){
_start:
{
lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; 
v___x_1849_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__3));
v___x_1850_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__4));
v___x_1851_ = l_Lean_MessageData_bracket(v___x_1849_, v_f_1848_, v___x_1850_);
return v___x_1851_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_sbracket(lean_object* v_f_1852_){
_start:
{
lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; 
v___x_1853_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__5));
v___x_1854_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__7));
v___x_1855_ = l_Lean_MessageData_bracket(v___x_1853_, v_f_1852_, v___x_1854_);
return v___x_1855_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_joinSep(lean_object* v_x_1856_, lean_object* v_x_1857_){
_start:
{
if (!lean_is_scalar(v_x_1856_))
{
lean_object* v_tail_1859_; 
v_tail_1859_ = lean_ctor_get(v_x_1856_, 1);
if (lean_obj_tag(v_tail_1859_) == 0)
{
lean_object* v_head_1860_; 
lean_dec_ref(v_x_1857_);
v_head_1860_ = lean_ctor_get(v_x_1856_, 0);
lean_inc(v_head_1860_);
lean_dec_ref_known(v_x_1856_, 2);
return v_head_1860_;
}
else
{
lean_object* v_head_1861_; lean_object* v___x_1863_; uint8_t v_isShared_1864_; uint8_t v_isSharedCheck_1870_; 
lean_inc(v_tail_1859_);
v_head_1861_ = lean_ctor_get(v_x_1856_, 0);
v_isSharedCheck_1870_ = !lean_is_exclusive(v_x_1856_);
if (v_isSharedCheck_1870_ == 0)
{
lean_object* v_unused_1871_; 
v_unused_1871_ = lean_ctor_get(v_x_1856_, 1);
lean_dec(v_unused_1871_);
v___x_1863_ = v_x_1856_;
v_isShared_1864_ = v_isSharedCheck_1870_;
goto v_resetjp_1862_;
}
else
{
lean_inc(v_head_1861_);
lean_dec(v_x_1856_);
v___x_1863_ = lean_box(0);
v_isShared_1864_ = v_isSharedCheck_1870_;
goto v_resetjp_1862_;
}
v_resetjp_1862_:
{
lean_object* v___x_1866_; 
lean_inc_ref(v_x_1857_);
if (v_isShared_1864_ == 0)
{
lean_ctor_set_tag(v___x_1863_, 8);
lean_ctor_set(v___x_1863_, 1, v_x_1857_);
v___x_1866_ = v___x_1863_;
goto v_reusejp_1865_;
}
else
{
lean_object* v_reuseFailAlloc_1869_; 
v_reuseFailAlloc_1869_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1869_, 0, v_head_1861_);
lean_ctor_set(v_reuseFailAlloc_1869_, 1, v_x_1857_);
v___x_1866_ = v_reuseFailAlloc_1869_;
goto v_reusejp_1865_;
}
v_reusejp_1865_:
{
lean_object* v___x_1867_; lean_object* v___x_1868_; 
v___x_1867_ = l_Lean_MessageData_joinSep(v_tail_1859_, v_x_1857_);
v___x_1868_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1868_, 0, v___x_1866_);
lean_ctor_set(v___x_1868_, 1, v___x_1867_);
return v___x_1868_;
}
}
}
}
else
{
lean_object* v___x_1858_; 
lean_dec_ref(v_x_1857_);
v___x_1858_ = ((lean_object*)(l_Lean_instInhabitedMessageData_default___closed__0));
return v___x_1858_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofList(lean_object* v_x_1887_){
_start:
{
if (lean_obj_tag(v_x_1887_) == 0)
{
lean_object* v___x_1888_; 
v___x_1888_ = ((lean_object*)(l_Lean_MessageData_ofList___closed__2));
return v___x_1888_;
}
else
{
lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1889_ = ((lean_object*)(l_Lean_MessageData_ofList___closed__7));
v___x_1890_ = l_Lean_MessageData_joinSep(v_x_1887_, v___x_1889_);
v___x_1891_ = l_Lean_MessageData_sbracket(v___x_1890_);
return v___x_1891_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofArray(lean_object* v_msgs_1892_){
_start:
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
v___x_1893_ = lean_array_to_list(v_msgs_1892_);
v___x_1894_ = l_Lean_MessageData_ofList(v___x_1893_);
return v___x_1894_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_orList(lean_object* v_xs_1910_){
_start:
{
if (!lean_is_scalar(v_xs_1910_))
{
lean_object* v_tail_1912_; 
v_tail_1912_ = lean_ctor_get(v_xs_1910_, 1);
lean_inc(v_tail_1912_);
if (!lean_is_scalar(v_tail_1912_))
{
lean_object* v_tail_1914_; 
v_tail_1914_ = lean_ctor_get(v_tail_1912_, 1);
if (lean_obj_tag(v_tail_1914_) == 0)
{
lean_object* v_head_1915_; lean_object* v___x_1917_; uint8_t v_isShared_1918_; uint8_t v_isSharedCheck_1932_; 
v_head_1915_ = lean_ctor_get(v_xs_1910_, 0);
v_isSharedCheck_1932_ = !lean_is_exclusive(v_xs_1910_);
if (v_isSharedCheck_1932_ == 0)
{
lean_object* v_unused_1933_; 
v_unused_1933_ = lean_ctor_get(v_xs_1910_, 1);
lean_dec(v_unused_1933_);
v___x_1917_ = v_xs_1910_;
v_isShared_1918_ = v_isSharedCheck_1932_;
goto v_resetjp_1916_;
}
else
{
lean_inc(v_head_1915_);
lean_dec(v_xs_1910_);
v___x_1917_ = lean_box(0);
v_isShared_1918_ = v_isSharedCheck_1932_;
goto v_resetjp_1916_;
}
v_resetjp_1916_:
{
lean_object* v_head_1919_; lean_object* v___x_1921_; uint8_t v_isShared_1922_; uint8_t v_isSharedCheck_1930_; 
v_head_1919_ = lean_ctor_get(v_tail_1912_, 0);
v_isSharedCheck_1930_ = !lean_is_exclusive(v_tail_1912_);
if (v_isSharedCheck_1930_ == 0)
{
lean_object* v_unused_1931_; 
v_unused_1931_ = lean_ctor_get(v_tail_1912_, 1);
lean_dec(v_unused_1931_);
v___x_1921_ = v_tail_1912_;
v_isShared_1922_ = v_isSharedCheck_1930_;
goto v_resetjp_1920_;
}
else
{
lean_inc(v_head_1919_);
lean_dec(v_tail_1912_);
v___x_1921_ = lean_box(0);
v_isShared_1922_ = v_isSharedCheck_1930_;
goto v_resetjp_1920_;
}
v_resetjp_1920_:
{
lean_object* v___x_1923_; lean_object* v___x_1925_; 
v___x_1923_ = ((lean_object*)(l_Lean_MessageData_orList___closed__5));
if (v_isShared_1922_ == 0)
{
lean_ctor_set_tag(v___x_1921_, 8);
lean_ctor_set(v___x_1921_, 1, v___x_1923_);
lean_ctor_set(v___x_1921_, 0, v_head_1915_);
v___x_1925_ = v___x_1921_;
goto v_reusejp_1924_;
}
else
{
lean_object* v_reuseFailAlloc_1929_; 
v_reuseFailAlloc_1929_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1929_, 0, v_head_1915_);
lean_ctor_set(v_reuseFailAlloc_1929_, 1, v___x_1923_);
v___x_1925_ = v_reuseFailAlloc_1929_;
goto v_reusejp_1924_;
}
v_reusejp_1924_:
{
lean_object* v___x_1927_; 
if (v_isShared_1918_ == 0)
{
lean_ctor_set_tag(v___x_1917_, 8);
lean_ctor_set(v___x_1917_, 1, v_head_1919_);
lean_ctor_set(v___x_1917_, 0, v___x_1925_);
v___x_1927_ = v___x_1917_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v___x_1925_);
lean_ctor_set(v_reuseFailAlloc_1928_, 1, v_head_1919_);
v___x_1927_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
return v___x_1927_;
}
}
}
}
}
else
{
lean_object* v___x_1935_; uint8_t v_isShared_1936_; uint8_t v_isSharedCheck_1957_; 
v_isSharedCheck_1957_ = !lean_is_exclusive(v_tail_1912_);
if (v_isSharedCheck_1957_ == 0)
{
lean_object* v_unused_1958_; lean_object* v_unused_1959_; 
v_unused_1958_ = lean_ctor_get(v_tail_1912_, 1);
lean_dec(v_unused_1958_);
v_unused_1959_ = lean_ctor_get(v_tail_1912_, 0);
lean_dec(v_unused_1959_);
v___x_1935_ = v_tail_1912_;
v_isShared_1936_ = v_isSharedCheck_1957_;
goto v_resetjp_1934_;
}
else
{
lean_dec(v_tail_1912_);
v___x_1935_ = lean_box(0);
v_isShared_1936_ = v_isSharedCheck_1957_;
goto v_resetjp_1934_;
}
v_resetjp_1934_:
{
lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1945_; 
v___x_1937_ = ((lean_object*)(l_Lean_instInhabitedMessageData_default));
lean_inc_ref(v_xs_1910_);
v___x_1938_ = lean_array_mk(v_xs_1910_);
v___x_1939_ = lean_array_pop(v___x_1938_);
v___x_1940_ = lean_array_to_list(v___x_1939_);
v___x_1941_ = ((lean_object*)(l_Lean_MessageData_arrayExpr_toMessageData___closed__3));
v___x_1942_ = l_Lean_MessageData_joinSep(v___x_1940_, v___x_1941_);
v___x_1943_ = ((lean_object*)(l_Lean_MessageData_orList___closed__8));
if (v_isShared_1936_ == 0)
{
lean_ctor_set_tag(v___x_1935_, 8);
lean_ctor_set(v___x_1935_, 1, v___x_1943_);
lean_ctor_set(v___x_1935_, 0, v___x_1942_);
v___x_1945_ = v___x_1935_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v___x_1942_);
lean_ctor_set(v_reuseFailAlloc_1956_, 1, v___x_1943_);
v___x_1945_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
lean_object* v___x_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1953_; 
v___x_1946_ = l_List_getLast_x21___redArg(v___x_1937_, v_xs_1910_);
v_isSharedCheck_1953_ = !lean_is_exclusive(v_xs_1910_);
if (v_isSharedCheck_1953_ == 0)
{
lean_object* v_unused_1954_; lean_object* v_unused_1955_; 
v_unused_1954_ = lean_ctor_get(v_xs_1910_, 1);
lean_dec(v_unused_1954_);
v_unused_1955_ = lean_ctor_get(v_xs_1910_, 0);
lean_dec(v_unused_1955_);
v___x_1948_ = v_xs_1910_;
v_isShared_1949_ = v_isSharedCheck_1953_;
goto v_resetjp_1947_;
}
else
{
lean_dec(v_xs_1910_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1953_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
lean_object* v___x_1951_; 
if (v_isShared_1949_ == 0)
{
lean_ctor_set_tag(v___x_1948_, 8);
lean_ctor_set(v___x_1948_, 1, v___x_1946_);
lean_ctor_set(v___x_1948_, 0, v___x_1945_);
v___x_1951_ = v___x_1948_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v___x_1945_);
lean_ctor_set(v_reuseFailAlloc_1952_, 1, v___x_1946_);
v___x_1951_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
return v___x_1951_;
}
}
}
}
}
}
else
{
lean_object* v_head_1913_; 
v_head_1913_ = lean_ctor_get(v_xs_1910_, 0);
lean_inc(v_head_1913_);
lean_dec_ref_known(v_xs_1910_, 2);
return v_head_1913_;
}
}
else
{
lean_object* v___x_1911_; 
v___x_1911_ = ((lean_object*)(l_Lean_MessageData_orList___closed__2));
return v___x_1911_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_andList(lean_object* v_xs_1970_){
_start:
{
if (!lean_is_scalar(v_xs_1970_))
{
lean_object* v_tail_1972_; 
v_tail_1972_ = lean_ctor_get(v_xs_1970_, 1);
lean_inc(v_tail_1972_);
if (!lean_is_scalar(v_tail_1972_))
{
lean_object* v_tail_1974_; 
v_tail_1974_ = lean_ctor_get(v_tail_1972_, 1);
if (lean_obj_tag(v_tail_1974_) == 0)
{
lean_object* v_head_1975_; lean_object* v___x_1977_; uint8_t v_isShared_1978_; uint8_t v_isSharedCheck_1992_; 
v_head_1975_ = lean_ctor_get(v_xs_1970_, 0);
v_isSharedCheck_1992_ = !lean_is_exclusive(v_xs_1970_);
if (v_isSharedCheck_1992_ == 0)
{
lean_object* v_unused_1993_; 
v_unused_1993_ = lean_ctor_get(v_xs_1970_, 1);
lean_dec(v_unused_1993_);
v___x_1977_ = v_xs_1970_;
v_isShared_1978_ = v_isSharedCheck_1992_;
goto v_resetjp_1976_;
}
else
{
lean_inc(v_head_1975_);
lean_dec(v_xs_1970_);
v___x_1977_ = lean_box(0);
v_isShared_1978_ = v_isSharedCheck_1992_;
goto v_resetjp_1976_;
}
v_resetjp_1976_:
{
lean_object* v_head_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_1990_; 
v_head_1979_ = lean_ctor_get(v_tail_1972_, 0);
v_isSharedCheck_1990_ = !lean_is_exclusive(v_tail_1972_);
if (v_isSharedCheck_1990_ == 0)
{
lean_object* v_unused_1991_; 
v_unused_1991_ = lean_ctor_get(v_tail_1972_, 1);
lean_dec(v_unused_1991_);
v___x_1981_ = v_tail_1972_;
v_isShared_1982_ = v_isSharedCheck_1990_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_head_1979_);
lean_dec(v_tail_1972_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_1990_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v___x_1983_; lean_object* v___x_1985_; 
v___x_1983_ = ((lean_object*)(l_Lean_MessageData_andList___closed__2));
if (v_isShared_1982_ == 0)
{
lean_ctor_set_tag(v___x_1981_, 8);
lean_ctor_set(v___x_1981_, 1, v___x_1983_);
lean_ctor_set(v___x_1981_, 0, v_head_1975_);
v___x_1985_ = v___x_1981_;
goto v_reusejp_1984_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v_head_1975_);
lean_ctor_set(v_reuseFailAlloc_1989_, 1, v___x_1983_);
v___x_1985_ = v_reuseFailAlloc_1989_;
goto v_reusejp_1984_;
}
v_reusejp_1984_:
{
lean_object* v___x_1987_; 
if (v_isShared_1978_ == 0)
{
lean_ctor_set_tag(v___x_1977_, 8);
lean_ctor_set(v___x_1977_, 1, v_head_1979_);
lean_ctor_set(v___x_1977_, 0, v___x_1985_);
v___x_1987_ = v___x_1977_;
goto v_reusejp_1986_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v___x_1985_);
lean_ctor_set(v_reuseFailAlloc_1988_, 1, v_head_1979_);
v___x_1987_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1986_;
}
v_reusejp_1986_:
{
return v___x_1987_;
}
}
}
}
}
else
{
lean_object* v___x_1995_; uint8_t v_isShared_1996_; uint8_t v_isSharedCheck_2017_; 
v_isSharedCheck_2017_ = !lean_is_exclusive(v_tail_1972_);
if (v_isSharedCheck_2017_ == 0)
{
lean_object* v_unused_2018_; lean_object* v_unused_2019_; 
v_unused_2018_ = lean_ctor_get(v_tail_1972_, 1);
lean_dec(v_unused_2018_);
v_unused_2019_ = lean_ctor_get(v_tail_1972_, 0);
lean_dec(v_unused_2019_);
v___x_1995_ = v_tail_1972_;
v_isShared_1996_ = v_isSharedCheck_2017_;
goto v_resetjp_1994_;
}
else
{
lean_dec(v_tail_1972_);
v___x_1995_ = lean_box(0);
v_isShared_1996_ = v_isSharedCheck_2017_;
goto v_resetjp_1994_;
}
v_resetjp_1994_:
{
lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2005_; 
v___x_1997_ = ((lean_object*)(l_Lean_instInhabitedMessageData_default));
lean_inc_ref(v_xs_1970_);
v___x_1998_ = lean_array_mk(v_xs_1970_);
v___x_1999_ = lean_array_pop(v___x_1998_);
v___x_2000_ = lean_array_to_list(v___x_1999_);
v___x_2001_ = ((lean_object*)(l_Lean_MessageData_arrayExpr_toMessageData___closed__3));
v___x_2002_ = l_Lean_MessageData_joinSep(v___x_2000_, v___x_2001_);
v___x_2003_ = ((lean_object*)(l_Lean_MessageData_andList___closed__5));
if (v_isShared_1996_ == 0)
{
lean_ctor_set_tag(v___x_1995_, 8);
lean_ctor_set(v___x_1995_, 1, v___x_2003_);
lean_ctor_set(v___x_1995_, 0, v___x_2002_);
v___x_2005_ = v___x_1995_;
goto v_reusejp_2004_;
}
else
{
lean_object* v_reuseFailAlloc_2016_; 
v_reuseFailAlloc_2016_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2016_, 0, v___x_2002_);
lean_ctor_set(v_reuseFailAlloc_2016_, 1, v___x_2003_);
v___x_2005_ = v_reuseFailAlloc_2016_;
goto v_reusejp_2004_;
}
v_reusejp_2004_:
{
lean_object* v___x_2006_; lean_object* v___x_2008_; uint8_t v_isShared_2009_; uint8_t v_isSharedCheck_2013_; 
v___x_2006_ = l_List_getLast_x21___redArg(v___x_1997_, v_xs_1970_);
v_isSharedCheck_2013_ = !lean_is_exclusive(v_xs_1970_);
if (v_isSharedCheck_2013_ == 0)
{
lean_object* v_unused_2014_; lean_object* v_unused_2015_; 
v_unused_2014_ = lean_ctor_get(v_xs_1970_, 1);
lean_dec(v_unused_2014_);
v_unused_2015_ = lean_ctor_get(v_xs_1970_, 0);
lean_dec(v_unused_2015_);
v___x_2008_ = v_xs_1970_;
v_isShared_2009_ = v_isSharedCheck_2013_;
goto v_resetjp_2007_;
}
else
{
lean_dec(v_xs_1970_);
v___x_2008_ = lean_box(0);
v_isShared_2009_ = v_isSharedCheck_2013_;
goto v_resetjp_2007_;
}
v_resetjp_2007_:
{
lean_object* v___x_2011_; 
if (v_isShared_2009_ == 0)
{
lean_ctor_set_tag(v___x_2008_, 8);
lean_ctor_set(v___x_2008_, 1, v___x_2006_);
lean_ctor_set(v___x_2008_, 0, v___x_2005_);
v___x_2011_ = v___x_2008_;
goto v_reusejp_2010_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v___x_2005_);
lean_ctor_set(v_reuseFailAlloc_2012_, 1, v___x_2006_);
v___x_2011_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2010_;
}
v_reusejp_2010_:
{
return v___x_2011_;
}
}
}
}
}
}
else
{
lean_object* v_head_1973_; 
v_head_1973_ = lean_ctor_get(v_xs_1970_, 0);
lean_inc(v_head_1973_);
lean_dec_ref_known(v_xs_1970_, 2);
return v_head_1973_;
}
}
else
{
lean_object* v___x_1971_; 
v___x_1971_ = ((lean_object*)(l_Lean_MessageData_orList___closed__2));
return v___x_1971_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_note(lean_object* v_note_2030_){
_start:
{
lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2031_ = ((lean_object*)(l_Lean_MessageData_note___closed__4));
v___x_2032_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2032_, 0, v___x_2031_);
lean_ctor_set(v___x_2032_, 1, v_note_2030_);
return v___x_2032_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_hint_x27(lean_object* v_hint_2041_){
_start:
{
lean_object* v___x_2042_; lean_object* v___x_2043_; 
v___x_2042_ = ((lean_object*)(l_Lean_MessageData_hint_x27___closed__3));
v___x_2043_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2043_, 0, v___x_2042_);
lean_ctor_set(v___x_2043_, 1, v_hint_2041_);
return v___x_2043_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeListExpr___lam__0(lean_object* v_es_2046_){
_start:
{
lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; 
v___x_2047_ = ((lean_object*)(l_Lean_MessageData_instCoeExpr___closed__0));
v___x_2048_ = lean_box(0);
v___x_2049_ = l_List_mapTR_loop___redArg(v___x_2047_, v_es_2046_, v___x_2048_);
v___x_2050_ = l_Lean_MessageData_ofList(v___x_2049_);
return v___x_2050_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBaseMessage_default___redArg(lean_object* v_inst_2053_){
_start:
{
lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; uint8_t v___x_2057_; uint8_t v___x_2058_; lean_object* v___x_2059_; 
v___x_2054_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__2));
v___x_2055_ = l_Lean_instInhabitedPosition_default;
v___x_2056_ = lean_box(0);
v___x_2057_ = 0;
v___x_2058_ = 2;
v___x_2059_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2059_, 0, v___x_2054_);
lean_ctor_set(v___x_2059_, 1, v___x_2055_);
lean_ctor_set(v___x_2059_, 2, v___x_2056_);
lean_ctor_set(v___x_2059_, 3, v___x_2054_);
lean_ctor_set(v___x_2059_, 4, v_inst_2053_);
lean_ctor_set_uint8(v___x_2059_, sizeof(void*)*5, v___x_2057_);
lean_ctor_set_uint8(v___x_2059_, sizeof(void*)*5 + 1, v___x_2058_);
lean_ctor_set_uint8(v___x_2059_, sizeof(void*)*5 + 2, v___x_2057_);
return v___x_2059_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBaseMessage_default(lean_object* v_00_u03b1_2060_, lean_object* v_inst_2061_){
_start:
{
lean_object* v___x_2062_; 
v___x_2062_ = l_Lean_instInhabitedBaseMessage_default___redArg(v_inst_2061_);
return v___x_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBaseMessage___redArg(lean_object* v_inst_2063_){
_start:
{
lean_object* v___x_2064_; 
v___x_2064_ = l_Lean_instInhabitedBaseMessage_default___redArg(v_inst_2063_);
return v___x_2064_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBaseMessage(lean_object* v_a_2065_, lean_object* v_inst_2066_){
_start:
{
lean_object* v___x_2067_; 
v___x_2067_ = l_Lean_instInhabitedBaseMessage_default___redArg(v_inst_2066_);
return v___x_2067_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg(lean_object* v_inst_2080_, lean_object* v_x_2081_){
_start:
{
lean_object* v_fileName_2082_; lean_object* v_pos_2083_; lean_object* v_endPos_2084_; uint8_t v_keepFullRange_2085_; uint8_t v_severity_2086_; uint8_t v_isSilent_2087_; lean_object* v_caption_2088_; lean_object* v_data_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
v_fileName_2082_ = lean_ctor_get(v_x_2081_, 0);
lean_inc_ref(v_fileName_2082_);
v_pos_2083_ = lean_ctor_get(v_x_2081_, 1);
lean_inc_ref(v_pos_2083_);
v_endPos_2084_ = lean_ctor_get(v_x_2081_, 2);
lean_inc(v_endPos_2084_);
v_keepFullRange_2085_ = lean_ctor_get_uint8(v_x_2081_, sizeof(void*)*5);
v_severity_2086_ = lean_ctor_get_uint8(v_x_2081_, sizeof(void*)*5 + 1);
v_isSilent_2087_ = lean_ctor_get_uint8(v_x_2081_, sizeof(void*)*5 + 2);
v_caption_2088_ = lean_ctor_get(v_x_2081_, 3);
lean_inc_ref(v_caption_2088_);
v_data_2089_ = lean_ctor_get(v_x_2081_, 4);
lean_inc(v_data_2089_);
lean_dec_ref(v_x_2081_);
v___x_2090_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__0));
v___x_2091_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1));
v___x_2092_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2092_, 0, v_fileName_2082_);
v___x_2093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2093_, 0, v___x_2091_);
lean_ctor_set(v___x_2093_, 1, v___x_2092_);
v___x_2094_ = lean_box(0);
v___x_2095_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2095_, 0, v___x_2093_);
lean_ctor_set(v___x_2095_, 1, v___x_2094_);
v___x_2096_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2));
v___x_2097_ = l_Lean_instToJsonPosition_toJson(v_pos_2083_);
v___x_2098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2098_, 0, v___x_2096_);
lean_ctor_set(v___x_2098_, 1, v___x_2097_);
v___x_2099_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2099_, 0, v___x_2098_);
lean_ctor_set(v___x_2099_, 1, v___x_2094_);
v___x_2100_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3));
v___x_2101_ = l_Lean_Option_toJson___redArg(v___x_2090_, v_endPos_2084_);
v___x_2102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2102_, 0, v___x_2100_);
lean_ctor_set(v___x_2102_, 1, v___x_2101_);
v___x_2103_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2103_, 0, v___x_2102_);
lean_ctor_set(v___x_2103_, 1, v___x_2094_);
v___x_2104_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4));
v___x_2105_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2105_, 0, v_keepFullRange_2085_);
v___x_2106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2104_);
lean_ctor_set(v___x_2106_, 1, v___x_2105_);
v___x_2107_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2107_, 0, v___x_2106_);
lean_ctor_set(v___x_2107_, 1, v___x_2094_);
v___x_2108_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5));
v___x_2109_ = l_Lean_instToJsonMessageSeverity_toJson(v_severity_2086_);
v___x_2110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2110_, 0, v___x_2108_);
lean_ctor_set(v___x_2110_, 1, v___x_2109_);
v___x_2111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2111_, 0, v___x_2110_);
lean_ctor_set(v___x_2111_, 1, v___x_2094_);
v___x_2112_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6));
v___x_2113_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2113_, 0, v_isSilent_2087_);
v___x_2114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2114_, 0, v___x_2112_);
lean_ctor_set(v___x_2114_, 1, v___x_2113_);
v___x_2115_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2115_, 0, v___x_2114_);
lean_ctor_set(v___x_2115_, 1, v___x_2094_);
v___x_2116_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7));
v___x_2117_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2117_, 0, v_caption_2088_);
v___x_2118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2116_);
lean_ctor_set(v___x_2118_, 1, v___x_2117_);
v___x_2119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2119_, 0, v___x_2118_);
lean_ctor_set(v___x_2119_, 1, v___x_2094_);
v___x_2120_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8));
v___x_2121_ = lean_apply_1(v_inst_2080_, v_data_2089_);
v___x_2122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2122_, 0, v___x_2120_);
lean_ctor_set(v___x_2122_, 1, v___x_2121_);
v___x_2123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2122_);
lean_ctor_set(v___x_2123_, 1, v___x_2094_);
v___x_2124_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2124_, 0, v___x_2123_);
lean_ctor_set(v___x_2124_, 1, v___x_2094_);
v___x_2125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2119_);
lean_ctor_set(v___x_2125_, 1, v___x_2124_);
v___x_2126_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2126_, 0, v___x_2115_);
lean_ctor_set(v___x_2126_, 1, v___x_2125_);
v___x_2127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2127_, 0, v___x_2111_);
lean_ctor_set(v___x_2127_, 1, v___x_2126_);
v___x_2128_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2128_, 0, v___x_2107_);
lean_ctor_set(v___x_2128_, 1, v___x_2127_);
v___x_2129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2129_, 0, v___x_2103_);
lean_ctor_set(v___x_2129_, 1, v___x_2128_);
v___x_2130_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2130_, 0, v___x_2099_);
lean_ctor_set(v___x_2130_, 1, v___x_2129_);
v___x_2131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2131_, 0, v___x_2095_);
lean_ctor_set(v___x_2131_, 1, v___x_2130_);
v___x_2132_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__9));
v___x_2133_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__10));
v___x_2134_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go(lean_box(0), lean_box(0), v___x_2132_, v___x_2131_, v___x_2133_);
v___x_2135_ = l_Lean_Json_mkObj(v___x_2134_);
lean_dec(v___x_2134_);
return v___x_2135_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonBaseMessage_toJson(lean_object* v_00_u03b1_2136_, lean_object* v_inst_2137_, lean_object* v_x_2138_){
_start:
{
lean_object* v___x_2139_; 
v___x_2139_ = l_Lean_instToJsonBaseMessage_toJson___redArg(v_inst_2137_, v_x_2138_);
return v___x_2139_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonBaseMessage___redArg(lean_object* v_inst_2140_){
_start:
{
lean_object* v___x_2141_; 
v___x_2141_ = lean_alloc_closure((void*)(l_Lean_instToJsonBaseMessage_toJson), 3, 2);
lean_closure_set(v___x_2141_, 0, lean_box(0));
lean_closure_set(v___x_2141_, 1, v_inst_2140_);
return v___x_2141_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonBaseMessage(lean_object* v_00_u03b1_2142_, lean_object* v_inst_2143_){
_start:
{
lean_object* v___x_2144_; 
v___x_2144_ = lean_alloc_closure((void*)(l_Lean_instToJsonBaseMessage_toJson), 3, 2);
lean_closure_set(v___x_2144_, 0, lean_box(0));
lean_closure_set(v___x_2144_, 1, v_inst_2143_);
return v___x_2144_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__3(void){
_start:
{
uint8_t v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; 
v___x_2150_ = 1;
v___x_2151_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__2));
v___x_2152_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2151_, v___x_2150_);
return v___x_2152_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5(void){
_start:
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2154_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__4));
v___x_2155_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__3, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__3_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__3);
v___x_2156_ = lean_string_append(v___x_2155_, v___x_2154_);
return v___x_2156_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7(void){
_start:
{
uint8_t v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2159_ = 1;
v___x_2160_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__6));
v___x_2161_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2160_, v___x_2159_);
return v___x_2161_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__8(void){
_start:
{
lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; 
v___x_2162_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7);
v___x_2163_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2164_ = lean_string_append(v___x_2163_, v___x_2162_);
return v___x_2164_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__10(void){
_start:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; 
v___x_2166_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2167_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__8, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__8_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__8);
v___x_2168_ = lean_string_append(v___x_2167_, v___x_2166_);
return v___x_2168_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14(void){
_start:
{
uint8_t v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; 
v___x_2174_ = 1;
v___x_2175_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__13));
v___x_2176_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2175_, v___x_2174_);
return v___x_2176_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__15(void){
_start:
{
lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; 
v___x_2177_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14);
v___x_2178_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2179_ = lean_string_append(v___x_2178_, v___x_2177_);
return v___x_2179_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__16(void){
_start:
{
lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; 
v___x_2180_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2181_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__15, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__15_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__15);
v___x_2182_ = lean_string_append(v___x_2181_, v___x_2180_);
return v___x_2182_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18(void){
_start:
{
uint8_t v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; 
v___x_2185_ = 1;
v___x_2186_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__17));
v___x_2187_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2186_, v___x_2185_);
return v___x_2187_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__19(void){
_start:
{
lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; 
v___x_2188_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18);
v___x_2189_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2190_ = lean_string_append(v___x_2189_, v___x_2188_);
return v___x_2190_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__20(void){
_start:
{
lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
v___x_2191_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2192_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__19, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__19_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__19);
v___x_2193_ = lean_string_append(v___x_2192_, v___x_2191_);
return v___x_2193_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23(void){
_start:
{
uint8_t v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; 
v___x_2197_ = 1;
v___x_2198_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__22));
v___x_2199_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2198_, v___x_2197_);
return v___x_2199_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__24(void){
_start:
{
lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; 
v___x_2200_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23);
v___x_2201_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2202_ = lean_string_append(v___x_2201_, v___x_2200_);
return v___x_2202_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__25(void){
_start:
{
lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; 
v___x_2203_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2204_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__24, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__24_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__24);
v___x_2205_ = lean_string_append(v___x_2204_, v___x_2203_);
return v___x_2205_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27(void){
_start:
{
uint8_t v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; 
v___x_2208_ = 1;
v___x_2209_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__26));
v___x_2210_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2209_, v___x_2208_);
return v___x_2210_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__28(void){
_start:
{
lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; 
v___x_2211_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27);
v___x_2212_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2213_ = lean_string_append(v___x_2212_, v___x_2211_);
return v___x_2213_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__29(void){
_start:
{
lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2214_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2215_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__28, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__28_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__28);
v___x_2216_ = lean_string_append(v___x_2215_, v___x_2214_);
return v___x_2216_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31(void){
_start:
{
uint8_t v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; 
v___x_2219_ = 1;
v___x_2220_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__30));
v___x_2221_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2220_, v___x_2219_);
return v___x_2221_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__32(void){
_start:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; 
v___x_2222_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31);
v___x_2223_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2224_ = lean_string_append(v___x_2223_, v___x_2222_);
return v___x_2224_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__33(void){
_start:
{
lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; 
v___x_2225_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2226_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__32, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__32_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__32);
v___x_2227_ = lean_string_append(v___x_2226_, v___x_2225_);
return v___x_2227_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35(void){
_start:
{
uint8_t v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; 
v___x_2230_ = 1;
v___x_2231_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__34));
v___x_2232_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2231_, v___x_2230_);
return v___x_2232_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__36(void){
_start:
{
lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; 
v___x_2233_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35);
v___x_2234_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2235_ = lean_string_append(v___x_2234_, v___x_2233_);
return v___x_2235_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__37(void){
_start:
{
lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2236_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2237_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__36, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__36_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__36);
v___x_2238_ = lean_string_append(v___x_2237_, v___x_2236_);
return v___x_2238_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39(void){
_start:
{
uint8_t v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
v___x_2241_ = 1;
v___x_2242_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__38));
v___x_2243_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2242_, v___x_2241_);
return v___x_2243_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__40(void){
_start:
{
lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2244_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39);
v___x_2245_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2246_ = lean_string_append(v___x_2245_, v___x_2244_);
return v___x_2246_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__41(void){
_start:
{
lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; 
v___x_2247_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2248_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__40, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__40_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__40);
v___x_2249_ = lean_string_append(v___x_2248_, v___x_2247_);
return v___x_2249_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonBaseMessage_fromJson___redArg(lean_object* v_inst_2250_, lean_object* v_json_2251_){
_start:
{
lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___y_2254_; uint8_t v___y_2255_; 
v___x_2252_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__0));
v___x_2253_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2251_, v___x_2252_, v___x_2253_);
v___y_2254_ = _res.v0;
v___y_2255_ = _res.v1;
}
if (v___y_2255_ == 0)
{
lean_object* v___x_2256_; lean_object* v___x_2257_; uint8_t v_tag_2258_; 
lean_dec_ref(v_inst_2250_);
v___x_2256_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__10, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__10_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__10);
v___x_2257_ = lean_string_append(v___x_2256_, v___y_2254_);
lean_dec(v___y_2254_);
v_tag_2258_ = 0;
struct lean_results_1 _res = {v___x_2257_, v_tag_2258_};
return _res;
}
else
{
lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___y_2262_; uint8_t v___y_2263_; 
v___x_2259_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__11));
v___x_2260_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__12));
v___x_2261_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2251_, v___x_2259_, v___x_2261_);
v___y_2262_ = _res.v0;
v___y_2263_ = _res.v1;
}
if (v___y_2263_ == 0)
{
lean_object* v___x_2264_; lean_object* v___x_2265_; uint8_t v_tag_2266_; 
lean_dec(v___y_2254_);
lean_dec_ref(v_inst_2250_);
v___x_2264_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__16, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__16_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__16);
v___x_2265_ = lean_string_append(v___x_2264_, v___y_2262_);
lean_dec(v___y_2262_);
v_tag_2266_ = 0;
struct lean_results_1 _res = {v___x_2265_, v_tag_2266_};
return _res;
}
else
{
lean_object* v___x_2267_; lean_object* v___y_2268_; uint8_t v___y_2269_; 
v___x_2267_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2251_, v___x_2260_, v___x_2267_);
v___y_2268_ = _res.v0;
v___y_2269_ = _res.v1;
}
if (v___y_2269_ == 0)
{
lean_object* v___x_2270_; lean_object* v___x_2271_; uint8_t v_tag_2272_; 
lean_dec(v___y_2262_);
lean_dec(v___y_2254_);
lean_dec_ref(v_inst_2250_);
v___x_2270_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__20, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__20_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__20);
v___x_2271_ = lean_string_append(v___x_2270_, v___y_2268_);
lean_dec(v___y_2268_);
v_tag_2272_ = 0;
struct lean_results_1 _res = {v___x_2271_, v_tag_2272_};
return _res;
}
else
{
lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___y_2275_; uint8_t v___y_2276_; 
v___x_2273_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__21));
v___x_2274_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2251_, v___x_2273_, v___x_2274_);
v___y_2275_ = _res.v0;
v___y_2276_ = _res.v1;
}
if (v___y_2276_ == 0)
{
lean_object* v___x_2277_; lean_object* v___x_2278_; uint8_t v_tag_2279_; 
lean_dec(v___y_2268_);
lean_dec(v___y_2262_);
lean_dec(v___y_2254_);
lean_dec_ref(v_inst_2250_);
v___x_2277_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__25, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__25_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__25);
v___x_2278_ = lean_string_append(v___x_2277_, v___y_2275_);
lean_dec(v___y_2275_);
v_tag_2279_ = 0;
struct lean_results_1 _res = {v___x_2278_, v_tag_2279_};
return _res;
}
else
{
lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___y_2282_; uint8_t v___y_2283_; 
v___x_2280_ = ((lean_object*)(l_Lean_instFromJsonMessageSeverity___closed__0));
v___x_2281_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2251_, v___x_2280_, v___x_2281_);
v___y_2282_ = _res.v0;
v___y_2283_ = _res.v1;
}
if (v___y_2283_ == 0)
{
lean_object* v___x_2284_; lean_object* v___x_2285_; uint8_t v_tag_2286_; 
lean_dec(v___y_2275_);
lean_dec(v___y_2268_);
lean_dec(v___y_2262_);
lean_dec(v___y_2254_);
lean_dec_ref(v_inst_2250_);
v___x_2284_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__29, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__29_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__29);
v___x_2285_ = lean_string_append(v___x_2284_, v___y_2282_);
lean_dec(v___y_2282_);
v_tag_2286_ = 0;
struct lean_results_1 _res = {v___x_2285_, v_tag_2286_};
return _res;
}
else
{
lean_object* v___x_2287_; lean_object* v___y_2288_; uint8_t v___y_2289_; 
v___x_2287_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2251_, v___x_2273_, v___x_2287_);
v___y_2288_ = _res.v0;
v___y_2289_ = _res.v1;
}
if (v___y_2289_ == 0)
{
lean_object* v___x_2290_; lean_object* v___x_2291_; uint8_t v_tag_2292_; 
lean_dec(v___y_2282_);
lean_dec(v___y_2275_);
lean_dec(v___y_2268_);
lean_dec(v___y_2262_);
lean_dec(v___y_2254_);
lean_dec_ref(v_inst_2250_);
v___x_2290_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__33, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__33_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__33);
v___x_2291_ = lean_string_append(v___x_2290_, v___y_2288_);
lean_dec(v___y_2288_);
v_tag_2292_ = 0;
struct lean_results_1 _res = {v___x_2291_, v_tag_2292_};
return _res;
}
else
{
lean_object* v___x_2293_; lean_object* v___y_2294_; uint8_t v___y_2295_; 
v___x_2293_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2251_, v___x_2252_, v___x_2293_);
v___y_2294_ = _res.v0;
v___y_2295_ = _res.v1;
}
if (v___y_2295_ == 0)
{
lean_object* v___x_2296_; lean_object* v___x_2297_; uint8_t v_tag_2298_; 
lean_dec(v___y_2288_);
lean_dec(v___y_2282_);
lean_dec(v___y_2275_);
lean_dec(v___y_2268_);
lean_dec(v___y_2262_);
lean_dec(v___y_2254_);
lean_dec_ref(v_inst_2250_);
v___x_2296_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__37, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__37_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__37);
v___x_2297_ = lean_string_append(v___x_2296_, v___y_2294_);
lean_dec(v___y_2294_);
v_tag_2298_ = 0;
struct lean_results_1 _res = {v___x_2297_, v_tag_2298_};
return _res;
}
else
{
lean_object* v___x_2299_; lean_object* v___y_2300_; uint8_t v___y_2301_; 
v___x_2299_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2251_, v_inst_2250_, v___x_2299_);
v___y_2300_ = _res.v0;
v___y_2301_ = _res.v1;
}
if (v___y_2301_ == 0)
{
lean_object* v___x_2302_; lean_object* v___x_2303_; uint8_t v_tag_2304_; 
lean_dec(v___y_2294_);
lean_dec(v___y_2288_);
lean_dec(v___y_2282_);
lean_dec(v___y_2275_);
lean_dec(v___y_2268_);
lean_dec(v___y_2262_);
lean_dec(v___y_2254_);
v___x_2302_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__41, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__41_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__41);
v___x_2303_ = lean_string_append(v___x_2302_, v___y_2300_);
lean_dec(v___y_2300_);
v_tag_2304_ = 0;
struct lean_results_1 _res = {v___x_2303_, v_tag_2304_};
return _res;
}
else
{
lean_object* v___x_2305_; uint8_t v___x_2306_; uint8_t v___x_2307_; uint8_t v___x_2308_; uint8_t v_tag_2309_; 
v___x_2305_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2305_, 0, v___y_2254_);
lean_ctor_set(v___x_2305_, 1, v___y_2262_);
lean_ctor_set(v___x_2305_, 2, v___y_2268_);
lean_ctor_set(v___x_2305_, 3, v___y_2294_);
lean_ctor_set(v___x_2305_, 4, v___y_2300_);
v___x_2306_ = lean_unbox(v___y_2275_);
lean_dec(v___y_2275_);
lean_ctor_set_uint8(v___x_2305_, sizeof(void*)*5, v___x_2306_);
v___x_2307_ = lean_unbox(v___y_2282_);
lean_dec(v___y_2282_);
lean_ctor_set_uint8(v___x_2305_, sizeof(void*)*5 + 1, v___x_2307_);
v___x_2308_ = lean_unbox(v___y_2288_);
lean_dec(v___y_2288_);
lean_ctor_set_uint8(v___x_2305_, sizeof(void*)*5 + 2, v___x_2308_);
v_tag_2309_ = 1;
struct lean_results_1 _res = {v___x_2305_, v_tag_2309_};
return _res;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___boxed(lean_object* v_inst_2310_, lean_object* v_json_2311_){
_start:
{
lean_object* v_res_2312_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonBaseMessage_fromJson___redArg(v_inst_2310_, v_json_2311_);
v_res_2312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2312_, 0, _res.v0);
}
lean_dec(v_json_2311_);
return v_res_2312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonBaseMessage_fromJson(lean_object* v_00_u03b1_2313_, lean_object* v_inst_2314_, lean_object* v_json_2315_){
_start:
{
return l_Lean_instFromJsonBaseMessage_fromJson___redArg(v_inst_2314_, v_json_2315_);
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage_fromJson___boxed(lean_object* v_00_u03b1_2318_, lean_object* v_inst_2319_, lean_object* v_json_2320_){
_start:
{
lean_object* v_res_2321_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonBaseMessage_fromJson(v_00_u03b1_2318_, v_inst_2319_, v_json_2320_);
v_res_2321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2321_, 0, _res.v0);
}
lean_dec(v_json_2320_);
return v_res_2321_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage___redArg(lean_object* v_inst_2322_){
_start:
{
lean_object* v___x_2323_; 
v___x_2323_ = lean_alloc_closure((void*)(l_Lean_instFromJsonBaseMessage_fromJson___boxed), 3, 2);
lean_closure_set(v___x_2323_, 0, lean_box(0));
lean_closure_set(v___x_2323_, 1, v_inst_2322_);
return v___x_2323_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage(lean_object* v_00_u03b1_2324_, lean_object* v_inst_2325_){
_start:
{
lean_object* v___x_2326_; 
v___x_2326_ = lean_alloc_closure((void*)(l_Lean_instFromJsonBaseMessage_fromJson___boxed), 3, 2);
lean_closure_set(v___x_2326_, 0, lean_box(0));
lean_closure_set(v___x_2326_, 1, v_inst_2325_);
return v___x_2326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_instToJsonSerialMessage_toJson_spec__0(lean_object* v_x_2327_){
_start:
{
if (!lean_is_scalar(v_x_2327_))
{
lean_object* v_val_2329_; lean_object* v___x_2330_; 
v_val_2329_ = lean_ctor_get(v_x_2327_, 0);
lean_inc(v_val_2329_);
lean_dec_ref_known(v_x_2327_, 1);
v___x_2330_ = l_Lean_instToJsonPosition_toJson(v_val_2329_);
return v___x_2330_;
}
else
{
lean_object* v___x_2328_; 
v___x_2328_ = lean_box(0);
return v___x_2328_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonSerialMessage_toJson_spec__1(lean_object* v_a_2331_, lean_object* v_a_2332_){
_start:
{
if (!lean_is_scalar(v_a_2331_))
{
lean_object* v_head_2334_; lean_object* v_tail_2335_; lean_object* v___x_2336_; 
v_head_2334_ = lean_ctor_get(v_a_2331_, 0);
lean_inc(v_head_2334_);
v_tail_2335_ = lean_ctor_get(v_a_2331_, 1);
lean_inc(v_tail_2335_);
lean_dec_ref_known(v_a_2331_, 2);
v___x_2336_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_2332_, v_head_2334_);
v_a_2331_ = v_tail_2335_;
v_a_2332_ = v___x_2336_;
goto _start;
}
else
{
lean_object* v___x_2333_; 
v___x_2333_ = lean_array_to_list(v_a_2332_);
return v___x_2333_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonSerialMessage_toJson(lean_object* v_x_2339_){
_start:
{
lean_object* v_toBaseMessage_2340_; lean_object* v_kind_2341_; lean_object* v___x_2343_; uint8_t v_isShared_2344_; uint8_t v_isSharedCheck_2406_; 
v_toBaseMessage_2340_ = lean_ctor_get(v_x_2339_, 0);
v_kind_2341_ = lean_ctor_get(v_x_2339_, 1);
v_isSharedCheck_2406_ = !lean_is_exclusive(v_x_2339_);
if (v_isSharedCheck_2406_ == 0)
{
v___x_2343_ = v_x_2339_;
v_isShared_2344_ = v_isSharedCheck_2406_;
goto v_resetjp_2342_;
}
else
{
lean_inc(v_kind_2341_);
lean_inc(v_toBaseMessage_2340_);
lean_dec(v_x_2339_);
v___x_2343_ = lean_box(0);
v_isShared_2344_ = v_isSharedCheck_2406_;
goto v_resetjp_2342_;
}
v_resetjp_2342_:
{
lean_object* v_fileName_2345_; lean_object* v_pos_2346_; lean_object* v_endPos_2347_; uint8_t v_keepFullRange_2348_; uint8_t v_severity_2349_; uint8_t v_isSilent_2350_; lean_object* v_caption_2351_; lean_object* v_data_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2356_; 
v_fileName_2345_ = lean_ctor_get(v_toBaseMessage_2340_, 0);
lean_inc_ref(v_fileName_2345_);
v_pos_2346_ = lean_ctor_get(v_toBaseMessage_2340_, 1);
lean_inc_ref(v_pos_2346_);
v_endPos_2347_ = lean_ctor_get(v_toBaseMessage_2340_, 2);
lean_inc(v_endPos_2347_);
v_keepFullRange_2348_ = lean_ctor_get_uint8(v_toBaseMessage_2340_, sizeof(void*)*5);
v_severity_2349_ = lean_ctor_get_uint8(v_toBaseMessage_2340_, sizeof(void*)*5 + 1);
v_isSilent_2350_ = lean_ctor_get_uint8(v_toBaseMessage_2340_, sizeof(void*)*5 + 2);
v_caption_2351_ = lean_ctor_get(v_toBaseMessage_2340_, 3);
lean_inc_ref(v_caption_2351_);
v_data_2352_ = lean_ctor_get(v_toBaseMessage_2340_, 4);
lean_inc(v_data_2352_);
lean_dec_ref(v_toBaseMessage_2340_);
v___x_2353_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1));
v___x_2354_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2354_, 0, v_fileName_2345_);
if (v_isShared_2344_ == 0)
{
lean_ctor_set(v___x_2343_, 1, v___x_2354_);
lean_ctor_set(v___x_2343_, 0, v___x_2353_);
v___x_2356_ = v___x_2343_;
goto v_reusejp_2355_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v___x_2353_);
lean_ctor_set(v_reuseFailAlloc_2405_, 1, v___x_2354_);
v___x_2356_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2355_;
}
v_reusejp_2355_:
{
lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; uint8_t v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; 
v___x_2357_ = lean_box(0);
v___x_2358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2358_, 0, v___x_2356_);
lean_ctor_set(v___x_2358_, 1, v___x_2357_);
v___x_2359_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2));
v___x_2360_ = l_Lean_instToJsonPosition_toJson(v_pos_2346_);
v___x_2361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2361_, 0, v___x_2359_);
lean_ctor_set(v___x_2361_, 1, v___x_2360_);
v___x_2362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2362_, 0, v___x_2361_);
lean_ctor_set(v___x_2362_, 1, v___x_2357_);
v___x_2363_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3));
v___x_2364_ = l_Lean_Option_toJson___at___00Lean_instToJsonSerialMessage_toJson_spec__0(v_endPos_2347_);
v___x_2365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2365_, 0, v___x_2363_);
lean_ctor_set(v___x_2365_, 1, v___x_2364_);
v___x_2366_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2366_, 0, v___x_2365_);
lean_ctor_set(v___x_2366_, 1, v___x_2357_);
v___x_2367_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4));
v___x_2368_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2368_, 0, v_keepFullRange_2348_);
v___x_2369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2369_, 0, v___x_2367_);
lean_ctor_set(v___x_2369_, 1, v___x_2368_);
v___x_2370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2370_, 0, v___x_2369_);
lean_ctor_set(v___x_2370_, 1, v___x_2357_);
v___x_2371_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5));
v___x_2372_ = l_Lean_instToJsonMessageSeverity_toJson(v_severity_2349_);
v___x_2373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2373_, 0, v___x_2371_);
lean_ctor_set(v___x_2373_, 1, v___x_2372_);
v___x_2374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2374_, 0, v___x_2373_);
lean_ctor_set(v___x_2374_, 1, v___x_2357_);
v___x_2375_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6));
v___x_2376_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2376_, 0, v_isSilent_2350_);
v___x_2377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2377_, 0, v___x_2375_);
lean_ctor_set(v___x_2377_, 1, v___x_2376_);
v___x_2378_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2378_, 0, v___x_2377_);
lean_ctor_set(v___x_2378_, 1, v___x_2357_);
v___x_2379_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7));
v___x_2380_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2380_, 0, v_caption_2351_);
v___x_2381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2381_, 0, v___x_2379_);
lean_ctor_set(v___x_2381_, 1, v___x_2380_);
v___x_2382_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2382_, 0, v___x_2381_);
lean_ctor_set(v___x_2382_, 1, v___x_2357_);
v___x_2383_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8));
v___x_2384_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2384_, 0, v_data_2352_);
v___x_2385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2385_, 0, v___x_2383_);
lean_ctor_set(v___x_2385_, 1, v___x_2384_);
v___x_2386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2386_, 0, v___x_2385_);
lean_ctor_set(v___x_2386_, 1, v___x_2357_);
v___x_2387_ = ((lean_object*)(l_Lean_instToJsonSerialMessage_toJson___closed__0));
v___x_2388_ = 1;
v___x_2389_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_kind_2341_, v___x_2388_);
v___x_2390_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2390_, 0, v___x_2389_);
v___x_2391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2391_, 0, v___x_2387_);
lean_ctor_set(v___x_2391_, 1, v___x_2390_);
v___x_2392_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2392_, 0, v___x_2391_);
lean_ctor_set(v___x_2392_, 1, v___x_2357_);
v___x_2393_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2393_, 0, v___x_2392_);
lean_ctor_set(v___x_2393_, 1, v___x_2357_);
v___x_2394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2394_, 0, v___x_2386_);
lean_ctor_set(v___x_2394_, 1, v___x_2393_);
v___x_2395_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2395_, 0, v___x_2382_);
lean_ctor_set(v___x_2395_, 1, v___x_2394_);
v___x_2396_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2396_, 0, v___x_2378_);
lean_ctor_set(v___x_2396_, 1, v___x_2395_);
v___x_2397_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2397_, 0, v___x_2374_);
lean_ctor_set(v___x_2397_, 1, v___x_2396_);
v___x_2398_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2398_, 0, v___x_2370_);
lean_ctor_set(v___x_2398_, 1, v___x_2397_);
v___x_2399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2399_, 0, v___x_2366_);
lean_ctor_set(v___x_2399_, 1, v___x_2398_);
v___x_2400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2400_, 0, v___x_2362_);
lean_ctor_set(v___x_2400_, 1, v___x_2399_);
v___x_2401_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2401_, 0, v___x_2358_);
lean_ctor_set(v___x_2401_, 1, v___x_2400_);
v___x_2402_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__10));
v___x_2403_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonSerialMessage_toJson_spec__1(v___x_2401_, v___x_2402_);
v___x_2404_ = l_Lean_Json_mkObj(v___x_2403_);
lean_dec(v___x_2403_);
return v___x_2404_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0(lean_object* v_j_2409_, lean_object* v_k_2410_){
_start:
{
lean_object* v___x_2411_; lean_object* v___y_2412_; uint8_t v___y_2413_; 
v___x_2411_ = l_Lean_Json_getObjValD(v_j_2409_, v_k_2410_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_2411_);
v___y_2412_ = _res.v0;
v___y_2413_ = _res.v1;
}
lean_dec(v___x_2411_);
struct lean_results_1 _res = {v___y_2412_, v___y_2413_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0___boxed(lean_object* v_j_2414_, lean_object* v_k_2415_){
_start:
{
lean_object* v_res_2416_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0(v_j_2414_, v_k_2415_);
v_res_2416_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2416_, 0, _res.v0);
}
lean_dec_ref(v_k_2415_);
lean_dec(v_j_2414_);
return v_res_2416_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__1(lean_object* v_j_2417_, lean_object* v_k_2418_){
_start:
{
lean_object* v___x_2419_; lean_object* v___y_2420_; uint8_t v___y_2421_; 
v___x_2419_ = l_Lean_Json_getObjValD(v_j_2417_, v_k_2418_);
{
struct lean_results_1 _res = l_Lean_instFromJsonPosition_fromJson(v___x_2419_);
v___y_2420_ = _res.v0;
v___y_2421_ = _res.v1;
}
lean_dec(v___x_2419_);
struct lean_results_1 _res = {v___y_2420_, v___y_2421_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__1___boxed(lean_object* v_j_2422_, lean_object* v_k_2423_){
_start:
{
lean_object* v_res_2424_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__1(v_j_2422_, v_k_2423_);
v_res_2424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2424_, 0, _res.v0);
}
lean_dec_ref(v_k_2423_);
lean_dec(v_j_2422_);
return v_res_2424_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3(lean_object* v_j_2425_, lean_object* v_k_2426_){
_start:
{
lean_object* v___x_2427_; lean_object* v___y_2428_; uint8_t v___y_2429_; 
v___x_2427_ = l_Lean_Json_getObjValD(v_j_2425_, v_k_2426_);
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v___x_2427_);
v___y_2428_ = _res.v0;
v___y_2429_ = _res.v1;
}
lean_dec(v___x_2427_);
struct lean_results_1 _res = {v___y_2428_, v___y_2429_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3___boxed(lean_object* v_j_2430_, lean_object* v_k_2431_){
_start:
{
lean_object* v_res_2432_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3(v_j_2430_, v_k_2431_);
v_res_2432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2432_, 0, _res.v0);
}
lean_dec_ref(v_k_2431_);
lean_dec(v_j_2430_);
return v_res_2432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__4(lean_object* v_j_2433_, lean_object* v_k_2434_){
_start:
{
lean_object* v___x_2435_; 
v___x_2435_ = l_Lean_Json_getObjValD(v_j_2433_, v_k_2434_);
return l_Lean_instFromJsonMessageSeverity_fromJson(v___x_2435_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__4___boxed(lean_object* v_j_2438_, lean_object* v_k_2439_){
_start:
{
lean_object* v_res_2440_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__4(v_j_2438_, v_k_2439_);
v_res_2440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2440_, 0, _res.v0);
}
lean_dec_ref(v_k_2439_);
lean_dec(v_j_2438_);
return v_res_2440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__5(lean_object* v_j_2441_, lean_object* v_k_2442_){
_start:
{
lean_object* v___x_2443_; 
v___x_2443_ = l_Lean_Json_getObjValD(v_j_2441_, v_k_2442_);
return l_Lean_Name_fromJson_x3f(v___x_2443_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__5___boxed(lean_object* v_j_2446_, lean_object* v_k_2447_){
_start:
{
lean_object* v_res_2448_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__5(v_j_2446_, v_k_2447_);
v_res_2448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2448_, 0, _res.v0);
}
lean_dec_ref(v_k_2447_);
lean_dec(v_j_2446_);
return v_res_2448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2(lean_object* v_x_2451_){
_start:
{
if (lean_obj_tag(v_x_2451_) == 0)
{
lean_object* v___x_2452_; 
v___x_2452_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2452_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2452_);
lean_dec_ref(v___x_2452_);
return _res;
}
else
{
lean_object* v___y_2453_; uint8_t v___y_2454_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonPosition_fromJson(v_x_2451_);
v___y_2453_ = _res.v0;
v___y_2454_ = _res.v1;
}
if (v___y_2454_ == 0)
{
uint8_t v_tag_2455_; 
v_tag_2455_ = 0;
struct lean_results_1 _res = {v___y_2453_, v_tag_2455_};
return _res;
}
else
{
lean_object* v___x_2456_; uint8_t v_tag_2457_; 
v___x_2456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2456_, 0, v___y_2453_);
v_tag_2457_ = 1;
struct lean_results_1 _res = {v___x_2456_, v_tag_2457_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2___boxed(lean_object* v_x_2458_){
_start:
{
lean_object* v_res_2459_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2(v_x_2458_);
v_res_2459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2459_, 0, _res.v0);
}
lean_dec(v_x_2458_);
return v_res_2459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2(lean_object* v_j_2460_, lean_object* v_k_2461_){
_start:
{
lean_object* v___x_2462_; lean_object* v___y_2463_; uint8_t v___y_2464_; 
v___x_2462_ = l_Lean_Json_getObjValD(v_j_2460_, v_k_2461_);
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2(v___x_2462_);
v___y_2463_ = _res.v0;
v___y_2464_ = _res.v1;
}
lean_dec(v___x_2462_);
struct lean_results_1 _res = {v___y_2463_, v___y_2464_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2___boxed(lean_object* v_j_2465_, lean_object* v_k_2466_){
_start:
{
lean_object* v_res_2467_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2(v_j_2465_, v_k_2466_);
v_res_2467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2467_, 0, _res.v0);
}
lean_dec_ref(v_k_2466_);
lean_dec(v_j_2465_);
return v_res_2467_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__2(void){
_start:
{
uint8_t v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; 
v___x_2472_ = 1;
v___x_2473_ = ((lean_object*)(l_Lean_instFromJsonSerialMessage_fromJson___closed__1));
v___x_2474_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2473_, v___x_2472_);
return v___x_2474_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3(void){
_start:
{
lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; 
v___x_2475_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__4));
v___x_2476_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__2, &l_Lean_instFromJsonSerialMessage_fromJson___closed__2_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__2);
v___x_2477_ = lean_string_append(v___x_2476_, v___x_2475_);
return v___x_2477_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; 
v___x_2478_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7);
v___x_2479_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2480_ = lean_string_append(v___x_2479_, v___x_2478_);
return v___x_2480_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__5(void){
_start:
{
lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; 
v___x_2481_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2482_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__4, &l_Lean_instFromJsonSerialMessage_fromJson___closed__4_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__4);
v___x_2483_ = lean_string_append(v___x_2482_, v___x_2481_);
return v___x_2483_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__6(void){
_start:
{
lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; 
v___x_2484_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14);
v___x_2485_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2486_ = lean_string_append(v___x_2485_, v___x_2484_);
return v___x_2486_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; 
v___x_2487_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2488_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__6, &l_Lean_instFromJsonSerialMessage_fromJson___closed__6_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__6);
v___x_2489_ = lean_string_append(v___x_2488_, v___x_2487_);
return v___x_2489_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__8(void){
_start:
{
lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; 
v___x_2490_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18);
v___x_2491_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2492_ = lean_string_append(v___x_2491_, v___x_2490_);
return v___x_2492_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__9(void){
_start:
{
lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; 
v___x_2493_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2494_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__8, &l_Lean_instFromJsonSerialMessage_fromJson___closed__8_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__8);
v___x_2495_ = lean_string_append(v___x_2494_, v___x_2493_);
return v___x_2495_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__10(void){
_start:
{
lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; 
v___x_2496_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23);
v___x_2497_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2498_ = lean_string_append(v___x_2497_, v___x_2496_);
return v___x_2498_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__11(void){
_start:
{
lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; 
v___x_2499_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2500_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__10, &l_Lean_instFromJsonSerialMessage_fromJson___closed__10_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__10);
v___x_2501_ = lean_string_append(v___x_2500_, v___x_2499_);
return v___x_2501_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__12(void){
_start:
{
lean_object* v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; 
v___x_2502_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27);
v___x_2503_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2504_ = lean_string_append(v___x_2503_, v___x_2502_);
return v___x_2504_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__13(void){
_start:
{
lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2505_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2506_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__12, &l_Lean_instFromJsonSerialMessage_fromJson___closed__12_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__12);
v___x_2507_ = lean_string_append(v___x_2506_, v___x_2505_);
return v___x_2507_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__14(void){
_start:
{
lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; 
v___x_2508_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31);
v___x_2509_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2510_ = lean_string_append(v___x_2509_, v___x_2508_);
return v___x_2510_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__15(void){
_start:
{
lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; 
v___x_2511_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2512_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__14, &l_Lean_instFromJsonSerialMessage_fromJson___closed__14_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__14);
v___x_2513_ = lean_string_append(v___x_2512_, v___x_2511_);
return v___x_2513_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__16(void){
_start:
{
lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; 
v___x_2514_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35);
v___x_2515_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2516_ = lean_string_append(v___x_2515_, v___x_2514_);
return v___x_2516_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__17(void){
_start:
{
lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; 
v___x_2517_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2518_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__16, &l_Lean_instFromJsonSerialMessage_fromJson___closed__16_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__16);
v___x_2519_ = lean_string_append(v___x_2518_, v___x_2517_);
return v___x_2519_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__18(void){
_start:
{
lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; 
v___x_2520_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39);
v___x_2521_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2522_ = lean_string_append(v___x_2521_, v___x_2520_);
return v___x_2522_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__19(void){
_start:
{
lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; 
v___x_2523_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2524_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__18, &l_Lean_instFromJsonSerialMessage_fromJson___closed__18_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__18);
v___x_2525_ = lean_string_append(v___x_2524_, v___x_2523_);
return v___x_2525_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__21(void){
_start:
{
uint8_t v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; 
v___x_2528_ = 1;
v___x_2529_ = ((lean_object*)(l_Lean_instFromJsonSerialMessage_fromJson___closed__20));
v___x_2530_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2529_, v___x_2528_);
return v___x_2530_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__22(void){
_start:
{
lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; 
v___x_2531_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__21, &l_Lean_instFromJsonSerialMessage_fromJson___closed__21_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__21);
v___x_2532_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2533_ = lean_string_append(v___x_2532_, v___x_2531_);
return v___x_2533_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__23(void){
_start:
{
lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; 
v___x_2534_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2535_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__22, &l_Lean_instFromJsonSerialMessage_fromJson___closed__22_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__22);
v___x_2536_ = lean_string_append(v___x_2535_, v___x_2534_);
return v___x_2536_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instFromJsonSerialMessage_fromJson(lean_object* v_json_2537_){
_start:
{
lean_object* v___x_2538_; lean_object* v___y_2539_; uint8_t v___y_2540_; 
v___x_2538_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0(v_json_2537_, v___x_2538_);
v___y_2539_ = _res.v0;
v___y_2540_ = _res.v1;
}
if (v___y_2540_ == 0)
{
lean_object* v___x_2541_; lean_object* v___x_2542_; uint8_t v_tag_2543_; 
v___x_2541_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__5, &l_Lean_instFromJsonSerialMessage_fromJson___closed__5_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__5);
v___x_2542_ = lean_string_append(v___x_2541_, v___y_2539_);
lean_dec(v___y_2539_);
v_tag_2543_ = 0;
struct lean_results_1 _res = {v___x_2542_, v_tag_2543_};
return _res;
}
else
{
lean_object* v___x_2544_; lean_object* v___y_2545_; uint8_t v___y_2546_; 
v___x_2544_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__1(v_json_2537_, v___x_2544_);
v___y_2545_ = _res.v0;
v___y_2546_ = _res.v1;
}
if (v___y_2546_ == 0)
{
lean_object* v___x_2547_; lean_object* v___x_2548_; uint8_t v_tag_2549_; 
lean_dec(v___y_2539_);
v___x_2547_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__7, &l_Lean_instFromJsonSerialMessage_fromJson___closed__7_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__7);
v___x_2548_ = lean_string_append(v___x_2547_, v___y_2545_);
lean_dec(v___y_2545_);
v_tag_2549_ = 0;
struct lean_results_1 _res = {v___x_2548_, v_tag_2549_};
return _res;
}
else
{
lean_object* v___x_2550_; lean_object* v___y_2551_; uint8_t v___y_2552_; 
v___x_2550_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2(v_json_2537_, v___x_2550_);
v___y_2551_ = _res.v0;
v___y_2552_ = _res.v1;
}
if (v___y_2552_ == 0)
{
lean_object* v___x_2553_; lean_object* v___x_2554_; uint8_t v_tag_2555_; 
lean_dec(v___y_2545_);
lean_dec(v___y_2539_);
v___x_2553_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__9, &l_Lean_instFromJsonSerialMessage_fromJson___closed__9_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__9);
v___x_2554_ = lean_string_append(v___x_2553_, v___y_2551_);
lean_dec(v___y_2551_);
v_tag_2555_ = 0;
struct lean_results_1 _res = {v___x_2554_, v_tag_2555_};
return _res;
}
else
{
lean_object* v___x_2556_; lean_object* v___y_2557_; uint8_t v___y_2558_; 
v___x_2556_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3(v_json_2537_, v___x_2556_);
v___y_2557_ = _res.v0;
v___y_2558_ = _res.v1;
}
if (v___y_2558_ == 0)
{
lean_object* v___x_2559_; lean_object* v___x_2560_; uint8_t v_tag_2561_; 
lean_dec(v___y_2551_);
lean_dec(v___y_2545_);
lean_dec(v___y_2539_);
v___x_2559_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__11, &l_Lean_instFromJsonSerialMessage_fromJson___closed__11_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__11);
v___x_2560_ = lean_string_append(v___x_2559_, v___y_2557_);
lean_dec(v___y_2557_);
v_tag_2561_ = 0;
struct lean_results_1 _res = {v___x_2560_, v_tag_2561_};
return _res;
}
else
{
lean_object* v___x_2562_; lean_object* v___y_2563_; uint8_t v___y_2564_; 
v___x_2562_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__4(v_json_2537_, v___x_2562_);
v___y_2563_ = _res.v0;
v___y_2564_ = _res.v1;
}
if (v___y_2564_ == 0)
{
lean_object* v___x_2565_; lean_object* v___x_2566_; uint8_t v_tag_2567_; 
lean_dec(v___y_2557_);
lean_dec(v___y_2551_);
lean_dec(v___y_2545_);
lean_dec(v___y_2539_);
v___x_2565_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__13, &l_Lean_instFromJsonSerialMessage_fromJson___closed__13_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__13);
v___x_2566_ = lean_string_append(v___x_2565_, v___y_2563_);
lean_dec(v___y_2563_);
v_tag_2567_ = 0;
struct lean_results_1 _res = {v___x_2566_, v_tag_2567_};
return _res;
}
else
{
lean_object* v___x_2568_; lean_object* v___y_2569_; uint8_t v___y_2570_; 
v___x_2568_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3(v_json_2537_, v___x_2568_);
v___y_2569_ = _res.v0;
v___y_2570_ = _res.v1;
}
if (v___y_2570_ == 0)
{
lean_object* v___x_2571_; lean_object* v___x_2572_; uint8_t v_tag_2573_; 
lean_dec(v___y_2563_);
lean_dec(v___y_2557_);
lean_dec(v___y_2551_);
lean_dec(v___y_2545_);
lean_dec(v___y_2539_);
v___x_2571_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__15, &l_Lean_instFromJsonSerialMessage_fromJson___closed__15_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__15);
v___x_2572_ = lean_string_append(v___x_2571_, v___y_2569_);
lean_dec(v___y_2569_);
v_tag_2573_ = 0;
struct lean_results_1 _res = {v___x_2572_, v_tag_2573_};
return _res;
}
else
{
lean_object* v___x_2574_; lean_object* v___y_2575_; uint8_t v___y_2576_; 
v___x_2574_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0(v_json_2537_, v___x_2574_);
v___y_2575_ = _res.v0;
v___y_2576_ = _res.v1;
}
if (v___y_2576_ == 0)
{
lean_object* v___x_2577_; lean_object* v___x_2578_; uint8_t v_tag_2579_; 
lean_dec(v___y_2569_);
lean_dec(v___y_2563_);
lean_dec(v___y_2557_);
lean_dec(v___y_2551_);
lean_dec(v___y_2545_);
lean_dec(v___y_2539_);
v___x_2577_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__17, &l_Lean_instFromJsonSerialMessage_fromJson___closed__17_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__17);
v___x_2578_ = lean_string_append(v___x_2577_, v___y_2575_);
lean_dec(v___y_2575_);
v_tag_2579_ = 0;
struct lean_results_1 _res = {v___x_2578_, v_tag_2579_};
return _res;
}
else
{
lean_object* v___x_2580_; lean_object* v___y_2581_; uint8_t v___y_2582_; 
v___x_2580_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0(v_json_2537_, v___x_2580_);
v___y_2581_ = _res.v0;
v___y_2582_ = _res.v1;
}
if (v___y_2582_ == 0)
{
lean_object* v___x_2583_; lean_object* v___x_2584_; uint8_t v_tag_2585_; 
lean_dec(v___y_2575_);
lean_dec(v___y_2569_);
lean_dec(v___y_2563_);
lean_dec(v___y_2557_);
lean_dec(v___y_2551_);
lean_dec(v___y_2545_);
lean_dec(v___y_2539_);
v___x_2583_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__19, &l_Lean_instFromJsonSerialMessage_fromJson___closed__19_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__19);
v___x_2584_ = lean_string_append(v___x_2583_, v___y_2581_);
lean_dec(v___y_2581_);
v_tag_2585_ = 0;
struct lean_results_1 _res = {v___x_2584_, v_tag_2585_};
return _res;
}
else
{
lean_object* v___x_2586_; lean_object* v___y_2587_; uint8_t v___y_2588_; 
v___x_2586_ = ((lean_object*)(l_Lean_instToJsonSerialMessage_toJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__5(v_json_2537_, v___x_2586_);
v___y_2587_ = _res.v0;
v___y_2588_ = _res.v1;
}
if (v___y_2588_ == 0)
{
lean_object* v___x_2589_; lean_object* v___x_2590_; uint8_t v_tag_2591_; 
lean_dec(v___y_2581_);
lean_dec(v___y_2575_);
lean_dec(v___y_2569_);
lean_dec(v___y_2563_);
lean_dec(v___y_2557_);
lean_dec(v___y_2551_);
lean_dec(v___y_2545_);
lean_dec(v___y_2539_);
v___x_2589_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__23, &l_Lean_instFromJsonSerialMessage_fromJson___closed__23_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__23);
v___x_2590_ = lean_string_append(v___x_2589_, v___y_2587_);
lean_dec(v___y_2587_);
v_tag_2591_ = 0;
struct lean_results_1 _res = {v___x_2590_, v_tag_2591_};
return _res;
}
else
{
lean_object* v___x_2592_; uint8_t v___x_2593_; uint8_t v___x_2594_; uint8_t v___x_2595_; lean_object* v___x_2596_; uint8_t v_tag_2597_; 
v___x_2592_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2592_, 0, v___y_2539_);
lean_ctor_set(v___x_2592_, 1, v___y_2545_);
lean_ctor_set(v___x_2592_, 2, v___y_2551_);
lean_ctor_set(v___x_2592_, 3, v___y_2575_);
lean_ctor_set(v___x_2592_, 4, v___y_2581_);
v___x_2593_ = lean_unbox(v___y_2557_);
lean_dec(v___y_2557_);
lean_ctor_set_uint8(v___x_2592_, sizeof(void*)*5, v___x_2593_);
v___x_2594_ = lean_unbox(v___y_2563_);
lean_dec(v___y_2563_);
lean_ctor_set_uint8(v___x_2592_, sizeof(void*)*5 + 1, v___x_2594_);
v___x_2595_ = lean_unbox(v___y_2569_);
lean_dec(v___y_2569_);
lean_ctor_set_uint8(v___x_2592_, sizeof(void*)*5 + 2, v___x_2595_);
v___x_2596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2596_, 0, v___x_2592_);
lean_ctor_set(v___x_2596_, 1, v___y_2587_);
v_tag_2597_ = 1;
struct lean_results_1 _res = {v___x_2596_, v_tag_2597_};
return _res;
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonSerialMessage_fromJson___boxed(lean_object* v_json_2598_){
_start:
{
lean_object* v_res_2599_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonSerialMessage_fromJson(v_json_2598_);
v_res_2599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2599_, 0, _res.v0);
}
lean_dec(v_json_2598_);
return v_res_2599_;
}
}
LEAN_EXPORT lean_object* l_Lean_kindOfErrorName(lean_object* v_errorName_2604_){
_start:
{
lean_object* v___x_2605_; lean_object* v___x_2606_; 
v___x_2605_ = ((lean_object*)(l_Lean_errorNameSuffix___closed__0));
v___x_2606_ = l_Lean_Name_str___override(v_errorName_2604_, v___x_2605_);
return v___x_2606_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_tagWithErrorName(lean_object* v_msg_2607_, lean_object* v_name_2608_){
_start:
{
lean_object* v___x_2609_; lean_object* v___x_2610_; 
v___x_2609_ = l_Lean_kindOfErrorName(v_name_2608_);
v___x_2610_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2610_, 0, v___x_2609_);
lean_ctor_set(v___x_2610_, 1, v_msg_2607_);
return v___x_2610_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix(lean_object* v_a_2612_){
_start:
{
switch(lean_obj_tag(v_a_2612_))
{
case 0:
{
return v_a_2612_;
}
case 1:
{
lean_object* v_pre_2613_; lean_object* v_str_2614_; lean_object* v_p_x27_2615_; uint8_t v___x_2616_; 
v_pre_2613_ = lean_ctor_get(v_a_2612_, 0);
lean_inc(v_pre_2613_);
v_str_2614_ = lean_ctor_get(v_a_2612_, 1);
lean_inc_ref(v_str_2614_);
lean_dec_ref_known(v_a_2612_, 2);
v_p_x27_2615_ = l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix(v_pre_2613_);
v___x_2616_ = l_Lean_Name_isAnonymous(v_p_x27_2615_);
if (v___x_2616_ == 0)
{
lean_object* v___x_2617_; 
v___x_2617_ = l_Lean_Name_str___override(v_p_x27_2615_, v_str_2614_);
return v___x_2617_;
}
else
{
lean_object* v___x_2618_; uint8_t v___x_2619_; 
v___x_2618_ = ((lean_object*)(l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix___closed__0));
v___x_2619_ = lean_string_dec_eq(v_str_2614_, v___x_2618_);
if (v___x_2619_ == 0)
{
lean_object* v___x_2620_; 
v___x_2620_ = l_Lean_Name_str___override(v_p_x27_2615_, v_str_2614_);
return v___x_2620_;
}
else
{
lean_object* v___x_2621_; 
lean_dec(v_p_x27_2615_);
lean_dec_ref(v_str_2614_);
v___x_2621_ = lean_box(0);
return v___x_2621_;
}
}
}
case 2:
{
lean_object* v_pre_2622_; lean_object* v_i_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; 
v_pre_2622_ = lean_ctor_get(v_a_2612_, 0);
lean_inc(v_pre_2622_);
v_i_2623_ = lean_ctor_get(v_a_2612_, 1);
lean_inc(v_i_2623_);
lean_dec_ref_known(v_a_2612_, 2);
v___x_2624_ = l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix(v_pre_2622_);
v___x_2625_ = l_Lean_Name_num___override(v___x_2624_, v_i_2623_);
return v___x_2625_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_stripNestedTags(lean_object* v_x_2626_){
_start:
{
switch(lean_ptr_tag(v_x_2626_))
{
case 4:
{
lean_object* v_a_2627_; lean_object* v_a_2628_; lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2636_; 
v_a_2627_ = lean_ctor_get(v_x_2626_, 0);
v_a_2628_ = lean_ctor_get(v_x_2626_, 1);
v_isSharedCheck_2636_ = !lean_is_exclusive(v_x_2626_);
if (v_isSharedCheck_2636_ == 0)
{
v___x_2630_ = v_x_2626_;
v_isShared_2631_ = v_isSharedCheck_2636_;
goto v_resetjp_2629_;
}
else
{
lean_inc(v_a_2628_);
lean_inc(v_a_2627_);
lean_dec(v_x_2626_);
v___x_2630_ = lean_box(0);
v_isShared_2631_ = v_isSharedCheck_2636_;
goto v_resetjp_2629_;
}
v_resetjp_2629_:
{
lean_object* v___x_2632_; lean_object* v___x_2634_; 
v___x_2632_ = l_Lean_MessageData_stripNestedTags(v_a_2628_);
if (v_isShared_2631_ == 0)
{
lean_ctor_set(v___x_2630_, 1, v___x_2632_);
v___x_2634_ = v___x_2630_;
goto v_reusejp_2633_;
}
else
{
lean_object* v_reuseFailAlloc_2635_; 
v_reuseFailAlloc_2635_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2635_, 0, v_a_2627_);
lean_ctor_set(v_reuseFailAlloc_2635_, 1, v___x_2632_);
v___x_2634_ = v_reuseFailAlloc_2635_;
goto v_reusejp_2633_;
}
v_reusejp_2633_:
{
return v___x_2634_;
}
}
}
case 5:
{
lean_object* v_a_2637_; lean_object* v_a_2638_; lean_object* v___x_2640_; uint8_t v_isShared_2641_; uint8_t v_isSharedCheck_2646_; 
v_a_2637_ = lean_ctor_get(v_x_2626_, 0);
v_a_2638_ = lean_ctor_get(v_x_2626_, 1);
v_isSharedCheck_2646_ = !lean_is_exclusive(v_x_2626_);
if (v_isSharedCheck_2646_ == 0)
{
v___x_2640_ = v_x_2626_;
v_isShared_2641_ = v_isSharedCheck_2646_;
goto v_resetjp_2639_;
}
else
{
lean_inc(v_a_2638_);
lean_inc(v_a_2637_);
lean_dec(v_x_2626_);
v___x_2640_ = lean_box(0);
v_isShared_2641_ = v_isSharedCheck_2646_;
goto v_resetjp_2639_;
}
v_resetjp_2639_:
{
lean_object* v___x_2642_; lean_object* v___x_2644_; 
v___x_2642_ = l_Lean_MessageData_stripNestedTags(v_a_2638_);
if (v_isShared_2641_ == 0)
{
lean_ctor_set(v___x_2640_, 1, v___x_2642_);
v___x_2644_ = v___x_2640_;
goto v_reusejp_2643_;
}
else
{
lean_object* v_reuseFailAlloc_2645_; 
v_reuseFailAlloc_2645_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2645_, 0, v_a_2637_);
lean_ctor_set(v_reuseFailAlloc_2645_, 1, v___x_2642_);
v___x_2644_ = v_reuseFailAlloc_2645_;
goto v_reusejp_2643_;
}
v_reusejp_2643_:
{
return v___x_2644_;
}
}
}
case 9:
{
lean_object* v_a_2647_; lean_object* v_a_2648_; lean_object* v___x_2650_; uint8_t v_isShared_2651_; uint8_t v_isSharedCheck_2656_; 
v_a_2647_ = lean_ctor_get(v_x_2626_, 0);
v_a_2648_ = lean_ctor_get(v_x_2626_, 1);
v_isSharedCheck_2656_ = !lean_is_exclusive(v_x_2626_);
if (v_isSharedCheck_2656_ == 0)
{
v___x_2650_ = v_x_2626_;
v_isShared_2651_ = v_isSharedCheck_2656_;
goto v_resetjp_2649_;
}
else
{
lean_inc(v_a_2648_);
lean_inc(v_a_2647_);
lean_dec(v_x_2626_);
v___x_2650_ = lean_box(0);
v_isShared_2651_ = v_isSharedCheck_2656_;
goto v_resetjp_2649_;
}
v_resetjp_2649_:
{
lean_object* v___x_2652_; lean_object* v___x_2654_; 
v___x_2652_ = l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix(v_a_2647_);
if (v_isShared_2651_ == 0)
{
lean_ctor_set(v___x_2650_, 0, v___x_2652_);
v___x_2654_ = v___x_2650_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v___x_2652_);
lean_ctor_set(v_reuseFailAlloc_2655_, 1, v_a_2648_);
v___x_2654_ = v_reuseFailAlloc_2655_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
return v___x_2654_;
}
}
}
case 12:
{
lean_object* v_a_2657_; lean_object* v_a_2658_; lean_object* v___x_2660_; uint8_t v_isShared_2661_; uint8_t v_isSharedCheck_2666_; 
v_a_2657_ = lean_ctor_get(v_x_2626_, 0);
v_a_2658_ = lean_ctor_get(v_x_2626_, 1);
v_isSharedCheck_2666_ = !lean_is_exclusive(v_x_2626_);
if (v_isSharedCheck_2666_ == 0)
{
v___x_2660_ = v_x_2626_;
v_isShared_2661_ = v_isSharedCheck_2666_;
goto v_resetjp_2659_;
}
else
{
lean_inc(v_a_2658_);
lean_inc(v_a_2657_);
lean_dec(v_x_2626_);
v___x_2660_ = lean_box(0);
v_isShared_2661_ = v_isSharedCheck_2666_;
goto v_resetjp_2659_;
}
v_resetjp_2659_:
{
lean_object* v___x_2662_; lean_object* v___x_2664_; 
v___x_2662_ = l_Lean_MessageData_stripNestedTags(v_a_2658_);
if (v_isShared_2661_ == 0)
{
lean_ctor_set(v___x_2660_, 1, v___x_2662_);
v___x_2664_ = v___x_2660_;
goto v_reusejp_2663_;
}
else
{
lean_object* v_reuseFailAlloc_2665_; 
v_reuseFailAlloc_2665_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2665_, 0, v_a_2657_);
lean_ctor_set(v_reuseFailAlloc_2665_, 1, v___x_2662_);
v___x_2664_ = v_reuseFailAlloc_2665_;
goto v_reusejp_2663_;
}
v_reusejp_2663_:
{
return v___x_2664_;
}
}
}
default: 
{
return v_x_2626_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_errorNameOfKind_x3f(lean_object* v_x_2667_){
_start:
{
if (lean_obj_tag(v_x_2667_) == 1)
{
lean_object* v_pre_2668_; lean_object* v_str_2669_; lean_object* v___x_2670_; uint8_t v___x_2671_; 
v_pre_2668_ = lean_ctor_get(v_x_2667_, 0);
v_str_2669_ = lean_ctor_get(v_x_2667_, 1);
v___x_2670_ = ((lean_object*)(l_Lean_errorNameSuffix___closed__0));
v___x_2671_ = lean_string_dec_eq(v_str_2669_, v___x_2670_);
if (v___x_2671_ == 0)
{
lean_object* v___x_2672_; 
v___x_2672_ = lean_box(0);
return v___x_2672_;
}
else
{
lean_object* v___x_2673_; 
lean_inc(v_pre_2668_);
v___x_2673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2673_, 0, v_pre_2668_);
return v___x_2673_;
}
}
else
{
lean_object* v___x_2674_; 
v___x_2674_ = lean_box(0);
return v___x_2674_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_errorNameOfKind_x3f___boxed(lean_object* v_x_2675_){
_start:
{
lean_object* v_res_2676_; 
v_res_2676_ = l_Lean_errorNameOfKind_x3f(v_x_2675_);
lean_dec(v_x_2675_);
return v_res_2676_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_errorName_x3f(lean_object* v_msg_2677_){
_start:
{
lean_object* v___x_2678_; lean_object* v___x_2679_; 
v___x_2678_ = l_Lean_MessageData_kind(v_msg_2677_);
v___x_2679_ = l_Lean_errorNameOfKind_x3f(v___x_2678_);
lean_dec(v___x_2678_);
return v___x_2679_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_errorName_x3f___boxed(lean_object* v_msg_2680_){
_start:
{
lean_object* v_res_2681_; 
v_res_2681_ = l_Lean_MessageData_errorName_x3f(v_msg_2680_);
lean_dec_ref(v_msg_2680_);
return v_res_2681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_errorName_x3f(lean_object* v_msg_2682_){
_start:
{
lean_object* v_data_2683_; lean_object* v___x_2684_; 
v_data_2683_ = lean_ctor_get(v_msg_2682_, 4);
v___x_2684_ = l_Lean_MessageData_errorName_x3f(v_data_2683_);
return v___x_2684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_errorName_x3f___boxed(lean_object* v_msg_2685_){
_start:
{
lean_object* v_res_2686_; 
v_res_2686_ = l_Lean_Message_errorName_x3f(v_msg_2685_);
lean_dec_ref(v_msg_2685_);
return v_res_2686_;
}
}
LEAN_EXPORT lean_object* l_Lean_SerialMessage_toMessage(lean_object* v_msg_2687_){
_start:
{
lean_object* v_toBaseMessage_2688_; lean_object* v_fileName_2689_; lean_object* v_pos_2690_; lean_object* v_endPos_2691_; uint8_t v_keepFullRange_2692_; uint8_t v_severity_2693_; uint8_t v_isSilent_2694_; lean_object* v_caption_2695_; lean_object* v_data_2696_; lean_object* v___x_2698_; uint8_t v_isShared_2699_; uint8_t v_isSharedCheck_2705_; 
v_toBaseMessage_2688_ = lean_ctor_get(v_msg_2687_, 0);
lean_inc_ref(v_toBaseMessage_2688_);
lean_dec_ref(v_msg_2687_);
v_fileName_2689_ = lean_ctor_get(v_toBaseMessage_2688_, 0);
v_pos_2690_ = lean_ctor_get(v_toBaseMessage_2688_, 1);
v_endPos_2691_ = lean_ctor_get(v_toBaseMessage_2688_, 2);
v_keepFullRange_2692_ = lean_ctor_get_uint8(v_toBaseMessage_2688_, sizeof(void*)*5);
v_severity_2693_ = lean_ctor_get_uint8(v_toBaseMessage_2688_, sizeof(void*)*5 + 1);
v_isSilent_2694_ = lean_ctor_get_uint8(v_toBaseMessage_2688_, sizeof(void*)*5 + 2);
v_caption_2695_ = lean_ctor_get(v_toBaseMessage_2688_, 3);
v_data_2696_ = lean_ctor_get(v_toBaseMessage_2688_, 4);
v_isSharedCheck_2705_ = !lean_is_exclusive(v_toBaseMessage_2688_);
if (v_isSharedCheck_2705_ == 0)
{
v___x_2698_ = v_toBaseMessage_2688_;
v_isShared_2699_ = v_isSharedCheck_2705_;
goto v_resetjp_2697_;
}
else
{
lean_inc(v_data_2696_);
lean_inc(v_caption_2695_);
lean_inc(v_endPos_2691_);
lean_inc(v_pos_2690_);
lean_inc(v_fileName_2689_);
lean_dec(v_toBaseMessage_2688_);
v___x_2698_ = lean_box(0);
v_isShared_2699_ = v_isSharedCheck_2705_;
goto v_resetjp_2697_;
}
v_resetjp_2697_:
{
lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2703_; 
v___x_2700_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2700_, 0, v_data_2696_);
v___x_2701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2701_, 0, v___x_2700_);
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 4, v___x_2701_);
v___x_2703_ = v___x_2698_;
goto v_reusejp_2702_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v_fileName_2689_);
lean_ctor_set(v_reuseFailAlloc_2704_, 1, v_pos_2690_);
lean_ctor_set(v_reuseFailAlloc_2704_, 2, v_endPos_2691_);
lean_ctor_set(v_reuseFailAlloc_2704_, 3, v_caption_2695_);
lean_ctor_set(v_reuseFailAlloc_2704_, 4, v___x_2701_);
lean_ctor_set_uint8(v_reuseFailAlloc_2704_, sizeof(void*)*5, v_keepFullRange_2692_);
lean_ctor_set_uint8(v_reuseFailAlloc_2704_, sizeof(void*)*5 + 1, v_severity_2693_);
lean_ctor_set_uint8(v_reuseFailAlloc_2704_, sizeof(void*)*5 + 2, v_isSilent_2694_);
v___x_2703_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2702_;
}
v_reusejp_2702_:
{
return v___x_2703_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SerialMessage_toString(lean_object* v_msg_2711_, uint8_t v_includeEndPos_2712_){
_start:
{
lean_object* v___y_2714_; lean_object* v___y_2718_; uint32_t v___y_2719_; lean_object* v___y_2723_; lean_object* v_str_2726_; lean_object* v_toBaseMessage_2735_; lean_object* v_kind_2736_; lean_object* v_fileName_2737_; lean_object* v_pos_2738_; lean_object* v_endPos_2739_; uint8_t v_severity_2740_; lean_object* v_caption_2741_; lean_object* v_data_2742_; lean_object* v___y_2744_; lean_object* v_str_2745_; lean_object* v___y_2753_; 
v_toBaseMessage_2735_ = lean_ctor_get(v_msg_2711_, 0);
lean_inc_ref(v_toBaseMessage_2735_);
v_kind_2736_ = lean_ctor_get(v_msg_2711_, 1);
lean_inc(v_kind_2736_);
lean_dec_ref(v_msg_2711_);
v_fileName_2737_ = lean_ctor_get(v_toBaseMessage_2735_, 0);
lean_inc_ref(v_fileName_2737_);
v_pos_2738_ = lean_ctor_get(v_toBaseMessage_2735_, 1);
lean_inc_ref(v_pos_2738_);
v_endPos_2739_ = lean_ctor_get(v_toBaseMessage_2735_, 2);
lean_inc(v_endPos_2739_);
v_severity_2740_ = lean_ctor_get_uint8(v_toBaseMessage_2735_, sizeof(void*)*5 + 1);
v_caption_2741_ = lean_ctor_get(v_toBaseMessage_2735_, 3);
lean_inc_ref(v_caption_2741_);
v_data_2742_ = lean_ctor_get(v_toBaseMessage_2735_, 4);
lean_inc(v_data_2742_);
lean_dec_ref(v_toBaseMessage_2735_);
if (v_includeEndPos_2712_ == 0)
{
lean_object* v___x_2759_; 
lean_dec(v_endPos_2739_);
v___x_2759_ = lean_box(0);
v___y_2753_ = v___x_2759_;
goto v___jp_2752_;
}
else
{
v___y_2753_ = v_endPos_2739_;
goto v___jp_2752_;
}
v___jp_2713_:
{
lean_object* v___x_2715_; lean_object* v_str_2716_; 
v___x_2715_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__0));
v_str_2716_ = lean_string_append(v___y_2714_, v___x_2715_);
return v_str_2716_;
}
v___jp_2717_:
{
uint32_t v___x_2720_; uint8_t v___x_2721_; 
v___x_2720_ = 10;
v___x_2721_ = lean_uint32_dec_eq(v___y_2719_, v___x_2720_);
if (v___x_2721_ == 0)
{
v___y_2714_ = v___y_2718_;
goto v___jp_2713_;
}
else
{
return v___y_2718_;
}
}
v___jp_2722_:
{
uint32_t v___x_2724_; 
v___x_2724_ = 65;
v___y_2718_ = v___y_2723_;
v___y_2719_ = v___x_2724_;
goto v___jp_2717_;
}
v___jp_2725_:
{
lean_object* v___x_2727_; lean_object* v___x_2728_; uint8_t v___x_2729_; 
v___x_2727_ = lean_string_utf8_byte_size(v_str_2726_);
v___x_2728_ = lean_unsigned_to_nat(0u);
v___x_2729_ = lean_nat_dec_eq(v___x_2727_, v___x_2728_);
if (v___x_2729_ == 0)
{
lean_object* v___x_2730_; lean_object* v___x_2731_; 
lean_inc_ref(v_str_2726_);
v___x_2730_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2730_, 0, v_str_2726_);
lean_ctor_set(v___x_2730_, 1, v___x_2728_);
lean_ctor_set(v___x_2730_, 2, v___x_2727_);
v___x_2731_ = l_String_Slice_Pos_prev_x3f(v___x_2730_, v___x_2727_);
lean_dec_ref_known(v___x_2730_, 3);
if (!lean_is_scalar(v___x_2731_))
{
lean_object* v_val_2732_; uint8_t v_decide_2733_; 
v_val_2732_ = lean_ctor_get(v___x_2731_, 0);
lean_inc(v_val_2732_);
lean_dec_ref_known(v___x_2731_, 1);
v_decide_2733_ = lean_nat_dec_eq(v_val_2732_, v___x_2727_);
if (v_decide_2733_ == 0)
{
uint32_t v___x_2734_; 
v___x_2734_ = lean_string_utf8_get_fast(v_str_2726_, v_val_2732_);
lean_dec(v_val_2732_);
v___y_2718_ = v_str_2726_;
v___y_2719_ = v___x_2734_;
goto v___jp_2717_;
}
else
{
lean_dec(v_val_2732_);
v___y_2723_ = v_str_2726_;
goto v___jp_2722_;
}
}
else
{
v___y_2723_ = v_str_2726_;
goto v___jp_2722_;
}
}
else
{
v___y_2714_ = v_str_2726_;
goto v___jp_2713_;
}
}
v___jp_2743_:
{
switch(v_severity_2740_)
{
case 0:
{
lean_dec(v___y_2744_);
lean_dec_ref(v_pos_2738_);
lean_dec_ref(v_fileName_2737_);
lean_dec(v_kind_2736_);
v_str_2726_ = v_str_2745_;
goto v___jp_2725_;
}
case 1:
{
lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v_str_2748_; 
v___x_2746_ = ((lean_object*)(l_Lean_SerialMessage_toString___closed__0));
v___x_2747_ = l_Lean_errorNameOfKind_x3f(v_kind_2736_);
lean_dec(v_kind_2736_);
v_str_2748_ = l_Lean_mkErrorStringWithPos(v_fileName_2737_, v_pos_2738_, v_str_2745_, v___y_2744_, v___x_2746_, v___x_2747_);
lean_dec(v___y_2744_);
lean_dec_ref(v_str_2745_);
lean_dec_ref(v_pos_2738_);
v_str_2726_ = v_str_2748_;
goto v___jp_2725_;
}
case 2:
{
lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v_str_2751_; 
v___x_2749_ = ((lean_object*)(l_Lean_SerialMessage_toString___closed__1));
v___x_2750_ = l_Lean_errorNameOfKind_x3f(v_kind_2736_);
lean_dec(v_kind_2736_);
v_str_2751_ = l_Lean_mkErrorStringWithPos(v_fileName_2737_, v_pos_2738_, v_str_2745_, v___y_2744_, v___x_2749_, v___x_2750_);
lean_dec(v___y_2744_);
lean_dec_ref(v_str_2745_);
lean_dec_ref(v_pos_2738_);
v_str_2726_ = v_str_2751_;
goto v___jp_2725_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_2752_:
{
lean_object* v___x_2754_; uint8_t v___x_2755_; 
v___x_2754_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__2));
v___x_2755_ = lean_string_dec_eq(v_caption_2741_, v___x_2754_);
if (v___x_2755_ == 0)
{
lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v_str_2758_; 
v___x_2756_ = ((lean_object*)(l_Lean_SerialMessage_toString___closed__2));
v___x_2757_ = lean_string_append(v_caption_2741_, v___x_2756_);
v_str_2758_ = lean_string_append(v___x_2757_, v_data_2742_);
lean_dec(v_data_2742_);
v___y_2744_ = v___y_2753_;
v_str_2745_ = v_str_2758_;
goto v___jp_2743_;
}
else
{
lean_dec_ref(v_caption_2741_);
v___y_2744_ = v___y_2753_;
v_str_2745_ = v_data_2742_;
goto v___jp_2743_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SerialMessage_toString___boxed(lean_object* v_msg_2760_, lean_object* v_includeEndPos_2761_){
_start:
{
uint8_t v_includeEndPos_boxed_2762_; lean_object* v_res_2763_; 
v_includeEndPos_boxed_2762_ = lean_unbox(v_includeEndPos_2761_);
v_res_2763_ = l_Lean_SerialMessage_toString(v_msg_2760_, v_includeEndPos_boxed_2762_);
return v_res_2763_;
}
}
LEAN_EXPORT lean_object* l_Lean_SerialMessage_instToString___lam__0(lean_object* v_msg_2764_){
_start:
{
uint8_t v___x_2765_; lean_object* v___x_2766_; 
v___x_2765_ = 0;
v___x_2766_ = l_Lean_SerialMessage_toString(v_msg_2764_, v___x_2765_);
return v___x_2766_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_kind(lean_object* v_msg_2769_){
_start:
{
lean_object* v_data_2770_; lean_object* v___x_2771_; 
v_data_2770_ = lean_ctor_get(v_msg_2769_, 4);
v___x_2771_ = l_Lean_MessageData_kind(v_data_2770_);
return v___x_2771_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_kind___boxed(lean_object* v_msg_2772_){
_start:
{
lean_object* v_res_2773_; 
v_res_2773_ = l_Lean_Message_kind(v_msg_2772_);
lean_dec_ref(v_msg_2772_);
return v_res_2773_;
}
}
LEAN_EXPORT uint8_t l_Lean_Message_isTrace(lean_object* v_msg_2774_){
_start:
{
lean_object* v_data_2775_; uint8_t v___x_2776_; 
v_data_2775_ = lean_ctor_get(v_msg_2774_, 4);
v___x_2776_ = l_Lean_MessageData_isTrace(v_data_2775_);
return v___x_2776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_isTrace___boxed(lean_object* v_msg_2777_){
_start:
{
uint8_t v_res_2778_; lean_object* v_r_2779_; 
v_res_2778_ = l_Lean_Message_isTrace(v_msg_2777_);
lean_dec_ref(v_msg_2777_);
v_r_2779_ = lean_box(v_res_2778_);
return v_r_2779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_serialize(lean_object* v_msg_2780_){
_start:
{
lean_object* v_fileName_2782_; lean_object* v_pos_2783_; lean_object* v_endPos_2784_; uint8_t v_keepFullRange_2785_; uint8_t v_severity_2786_; uint8_t v_isSilent_2787_; lean_object* v_caption_2788_; lean_object* v_data_2789_; lean_object* v___x_2791_; uint8_t v_isShared_2792_; uint8_t v_isSharedCheck_2799_; 
v_fileName_2782_ = lean_ctor_get(v_msg_2780_, 0);
v_pos_2783_ = lean_ctor_get(v_msg_2780_, 1);
v_endPos_2784_ = lean_ctor_get(v_msg_2780_, 2);
v_keepFullRange_2785_ = lean_ctor_get_uint8(v_msg_2780_, sizeof(void*)*5);
v_severity_2786_ = lean_ctor_get_uint8(v_msg_2780_, sizeof(void*)*5 + 1);
v_isSilent_2787_ = lean_ctor_get_uint8(v_msg_2780_, sizeof(void*)*5 + 2);
v_caption_2788_ = lean_ctor_get(v_msg_2780_, 3);
v_data_2789_ = lean_ctor_get(v_msg_2780_, 4);
v_isSharedCheck_2799_ = !lean_is_exclusive(v_msg_2780_);
if (v_isSharedCheck_2799_ == 0)
{
v___x_2791_ = v_msg_2780_;
v_isShared_2792_ = v_isSharedCheck_2799_;
goto v_resetjp_2790_;
}
else
{
lean_inc(v_data_2789_);
lean_inc(v_caption_2788_);
lean_inc(v_endPos_2784_);
lean_inc(v_pos_2783_);
lean_inc(v_fileName_2782_);
lean_dec(v_msg_2780_);
v___x_2791_ = lean_box(0);
v_isShared_2792_ = v_isSharedCheck_2799_;
goto v_resetjp_2790_;
}
v_resetjp_2790_:
{
lean_object* v___x_2793_; lean_object* v___x_2795_; 
lean_inc(v_data_2789_);
v___x_2793_ = l_Lean_MessageData_toString(v_data_2789_);
if (v_isShared_2792_ == 0)
{
lean_ctor_set(v___x_2791_, 4, v___x_2793_);
v___x_2795_ = v___x_2791_;
goto v_reusejp_2794_;
}
else
{
lean_object* v_reuseFailAlloc_2798_; 
v_reuseFailAlloc_2798_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_2798_, 0, v_fileName_2782_);
lean_ctor_set(v_reuseFailAlloc_2798_, 1, v_pos_2783_);
lean_ctor_set(v_reuseFailAlloc_2798_, 2, v_endPos_2784_);
lean_ctor_set(v_reuseFailAlloc_2798_, 3, v_caption_2788_);
lean_ctor_set(v_reuseFailAlloc_2798_, 4, v___x_2793_);
lean_ctor_set_uint8(v_reuseFailAlloc_2798_, sizeof(void*)*5, v_keepFullRange_2785_);
lean_ctor_set_uint8(v_reuseFailAlloc_2798_, sizeof(void*)*5 + 1, v_severity_2786_);
lean_ctor_set_uint8(v_reuseFailAlloc_2798_, sizeof(void*)*5 + 2, v_isSilent_2787_);
v___x_2795_ = v_reuseFailAlloc_2798_;
goto v_reusejp_2794_;
}
v_reusejp_2794_:
{
lean_object* v___x_2796_; lean_object* v___x_2797_; 
v___x_2796_ = l_Lean_MessageData_kind(v_data_2789_);
lean_dec(v_data_2789_);
v___x_2797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2797_, 0, v___x_2795_);
lean_ctor_set(v___x_2797_, 1, v___x_2796_);
return v___x_2797_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Message_serialize___boxed(lean_object* v_msg_2800_, lean_object* v_a_2801_){
_start:
{
lean_object* v_res_2802_; 
v_res_2802_ = l_Lean_Message_serialize(v_msg_2800_);
return v_res_2802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_toString(lean_object* v_msg_2803_, uint8_t v_includeEndPos_2804_){
_start:
{
lean_object* v_fileName_2806_; lean_object* v_pos_2807_; lean_object* v_endPos_2808_; uint8_t v_severity_2809_; lean_object* v_caption_2810_; lean_object* v_data_2811_; lean_object* v___x_2812_; lean_object* v___y_2814_; lean_object* v___y_2818_; uint32_t v___y_2819_; lean_object* v___y_2823_; lean_object* v_str_2826_; lean_object* v___x_2835_; lean_object* v___y_2837_; lean_object* v_str_2838_; lean_object* v___y_2846_; 
v_fileName_2806_ = lean_ctor_get(v_msg_2803_, 0);
lean_inc_ref(v_fileName_2806_);
v_pos_2807_ = lean_ctor_get(v_msg_2803_, 1);
lean_inc_ref(v_pos_2807_);
v_endPos_2808_ = lean_ctor_get(v_msg_2803_, 2);
lean_inc(v_endPos_2808_);
v_severity_2809_ = lean_ctor_get_uint8(v_msg_2803_, sizeof(void*)*5 + 1);
v_caption_2810_ = lean_ctor_get(v_msg_2803_, 3);
lean_inc_ref(v_caption_2810_);
v_data_2811_ = lean_ctor_get(v_msg_2803_, 4);
lean_inc_n(v_data_2811_, 2);
lean_dec_ref(v_msg_2803_);
v___x_2812_ = l_Lean_MessageData_toString(v_data_2811_);
v___x_2835_ = l_Lean_MessageData_kind(v_data_2811_);
lean_dec(v_data_2811_);
if (v_includeEndPos_2804_ == 0)
{
lean_object* v___x_2852_; 
lean_dec(v_endPos_2808_);
v___x_2852_ = lean_box(0);
v___y_2846_ = v___x_2852_;
goto v___jp_2845_;
}
else
{
v___y_2846_ = v_endPos_2808_;
goto v___jp_2845_;
}
v___jp_2813_:
{
lean_object* v___x_2815_; lean_object* v_str_2816_; 
v___x_2815_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__0));
v_str_2816_ = lean_string_append(v___y_2814_, v___x_2815_);
return v_str_2816_;
}
v___jp_2817_:
{
uint32_t v___x_2820_; uint8_t v___x_2821_; 
v___x_2820_ = 10;
v___x_2821_ = lean_uint32_dec_eq(v___y_2819_, v___x_2820_);
if (v___x_2821_ == 0)
{
v___y_2814_ = v___y_2818_;
goto v___jp_2813_;
}
else
{
return v___y_2818_;
}
}
v___jp_2822_:
{
uint32_t v___x_2824_; 
v___x_2824_ = 65;
v___y_2818_ = v___y_2823_;
v___y_2819_ = v___x_2824_;
goto v___jp_2817_;
}
v___jp_2825_:
{
lean_object* v___x_2827_; lean_object* v___x_2828_; uint8_t v___x_2829_; 
v___x_2827_ = lean_string_utf8_byte_size(v_str_2826_);
v___x_2828_ = lean_unsigned_to_nat(0u);
v___x_2829_ = lean_nat_dec_eq(v___x_2827_, v___x_2828_);
if (v___x_2829_ == 0)
{
lean_object* v___x_2830_; lean_object* v___x_2831_; 
lean_inc_ref(v_str_2826_);
v___x_2830_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2830_, 0, v_str_2826_);
lean_ctor_set(v___x_2830_, 1, v___x_2828_);
lean_ctor_set(v___x_2830_, 2, v___x_2827_);
v___x_2831_ = l_String_Slice_Pos_prev_x3f(v___x_2830_, v___x_2827_);
lean_dec_ref_known(v___x_2830_, 3);
if (!lean_is_scalar(v___x_2831_))
{
lean_object* v_val_2832_; uint8_t v_decide_2833_; 
v_val_2832_ = lean_ctor_get(v___x_2831_, 0);
lean_inc(v_val_2832_);
lean_dec_ref_known(v___x_2831_, 1);
v_decide_2833_ = lean_nat_dec_eq(v_val_2832_, v___x_2827_);
if (v_decide_2833_ == 0)
{
uint32_t v___x_2834_; 
v___x_2834_ = lean_string_utf8_get_fast(v_str_2826_, v_val_2832_);
lean_dec(v_val_2832_);
v___y_2818_ = v_str_2826_;
v___y_2819_ = v___x_2834_;
goto v___jp_2817_;
}
else
{
lean_dec(v_val_2832_);
v___y_2823_ = v_str_2826_;
goto v___jp_2822_;
}
}
else
{
v___y_2823_ = v_str_2826_;
goto v___jp_2822_;
}
}
else
{
v___y_2814_ = v_str_2826_;
goto v___jp_2813_;
}
}
v___jp_2836_:
{
switch(v_severity_2809_)
{
case 0:
{
lean_dec(v___y_2837_);
lean_dec(v___x_2835_);
lean_dec_ref(v_pos_2807_);
lean_dec_ref(v_fileName_2806_);
v_str_2826_ = v_str_2838_;
goto v___jp_2825_;
}
case 1:
{
lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v_str_2841_; 
v___x_2839_ = ((lean_object*)(l_Lean_SerialMessage_toString___closed__0));
v___x_2840_ = l_Lean_errorNameOfKind_x3f(v___x_2835_);
lean_dec(v___x_2835_);
v_str_2841_ = l_Lean_mkErrorStringWithPos(v_fileName_2806_, v_pos_2807_, v_str_2838_, v___y_2837_, v___x_2839_, v___x_2840_);
lean_dec(v___y_2837_);
lean_dec_ref(v_str_2838_);
lean_dec_ref(v_pos_2807_);
v_str_2826_ = v_str_2841_;
goto v___jp_2825_;
}
case 2:
{
lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v_str_2844_; 
v___x_2842_ = ((lean_object*)(l_Lean_SerialMessage_toString___closed__1));
v___x_2843_ = l_Lean_errorNameOfKind_x3f(v___x_2835_);
lean_dec(v___x_2835_);
v_str_2844_ = l_Lean_mkErrorStringWithPos(v_fileName_2806_, v_pos_2807_, v_str_2838_, v___y_2837_, v___x_2842_, v___x_2843_);
lean_dec(v___y_2837_);
lean_dec_ref(v_str_2838_);
lean_dec_ref(v_pos_2807_);
v_str_2826_ = v_str_2844_;
goto v___jp_2825_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_2845_:
{
lean_object* v___x_2847_; uint8_t v___x_2848_; 
v___x_2847_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__2));
v___x_2848_ = lean_string_dec_eq(v_caption_2810_, v___x_2847_);
if (v___x_2848_ == 0)
{
lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v_str_2851_; 
v___x_2849_ = ((lean_object*)(l_Lean_SerialMessage_toString___closed__2));
v___x_2850_ = lean_string_append(v_caption_2810_, v___x_2849_);
v_str_2851_ = lean_string_append(v___x_2850_, v___x_2812_);
lean_dec_ref(v___x_2812_);
v___y_2837_ = v___y_2846_;
v_str_2838_ = v_str_2851_;
goto v___jp_2836_;
}
else
{
lean_dec_ref(v_caption_2810_);
v___y_2837_ = v___y_2846_;
v_str_2838_ = v___x_2812_;
goto v___jp_2836_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Message_toString___boxed(lean_object* v_msg_2853_, lean_object* v_includeEndPos_2854_, lean_object* v_a_2855_){
_start:
{
uint8_t v_includeEndPos_boxed_2856_; lean_object* v_res_2857_; 
v_includeEndPos_boxed_2856_ = lean_unbox(v_includeEndPos_2854_);
v_res_2857_ = l_Lean_Message_toString(v_msg_2853_, v_includeEndPos_boxed_2856_);
return v_res_2857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_toJson(lean_object* v_msg_2858_){
_start:
{
lean_object* v_fileName_2860_; lean_object* v_pos_2861_; lean_object* v_endPos_2862_; uint8_t v_keepFullRange_2863_; uint8_t v_severity_2864_; uint8_t v_isSilent_2865_; lean_object* v_caption_2866_; lean_object* v_data_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; uint8_t v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; 
v_fileName_2860_ = lean_ctor_get(v_msg_2858_, 0);
lean_inc_ref(v_fileName_2860_);
v_pos_2861_ = lean_ctor_get(v_msg_2858_, 1);
lean_inc_ref(v_pos_2861_);
v_endPos_2862_ = lean_ctor_get(v_msg_2858_, 2);
lean_inc(v_endPos_2862_);
v_keepFullRange_2863_ = lean_ctor_get_uint8(v_msg_2858_, sizeof(void*)*5);
v_severity_2864_ = lean_ctor_get_uint8(v_msg_2858_, sizeof(void*)*5 + 1);
v_isSilent_2865_ = lean_ctor_get_uint8(v_msg_2858_, sizeof(void*)*5 + 2);
v_caption_2866_ = lean_ctor_get(v_msg_2858_, 3);
lean_inc_ref(v_caption_2866_);
v_data_2867_ = lean_ctor_get(v_msg_2858_, 4);
lean_inc_n(v_data_2867_, 2);
lean_dec_ref(v_msg_2858_);
v___x_2868_ = l_Lean_MessageData_toString(v_data_2867_);
v___x_2869_ = l_Lean_MessageData_kind(v_data_2867_);
lean_dec(v_data_2867_);
v___x_2870_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1));
v___x_2871_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2871_, 0, v_fileName_2860_);
v___x_2872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2872_, 0, v___x_2870_);
lean_ctor_set(v___x_2872_, 1, v___x_2871_);
v___x_2873_ = lean_box(0);
v___x_2874_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2874_, 0, v___x_2872_);
lean_ctor_set(v___x_2874_, 1, v___x_2873_);
v___x_2875_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2));
v___x_2876_ = l_Lean_instToJsonPosition_toJson(v_pos_2861_);
v___x_2877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2877_, 0, v___x_2875_);
lean_ctor_set(v___x_2877_, 1, v___x_2876_);
v___x_2878_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2878_, 0, v___x_2877_);
lean_ctor_set(v___x_2878_, 1, v___x_2873_);
v___x_2879_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3));
v___x_2880_ = l_Lean_Option_toJson___at___00Lean_instToJsonSerialMessage_toJson_spec__0(v_endPos_2862_);
v___x_2881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2881_, 0, v___x_2879_);
lean_ctor_set(v___x_2881_, 1, v___x_2880_);
v___x_2882_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2882_, 0, v___x_2881_);
lean_ctor_set(v___x_2882_, 1, v___x_2873_);
v___x_2883_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4));
v___x_2884_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2884_, 0, v_keepFullRange_2863_);
v___x_2885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2885_, 0, v___x_2883_);
lean_ctor_set(v___x_2885_, 1, v___x_2884_);
v___x_2886_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2886_, 0, v___x_2885_);
lean_ctor_set(v___x_2886_, 1, v___x_2873_);
v___x_2887_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5));
v___x_2888_ = l_Lean_instToJsonMessageSeverity_toJson(v_severity_2864_);
v___x_2889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2889_, 0, v___x_2887_);
lean_ctor_set(v___x_2889_, 1, v___x_2888_);
v___x_2890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2890_, 0, v___x_2889_);
lean_ctor_set(v___x_2890_, 1, v___x_2873_);
v___x_2891_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6));
v___x_2892_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2892_, 0, v_isSilent_2865_);
v___x_2893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2893_, 0, v___x_2891_);
lean_ctor_set(v___x_2893_, 1, v___x_2892_);
v___x_2894_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2894_, 0, v___x_2893_);
lean_ctor_set(v___x_2894_, 1, v___x_2873_);
v___x_2895_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7));
v___x_2896_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2896_, 0, v_caption_2866_);
v___x_2897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2897_, 0, v___x_2895_);
lean_ctor_set(v___x_2897_, 1, v___x_2896_);
v___x_2898_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2898_, 0, v___x_2897_);
lean_ctor_set(v___x_2898_, 1, v___x_2873_);
v___x_2899_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8));
v___x_2900_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2900_, 0, v___x_2868_);
v___x_2901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2901_, 0, v___x_2899_);
lean_ctor_set(v___x_2901_, 1, v___x_2900_);
v___x_2902_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2902_, 0, v___x_2901_);
lean_ctor_set(v___x_2902_, 1, v___x_2873_);
v___x_2903_ = ((lean_object*)(l_Lean_instToJsonSerialMessage_toJson___closed__0));
v___x_2904_ = 1;
v___x_2905_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2869_, v___x_2904_);
v___x_2906_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2906_, 0, v___x_2905_);
v___x_2907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2907_, 0, v___x_2903_);
lean_ctor_set(v___x_2907_, 1, v___x_2906_);
v___x_2908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2908_, 0, v___x_2907_);
lean_ctor_set(v___x_2908_, 1, v___x_2873_);
v___x_2909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2909_, 0, v___x_2908_);
lean_ctor_set(v___x_2909_, 1, v___x_2873_);
v___x_2910_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2910_, 0, v___x_2902_);
lean_ctor_set(v___x_2910_, 1, v___x_2909_);
v___x_2911_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2911_, 0, v___x_2898_);
lean_ctor_set(v___x_2911_, 1, v___x_2910_);
v___x_2912_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2912_, 0, v___x_2894_);
lean_ctor_set(v___x_2912_, 1, v___x_2911_);
v___x_2913_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2913_, 0, v___x_2890_);
lean_ctor_set(v___x_2913_, 1, v___x_2912_);
v___x_2914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2914_, 0, v___x_2886_);
lean_ctor_set(v___x_2914_, 1, v___x_2913_);
v___x_2915_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2915_, 0, v___x_2882_);
lean_ctor_set(v___x_2915_, 1, v___x_2914_);
v___x_2916_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2916_, 0, v___x_2878_);
lean_ctor_set(v___x_2916_, 1, v___x_2915_);
v___x_2917_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2917_, 0, v___x_2874_);
lean_ctor_set(v___x_2917_, 1, v___x_2916_);
v___x_2918_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__10));
v___x_2919_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonSerialMessage_toJson_spec__1(v___x_2917_, v___x_2918_);
v___x_2920_ = l_Lean_Json_mkObj(v___x_2919_);
lean_dec(v___x_2919_);
return v___x_2920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_toJson___boxed(lean_object* v_msg_2921_, lean_object* v_a_2922_){
_start:
{
lean_object* v_res_2923_; 
v_res_2923_ = l_Lean_Message_toJson(v_msg_2921_);
return v_res_2923_;
}
}
static lean_object* _init_l_Lean_instInhabitedMessageLog_default___closed__0(void){
_start:
{
lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; 
v___x_2924_ = lean_unsigned_to_nat(32u);
v___x_2925_ = lean_mk_empty_array_with_capacity(v___x_2924_);
v___x_2926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2926_, 0, v___x_2925_);
return v___x_2926_;
}
}
static lean_object* _init_l_Lean_instInhabitedMessageLog_default___closed__1(void){
_start:
{
size_t v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; 
v___x_2927_ = ((size_t)5ULL);
v___x_2928_ = lean_unsigned_to_nat(0u);
v___x_2929_ = lean_unsigned_to_nat(32u);
v___x_2930_ = lean_mk_empty_array_with_capacity(v___x_2929_);
v___x_2931_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__0, &l_Lean_instInhabitedMessageLog_default___closed__0_once, _init_l_Lean_instInhabitedMessageLog_default___closed__0);
v___x_2932_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2932_, 0, v___x_2931_);
lean_ctor_set(v___x_2932_, 1, v___x_2930_);
lean_ctor_set(v___x_2932_, 2, v___x_2928_);
lean_ctor_set(v___x_2932_, 3, v___x_2928_);
lean_ctor_set_usize(v___x_2932_, 4, v___x_2927_);
return v___x_2932_;
}
}
static lean_object* _init_l_Lean_instInhabitedMessageLog_default___closed__2(void){
_start:
{
lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; 
v___x_2933_ = l_Lean_NameSet_empty;
v___x_2934_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__1, &l_Lean_instInhabitedMessageLog_default___closed__1_once, _init_l_Lean_instInhabitedMessageLog_default___closed__1);
v___x_2935_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2935_, 0, v___x_2934_);
lean_ctor_set(v___x_2935_, 1, v___x_2934_);
lean_ctor_set(v___x_2935_, 2, v___x_2933_);
return v___x_2935_;
}
}
static lean_object* _init_l_Lean_instInhabitedMessageLog_default(void){
_start:
{
lean_object* v___x_2936_; 
v___x_2936_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__2, &l_Lean_instInhabitedMessageLog_default___closed__2_once, _init_l_Lean_instInhabitedMessageLog_default___closed__2);
return v___x_2936_;
}
}
static lean_object* _init_l_Lean_instInhabitedMessageLog(void){
_start:
{
lean_object* v___x_2937_; 
v___x_2937_ = l_Lean_instInhabitedMessageLog_default;
return v___x_2937_;
}
}
static lean_object* _init_l_Lean_MessageLog_empty(void){
_start:
{
lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; 
v___x_2938_ = lean_unsigned_to_nat(32u);
v___x_2939_ = lean_mk_empty_array_with_capacity(v___x_2938_);
lean_dec_ref(v___x_2939_);
v___x_2940_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__2, &l_Lean_instInhabitedMessageLog_default___closed__2_once, _init_l_Lean_instInhabitedMessageLog_default___closed__2);
return v___x_2940_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_msgs(lean_object* v_self_2941_){
_start:
{
lean_object* v_unreported_2942_; 
v_unreported_2942_ = lean_ctor_get(v_self_2941_, 1);
lean_inc_ref(v_unreported_2942_);
return v_unreported_2942_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_msgs___boxed(lean_object* v_self_2943_){
_start:
{
lean_object* v_res_2944_; 
v_res_2944_ = l_Lean_MessageLog_msgs(v_self_2943_);
lean_dec_ref(v_self_2943_);
return v_res_2944_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_reportedPlusUnreported(lean_object* v_x_2945_){
_start:
{
lean_object* v_reported_2946_; lean_object* v_unreported_2947_; lean_object* v___x_2948_; 
v_reported_2946_ = lean_ctor_get(v_x_2945_, 0);
lean_inc_ref(v_reported_2946_);
v_unreported_2947_ = lean_ctor_get(v_x_2945_, 1);
lean_inc_ref(v_unreported_2947_);
lean_dec_ref(v_x_2945_);
v___x_2948_ = l_Lean_PersistentArray_append___redArg(v_reported_2946_, v_unreported_2947_);
lean_dec_ref(v_unreported_2947_);
return v___x_2948_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageLog_hasUnreported(lean_object* v_log_2949_){
_start:
{
lean_object* v_unreported_2950_; uint8_t v___x_2951_; 
v_unreported_2950_ = lean_ctor_get(v_log_2949_, 1);
v___x_2951_ = l_Lean_PersistentArray_isEmpty___redArg(v_unreported_2950_);
if (v___x_2951_ == 0)
{
uint8_t v___x_2952_; 
v___x_2952_ = 1;
return v___x_2952_;
}
else
{
uint8_t v___x_2953_; 
v___x_2953_ = 0;
return v___x_2953_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_hasUnreported___boxed(lean_object* v_log_2954_){
_start:
{
uint8_t v_res_2955_; lean_object* v_r_2956_; 
v_res_2955_ = l_Lean_MessageLog_hasUnreported(v_log_2954_);
lean_dec_ref(v_log_2954_);
v_r_2956_ = lean_box(v_res_2955_);
return v_r_2956_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_add(lean_object* v_msg_2957_, lean_object* v_log_2958_){
_start:
{
lean_object* v_reported_2959_; lean_object* v_unreported_2960_; lean_object* v_loggedKinds_2961_; lean_object* v___x_2963_; uint8_t v_isShared_2964_; uint8_t v_isSharedCheck_2969_; 
v_reported_2959_ = lean_ctor_get(v_log_2958_, 0);
v_unreported_2960_ = lean_ctor_get(v_log_2958_, 1);
v_loggedKinds_2961_ = lean_ctor_get(v_log_2958_, 2);
v_isSharedCheck_2969_ = !lean_is_exclusive(v_log_2958_);
if (v_isSharedCheck_2969_ == 0)
{
v___x_2963_ = v_log_2958_;
v_isShared_2964_ = v_isSharedCheck_2969_;
goto v_resetjp_2962_;
}
else
{
lean_inc(v_loggedKinds_2961_);
lean_inc(v_unreported_2960_);
lean_inc(v_reported_2959_);
lean_dec(v_log_2958_);
v___x_2963_ = lean_box(0);
v_isShared_2964_ = v_isSharedCheck_2969_;
goto v_resetjp_2962_;
}
v_resetjp_2962_:
{
lean_object* v___x_2965_; lean_object* v___x_2967_; 
v___x_2965_ = l_Lean_PersistentArray_push___redArg(v_unreported_2960_, v_msg_2957_);
if (v_isShared_2964_ == 0)
{
lean_ctor_set(v___x_2963_, 1, v___x_2965_);
v___x_2967_ = v___x_2963_;
goto v_reusejp_2966_;
}
else
{
lean_object* v_reuseFailAlloc_2968_; 
v_reuseFailAlloc_2968_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2968_, 0, v_reported_2959_);
lean_ctor_set(v_reuseFailAlloc_2968_, 1, v___x_2965_);
lean_ctor_set(v_reuseFailAlloc_2968_, 2, v_loggedKinds_2961_);
v___x_2967_ = v_reuseFailAlloc_2968_;
goto v_reusejp_2966_;
}
v_reusejp_2966_:
{
return v___x_2967_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0(lean_object* v_b_u2082_2972_, lean_object* v_x_2973_){
_start:
{
if (!lean_is_scalar(v_x_2973_))
{
lean_object* v___x_2975_; 
v___x_2975_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0___closed__0));
return v___x_2975_;
}
else
{
lean_object* v___x_2974_; 
v___x_2974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2974_, 0, v_b_u2082_2972_);
return v___x_2974_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0___boxed(lean_object* v_b_u2082_2976_, lean_object* v_x_2977_){
_start:
{
lean_object* v_res_2978_; 
v_res_2978_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0(v_b_u2082_2976_, v_x_2977_);
lean_dec(v_x_2977_);
return v_res_2978_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg(lean_object* v_b_u2082_2979_, lean_object* v_k_2980_, lean_object* v_t_2981_){
_start:
{
if (!lean_is_scalar(v_t_2981_))
{
lean_object* v_size_2982_; lean_object* v_k_2983_; lean_object* v_v_2984_; lean_object* v_l_2985_; lean_object* v_r_2986_; lean_object* v___x_2988_; uint8_t v_isShared_2989_; uint8_t v_isSharedCheck_3001_; 
v_size_2982_ = lean_ctor_get(v_t_2981_, 0);
v_k_2983_ = lean_ctor_get(v_t_2981_, 1);
v_v_2984_ = lean_ctor_get(v_t_2981_, 2);
v_l_2985_ = lean_ctor_get(v_t_2981_, 3);
v_r_2986_ = lean_ctor_get(v_t_2981_, 4);
v_isSharedCheck_3001_ = !lean_is_exclusive(v_t_2981_);
if (v_isSharedCheck_3001_ == 0)
{
v___x_2988_ = v_t_2981_;
v_isShared_2989_ = v_isSharedCheck_3001_;
goto v_resetjp_2987_;
}
else
{
lean_inc(v_r_2986_);
lean_inc(v_l_2985_);
lean_inc(v_v_2984_);
lean_inc(v_k_2983_);
lean_inc(v_size_2982_);
lean_dec(v_t_2981_);
v___x_2988_ = lean_box(0);
v_isShared_2989_ = v_isSharedCheck_3001_;
goto v_resetjp_2987_;
}
v_resetjp_2987_:
{
uint8_t v___x_2990_; 
v___x_2990_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2980_, v_k_2983_);
switch(v___x_2990_)
{
case 0:
{
lean_object* v_impl_2991_; lean_object* v___x_2992_; 
lean_del_object(v___x_2988_);
lean_dec(v_size_2982_);
v_impl_2991_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg(v_b_u2082_2979_, v_k_2980_, v_l_2985_);
v___x_2992_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_2983_, v_v_2984_, v_impl_2991_, v_r_2986_);
return v___x_2992_;
}
case 1:
{
lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v_val_2995_; lean_object* v___x_2997_; 
lean_dec(v_k_2983_);
v___x_2993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2993_, 0, v_v_2984_);
v___x_2994_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0(v_b_u2082_2979_, v___x_2993_);
lean_dec_ref_known(v___x_2993_, 1);
v_val_2995_ = lean_ctor_get(v___x_2994_, 0);
lean_inc(v_val_2995_);
lean_dec(v___x_2994_);
if (v_isShared_2989_ == 0)
{
lean_ctor_set(v___x_2988_, 2, v_val_2995_);
lean_ctor_set(v___x_2988_, 1, v_k_2980_);
v___x_2997_ = v___x_2988_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v_size_2982_);
lean_ctor_set(v_reuseFailAlloc_2998_, 1, v_k_2980_);
lean_ctor_set(v_reuseFailAlloc_2998_, 2, v_val_2995_);
lean_ctor_set(v_reuseFailAlloc_2998_, 3, v_l_2985_);
lean_ctor_set(v_reuseFailAlloc_2998_, 4, v_r_2986_);
v___x_2997_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
return v___x_2997_;
}
}
case 2:
{
lean_object* v_impl_2999_; lean_object* v___x_3000_; 
lean_del_object(v___x_2988_);
lean_dec(v_size_2982_);
v_impl_2999_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg(v_b_u2082_2979_, v_k_2980_, v_r_2986_);
v___x_3000_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_2983_, v_v_2984_, v_l_2985_, v_impl_2999_);
return v___x_3000_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v_val_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; 
v___x_3002_ = lean_box(0);
v___x_3003_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0(v_b_u2082_2979_, v___x_3002_);
v_val_3004_ = lean_ctor_get(v___x_3003_, 0);
lean_inc(v_val_3004_);
lean_dec(v___x_3003_);
v___x_3005_ = lean_unsigned_to_nat(1u);
v___x_3006_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3006_, 0, v___x_3005_);
lean_ctor_set(v___x_3006_, 1, v_k_2980_);
lean_ctor_set(v___x_3006_, 2, v_val_3004_);
lean_ctor_set(v___x_3006_, 3, v_t_2981_);
lean_ctor_set(v___x_3006_, 4, v_t_2981_);
return v___x_3006_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_MessageLog_append_spec__1_spec__1(lean_object* v_init_3007_, lean_object* v_x_3008_){
_start:
{
if (!lean_is_scalar(v_x_3008_))
{
lean_object* v_k_3009_; lean_object* v_v_3010_; lean_object* v_l_3011_; lean_object* v_r_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; 
v_k_3009_ = lean_ctor_get(v_x_3008_, 1);
lean_inc(v_k_3009_);
v_v_3010_ = lean_ctor_get(v_x_3008_, 2);
lean_inc(v_v_3010_);
v_l_3011_ = lean_ctor_get(v_x_3008_, 3);
lean_inc(v_l_3011_);
v_r_3012_ = lean_ctor_get(v_x_3008_, 4);
lean_inc(v_r_3012_);
lean_dec_ref_known(v_x_3008_, 5);
v___x_3013_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_MessageLog_append_spec__1_spec__1(v_init_3007_, v_l_3011_);
v___x_3014_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg(v_v_3010_, v_k_3009_, v___x_3013_);
v_init_3007_ = v___x_3014_;
v_x_3008_ = v_r_3012_;
goto _start;
}
else
{
return v_init_3007_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_append(lean_object* v_l_u2081_3016_, lean_object* v_l_u2082_3017_){
_start:
{
lean_object* v_reported_3018_; lean_object* v_unreported_3019_; lean_object* v_loggedKinds_3020_; lean_object* v_reported_3021_; lean_object* v_unreported_3022_; lean_object* v_loggedKinds_3023_; lean_object* v___x_3025_; uint8_t v_isShared_3026_; uint8_t v_isSharedCheck_3033_; 
v_reported_3018_ = lean_ctor_get(v_l_u2081_3016_, 0);
lean_inc_ref(v_reported_3018_);
v_unreported_3019_ = lean_ctor_get(v_l_u2081_3016_, 1);
lean_inc_ref(v_unreported_3019_);
v_loggedKinds_3020_ = lean_ctor_get(v_l_u2081_3016_, 2);
lean_inc(v_loggedKinds_3020_);
lean_dec_ref(v_l_u2081_3016_);
v_reported_3021_ = lean_ctor_get(v_l_u2082_3017_, 0);
v_unreported_3022_ = lean_ctor_get(v_l_u2082_3017_, 1);
v_loggedKinds_3023_ = lean_ctor_get(v_l_u2082_3017_, 2);
v_isSharedCheck_3033_ = !lean_is_exclusive(v_l_u2082_3017_);
if (v_isSharedCheck_3033_ == 0)
{
v___x_3025_ = v_l_u2082_3017_;
v_isShared_3026_ = v_isSharedCheck_3033_;
goto v_resetjp_3024_;
}
else
{
lean_inc(v_loggedKinds_3023_);
lean_inc(v_unreported_3022_);
lean_inc(v_reported_3021_);
lean_dec(v_l_u2082_3017_);
v___x_3025_ = lean_box(0);
v_isShared_3026_ = v_isSharedCheck_3033_;
goto v_resetjp_3024_;
}
v_resetjp_3024_:
{
lean_object* v___x_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3031_; 
v___x_3027_ = l_Lean_PersistentArray_append___redArg(v_reported_3018_, v_reported_3021_);
lean_dec_ref(v_reported_3021_);
v___x_3028_ = l_Lean_PersistentArray_append___redArg(v_unreported_3019_, v_unreported_3022_);
lean_dec_ref(v_unreported_3022_);
v___x_3029_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_MessageLog_append_spec__1_spec__1(v_loggedKinds_3020_, v_loggedKinds_3023_);
if (v_isShared_3026_ == 0)
{
lean_ctor_set(v___x_3025_, 2, v___x_3029_);
lean_ctor_set(v___x_3025_, 1, v___x_3028_);
lean_ctor_set(v___x_3025_, 0, v___x_3027_);
v___x_3031_ = v___x_3025_;
goto v_reusejp_3030_;
}
else
{
lean_object* v_reuseFailAlloc_3032_; 
v_reuseFailAlloc_3032_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3032_, 0, v___x_3027_);
lean_ctor_set(v_reuseFailAlloc_3032_, 1, v___x_3028_);
lean_ctor_set(v_reuseFailAlloc_3032_, 2, v___x_3029_);
v___x_3031_ = v_reuseFailAlloc_3032_;
goto v_reusejp_3030_;
}
v_reusejp_3030_:
{
return v___x_3031_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0(lean_object* v_b_u2082_3034_, lean_object* v_k_3035_, lean_object* v_t_3036_, lean_object* v_hl_3037_){
_start:
{
lean_object* v___x_3038_; 
v___x_3038_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg(v_b_u2082_3034_, v_k_3035_, v_t_3036_);
return v___x_3038_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_MessageLog_append_spec__1(lean_object* v_init_3039_, lean_object* v_t_3040_){
_start:
{
lean_object* v___x_3041_; 
v___x_3041_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_MessageLog_append_spec__1_spec__1(v_init_3039_, v_t_3040_);
return v___x_3041_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__1(lean_object* v_as_3044_, size_t v_i_3045_, size_t v_stop_3046_){
_start:
{
uint8_t v___x_3047_; 
v___x_3047_ = lean_usize_dec_eq(v_i_3045_, v_stop_3046_);
if (v___x_3047_ == 0)
{
lean_object* v___x_3048_; uint8_t v_severity_3049_; 
v___x_3048_ = lean_array_uget_borrowed(v_as_3044_, v_i_3045_);
v_severity_3049_ = lean_ctor_get_uint8(v___x_3048_, sizeof(void*)*5 + 1);
if (v_severity_3049_ == 2)
{
uint8_t v___x_3050_; 
v___x_3050_ = 1;
return v___x_3050_;
}
else
{
size_t v___x_3051_; size_t v___x_3052_; 
v___x_3051_ = ((size_t)1ULL);
v___x_3052_ = lean_usize_add(v_i_3045_, v___x_3051_);
v_i_3045_ = v___x_3052_;
goto _start;
}
}
else
{
uint8_t v___x_3054_; 
v___x_3054_ = 0;
return v___x_3054_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__1___boxed(lean_object* v_as_3055_, lean_object* v_i_3056_, lean_object* v_stop_3057_){
_start:
{
size_t v_i_boxed_3058_; size_t v_stop_boxed_3059_; uint8_t v_res_3060_; lean_object* v_r_3061_; 
v_i_boxed_3058_ = lean_unbox_usize(v_i_3056_);
lean_dec(v_i_3056_);
v_stop_boxed_3059_ = lean_unbox_usize(v_stop_3057_);
lean_dec(v_stop_3057_);
v_res_3060_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__1(v_as_3055_, v_i_boxed_3058_, v_stop_boxed_3059_);
lean_dec_ref(v_as_3055_);
v_r_3061_ = lean_box(v_res_3060_);
return v_r_3061_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0(lean_object* v_x_3062_){
_start:
{
if (lean_ptr_tag(v_x_3062_) == 0)
{
lean_object* v_cs_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; uint8_t v___x_3066_; 
v_cs_3063_ = lean_ctor_get(v_x_3062_, 0);
v___x_3064_ = lean_unsigned_to_nat(0u);
v___x_3065_ = lean_array_get_size(v_cs_3063_);
v___x_3066_ = lean_nat_dec_lt(v___x_3064_, v___x_3065_);
if (v___x_3066_ == 0)
{
return v___x_3066_;
}
else
{
size_t v___x_3067_; size_t v___x_3068_; uint8_t v___x_3069_; 
v___x_3067_ = ((size_t)0ULL);
v___x_3068_ = lean_usize_of_nat(v___x_3065_);
v___x_3069_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0_spec__1(v_cs_3063_, v___x_3067_, v___x_3068_);
return v___x_3069_;
}
}
else
{
lean_object* v_vs_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; uint8_t v___x_3073_; 
v_vs_3070_ = lean_ctor_get(v_x_3062_, 0);
v___x_3071_ = lean_unsigned_to_nat(0u);
v___x_3072_ = lean_array_get_size(v_vs_3070_);
v___x_3073_ = lean_nat_dec_lt(v___x_3071_, v___x_3072_);
if (v___x_3073_ == 0)
{
return v___x_3073_;
}
else
{
size_t v___x_3074_; size_t v___x_3075_; uint8_t v___x_3076_; 
v___x_3074_ = ((size_t)0ULL);
v___x_3075_ = lean_usize_of_nat(v___x_3072_);
v___x_3076_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__1(v_vs_3070_, v___x_3074_, v___x_3075_);
return v___x_3076_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0_spec__1(lean_object* v_as_3077_, size_t v_i_3078_, size_t v_stop_3079_){
_start:
{
uint8_t v___x_3080_; 
v___x_3080_ = lean_usize_dec_eq(v_i_3078_, v_stop_3079_);
if (v___x_3080_ == 0)
{
lean_object* v___x_3081_; uint8_t v___x_3082_; 
v___x_3081_ = lean_array_uget_borrowed(v_as_3077_, v_i_3078_);
v___x_3082_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0(v___x_3081_);
if (v___x_3082_ == 0)
{
size_t v___x_3083_; size_t v___x_3084_; 
v___x_3083_ = ((size_t)1ULL);
v___x_3084_ = lean_usize_add(v_i_3078_, v___x_3083_);
v_i_3078_ = v___x_3084_;
goto _start;
}
else
{
return v___x_3082_;
}
}
else
{
uint8_t v___x_3086_; 
v___x_3086_ = 0;
return v___x_3086_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0_spec__1___boxed(lean_object* v_as_3087_, lean_object* v_i_3088_, lean_object* v_stop_3089_){
_start:
{
size_t v_i_boxed_3090_; size_t v_stop_boxed_3091_; uint8_t v_res_3092_; lean_object* v_r_3093_; 
v_i_boxed_3090_ = lean_unbox_usize(v_i_3088_);
lean_dec(v_i_3088_);
v_stop_boxed_3091_ = lean_unbox_usize(v_stop_3089_);
lean_dec(v_stop_3089_);
v_res_3092_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0_spec__1(v_as_3087_, v_i_boxed_3090_, v_stop_boxed_3091_);
lean_dec_ref(v_as_3087_);
v_r_3093_ = lean_box(v_res_3092_);
return v_r_3093_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0___boxed(lean_object* v_x_3094_){
_start:
{
uint8_t v_res_3095_; lean_object* v_r_3096_; 
v_res_3095_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0(v_x_3094_);
lean_dec_ref(v_x_3094_);
v_r_3096_ = lean_box(v_res_3095_);
return v_r_3096_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0(lean_object* v_t_3097_){
_start:
{
lean_object* v_root_3098_; lean_object* v_tail_3099_; uint8_t v___x_3100_; 
v_root_3098_ = lean_ctor_get(v_t_3097_, 0);
v_tail_3099_ = lean_ctor_get(v_t_3097_, 1);
v___x_3100_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0(v_root_3098_);
if (v___x_3100_ == 0)
{
lean_object* v___x_3101_; lean_object* v___x_3102_; uint8_t v___x_3103_; 
v___x_3101_ = lean_unsigned_to_nat(0u);
v___x_3102_ = lean_array_get_size(v_tail_3099_);
v___x_3103_ = lean_nat_dec_lt(v___x_3101_, v___x_3102_);
if (v___x_3103_ == 0)
{
return v___x_3103_;
}
else
{
size_t v___x_3104_; size_t v___x_3105_; uint8_t v___x_3106_; 
v___x_3104_ = ((size_t)0ULL);
v___x_3105_ = lean_usize_of_nat(v___x_3102_);
v___x_3106_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__1(v_tail_3099_, v___x_3104_, v___x_3105_);
return v___x_3106_;
}
}
else
{
return v___x_3100_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0___boxed(lean_object* v_t_3107_){
_start:
{
uint8_t v_res_3108_; lean_object* v_r_3109_; 
v_res_3108_ = l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0(v_t_3107_);
lean_dec_ref(v_t_3107_);
v_r_3109_ = lean_box(v_res_3108_);
return v_r_3109_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__4(uint8_t v___x_3110_, lean_object* v_as_3111_, size_t v_i_3112_, size_t v_stop_3113_){
_start:
{
uint8_t v___x_3114_; 
v___x_3114_ = lean_usize_dec_eq(v_i_3112_, v_stop_3113_);
if (v___x_3114_ == 0)
{
lean_object* v___x_3115_; uint8_t v_severity_3116_; uint8_t v___x_3117_; 
v___x_3115_ = lean_array_uget_borrowed(v_as_3111_, v_i_3112_);
v_severity_3116_ = lean_ctor_get_uint8(v___x_3115_, sizeof(void*)*5 + 1);
v___x_3117_ = 1;
if (v_severity_3116_ == 2)
{
return v___x_3117_;
}
else
{
if (v___x_3110_ == 0)
{
size_t v___x_3118_; size_t v___x_3119_; 
v___x_3118_ = ((size_t)1ULL);
v___x_3119_ = lean_usize_add(v_i_3112_, v___x_3118_);
v_i_3112_ = v___x_3119_;
goto _start;
}
else
{
return v___x_3117_;
}
}
}
else
{
uint8_t v___x_3121_; 
v___x_3121_ = 0;
return v___x_3121_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__4___boxed(lean_object* v___x_3122_, lean_object* v_as_3123_, lean_object* v_i_3124_, lean_object* v_stop_3125_){
_start:
{
uint8_t v___x_919__boxed_3126_; size_t v_i_boxed_3127_; size_t v_stop_boxed_3128_; uint8_t v_res_3129_; lean_object* v_r_3130_; 
v___x_919__boxed_3126_ = lean_unbox(v___x_3122_);
v_i_boxed_3127_ = lean_unbox_usize(v_i_3124_);
lean_dec(v_i_3124_);
v_stop_boxed_3128_ = lean_unbox_usize(v_stop_3125_);
lean_dec(v_stop_3125_);
v_res_3129_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__4(v___x_919__boxed_3126_, v_as_3123_, v_i_boxed_3127_, v_stop_boxed_3128_);
lean_dec_ref(v_as_3123_);
v_r_3130_ = lean_box(v_res_3129_);
return v_r_3130_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3(uint8_t v___x_3131_, lean_object* v_x_3132_){
_start:
{
if (lean_ptr_tag(v_x_3132_) == 0)
{
lean_object* v_cs_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; uint8_t v___x_3136_; 
v_cs_3133_ = lean_ctor_get(v_x_3132_, 0);
v___x_3134_ = lean_unsigned_to_nat(0u);
v___x_3135_ = lean_array_get_size(v_cs_3133_);
v___x_3136_ = lean_nat_dec_lt(v___x_3134_, v___x_3135_);
if (v___x_3136_ == 0)
{
return v___x_3136_;
}
else
{
size_t v___x_3137_; size_t v___x_3138_; uint8_t v___x_3139_; 
v___x_3137_ = ((size_t)0ULL);
v___x_3138_ = lean_usize_of_nat(v___x_3135_);
v___x_3139_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3_spec__5(v___x_3131_, v_cs_3133_, v___x_3137_, v___x_3138_);
return v___x_3139_;
}
}
else
{
lean_object* v_vs_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; uint8_t v___x_3143_; 
v_vs_3140_ = lean_ctor_get(v_x_3132_, 0);
v___x_3141_ = lean_unsigned_to_nat(0u);
v___x_3142_ = lean_array_get_size(v_vs_3140_);
v___x_3143_ = lean_nat_dec_lt(v___x_3141_, v___x_3142_);
if (v___x_3143_ == 0)
{
return v___x_3143_;
}
else
{
size_t v___x_3144_; size_t v___x_3145_; uint8_t v___x_3146_; 
v___x_3144_ = ((size_t)0ULL);
v___x_3145_ = lean_usize_of_nat(v___x_3142_);
v___x_3146_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__4(v___x_3131_, v_vs_3140_, v___x_3144_, v___x_3145_);
return v___x_3146_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3_spec__5(uint8_t v___x_3147_, lean_object* v_as_3148_, size_t v_i_3149_, size_t v_stop_3150_){
_start:
{
uint8_t v___x_3151_; 
v___x_3151_ = lean_usize_dec_eq(v_i_3149_, v_stop_3150_);
if (v___x_3151_ == 0)
{
lean_object* v___x_3152_; uint8_t v___x_3153_; 
v___x_3152_ = lean_array_uget_borrowed(v_as_3148_, v_i_3149_);
v___x_3153_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3(v___x_3147_, v___x_3152_);
if (v___x_3153_ == 0)
{
size_t v___x_3154_; size_t v___x_3155_; 
v___x_3154_ = ((size_t)1ULL);
v___x_3155_ = lean_usize_add(v_i_3149_, v___x_3154_);
v_i_3149_ = v___x_3155_;
goto _start;
}
else
{
return v___x_3153_;
}
}
else
{
uint8_t v___x_3157_; 
v___x_3157_ = 0;
return v___x_3157_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3_spec__5___boxed(lean_object* v___x_3158_, lean_object* v_as_3159_, lean_object* v_i_3160_, lean_object* v_stop_3161_){
_start:
{
uint8_t v___x_936__boxed_3162_; size_t v_i_boxed_3163_; size_t v_stop_boxed_3164_; uint8_t v_res_3165_; lean_object* v_r_3166_; 
v___x_936__boxed_3162_ = lean_unbox(v___x_3158_);
v_i_boxed_3163_ = lean_unbox_usize(v_i_3160_);
lean_dec(v_i_3160_);
v_stop_boxed_3164_ = lean_unbox_usize(v_stop_3161_);
lean_dec(v_stop_3161_);
v_res_3165_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3_spec__5(v___x_936__boxed_3162_, v_as_3159_, v_i_boxed_3163_, v_stop_boxed_3164_);
lean_dec_ref(v_as_3159_);
v_r_3166_ = lean_box(v_res_3165_);
return v_r_3166_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3___boxed(lean_object* v___x_3167_, lean_object* v_x_3168_){
_start:
{
uint8_t v___x_944__boxed_3169_; uint8_t v_res_3170_; lean_object* v_r_3171_; 
v___x_944__boxed_3169_ = lean_unbox(v___x_3167_);
v_res_3170_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3(v___x_944__boxed_3169_, v_x_3168_);
lean_dec_ref(v_x_3168_);
v_r_3171_ = lean_box(v_res_3170_);
return v_r_3171_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1(uint8_t v___x_3172_, lean_object* v_t_3173_){
_start:
{
lean_object* v_root_3174_; lean_object* v_tail_3175_; uint8_t v___x_3176_; 
v_root_3174_ = lean_ctor_get(v_t_3173_, 0);
v_tail_3175_ = lean_ctor_get(v_t_3173_, 1);
v___x_3176_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3(v___x_3172_, v_root_3174_);
if (v___x_3176_ == 0)
{
lean_object* v___x_3177_; lean_object* v___x_3178_; uint8_t v___x_3179_; 
v___x_3177_ = lean_unsigned_to_nat(0u);
v___x_3178_ = lean_array_get_size(v_tail_3175_);
v___x_3179_ = lean_nat_dec_lt(v___x_3177_, v___x_3178_);
if (v___x_3179_ == 0)
{
return v___x_3179_;
}
else
{
size_t v___x_3180_; size_t v___x_3181_; uint8_t v___x_3182_; 
v___x_3180_ = ((size_t)0ULL);
v___x_3181_ = lean_usize_of_nat(v___x_3178_);
v___x_3182_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__4(v___x_3172_, v_tail_3175_, v___x_3180_, v___x_3181_);
return v___x_3182_;
}
}
else
{
return v___x_3176_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1___boxed(lean_object* v___x_3183_, lean_object* v_t_3184_){
_start:
{
uint8_t v___x_987__boxed_3185_; uint8_t v_res_3186_; lean_object* v_r_3187_; 
v___x_987__boxed_3185_ = lean_unbox(v___x_3183_);
v_res_3186_ = l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1(v___x_987__boxed_3185_, v_t_3184_);
lean_dec_ref(v_t_3184_);
v_r_3187_ = lean_box(v_res_3186_);
return v_r_3187_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageLog_hasErrors(lean_object* v_log_3188_){
_start:
{
lean_object* v_reported_3189_; lean_object* v_unreported_3190_; uint8_t v___x_3191_; 
v_reported_3189_ = lean_ctor_get(v_log_3188_, 0);
v_unreported_3190_ = lean_ctor_get(v_log_3188_, 1);
v___x_3191_ = l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0(v_reported_3189_);
if (v___x_3191_ == 0)
{
uint8_t v___x_3192_; 
v___x_3192_ = l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1(v___x_3191_, v_unreported_3190_);
return v___x_3192_;
}
else
{
return v___x_3191_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_hasErrors___boxed(lean_object* v_log_3193_){
_start:
{
uint8_t v_res_3194_; lean_object* v_r_3195_; 
v_res_3194_ = l_Lean_MessageLog_hasErrors(v_log_3193_);
lean_dec_ref(v_log_3193_);
v_r_3195_ = lean_box(v_res_3194_);
return v_r_3195_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_markAllReported(lean_object* v_log_3196_){
_start:
{
lean_object* v_reported_3197_; lean_object* v_unreported_3198_; lean_object* v_loggedKinds_3199_; lean_object* v___x_3201_; uint8_t v_isShared_3202_; uint8_t v_isSharedCheck_3210_; 
v_reported_3197_ = lean_ctor_get(v_log_3196_, 0);
v_unreported_3198_ = lean_ctor_get(v_log_3196_, 1);
v_loggedKinds_3199_ = lean_ctor_get(v_log_3196_, 2);
v_isSharedCheck_3210_ = !lean_is_exclusive(v_log_3196_);
if (v_isSharedCheck_3210_ == 0)
{
v___x_3201_ = v_log_3196_;
v_isShared_3202_ = v_isSharedCheck_3210_;
goto v_resetjp_3200_;
}
else
{
lean_inc(v_loggedKinds_3199_);
lean_inc(v_unreported_3198_);
lean_inc(v_reported_3197_);
lean_dec(v_log_3196_);
v___x_3201_ = lean_box(0);
v_isShared_3202_ = v_isSharedCheck_3210_;
goto v_resetjp_3200_;
}
v_resetjp_3200_:
{
lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3208_; 
v___x_3203_ = l_Lean_PersistentArray_append___redArg(v_reported_3197_, v_unreported_3198_);
lean_dec_ref(v_unreported_3198_);
v___x_3204_ = lean_unsigned_to_nat(32u);
v___x_3205_ = lean_mk_empty_array_with_capacity(v___x_3204_);
lean_dec_ref(v___x_3205_);
v___x_3206_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__1, &l_Lean_instInhabitedMessageLog_default___closed__1_once, _init_l_Lean_instInhabitedMessageLog_default___closed__1);
if (v_isShared_3202_ == 0)
{
lean_ctor_set(v___x_3201_, 1, v___x_3206_);
lean_ctor_set(v___x_3201_, 0, v___x_3203_);
v___x_3208_ = v___x_3201_;
goto v_reusejp_3207_;
}
else
{
lean_object* v_reuseFailAlloc_3209_; 
v_reuseFailAlloc_3209_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3209_, 0, v___x_3203_);
lean_ctor_set(v_reuseFailAlloc_3209_, 1, v___x_3206_);
lean_ctor_set(v_reuseFailAlloc_3209_, 2, v_loggedKinds_3199_);
v___x_3208_ = v_reuseFailAlloc_3209_;
goto v_reusejp_3207_;
}
v_reusejp_3207_:
{
return v___x_3208_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0(size_t v_sz_3211_, size_t v_i_3212_, lean_object* v_bs_3213_){
_start:
{
uint8_t v___x_3214_; 
v___x_3214_ = lean_usize_dec_lt(v_i_3212_, v_sz_3211_);
if (v___x_3214_ == 0)
{
return v_bs_3213_;
}
else
{
lean_object* v_v_3215_; lean_object* v_fileName_3216_; lean_object* v_pos_3217_; lean_object* v_endPos_3218_; uint8_t v_keepFullRange_3219_; uint8_t v_severity_3220_; uint8_t v_isSilent_3221_; lean_object* v_caption_3222_; lean_object* v_data_3223_; lean_object* v___x_3224_; lean_object* v_bs_x27_3225_; lean_object* v___y_3227_; 
v_v_3215_ = lean_array_uget(v_bs_3213_, v_i_3212_);
v_fileName_3216_ = lean_ctor_get(v_v_3215_, 0);
v_pos_3217_ = lean_ctor_get(v_v_3215_, 1);
v_endPos_3218_ = lean_ctor_get(v_v_3215_, 2);
v_keepFullRange_3219_ = lean_ctor_get_uint8(v_v_3215_, sizeof(void*)*5);
v_severity_3220_ = lean_ctor_get_uint8(v_v_3215_, sizeof(void*)*5 + 1);
v_isSilent_3221_ = lean_ctor_get_uint8(v_v_3215_, sizeof(void*)*5 + 2);
v_caption_3222_ = lean_ctor_get(v_v_3215_, 3);
v_data_3223_ = lean_ctor_get(v_v_3215_, 4);
v___x_3224_ = lean_unsigned_to_nat(0u);
v_bs_x27_3225_ = lean_array_uset(v_bs_3213_, v_i_3212_, v___x_3224_);
if (v_severity_3220_ == 2)
{
lean_object* v___x_3233_; uint8_t v_isShared_3234_; uint8_t v_isSharedCheck_3239_; 
lean_inc(v_data_3223_);
lean_inc_ref(v_caption_3222_);
lean_inc(v_endPos_3218_);
lean_inc_ref(v_pos_3217_);
lean_inc_ref(v_fileName_3216_);
v_isSharedCheck_3239_ = !lean_is_exclusive(v_v_3215_);
if (v_isSharedCheck_3239_ == 0)
{
lean_object* v_unused_3240_; lean_object* v_unused_3241_; lean_object* v_unused_3242_; lean_object* v_unused_3243_; lean_object* v_unused_3244_; 
v_unused_3240_ = lean_ctor_get(v_v_3215_, 4);
lean_dec(v_unused_3240_);
v_unused_3241_ = lean_ctor_get(v_v_3215_, 3);
lean_dec(v_unused_3241_);
v_unused_3242_ = lean_ctor_get(v_v_3215_, 2);
lean_dec(v_unused_3242_);
v_unused_3243_ = lean_ctor_get(v_v_3215_, 1);
lean_dec(v_unused_3243_);
v_unused_3244_ = lean_ctor_get(v_v_3215_, 0);
lean_dec(v_unused_3244_);
v___x_3233_ = v_v_3215_;
v_isShared_3234_ = v_isSharedCheck_3239_;
goto v_resetjp_3232_;
}
else
{
lean_dec(v_v_3215_);
v___x_3233_ = lean_box(0);
v_isShared_3234_ = v_isSharedCheck_3239_;
goto v_resetjp_3232_;
}
v_resetjp_3232_:
{
uint8_t v___x_3235_; lean_object* v___x_3237_; 
v___x_3235_ = 1;
if (v_isShared_3234_ == 0)
{
v___x_3237_ = v___x_3233_;
goto v_reusejp_3236_;
}
else
{
lean_object* v_reuseFailAlloc_3238_; 
v_reuseFailAlloc_3238_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_3238_, 0, v_fileName_3216_);
lean_ctor_set(v_reuseFailAlloc_3238_, 1, v_pos_3217_);
lean_ctor_set(v_reuseFailAlloc_3238_, 2, v_endPos_3218_);
lean_ctor_set(v_reuseFailAlloc_3238_, 3, v_caption_3222_);
lean_ctor_set(v_reuseFailAlloc_3238_, 4, v_data_3223_);
lean_ctor_set_uint8(v_reuseFailAlloc_3238_, sizeof(void*)*5, v_keepFullRange_3219_);
lean_ctor_set_uint8(v_reuseFailAlloc_3238_, sizeof(void*)*5 + 2, v_isSilent_3221_);
v___x_3237_ = v_reuseFailAlloc_3238_;
goto v_reusejp_3236_;
}
v_reusejp_3236_:
{
lean_ctor_set_uint8(v___x_3237_, sizeof(void*)*5 + 1, v___x_3235_);
v___y_3227_ = v___x_3237_;
goto v___jp_3226_;
}
}
}
else
{
v___y_3227_ = v_v_3215_;
goto v___jp_3226_;
}
v___jp_3226_:
{
size_t v___x_3228_; size_t v___x_3229_; lean_object* v___x_3230_; 
v___x_3228_ = ((size_t)1ULL);
v___x_3229_ = lean_usize_add(v_i_3212_, v___x_3228_);
v___x_3230_ = lean_array_uset(v_bs_x27_3225_, v_i_3212_, v___y_3227_);
v_i_3212_ = v___x_3229_;
v_bs_3213_ = v___x_3230_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0___boxed(lean_object* v_sz_3245_, lean_object* v_i_3246_, lean_object* v_bs_3247_){
_start:
{
size_t v_sz_boxed_3248_; size_t v_i_boxed_3249_; lean_object* v_res_3250_; 
v_sz_boxed_3248_ = lean_unbox_usize(v_sz_3245_);
lean_dec(v_sz_3245_);
v_i_boxed_3249_ = lean_unbox_usize(v_i_3246_);
lean_dec(v_i_3246_);
v_res_3250_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0(v_sz_boxed_3248_, v_i_boxed_3249_, v_bs_3247_);
return v_res_3250_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__3(size_t v_sz_3251_, size_t v_i_3252_, lean_object* v_bs_3253_){
_start:
{
uint8_t v___x_3254_; 
v___x_3254_ = lean_usize_dec_lt(v_i_3252_, v_sz_3251_);
if (v___x_3254_ == 0)
{
return v_bs_3253_;
}
else
{
lean_object* v_v_3255_; lean_object* v___x_3256_; lean_object* v_bs_x27_3257_; lean_object* v___x_3258_; size_t v___x_3259_; size_t v___x_3260_; lean_object* v___x_3261_; 
v_v_3255_ = lean_array_uget(v_bs_3253_, v_i_3252_);
v___x_3256_ = lean_unsigned_to_nat(0u);
v_bs_x27_3257_ = lean_array_uset(v_bs_3253_, v_i_3252_, v___x_3256_);
v___x_3258_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__2(v_v_3255_);
v___x_3259_ = ((size_t)1ULL);
v___x_3260_ = lean_usize_add(v_i_3252_, v___x_3259_);
v___x_3261_ = lean_array_uset(v_bs_x27_3257_, v_i_3252_, v___x_3258_);
v_i_3252_ = v___x_3260_;
v_bs_3253_ = v___x_3261_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__2(lean_object* v_x_3263_){
_start:
{
if (lean_ptr_tag(v_x_3263_) == 0)
{
lean_object* v_cs_3264_; lean_object* v___x_3266_; uint8_t v_isShared_3267_; uint8_t v_isSharedCheck_3274_; 
v_cs_3264_ = lean_ctor_get(v_x_3263_, 0);
v_isSharedCheck_3274_ = !lean_is_exclusive(v_x_3263_);
if (v_isSharedCheck_3274_ == 0)
{
v___x_3266_ = v_x_3263_;
v_isShared_3267_ = v_isSharedCheck_3274_;
goto v_resetjp_3265_;
}
else
{
lean_inc(v_cs_3264_);
lean_dec(v_x_3263_);
v___x_3266_ = lean_box(0);
v_isShared_3267_ = v_isSharedCheck_3274_;
goto v_resetjp_3265_;
}
v_resetjp_3265_:
{
size_t v_sz_3268_; size_t v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3272_; 
v_sz_3268_ = lean_array_size(v_cs_3264_);
v___x_3269_ = ((size_t)0ULL);
v___x_3270_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__3(v_sz_3268_, v___x_3269_, v_cs_3264_);
if (v_isShared_3267_ == 0)
{
lean_ctor_set(v___x_3266_, 0, v___x_3270_);
v___x_3272_ = v___x_3266_;
goto v_reusejp_3271_;
}
else
{
lean_object* v_reuseFailAlloc_3273_; 
v_reuseFailAlloc_3273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3273_, 0, v___x_3270_);
v___x_3272_ = v_reuseFailAlloc_3273_;
goto v_reusejp_3271_;
}
v_reusejp_3271_:
{
return v___x_3272_;
}
}
}
else
{
lean_object* v_vs_3275_; lean_object* v___x_3277_; uint8_t v_isShared_3278_; uint8_t v_isSharedCheck_3285_; 
v_vs_3275_ = lean_ctor_get(v_x_3263_, 0);
v_isSharedCheck_3285_ = !lean_is_exclusive(v_x_3263_);
if (v_isSharedCheck_3285_ == 0)
{
v___x_3277_ = v_x_3263_;
v_isShared_3278_ = v_isSharedCheck_3285_;
goto v_resetjp_3276_;
}
else
{
lean_inc(v_vs_3275_);
lean_dec(v_x_3263_);
v___x_3277_ = lean_box(0);
v_isShared_3278_ = v_isSharedCheck_3285_;
goto v_resetjp_3276_;
}
v_resetjp_3276_:
{
size_t v_sz_3279_; size_t v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3283_; 
v_sz_3279_ = lean_array_size(v_vs_3275_);
v___x_3280_ = ((size_t)0ULL);
v___x_3281_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0(v_sz_3279_, v___x_3280_, v_vs_3275_);
if (v_isShared_3278_ == 0)
{
lean_ctor_set(v___x_3277_, 0, v___x_3281_);
v___x_3283_ = v___x_3277_;
goto v_reusejp_3282_;
}
else
{
lean_object* v_reuseFailAlloc_3284_; 
v_reuseFailAlloc_3284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3284_, 0, v___x_3281_);
v___x_3283_ = v_reuseFailAlloc_3284_;
goto v_reusejp_3282_;
}
v_reusejp_3282_:
{
return v___x_3283_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__3___boxed(lean_object* v_sz_3286_, lean_object* v_i_3287_, lean_object* v_bs_3288_){
_start:
{
size_t v_sz_boxed_3289_; size_t v_i_boxed_3290_; lean_object* v_res_3291_; 
v_sz_boxed_3289_ = lean_unbox_usize(v_sz_3286_);
lean_dec(v_sz_3286_);
v_i_boxed_3290_ = lean_unbox_usize(v_i_3287_);
lean_dec(v_i_3287_);
v_res_3291_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__3(v_sz_boxed_3289_, v_i_boxed_3290_, v_bs_3288_);
return v_res_3291_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1(lean_object* v_x_3292_){
_start:
{
if (lean_ptr_tag(v_x_3292_) == 0)
{
lean_object* v_cs_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3303_; 
v_cs_3293_ = lean_ctor_get(v_x_3292_, 0);
v_isSharedCheck_3303_ = !lean_is_exclusive(v_x_3292_);
if (v_isSharedCheck_3303_ == 0)
{
v___x_3295_ = v_x_3292_;
v_isShared_3296_ = v_isSharedCheck_3303_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_cs_3293_);
lean_dec(v_x_3292_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3303_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
size_t v_sz_3297_; size_t v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3301_; 
v_sz_3297_ = lean_array_size(v_cs_3293_);
v___x_3298_ = ((size_t)0ULL);
v___x_3299_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__3(v_sz_3297_, v___x_3298_, v_cs_3293_);
if (v_isShared_3296_ == 0)
{
lean_ctor_set(v___x_3295_, 0, v___x_3299_);
v___x_3301_ = v___x_3295_;
goto v_reusejp_3300_;
}
else
{
lean_object* v_reuseFailAlloc_3302_; 
v_reuseFailAlloc_3302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3302_, 0, v___x_3299_);
v___x_3301_ = v_reuseFailAlloc_3302_;
goto v_reusejp_3300_;
}
v_reusejp_3300_:
{
return v___x_3301_;
}
}
}
else
{
lean_object* v_vs_3304_; lean_object* v___x_3306_; uint8_t v_isShared_3307_; uint8_t v_isSharedCheck_3314_; 
v_vs_3304_ = lean_ctor_get(v_x_3292_, 0);
v_isSharedCheck_3314_ = !lean_is_exclusive(v_x_3292_);
if (v_isSharedCheck_3314_ == 0)
{
v___x_3306_ = v_x_3292_;
v_isShared_3307_ = v_isSharedCheck_3314_;
goto v_resetjp_3305_;
}
else
{
lean_inc(v_vs_3304_);
lean_dec(v_x_3292_);
v___x_3306_ = lean_box(0);
v_isShared_3307_ = v_isSharedCheck_3314_;
goto v_resetjp_3305_;
}
v_resetjp_3305_:
{
size_t v_sz_3308_; size_t v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3312_; 
v_sz_3308_ = lean_array_size(v_vs_3304_);
v___x_3309_ = ((size_t)0ULL);
v___x_3310_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0(v_sz_3308_, v___x_3309_, v_vs_3304_);
if (v_isShared_3307_ == 0)
{
lean_ctor_set(v___x_3306_, 0, v___x_3310_);
v___x_3312_ = v___x_3306_;
goto v_reusejp_3311_;
}
else
{
lean_object* v_reuseFailAlloc_3313_; 
v_reuseFailAlloc_3313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3313_, 0, v___x_3310_);
v___x_3312_ = v_reuseFailAlloc_3313_;
goto v_reusejp_3311_;
}
v_reusejp_3311_:
{
return v___x_3312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0(size_t v_sz_3315_, size_t v_i_3316_, lean_object* v_bs_3317_){
_start:
{
uint8_t v___x_3318_; 
v___x_3318_ = lean_usize_dec_lt(v_i_3316_, v_sz_3315_);
if (v___x_3318_ == 0)
{
return v_bs_3317_;
}
else
{
lean_object* v_v_3319_; lean_object* v_fileName_3320_; lean_object* v_pos_3321_; lean_object* v_endPos_3322_; uint8_t v_keepFullRange_3323_; uint8_t v_severity_3324_; uint8_t v_isSilent_3325_; lean_object* v_caption_3326_; lean_object* v_data_3327_; lean_object* v___x_3328_; lean_object* v_bs_x27_3329_; lean_object* v___y_3331_; 
v_v_3319_ = lean_array_uget(v_bs_3317_, v_i_3316_);
v_fileName_3320_ = lean_ctor_get(v_v_3319_, 0);
v_pos_3321_ = lean_ctor_get(v_v_3319_, 1);
v_endPos_3322_ = lean_ctor_get(v_v_3319_, 2);
v_keepFullRange_3323_ = lean_ctor_get_uint8(v_v_3319_, sizeof(void*)*5);
v_severity_3324_ = lean_ctor_get_uint8(v_v_3319_, sizeof(void*)*5 + 1);
v_isSilent_3325_ = lean_ctor_get_uint8(v_v_3319_, sizeof(void*)*5 + 2);
v_caption_3326_ = lean_ctor_get(v_v_3319_, 3);
v_data_3327_ = lean_ctor_get(v_v_3319_, 4);
v___x_3328_ = lean_unsigned_to_nat(0u);
v_bs_x27_3329_ = lean_array_uset(v_bs_3317_, v_i_3316_, v___x_3328_);
if (v_severity_3324_ == 2)
{
lean_object* v___x_3337_; uint8_t v_isShared_3338_; uint8_t v_isSharedCheck_3343_; 
lean_inc(v_data_3327_);
lean_inc_ref(v_caption_3326_);
lean_inc(v_endPos_3322_);
lean_inc_ref(v_pos_3321_);
lean_inc_ref(v_fileName_3320_);
v_isSharedCheck_3343_ = !lean_is_exclusive(v_v_3319_);
if (v_isSharedCheck_3343_ == 0)
{
lean_object* v_unused_3344_; lean_object* v_unused_3345_; lean_object* v_unused_3346_; lean_object* v_unused_3347_; lean_object* v_unused_3348_; 
v_unused_3344_ = lean_ctor_get(v_v_3319_, 4);
lean_dec(v_unused_3344_);
v_unused_3345_ = lean_ctor_get(v_v_3319_, 3);
lean_dec(v_unused_3345_);
v_unused_3346_ = lean_ctor_get(v_v_3319_, 2);
lean_dec(v_unused_3346_);
v_unused_3347_ = lean_ctor_get(v_v_3319_, 1);
lean_dec(v_unused_3347_);
v_unused_3348_ = lean_ctor_get(v_v_3319_, 0);
lean_dec(v_unused_3348_);
v___x_3337_ = v_v_3319_;
v_isShared_3338_ = v_isSharedCheck_3343_;
goto v_resetjp_3336_;
}
else
{
lean_dec(v_v_3319_);
v___x_3337_ = lean_box(0);
v_isShared_3338_ = v_isSharedCheck_3343_;
goto v_resetjp_3336_;
}
v_resetjp_3336_:
{
uint8_t v___x_3339_; lean_object* v___x_3341_; 
v___x_3339_ = 1;
if (v_isShared_3338_ == 0)
{
v___x_3341_ = v___x_3337_;
goto v_reusejp_3340_;
}
else
{
lean_object* v_reuseFailAlloc_3342_; 
v_reuseFailAlloc_3342_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_3342_, 0, v_fileName_3320_);
lean_ctor_set(v_reuseFailAlloc_3342_, 1, v_pos_3321_);
lean_ctor_set(v_reuseFailAlloc_3342_, 2, v_endPos_3322_);
lean_ctor_set(v_reuseFailAlloc_3342_, 3, v_caption_3326_);
lean_ctor_set(v_reuseFailAlloc_3342_, 4, v_data_3327_);
lean_ctor_set_uint8(v_reuseFailAlloc_3342_, sizeof(void*)*5, v_keepFullRange_3323_);
lean_ctor_set_uint8(v_reuseFailAlloc_3342_, sizeof(void*)*5 + 2, v_isSilent_3325_);
v___x_3341_ = v_reuseFailAlloc_3342_;
goto v_reusejp_3340_;
}
v_reusejp_3340_:
{
lean_ctor_set_uint8(v___x_3341_, sizeof(void*)*5 + 1, v___x_3339_);
v___y_3331_ = v___x_3341_;
goto v___jp_3330_;
}
}
}
else
{
v___y_3331_ = v_v_3319_;
goto v___jp_3330_;
}
v___jp_3330_:
{
size_t v___x_3332_; size_t v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; 
v___x_3332_ = ((size_t)1ULL);
v___x_3333_ = lean_usize_add(v_i_3316_, v___x_3332_);
v___x_3334_ = lean_array_uset(v_bs_x27_3329_, v_i_3316_, v___y_3331_);
v___x_3335_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0(v_sz_3315_, v___x_3333_, v___x_3334_);
return v___x_3335_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0___boxed(lean_object* v_sz_3349_, lean_object* v_i_3350_, lean_object* v_bs_3351_){
_start:
{
size_t v_sz_boxed_3352_; size_t v_i_boxed_3353_; lean_object* v_res_3354_; 
v_sz_boxed_3352_ = lean_unbox_usize(v_sz_3349_);
lean_dec(v_sz_3349_);
v_i_boxed_3353_ = lean_unbox_usize(v_i_3350_);
lean_dec(v_i_3350_);
v_res_3354_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0(v_sz_boxed_3352_, v_i_boxed_3353_, v_bs_3351_);
return v_res_3354_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_errorsToWarnings(lean_object* v_log_3359_){
_start:
{
lean_object* v___x_3360_; lean_object* v_unreported_3361_; lean_object* v___x_3363_; uint8_t v_isShared_3364_; uint8_t v_isSharedCheck_3390_; 
v___x_3360_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__1, &l_Lean_instInhabitedMessageLog_default___closed__1_once, _init_l_Lean_instInhabitedMessageLog_default___closed__1);
v_unreported_3361_ = lean_ctor_get(v_log_3359_, 1);
v_isSharedCheck_3390_ = !lean_is_exclusive(v_log_3359_);
if (v_isSharedCheck_3390_ == 0)
{
lean_object* v_unused_3391_; lean_object* v_unused_3392_; 
v_unused_3391_ = lean_ctor_get(v_log_3359_, 2);
lean_dec(v_unused_3391_);
v_unused_3392_ = lean_ctor_get(v_log_3359_, 0);
lean_dec(v_unused_3392_);
v___x_3363_ = v_log_3359_;
v_isShared_3364_ = v_isSharedCheck_3390_;
goto v_resetjp_3362_;
}
else
{
lean_inc(v_unreported_3361_);
lean_dec(v_log_3359_);
v___x_3363_ = lean_box(0);
v_isShared_3364_ = v_isSharedCheck_3390_;
goto v_resetjp_3362_;
}
v_resetjp_3362_:
{
lean_object* v___y_3366_; uint8_t v___x_3386_; 
v___x_3386_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_unreported_3361_);
if (v___x_3386_ == 0)
{
lean_object* v_root_3387_; lean_object* v___x_3388_; 
v_root_3387_ = lean_ctor_get(v_unreported_3361_, 0);
lean_inc_ref(v_root_3387_);
v___x_3388_ = l_Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1(v_root_3387_);
v___y_3366_ = v___x_3388_;
goto v___jp_3365_;
}
else
{
lean_object* v___x_3389_; 
v___x_3389_ = ((lean_object*)(l_Lean_MessageLog_errorsToWarnings___closed__1));
v___y_3366_ = v___x_3389_;
goto v___jp_3365_;
}
v___jp_3365_:
{
lean_object* v_tail_3367_; lean_object* v_size_3368_; size_t v_shift_3369_; lean_object* v_tailOff_3370_; lean_object* v___x_3372_; uint8_t v_isShared_3373_; uint8_t v_isSharedCheck_3384_; 
v_tail_3367_ = lean_ctor_get(v_unreported_3361_, 1);
v_size_3368_ = lean_ctor_get(v_unreported_3361_, 2);
v_shift_3369_ = lean_ctor_get_usize(v_unreported_3361_, 4);
v_tailOff_3370_ = lean_ctor_get(v_unreported_3361_, 3);
v_isSharedCheck_3384_ = !lean_is_exclusive(v_unreported_3361_);
if (v_isSharedCheck_3384_ == 0)
{
lean_object* v_unused_3385_; 
v_unused_3385_ = lean_ctor_get(v_unreported_3361_, 0);
lean_dec(v_unused_3385_);
v___x_3372_ = v_unreported_3361_;
v_isShared_3373_ = v_isSharedCheck_3384_;
goto v_resetjp_3371_;
}
else
{
lean_inc(v_tailOff_3370_);
lean_inc(v_size_3368_);
lean_inc(v_tail_3367_);
lean_dec(v_unreported_3361_);
v___x_3372_ = lean_box(0);
v_isShared_3373_ = v_isSharedCheck_3384_;
goto v_resetjp_3371_;
}
v_resetjp_3371_:
{
size_t v_sz_3374_; size_t v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3378_; 
v_sz_3374_ = lean_array_size(v_tail_3367_);
v___x_3375_ = ((size_t)0ULL);
v___x_3376_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0(v_sz_3374_, v___x_3375_, v_tail_3367_);
if (v_isShared_3373_ == 0)
{
lean_ctor_set(v___x_3372_, 1, v___x_3376_);
lean_ctor_set(v___x_3372_, 0, v___y_3366_);
v___x_3378_ = v___x_3372_;
goto v_reusejp_3377_;
}
else
{
lean_object* v_reuseFailAlloc_3383_; 
v_reuseFailAlloc_3383_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_3383_, 0, v___y_3366_);
lean_ctor_set(v_reuseFailAlloc_3383_, 1, v___x_3376_);
lean_ctor_set(v_reuseFailAlloc_3383_, 2, v_size_3368_);
lean_ctor_set(v_reuseFailAlloc_3383_, 3, v_tailOff_3370_);
lean_ctor_set_usize(v_reuseFailAlloc_3383_, 4, v_shift_3369_);
v___x_3378_ = v_reuseFailAlloc_3383_;
goto v_reusejp_3377_;
}
v_reusejp_3377_:
{
lean_object* v___x_3379_; lean_object* v___x_3381_; 
v___x_3379_ = l_Lean_NameSet_empty;
if (v_isShared_3364_ == 0)
{
lean_ctor_set(v___x_3363_, 2, v___x_3379_);
lean_ctor_set(v___x_3363_, 1, v___x_3378_);
lean_ctor_set(v___x_3363_, 0, v___x_3360_);
v___x_3381_ = v___x_3363_;
goto v_reusejp_3380_;
}
else
{
lean_object* v_reuseFailAlloc_3382_; 
v_reuseFailAlloc_3382_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3382_, 0, v___x_3360_);
lean_ctor_set(v_reuseFailAlloc_3382_, 1, v___x_3378_);
lean_ctor_set(v_reuseFailAlloc_3382_, 2, v___x_3379_);
v___x_3381_ = v_reuseFailAlloc_3382_;
goto v_reusejp_3380_;
}
v_reusejp_3380_:
{
return v___x_3381_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0(size_t v_sz_3393_, size_t v_i_3394_, lean_object* v_bs_3395_){
_start:
{
uint8_t v___x_3396_; 
v___x_3396_ = lean_usize_dec_lt(v_i_3394_, v_sz_3393_);
if (v___x_3396_ == 0)
{
return v_bs_3395_;
}
else
{
lean_object* v_v_3397_; lean_object* v_fileName_3398_; lean_object* v_pos_3399_; lean_object* v_endPos_3400_; uint8_t v_keepFullRange_3401_; uint8_t v_severity_3402_; uint8_t v_isSilent_3403_; lean_object* v_caption_3404_; lean_object* v_data_3405_; lean_object* v___x_3406_; lean_object* v_bs_x27_3407_; lean_object* v___y_3409_; 
v_v_3397_ = lean_array_uget(v_bs_3395_, v_i_3394_);
v_fileName_3398_ = lean_ctor_get(v_v_3397_, 0);
v_pos_3399_ = lean_ctor_get(v_v_3397_, 1);
v_endPos_3400_ = lean_ctor_get(v_v_3397_, 2);
v_keepFullRange_3401_ = lean_ctor_get_uint8(v_v_3397_, sizeof(void*)*5);
v_severity_3402_ = lean_ctor_get_uint8(v_v_3397_, sizeof(void*)*5 + 1);
v_isSilent_3403_ = lean_ctor_get_uint8(v_v_3397_, sizeof(void*)*5 + 2);
v_caption_3404_ = lean_ctor_get(v_v_3397_, 3);
v_data_3405_ = lean_ctor_get(v_v_3397_, 4);
v___x_3406_ = lean_unsigned_to_nat(0u);
v_bs_x27_3407_ = lean_array_uset(v_bs_3395_, v_i_3394_, v___x_3406_);
if (v_severity_3402_ == 2)
{
lean_object* v___x_3415_; uint8_t v_isShared_3416_; uint8_t v_isSharedCheck_3421_; 
lean_inc(v_data_3405_);
lean_inc_ref(v_caption_3404_);
lean_inc(v_endPos_3400_);
lean_inc_ref(v_pos_3399_);
lean_inc_ref(v_fileName_3398_);
v_isSharedCheck_3421_ = !lean_is_exclusive(v_v_3397_);
if (v_isSharedCheck_3421_ == 0)
{
lean_object* v_unused_3422_; lean_object* v_unused_3423_; lean_object* v_unused_3424_; lean_object* v_unused_3425_; lean_object* v_unused_3426_; 
v_unused_3422_ = lean_ctor_get(v_v_3397_, 4);
lean_dec(v_unused_3422_);
v_unused_3423_ = lean_ctor_get(v_v_3397_, 3);
lean_dec(v_unused_3423_);
v_unused_3424_ = lean_ctor_get(v_v_3397_, 2);
lean_dec(v_unused_3424_);
v_unused_3425_ = lean_ctor_get(v_v_3397_, 1);
lean_dec(v_unused_3425_);
v_unused_3426_ = lean_ctor_get(v_v_3397_, 0);
lean_dec(v_unused_3426_);
v___x_3415_ = v_v_3397_;
v_isShared_3416_ = v_isSharedCheck_3421_;
goto v_resetjp_3414_;
}
else
{
lean_dec(v_v_3397_);
v___x_3415_ = lean_box(0);
v_isShared_3416_ = v_isSharedCheck_3421_;
goto v_resetjp_3414_;
}
v_resetjp_3414_:
{
uint8_t v___x_3417_; lean_object* v___x_3419_; 
v___x_3417_ = 0;
if (v_isShared_3416_ == 0)
{
v___x_3419_ = v___x_3415_;
goto v_reusejp_3418_;
}
else
{
lean_object* v_reuseFailAlloc_3420_; 
v_reuseFailAlloc_3420_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_3420_, 0, v_fileName_3398_);
lean_ctor_set(v_reuseFailAlloc_3420_, 1, v_pos_3399_);
lean_ctor_set(v_reuseFailAlloc_3420_, 2, v_endPos_3400_);
lean_ctor_set(v_reuseFailAlloc_3420_, 3, v_caption_3404_);
lean_ctor_set(v_reuseFailAlloc_3420_, 4, v_data_3405_);
lean_ctor_set_uint8(v_reuseFailAlloc_3420_, sizeof(void*)*5, v_keepFullRange_3401_);
lean_ctor_set_uint8(v_reuseFailAlloc_3420_, sizeof(void*)*5 + 2, v_isSilent_3403_);
v___x_3419_ = v_reuseFailAlloc_3420_;
goto v_reusejp_3418_;
}
v_reusejp_3418_:
{
lean_ctor_set_uint8(v___x_3419_, sizeof(void*)*5 + 1, v___x_3417_);
v___y_3409_ = v___x_3419_;
goto v___jp_3408_;
}
}
}
else
{
v___y_3409_ = v_v_3397_;
goto v___jp_3408_;
}
v___jp_3408_:
{
size_t v___x_3410_; size_t v___x_3411_; lean_object* v___x_3412_; 
v___x_3410_ = ((size_t)1ULL);
v___x_3411_ = lean_usize_add(v_i_3394_, v___x_3410_);
v___x_3412_ = lean_array_uset(v_bs_x27_3407_, v_i_3394_, v___y_3409_);
v_i_3394_ = v___x_3411_;
v_bs_3395_ = v___x_3412_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0___boxed(lean_object* v_sz_3427_, lean_object* v_i_3428_, lean_object* v_bs_3429_){
_start:
{
size_t v_sz_boxed_3430_; size_t v_i_boxed_3431_; lean_object* v_res_3432_; 
v_sz_boxed_3430_ = lean_unbox_usize(v_sz_3427_);
lean_dec(v_sz_3427_);
v_i_boxed_3431_ = lean_unbox_usize(v_i_3428_);
lean_dec(v_i_3428_);
v_res_3432_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0(v_sz_boxed_3430_, v_i_boxed_3431_, v_bs_3429_);
return v_res_3432_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__3(size_t v_sz_3433_, size_t v_i_3434_, lean_object* v_bs_3435_){
_start:
{
uint8_t v___x_3436_; 
v___x_3436_ = lean_usize_dec_lt(v_i_3434_, v_sz_3433_);
if (v___x_3436_ == 0)
{
return v_bs_3435_;
}
else
{
lean_object* v_v_3437_; lean_object* v___x_3438_; lean_object* v_bs_x27_3439_; lean_object* v___x_3440_; size_t v___x_3441_; size_t v___x_3442_; lean_object* v___x_3443_; 
v_v_3437_ = lean_array_uget(v_bs_3435_, v_i_3434_);
v___x_3438_ = lean_unsigned_to_nat(0u);
v_bs_x27_3439_ = lean_array_uset(v_bs_3435_, v_i_3434_, v___x_3438_);
v___x_3440_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__2(v_v_3437_);
v___x_3441_ = ((size_t)1ULL);
v___x_3442_ = lean_usize_add(v_i_3434_, v___x_3441_);
v___x_3443_ = lean_array_uset(v_bs_x27_3439_, v_i_3434_, v___x_3440_);
v_i_3434_ = v___x_3442_;
v_bs_3435_ = v___x_3443_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__2(lean_object* v_x_3445_){
_start:
{
if (lean_ptr_tag(v_x_3445_) == 0)
{
lean_object* v_cs_3446_; lean_object* v___x_3448_; uint8_t v_isShared_3449_; uint8_t v_isSharedCheck_3456_; 
v_cs_3446_ = lean_ctor_get(v_x_3445_, 0);
v_isSharedCheck_3456_ = !lean_is_exclusive(v_x_3445_);
if (v_isSharedCheck_3456_ == 0)
{
v___x_3448_ = v_x_3445_;
v_isShared_3449_ = v_isSharedCheck_3456_;
goto v_resetjp_3447_;
}
else
{
lean_inc(v_cs_3446_);
lean_dec(v_x_3445_);
v___x_3448_ = lean_box(0);
v_isShared_3449_ = v_isSharedCheck_3456_;
goto v_resetjp_3447_;
}
v_resetjp_3447_:
{
size_t v_sz_3450_; size_t v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3454_; 
v_sz_3450_ = lean_array_size(v_cs_3446_);
v___x_3451_ = ((size_t)0ULL);
v___x_3452_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__3(v_sz_3450_, v___x_3451_, v_cs_3446_);
if (v_isShared_3449_ == 0)
{
lean_ctor_set(v___x_3448_, 0, v___x_3452_);
v___x_3454_ = v___x_3448_;
goto v_reusejp_3453_;
}
else
{
lean_object* v_reuseFailAlloc_3455_; 
v_reuseFailAlloc_3455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3455_, 0, v___x_3452_);
v___x_3454_ = v_reuseFailAlloc_3455_;
goto v_reusejp_3453_;
}
v_reusejp_3453_:
{
return v___x_3454_;
}
}
}
else
{
lean_object* v_vs_3457_; lean_object* v___x_3459_; uint8_t v_isShared_3460_; uint8_t v_isSharedCheck_3467_; 
v_vs_3457_ = lean_ctor_get(v_x_3445_, 0);
v_isSharedCheck_3467_ = !lean_is_exclusive(v_x_3445_);
if (v_isSharedCheck_3467_ == 0)
{
v___x_3459_ = v_x_3445_;
v_isShared_3460_ = v_isSharedCheck_3467_;
goto v_resetjp_3458_;
}
else
{
lean_inc(v_vs_3457_);
lean_dec(v_x_3445_);
v___x_3459_ = lean_box(0);
v_isShared_3460_ = v_isSharedCheck_3467_;
goto v_resetjp_3458_;
}
v_resetjp_3458_:
{
size_t v_sz_3461_; size_t v___x_3462_; lean_object* v___x_3463_; lean_object* v___x_3465_; 
v_sz_3461_ = lean_array_size(v_vs_3457_);
v___x_3462_ = ((size_t)0ULL);
v___x_3463_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0(v_sz_3461_, v___x_3462_, v_vs_3457_);
if (v_isShared_3460_ == 0)
{
lean_ctor_set(v___x_3459_, 0, v___x_3463_);
v___x_3465_ = v___x_3459_;
goto v_reusejp_3464_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v___x_3463_);
v___x_3465_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3464_;
}
v_reusejp_3464_:
{
return v___x_3465_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__3___boxed(lean_object* v_sz_3468_, lean_object* v_i_3469_, lean_object* v_bs_3470_){
_start:
{
size_t v_sz_boxed_3471_; size_t v_i_boxed_3472_; lean_object* v_res_3473_; 
v_sz_boxed_3471_ = lean_unbox_usize(v_sz_3468_);
lean_dec(v_sz_3468_);
v_i_boxed_3472_ = lean_unbox_usize(v_i_3469_);
lean_dec(v_i_3469_);
v_res_3473_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__3(v_sz_boxed_3471_, v_i_boxed_3472_, v_bs_3470_);
return v_res_3473_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1(lean_object* v_x_3474_){
_start:
{
if (lean_ptr_tag(v_x_3474_) == 0)
{
lean_object* v_cs_3475_; lean_object* v___x_3477_; uint8_t v_isShared_3478_; uint8_t v_isSharedCheck_3485_; 
v_cs_3475_ = lean_ctor_get(v_x_3474_, 0);
v_isSharedCheck_3485_ = !lean_is_exclusive(v_x_3474_);
if (v_isSharedCheck_3485_ == 0)
{
v___x_3477_ = v_x_3474_;
v_isShared_3478_ = v_isSharedCheck_3485_;
goto v_resetjp_3476_;
}
else
{
lean_inc(v_cs_3475_);
lean_dec(v_x_3474_);
v___x_3477_ = lean_box(0);
v_isShared_3478_ = v_isSharedCheck_3485_;
goto v_resetjp_3476_;
}
v_resetjp_3476_:
{
size_t v_sz_3479_; size_t v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3483_; 
v_sz_3479_ = lean_array_size(v_cs_3475_);
v___x_3480_ = ((size_t)0ULL);
v___x_3481_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__3(v_sz_3479_, v___x_3480_, v_cs_3475_);
if (v_isShared_3478_ == 0)
{
lean_ctor_set(v___x_3477_, 0, v___x_3481_);
v___x_3483_ = v___x_3477_;
goto v_reusejp_3482_;
}
else
{
lean_object* v_reuseFailAlloc_3484_; 
v_reuseFailAlloc_3484_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3484_, 0, v___x_3481_);
v___x_3483_ = v_reuseFailAlloc_3484_;
goto v_reusejp_3482_;
}
v_reusejp_3482_:
{
return v___x_3483_;
}
}
}
else
{
lean_object* v_vs_3486_; lean_object* v___x_3488_; uint8_t v_isShared_3489_; uint8_t v_isSharedCheck_3496_; 
v_vs_3486_ = lean_ctor_get(v_x_3474_, 0);
v_isSharedCheck_3496_ = !lean_is_exclusive(v_x_3474_);
if (v_isSharedCheck_3496_ == 0)
{
v___x_3488_ = v_x_3474_;
v_isShared_3489_ = v_isSharedCheck_3496_;
goto v_resetjp_3487_;
}
else
{
lean_inc(v_vs_3486_);
lean_dec(v_x_3474_);
v___x_3488_ = lean_box(0);
v_isShared_3489_ = v_isSharedCheck_3496_;
goto v_resetjp_3487_;
}
v_resetjp_3487_:
{
size_t v_sz_3490_; size_t v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3494_; 
v_sz_3490_ = lean_array_size(v_vs_3486_);
v___x_3491_ = ((size_t)0ULL);
v___x_3492_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0(v_sz_3490_, v___x_3491_, v_vs_3486_);
if (v_isShared_3489_ == 0)
{
lean_ctor_set(v___x_3488_, 0, v___x_3492_);
v___x_3494_ = v___x_3488_;
goto v_reusejp_3493_;
}
else
{
lean_object* v_reuseFailAlloc_3495_; 
v_reuseFailAlloc_3495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3495_, 0, v___x_3492_);
v___x_3494_ = v_reuseFailAlloc_3495_;
goto v_reusejp_3493_;
}
v_reusejp_3493_:
{
return v___x_3494_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0(size_t v_sz_3497_, size_t v_i_3498_, lean_object* v_bs_3499_){
_start:
{
uint8_t v___x_3500_; 
v___x_3500_ = lean_usize_dec_lt(v_i_3498_, v_sz_3497_);
if (v___x_3500_ == 0)
{
return v_bs_3499_;
}
else
{
lean_object* v_v_3501_; lean_object* v_fileName_3502_; lean_object* v_pos_3503_; lean_object* v_endPos_3504_; uint8_t v_keepFullRange_3505_; uint8_t v_severity_3506_; uint8_t v_isSilent_3507_; lean_object* v_caption_3508_; lean_object* v_data_3509_; lean_object* v___x_3510_; lean_object* v_bs_x27_3511_; lean_object* v___y_3513_; 
v_v_3501_ = lean_array_uget(v_bs_3499_, v_i_3498_);
v_fileName_3502_ = lean_ctor_get(v_v_3501_, 0);
v_pos_3503_ = lean_ctor_get(v_v_3501_, 1);
v_endPos_3504_ = lean_ctor_get(v_v_3501_, 2);
v_keepFullRange_3505_ = lean_ctor_get_uint8(v_v_3501_, sizeof(void*)*5);
v_severity_3506_ = lean_ctor_get_uint8(v_v_3501_, sizeof(void*)*5 + 1);
v_isSilent_3507_ = lean_ctor_get_uint8(v_v_3501_, sizeof(void*)*5 + 2);
v_caption_3508_ = lean_ctor_get(v_v_3501_, 3);
v_data_3509_ = lean_ctor_get(v_v_3501_, 4);
v___x_3510_ = lean_unsigned_to_nat(0u);
v_bs_x27_3511_ = lean_array_uset(v_bs_3499_, v_i_3498_, v___x_3510_);
if (v_severity_3506_ == 2)
{
lean_object* v___x_3519_; uint8_t v_isShared_3520_; uint8_t v_isSharedCheck_3525_; 
lean_inc(v_data_3509_);
lean_inc_ref(v_caption_3508_);
lean_inc(v_endPos_3504_);
lean_inc_ref(v_pos_3503_);
lean_inc_ref(v_fileName_3502_);
v_isSharedCheck_3525_ = !lean_is_exclusive(v_v_3501_);
if (v_isSharedCheck_3525_ == 0)
{
lean_object* v_unused_3526_; lean_object* v_unused_3527_; lean_object* v_unused_3528_; lean_object* v_unused_3529_; lean_object* v_unused_3530_; 
v_unused_3526_ = lean_ctor_get(v_v_3501_, 4);
lean_dec(v_unused_3526_);
v_unused_3527_ = lean_ctor_get(v_v_3501_, 3);
lean_dec(v_unused_3527_);
v_unused_3528_ = lean_ctor_get(v_v_3501_, 2);
lean_dec(v_unused_3528_);
v_unused_3529_ = lean_ctor_get(v_v_3501_, 1);
lean_dec(v_unused_3529_);
v_unused_3530_ = lean_ctor_get(v_v_3501_, 0);
lean_dec(v_unused_3530_);
v___x_3519_ = v_v_3501_;
v_isShared_3520_ = v_isSharedCheck_3525_;
goto v_resetjp_3518_;
}
else
{
lean_dec(v_v_3501_);
v___x_3519_ = lean_box(0);
v_isShared_3520_ = v_isSharedCheck_3525_;
goto v_resetjp_3518_;
}
v_resetjp_3518_:
{
uint8_t v___x_3521_; lean_object* v___x_3523_; 
v___x_3521_ = 0;
if (v_isShared_3520_ == 0)
{
v___x_3523_ = v___x_3519_;
goto v_reusejp_3522_;
}
else
{
lean_object* v_reuseFailAlloc_3524_; 
v_reuseFailAlloc_3524_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_3524_, 0, v_fileName_3502_);
lean_ctor_set(v_reuseFailAlloc_3524_, 1, v_pos_3503_);
lean_ctor_set(v_reuseFailAlloc_3524_, 2, v_endPos_3504_);
lean_ctor_set(v_reuseFailAlloc_3524_, 3, v_caption_3508_);
lean_ctor_set(v_reuseFailAlloc_3524_, 4, v_data_3509_);
lean_ctor_set_uint8(v_reuseFailAlloc_3524_, sizeof(void*)*5, v_keepFullRange_3505_);
lean_ctor_set_uint8(v_reuseFailAlloc_3524_, sizeof(void*)*5 + 2, v_isSilent_3507_);
v___x_3523_ = v_reuseFailAlloc_3524_;
goto v_reusejp_3522_;
}
v_reusejp_3522_:
{
lean_ctor_set_uint8(v___x_3523_, sizeof(void*)*5 + 1, v___x_3521_);
v___y_3513_ = v___x_3523_;
goto v___jp_3512_;
}
}
}
else
{
v___y_3513_ = v_v_3501_;
goto v___jp_3512_;
}
v___jp_3512_:
{
size_t v___x_3514_; size_t v___x_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; 
v___x_3514_ = ((size_t)1ULL);
v___x_3515_ = lean_usize_add(v_i_3498_, v___x_3514_);
v___x_3516_ = lean_array_uset(v_bs_x27_3511_, v_i_3498_, v___y_3513_);
v___x_3517_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0(v_sz_3497_, v___x_3515_, v___x_3516_);
return v___x_3517_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0___boxed(lean_object* v_sz_3531_, lean_object* v_i_3532_, lean_object* v_bs_3533_){
_start:
{
size_t v_sz_boxed_3534_; size_t v_i_boxed_3535_; lean_object* v_res_3536_; 
v_sz_boxed_3534_ = lean_unbox_usize(v_sz_3531_);
lean_dec(v_sz_3531_);
v_i_boxed_3535_ = lean_unbox_usize(v_i_3532_);
lean_dec(v_i_3532_);
v_res_3536_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0(v_sz_boxed_3534_, v_i_boxed_3535_, v_bs_3533_);
return v_res_3536_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_errorsToInfos(lean_object* v_log_3537_){
_start:
{
lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v_unreported_3541_; lean_object* v___x_3543_; uint8_t v_isShared_3544_; uint8_t v_isSharedCheck_3570_; 
v___x_3538_ = lean_unsigned_to_nat(32u);
v___x_3539_ = lean_mk_empty_array_with_capacity(v___x_3538_);
lean_dec_ref(v___x_3539_);
v___x_3540_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__1, &l_Lean_instInhabitedMessageLog_default___closed__1_once, _init_l_Lean_instInhabitedMessageLog_default___closed__1);
v_unreported_3541_ = lean_ctor_get(v_log_3537_, 1);
v_isSharedCheck_3570_ = !lean_is_exclusive(v_log_3537_);
if (v_isSharedCheck_3570_ == 0)
{
lean_object* v_unused_3571_; lean_object* v_unused_3572_; 
v_unused_3571_ = lean_ctor_get(v_log_3537_, 2);
lean_dec(v_unused_3571_);
v_unused_3572_ = lean_ctor_get(v_log_3537_, 0);
lean_dec(v_unused_3572_);
v___x_3543_ = v_log_3537_;
v_isShared_3544_ = v_isSharedCheck_3570_;
goto v_resetjp_3542_;
}
else
{
lean_inc(v_unreported_3541_);
lean_dec(v_log_3537_);
v___x_3543_ = lean_box(0);
v_isShared_3544_ = v_isSharedCheck_3570_;
goto v_resetjp_3542_;
}
v_resetjp_3542_:
{
lean_object* v___y_3546_; uint8_t v___x_3566_; 
v___x_3566_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_unreported_3541_);
if (v___x_3566_ == 0)
{
lean_object* v_root_3567_; lean_object* v___x_3568_; 
v_root_3567_ = lean_ctor_get(v_unreported_3541_, 0);
lean_inc_ref(v_root_3567_);
v___x_3568_ = l_Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1(v_root_3567_);
v___y_3546_ = v___x_3568_;
goto v___jp_3545_;
}
else
{
lean_object* v___x_3569_; 
v___x_3569_ = ((lean_object*)(l_Lean_MessageLog_errorsToWarnings___closed__1));
v___y_3546_ = v___x_3569_;
goto v___jp_3545_;
}
v___jp_3545_:
{
lean_object* v_tail_3547_; lean_object* v_size_3548_; size_t v_shift_3549_; lean_object* v_tailOff_3550_; lean_object* v___x_3552_; uint8_t v_isShared_3553_; uint8_t v_isSharedCheck_3564_; 
v_tail_3547_ = lean_ctor_get(v_unreported_3541_, 1);
v_size_3548_ = lean_ctor_get(v_unreported_3541_, 2);
v_shift_3549_ = lean_ctor_get_usize(v_unreported_3541_, 4);
v_tailOff_3550_ = lean_ctor_get(v_unreported_3541_, 3);
v_isSharedCheck_3564_ = !lean_is_exclusive(v_unreported_3541_);
if (v_isSharedCheck_3564_ == 0)
{
lean_object* v_unused_3565_; 
v_unused_3565_ = lean_ctor_get(v_unreported_3541_, 0);
lean_dec(v_unused_3565_);
v___x_3552_ = v_unreported_3541_;
v_isShared_3553_ = v_isSharedCheck_3564_;
goto v_resetjp_3551_;
}
else
{
lean_inc(v_tailOff_3550_);
lean_inc(v_size_3548_);
lean_inc(v_tail_3547_);
lean_dec(v_unreported_3541_);
v___x_3552_ = lean_box(0);
v_isShared_3553_ = v_isSharedCheck_3564_;
goto v_resetjp_3551_;
}
v_resetjp_3551_:
{
size_t v_sz_3554_; size_t v___x_3555_; lean_object* v___x_3556_; lean_object* v___x_3558_; 
v_sz_3554_ = lean_array_size(v_tail_3547_);
v___x_3555_ = ((size_t)0ULL);
v___x_3556_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0(v_sz_3554_, v___x_3555_, v_tail_3547_);
if (v_isShared_3553_ == 0)
{
lean_ctor_set(v___x_3552_, 1, v___x_3556_);
lean_ctor_set(v___x_3552_, 0, v___y_3546_);
v___x_3558_ = v___x_3552_;
goto v_reusejp_3557_;
}
else
{
lean_object* v_reuseFailAlloc_3563_; 
v_reuseFailAlloc_3563_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_3563_, 0, v___y_3546_);
lean_ctor_set(v_reuseFailAlloc_3563_, 1, v___x_3556_);
lean_ctor_set(v_reuseFailAlloc_3563_, 2, v_size_3548_);
lean_ctor_set(v_reuseFailAlloc_3563_, 3, v_tailOff_3550_);
lean_ctor_set_usize(v_reuseFailAlloc_3563_, 4, v_shift_3549_);
v___x_3558_ = v_reuseFailAlloc_3563_;
goto v_reusejp_3557_;
}
v_reusejp_3557_:
{
lean_object* v___x_3559_; lean_object* v___x_3561_; 
v___x_3559_ = l_Lean_NameSet_empty;
if (v_isShared_3544_ == 0)
{
lean_ctor_set(v___x_3543_, 2, v___x_3559_);
lean_ctor_set(v___x_3543_, 1, v___x_3558_);
lean_ctor_set(v___x_3543_, 0, v___x_3540_);
v___x_3561_ = v___x_3543_;
goto v_reusejp_3560_;
}
else
{
lean_object* v_reuseFailAlloc_3562_; 
v_reuseFailAlloc_3562_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3562_, 0, v___x_3540_);
lean_ctor_set(v_reuseFailAlloc_3562_, 1, v___x_3558_);
lean_ctor_set(v_reuseFailAlloc_3562_, 2, v___x_3559_);
v___x_3561_ = v_reuseFailAlloc_3562_;
goto v_reusejp_3560_;
}
v_reusejp_3560_:
{
return v___x_3561_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(lean_object* v_as_3573_, size_t v_i_3574_, size_t v_stop_3575_, lean_object* v_b_3576_){
_start:
{
lean_object* v___y_3578_; uint8_t v___x_3582_; 
v___x_3582_ = lean_usize_dec_eq(v_i_3574_, v_stop_3575_);
if (v___x_3582_ == 0)
{
lean_object* v___x_3583_; uint8_t v_severity_3584_; 
v___x_3583_ = lean_array_uget_borrowed(v_as_3573_, v_i_3574_);
v_severity_3584_ = lean_ctor_get_uint8(v___x_3583_, sizeof(void*)*5 + 1);
if (v_severity_3584_ == 0)
{
lean_object* v___x_3585_; 
lean_inc(v___x_3583_);
v___x_3585_ = l_Lean_PersistentArray_push___redArg(v_b_3576_, v___x_3583_);
v___y_3578_ = v___x_3585_;
goto v___jp_3577_;
}
else
{
v___y_3578_ = v_b_3576_;
goto v___jp_3577_;
}
}
else
{
return v_b_3576_;
}
v___jp_3577_:
{
size_t v___x_3579_; size_t v___x_3580_; 
v___x_3579_ = ((size_t)1ULL);
v___x_3580_ = lean_usize_add(v_i_3574_, v___x_3579_);
v_i_3574_ = v___x_3580_;
v_b_3576_ = v___y_3578_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1___boxed(lean_object* v_as_3586_, lean_object* v_i_3587_, lean_object* v_stop_3588_, lean_object* v_b_3589_){
_start:
{
size_t v_i_boxed_3590_; size_t v_stop_boxed_3591_; lean_object* v_res_3592_; 
v_i_boxed_3590_ = lean_unbox_usize(v_i_3587_);
lean_dec(v_i_3587_);
v_stop_boxed_3591_ = lean_unbox_usize(v_stop_3588_);
lean_dec(v_stop_3588_);
v_res_3592_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(v_as_3586_, v_i_boxed_3590_, v_stop_boxed_3591_, v_b_3589_);
lean_dec_ref(v_as_3586_);
return v_res_3592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__2(lean_object* v_x_3593_, lean_object* v_x_3594_){
_start:
{
if (lean_ptr_tag(v_x_3593_) == 0)
{
lean_object* v_cs_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; uint8_t v___x_3598_; 
v_cs_3595_ = lean_ctor_get(v_x_3593_, 0);
v___x_3596_ = lean_unsigned_to_nat(0u);
v___x_3597_ = lean_array_get_size(v_cs_3595_);
v___x_3598_ = lean_nat_dec_lt(v___x_3596_, v___x_3597_);
if (v___x_3598_ == 0)
{
return v_x_3594_;
}
else
{
size_t v___x_3599_; size_t v___x_3600_; lean_object* v___x_3601_; 
v___x_3599_ = ((size_t)0ULL);
v___x_3600_ = lean_usize_of_nat(v___x_3597_);
v___x_3601_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0_spec__1(v_cs_3595_, v___x_3599_, v___x_3600_, v_x_3594_);
return v___x_3601_;
}
}
else
{
lean_object* v_vs_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; uint8_t v___x_3605_; 
v_vs_3602_ = lean_ctor_get(v_x_3593_, 0);
v___x_3603_ = lean_unsigned_to_nat(0u);
v___x_3604_ = lean_array_get_size(v_vs_3602_);
v___x_3605_ = lean_nat_dec_lt(v___x_3603_, v___x_3604_);
if (v___x_3605_ == 0)
{
return v_x_3594_;
}
else
{
size_t v___x_3606_; size_t v___x_3607_; lean_object* v___x_3608_; 
v___x_3606_ = ((size_t)0ULL);
v___x_3607_ = lean_usize_of_nat(v___x_3604_);
v___x_3608_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(v_vs_3602_, v___x_3606_, v___x_3607_, v_x_3594_);
return v___x_3608_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0_spec__1(lean_object* v_as_3609_, size_t v_i_3610_, size_t v_stop_3611_, lean_object* v_b_3612_){
_start:
{
uint8_t v___x_3613_; 
v___x_3613_ = lean_usize_dec_eq(v_i_3610_, v_stop_3611_);
if (v___x_3613_ == 0)
{
lean_object* v___x_3614_; lean_object* v___x_3615_; size_t v___x_3616_; size_t v___x_3617_; 
v___x_3614_ = lean_array_uget_borrowed(v_as_3609_, v_i_3610_);
v___x_3615_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__2(v___x_3614_, v_b_3612_);
v___x_3616_ = ((size_t)1ULL);
v___x_3617_ = lean_usize_add(v_i_3610_, v___x_3616_);
v_i_3610_ = v___x_3617_;
v_b_3612_ = v___x_3615_;
goto _start;
}
else
{
return v_b_3612_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0_spec__1___boxed(lean_object* v_as_3619_, lean_object* v_i_3620_, lean_object* v_stop_3621_, lean_object* v_b_3622_){
_start:
{
size_t v_i_boxed_3623_; size_t v_stop_boxed_3624_; lean_object* v_res_3625_; 
v_i_boxed_3623_ = lean_unbox_usize(v_i_3620_);
lean_dec(v_i_3620_);
v_stop_boxed_3624_ = lean_unbox_usize(v_stop_3621_);
lean_dec(v_stop_3621_);
v_res_3625_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0_spec__1(v_as_3619_, v_i_boxed_3623_, v_stop_boxed_3624_, v_b_3622_);
lean_dec_ref(v_as_3619_);
return v_res_3625_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__2___boxed(lean_object* v_x_3626_, lean_object* v_x_3627_){
_start:
{
lean_object* v_res_3628_; 
v_res_3628_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__2(v_x_3626_, v_x_3627_);
lean_dec_ref(v_x_3626_);
return v_res_3628_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3629_; 
v___x_3629_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_3629_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0(lean_object* v_x_3630_, size_t v_x_3631_, size_t v_x_3632_, lean_object* v_x_3633_){
_start:
{
if (lean_ptr_tag(v_x_3630_) == 0)
{
lean_object* v_cs_3634_; lean_object* v___x_3635_; size_t v___x_3636_; lean_object* v_j_3637_; lean_object* v___x_3638_; size_t v___x_3639_; size_t v___x_3640_; size_t v___x_3641_; size_t v___x_3642_; size_t v___x_3643_; size_t v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; uint8_t v___x_3649_; 
v_cs_3634_ = lean_ctor_get(v_x_3630_, 0);
v___x_3635_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0);
v___x_3636_ = lean_usize_shift_right(v_x_3631_, v_x_3632_);
v_j_3637_ = lean_usize_to_nat(v___x_3636_);
v___x_3638_ = lean_array_get_borrowed(v___x_3635_, v_cs_3634_, v_j_3637_);
v___x_3639_ = ((size_t)1ULL);
v___x_3640_ = lean_usize_shift_left(v___x_3639_, v_x_3632_);
v___x_3641_ = lean_usize_sub(v___x_3640_, v___x_3639_);
v___x_3642_ = lean_usize_land(v_x_3631_, v___x_3641_);
v___x_3643_ = ((size_t)5ULL);
v___x_3644_ = lean_usize_sub(v_x_3632_, v___x_3643_);
v___x_3645_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0(v___x_3638_, v___x_3642_, v___x_3644_, v_x_3633_);
v___x_3646_ = lean_unsigned_to_nat(1u);
v___x_3647_ = lean_nat_add(v_j_3637_, v___x_3646_);
lean_dec(v_j_3637_);
v___x_3648_ = lean_array_get_size(v_cs_3634_);
v___x_3649_ = lean_nat_dec_lt(v___x_3647_, v___x_3648_);
if (v___x_3649_ == 0)
{
lean_dec(v___x_3647_);
return v___x_3645_;
}
else
{
size_t v___x_3650_; size_t v___x_3651_; lean_object* v___x_3652_; 
v___x_3650_ = lean_usize_of_nat(v___x_3647_);
lean_dec(v___x_3647_);
v___x_3651_ = lean_usize_of_nat(v___x_3648_);
v___x_3652_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0_spec__1(v_cs_3634_, v___x_3650_, v___x_3651_, v___x_3645_);
return v___x_3652_;
}
}
else
{
lean_object* v_vs_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; uint8_t v___x_3656_; 
v_vs_3653_ = lean_ctor_get(v_x_3630_, 0);
v___x_3654_ = lean_usize_to_nat(v_x_3631_);
v___x_3655_ = lean_array_get_size(v_vs_3653_);
v___x_3656_ = lean_nat_dec_lt(v___x_3654_, v___x_3655_);
if (v___x_3656_ == 0)
{
lean_dec(v___x_3654_);
return v_x_3633_;
}
else
{
size_t v___x_3657_; size_t v___x_3658_; lean_object* v___x_3659_; 
v___x_3657_ = lean_usize_of_nat(v___x_3654_);
lean_dec(v___x_3654_);
v___x_3658_ = lean_usize_of_nat(v___x_3655_);
v___x_3659_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(v_vs_3653_, v___x_3657_, v___x_3658_, v_x_3633_);
return v___x_3659_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___boxed(lean_object* v_x_3660_, lean_object* v_x_3661_, lean_object* v_x_3662_, lean_object* v_x_3663_){
_start:
{
size_t v_x_710__boxed_3664_; size_t v_x_711__boxed_3665_; lean_object* v_res_3666_; 
v_x_710__boxed_3664_ = lean_unbox_usize(v_x_3661_);
lean_dec(v_x_3661_);
v_x_711__boxed_3665_ = lean_unbox_usize(v_x_3662_);
lean_dec(v_x_3662_);
v_res_3666_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0(v_x_3660_, v_x_710__boxed_3664_, v_x_711__boxed_3665_, v_x_3663_);
lean_dec_ref(v_x_3660_);
return v_res_3666_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0(lean_object* v_t_3667_, lean_object* v_init_3668_, lean_object* v_start_3669_){
_start:
{
lean_object* v___x_3670_; uint8_t v___x_3671_; 
v___x_3670_ = lean_unsigned_to_nat(0u);
v___x_3671_ = lean_nat_dec_eq(v_start_3669_, v___x_3670_);
if (v___x_3671_ == 0)
{
lean_object* v_root_3672_; lean_object* v_tail_3673_; size_t v_shift_3674_; lean_object* v_tailOff_3675_; uint8_t v___x_3676_; 
v_root_3672_ = lean_ctor_get(v_t_3667_, 0);
v_tail_3673_ = lean_ctor_get(v_t_3667_, 1);
v_shift_3674_ = lean_ctor_get_usize(v_t_3667_, 4);
v_tailOff_3675_ = lean_ctor_get(v_t_3667_, 3);
v___x_3676_ = lean_nat_dec_le(v_tailOff_3675_, v_start_3669_);
if (v___x_3676_ == 0)
{
size_t v___x_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; uint8_t v___x_3680_; 
v___x_3677_ = lean_usize_of_nat(v_start_3669_);
v___x_3678_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0(v_root_3672_, v___x_3677_, v_shift_3674_, v_init_3668_);
v___x_3679_ = lean_array_get_size(v_tail_3673_);
v___x_3680_ = lean_nat_dec_lt(v___x_3670_, v___x_3679_);
if (v___x_3680_ == 0)
{
return v___x_3678_;
}
else
{
size_t v___x_3681_; size_t v___x_3682_; lean_object* v___x_3683_; 
v___x_3681_ = ((size_t)0ULL);
v___x_3682_ = lean_usize_of_nat(v___x_3679_);
v___x_3683_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(v_tail_3673_, v___x_3681_, v___x_3682_, v___x_3678_);
return v___x_3683_;
}
}
else
{
lean_object* v___x_3684_; lean_object* v___x_3685_; uint8_t v___x_3686_; 
v___x_3684_ = lean_nat_sub(v_start_3669_, v_tailOff_3675_);
v___x_3685_ = lean_array_get_size(v_tail_3673_);
v___x_3686_ = lean_nat_dec_lt(v___x_3684_, v___x_3685_);
if (v___x_3686_ == 0)
{
lean_dec(v___x_3684_);
return v_init_3668_;
}
else
{
size_t v___x_3687_; size_t v___x_3688_; lean_object* v___x_3689_; 
v___x_3687_ = lean_usize_of_nat(v___x_3684_);
lean_dec(v___x_3684_);
v___x_3688_ = lean_usize_of_nat(v___x_3685_);
v___x_3689_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(v_tail_3673_, v___x_3687_, v___x_3688_, v_init_3668_);
return v___x_3689_;
}
}
}
else
{
lean_object* v_root_3690_; lean_object* v_tail_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; uint8_t v___x_3694_; 
v_root_3690_ = lean_ctor_get(v_t_3667_, 0);
v_tail_3691_ = lean_ctor_get(v_t_3667_, 1);
v___x_3692_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__2(v_root_3690_, v_init_3668_);
v___x_3693_ = lean_array_get_size(v_tail_3691_);
v___x_3694_ = lean_nat_dec_lt(v___x_3670_, v___x_3693_);
if (v___x_3694_ == 0)
{
return v___x_3692_;
}
else
{
size_t v___x_3695_; size_t v___x_3696_; lean_object* v___x_3697_; 
v___x_3695_ = ((size_t)0ULL);
v___x_3696_ = lean_usize_of_nat(v___x_3693_);
v___x_3697_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(v_tail_3691_, v___x_3695_, v___x_3696_, v___x_3692_);
return v___x_3697_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0___boxed(lean_object* v_t_3698_, lean_object* v_init_3699_, lean_object* v_start_3700_){
_start:
{
lean_object* v_res_3701_; 
v_res_3701_ = l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0(v_t_3698_, v_init_3699_, v_start_3700_);
lean_dec(v_start_3700_);
lean_dec_ref(v_t_3698_);
return v_res_3701_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_getInfoMessages(lean_object* v_log_3702_){
_start:
{
lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v_unreported_3707_; lean_object* v___x_3709_; uint8_t v_isShared_3710_; uint8_t v_isSharedCheck_3716_; 
v___x_3703_ = lean_unsigned_to_nat(32u);
v___x_3704_ = lean_mk_empty_array_with_capacity(v___x_3703_);
lean_dec_ref(v___x_3704_);
v___x_3705_ = lean_unsigned_to_nat(0u);
v___x_3706_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__1, &l_Lean_instInhabitedMessageLog_default___closed__1_once, _init_l_Lean_instInhabitedMessageLog_default___closed__1);
v_unreported_3707_ = lean_ctor_get(v_log_3702_, 1);
v_isSharedCheck_3716_ = !lean_is_exclusive(v_log_3702_);
if (v_isSharedCheck_3716_ == 0)
{
lean_object* v_unused_3717_; lean_object* v_unused_3718_; 
v_unused_3717_ = lean_ctor_get(v_log_3702_, 2);
lean_dec(v_unused_3717_);
v_unused_3718_ = lean_ctor_get(v_log_3702_, 0);
lean_dec(v_unused_3718_);
v___x_3709_ = v_log_3702_;
v_isShared_3710_ = v_isSharedCheck_3716_;
goto v_resetjp_3708_;
}
else
{
lean_inc(v_unreported_3707_);
lean_dec(v_log_3702_);
v___x_3709_ = lean_box(0);
v_isShared_3710_ = v_isSharedCheck_3716_;
goto v_resetjp_3708_;
}
v_resetjp_3708_:
{
lean_object* v___x_3711_; lean_object* v___x_3712_; lean_object* v___x_3714_; 
v___x_3711_ = l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0(v_unreported_3707_, v___x_3706_, v___x_3705_);
lean_dec_ref(v_unreported_3707_);
v___x_3712_ = l_Lean_NameSet_empty;
if (v_isShared_3710_ == 0)
{
lean_ctor_set(v___x_3709_, 2, v___x_3712_);
lean_ctor_set(v___x_3709_, 1, v___x_3711_);
lean_ctor_set(v___x_3709_, 0, v___x_3706_);
v___x_3714_ = v___x_3709_;
goto v_reusejp_3713_;
}
else
{
lean_object* v_reuseFailAlloc_3715_; 
v_reuseFailAlloc_3715_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3715_, 0, v___x_3706_);
lean_ctor_set(v_reuseFailAlloc_3715_, 1, v___x_3711_);
lean_ctor_set(v_reuseFailAlloc_3715_, 2, v___x_3712_);
v___x_3714_ = v_reuseFailAlloc_3715_;
goto v_reusejp_3713_;
}
v_reusejp_3713_:
{
return v___x_3714_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(lean_object* v_as_3719_, size_t v_i_3720_, size_t v_stop_3721_, lean_object* v_b_3722_){
_start:
{
lean_object* v___y_3724_; uint8_t v___x_3728_; 
v___x_3728_ = lean_usize_dec_eq(v_i_3720_, v_stop_3721_);
if (v___x_3728_ == 0)
{
lean_object* v___x_3729_; uint8_t v_severity_3730_; 
v___x_3729_ = lean_array_uget_borrowed(v_as_3719_, v_i_3720_);
v_severity_3730_ = lean_ctor_get_uint8(v___x_3729_, sizeof(void*)*5 + 1);
if (v_severity_3730_ == 1)
{
lean_object* v___x_3731_; 
lean_inc(v___x_3729_);
v___x_3731_ = l_Lean_PersistentArray_push___redArg(v_b_3722_, v___x_3729_);
v___y_3724_ = v___x_3731_;
goto v___jp_3723_;
}
else
{
v___y_3724_ = v_b_3722_;
goto v___jp_3723_;
}
}
else
{
return v_b_3722_;
}
v___jp_3723_:
{
size_t v___x_3725_; size_t v___x_3726_; 
v___x_3725_ = ((size_t)1ULL);
v___x_3726_ = lean_usize_add(v_i_3720_, v___x_3725_);
v_i_3720_ = v___x_3726_;
v_b_3722_ = v___y_3724_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1___boxed(lean_object* v_as_3732_, lean_object* v_i_3733_, lean_object* v_stop_3734_, lean_object* v_b_3735_){
_start:
{
size_t v_i_boxed_3736_; size_t v_stop_boxed_3737_; lean_object* v_res_3738_; 
v_i_boxed_3736_ = lean_unbox_usize(v_i_3733_);
lean_dec(v_i_3733_);
v_stop_boxed_3737_ = lean_unbox_usize(v_stop_3734_);
lean_dec(v_stop_3734_);
v_res_3738_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(v_as_3732_, v_i_boxed_3736_, v_stop_boxed_3737_, v_b_3735_);
lean_dec_ref(v_as_3732_);
return v_res_3738_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__2(lean_object* v_x_3739_, lean_object* v_x_3740_){
_start:
{
if (lean_ptr_tag(v_x_3739_) == 0)
{
lean_object* v_cs_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; uint8_t v___x_3744_; 
v_cs_3741_ = lean_ctor_get(v_x_3739_, 0);
v___x_3742_ = lean_unsigned_to_nat(0u);
v___x_3743_ = lean_array_get_size(v_cs_3741_);
v___x_3744_ = lean_nat_dec_lt(v___x_3742_, v___x_3743_);
if (v___x_3744_ == 0)
{
return v_x_3740_;
}
else
{
size_t v___x_3745_; size_t v___x_3746_; lean_object* v___x_3747_; 
v___x_3745_ = ((size_t)0ULL);
v___x_3746_ = lean_usize_of_nat(v___x_3743_);
v___x_3747_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0_spec__1(v_cs_3741_, v___x_3745_, v___x_3746_, v_x_3740_);
return v___x_3747_;
}
}
else
{
lean_object* v_vs_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; uint8_t v___x_3751_; 
v_vs_3748_ = lean_ctor_get(v_x_3739_, 0);
v___x_3749_ = lean_unsigned_to_nat(0u);
v___x_3750_ = lean_array_get_size(v_vs_3748_);
v___x_3751_ = lean_nat_dec_lt(v___x_3749_, v___x_3750_);
if (v___x_3751_ == 0)
{
return v_x_3740_;
}
else
{
size_t v___x_3752_; size_t v___x_3753_; lean_object* v___x_3754_; 
v___x_3752_ = ((size_t)0ULL);
v___x_3753_ = lean_usize_of_nat(v___x_3750_);
v___x_3754_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(v_vs_3748_, v___x_3752_, v___x_3753_, v_x_3740_);
return v___x_3754_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0_spec__1(lean_object* v_as_3755_, size_t v_i_3756_, size_t v_stop_3757_, lean_object* v_b_3758_){
_start:
{
uint8_t v___x_3759_; 
v___x_3759_ = lean_usize_dec_eq(v_i_3756_, v_stop_3757_);
if (v___x_3759_ == 0)
{
lean_object* v___x_3760_; lean_object* v___x_3761_; size_t v___x_3762_; size_t v___x_3763_; 
v___x_3760_ = lean_array_uget_borrowed(v_as_3755_, v_i_3756_);
v___x_3761_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__2(v___x_3760_, v_b_3758_);
v___x_3762_ = ((size_t)1ULL);
v___x_3763_ = lean_usize_add(v_i_3756_, v___x_3762_);
v_i_3756_ = v___x_3763_;
v_b_3758_ = v___x_3761_;
goto _start;
}
else
{
return v_b_3758_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0_spec__1___boxed(lean_object* v_as_3765_, lean_object* v_i_3766_, lean_object* v_stop_3767_, lean_object* v_b_3768_){
_start:
{
size_t v_i_boxed_3769_; size_t v_stop_boxed_3770_; lean_object* v_res_3771_; 
v_i_boxed_3769_ = lean_unbox_usize(v_i_3766_);
lean_dec(v_i_3766_);
v_stop_boxed_3770_ = lean_unbox_usize(v_stop_3767_);
lean_dec(v_stop_3767_);
v_res_3771_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0_spec__1(v_as_3765_, v_i_boxed_3769_, v_stop_boxed_3770_, v_b_3768_);
lean_dec_ref(v_as_3765_);
return v_res_3771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__2___boxed(lean_object* v_x_3772_, lean_object* v_x_3773_){
_start:
{
lean_object* v_res_3774_; 
v_res_3774_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__2(v_x_3772_, v_x_3773_);
lean_dec_ref(v_x_3772_);
return v_res_3774_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0(lean_object* v_x_3775_, size_t v_x_3776_, size_t v_x_3777_, lean_object* v_x_3778_){
_start:
{
if (lean_ptr_tag(v_x_3775_) == 0)
{
lean_object* v_cs_3779_; lean_object* v___x_3780_; size_t v___x_3781_; lean_object* v_j_3782_; lean_object* v___x_3783_; size_t v___x_3784_; size_t v___x_3785_; size_t v___x_3786_; size_t v___x_3787_; size_t v___x_3788_; size_t v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; uint8_t v___x_3794_; 
v_cs_3779_ = lean_ctor_get(v_x_3775_, 0);
v___x_3780_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0);
v___x_3781_ = lean_usize_shift_right(v_x_3776_, v_x_3777_);
v_j_3782_ = lean_usize_to_nat(v___x_3781_);
v___x_3783_ = lean_array_get_borrowed(v___x_3780_, v_cs_3779_, v_j_3782_);
v___x_3784_ = ((size_t)1ULL);
v___x_3785_ = lean_usize_shift_left(v___x_3784_, v_x_3777_);
v___x_3786_ = lean_usize_sub(v___x_3785_, v___x_3784_);
v___x_3787_ = lean_usize_land(v_x_3776_, v___x_3786_);
v___x_3788_ = ((size_t)5ULL);
v___x_3789_ = lean_usize_sub(v_x_3777_, v___x_3788_);
v___x_3790_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0(v___x_3783_, v___x_3787_, v___x_3789_, v_x_3778_);
v___x_3791_ = lean_unsigned_to_nat(1u);
v___x_3792_ = lean_nat_add(v_j_3782_, v___x_3791_);
lean_dec(v_j_3782_);
v___x_3793_ = lean_array_get_size(v_cs_3779_);
v___x_3794_ = lean_nat_dec_lt(v___x_3792_, v___x_3793_);
if (v___x_3794_ == 0)
{
lean_dec(v___x_3792_);
return v___x_3790_;
}
else
{
size_t v___x_3795_; size_t v___x_3796_; lean_object* v___x_3797_; 
v___x_3795_ = lean_usize_of_nat(v___x_3792_);
lean_dec(v___x_3792_);
v___x_3796_ = lean_usize_of_nat(v___x_3793_);
v___x_3797_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0_spec__1(v_cs_3779_, v___x_3795_, v___x_3796_, v___x_3790_);
return v___x_3797_;
}
}
else
{
lean_object* v_vs_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; uint8_t v___x_3801_; 
v_vs_3798_ = lean_ctor_get(v_x_3775_, 0);
v___x_3799_ = lean_usize_to_nat(v_x_3776_);
v___x_3800_ = lean_array_get_size(v_vs_3798_);
v___x_3801_ = lean_nat_dec_lt(v___x_3799_, v___x_3800_);
if (v___x_3801_ == 0)
{
lean_dec(v___x_3799_);
return v_x_3778_;
}
else
{
size_t v___x_3802_; size_t v___x_3803_; lean_object* v___x_3804_; 
v___x_3802_ = lean_usize_of_nat(v___x_3799_);
lean_dec(v___x_3799_);
v___x_3803_ = lean_usize_of_nat(v___x_3800_);
v___x_3804_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(v_vs_3798_, v___x_3802_, v___x_3803_, v_x_3778_);
return v___x_3804_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0___boxed(lean_object* v_x_3805_, lean_object* v_x_3806_, lean_object* v_x_3807_, lean_object* v_x_3808_){
_start:
{
size_t v_x_709__boxed_3809_; size_t v_x_710__boxed_3810_; lean_object* v_res_3811_; 
v_x_709__boxed_3809_ = lean_unbox_usize(v_x_3806_);
lean_dec(v_x_3806_);
v_x_710__boxed_3810_ = lean_unbox_usize(v_x_3807_);
lean_dec(v_x_3807_);
v_res_3811_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0(v_x_3805_, v_x_709__boxed_3809_, v_x_710__boxed_3810_, v_x_3808_);
lean_dec_ref(v_x_3805_);
return v_res_3811_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0(lean_object* v_t_3812_, lean_object* v_init_3813_, lean_object* v_start_3814_){
_start:
{
lean_object* v___x_3815_; uint8_t v___x_3816_; 
v___x_3815_ = lean_unsigned_to_nat(0u);
v___x_3816_ = lean_nat_dec_eq(v_start_3814_, v___x_3815_);
if (v___x_3816_ == 0)
{
lean_object* v_root_3817_; lean_object* v_tail_3818_; size_t v_shift_3819_; lean_object* v_tailOff_3820_; uint8_t v___x_3821_; 
v_root_3817_ = lean_ctor_get(v_t_3812_, 0);
v_tail_3818_ = lean_ctor_get(v_t_3812_, 1);
v_shift_3819_ = lean_ctor_get_usize(v_t_3812_, 4);
v_tailOff_3820_ = lean_ctor_get(v_t_3812_, 3);
v___x_3821_ = lean_nat_dec_le(v_tailOff_3820_, v_start_3814_);
if (v___x_3821_ == 0)
{
size_t v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; uint8_t v___x_3825_; 
v___x_3822_ = lean_usize_of_nat(v_start_3814_);
v___x_3823_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0(v_root_3817_, v___x_3822_, v_shift_3819_, v_init_3813_);
v___x_3824_ = lean_array_get_size(v_tail_3818_);
v___x_3825_ = lean_nat_dec_lt(v___x_3815_, v___x_3824_);
if (v___x_3825_ == 0)
{
return v___x_3823_;
}
else
{
size_t v___x_3826_; size_t v___x_3827_; lean_object* v___x_3828_; 
v___x_3826_ = ((size_t)0ULL);
v___x_3827_ = lean_usize_of_nat(v___x_3824_);
v___x_3828_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(v_tail_3818_, v___x_3826_, v___x_3827_, v___x_3823_);
return v___x_3828_;
}
}
else
{
lean_object* v___x_3829_; lean_object* v___x_3830_; uint8_t v___x_3831_; 
v___x_3829_ = lean_nat_sub(v_start_3814_, v_tailOff_3820_);
v___x_3830_ = lean_array_get_size(v_tail_3818_);
v___x_3831_ = lean_nat_dec_lt(v___x_3829_, v___x_3830_);
if (v___x_3831_ == 0)
{
lean_dec(v___x_3829_);
return v_init_3813_;
}
else
{
size_t v___x_3832_; size_t v___x_3833_; lean_object* v___x_3834_; 
v___x_3832_ = lean_usize_of_nat(v___x_3829_);
lean_dec(v___x_3829_);
v___x_3833_ = lean_usize_of_nat(v___x_3830_);
v___x_3834_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(v_tail_3818_, v___x_3832_, v___x_3833_, v_init_3813_);
return v___x_3834_;
}
}
}
else
{
lean_object* v_root_3835_; lean_object* v_tail_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; uint8_t v___x_3839_; 
v_root_3835_ = lean_ctor_get(v_t_3812_, 0);
v_tail_3836_ = lean_ctor_get(v_t_3812_, 1);
v___x_3837_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__2(v_root_3835_, v_init_3813_);
v___x_3838_ = lean_array_get_size(v_tail_3836_);
v___x_3839_ = lean_nat_dec_lt(v___x_3815_, v___x_3838_);
if (v___x_3839_ == 0)
{
return v___x_3837_;
}
else
{
size_t v___x_3840_; size_t v___x_3841_; lean_object* v___x_3842_; 
v___x_3840_ = ((size_t)0ULL);
v___x_3841_ = lean_usize_of_nat(v___x_3838_);
v___x_3842_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(v_tail_3836_, v___x_3840_, v___x_3841_, v___x_3837_);
return v___x_3842_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0___boxed(lean_object* v_t_3843_, lean_object* v_init_3844_, lean_object* v_start_3845_){
_start:
{
lean_object* v_res_3846_; 
v_res_3846_ = l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0(v_t_3843_, v_init_3844_, v_start_3845_);
lean_dec(v_start_3845_);
lean_dec_ref(v_t_3843_);
return v_res_3846_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_getWarningMessages(lean_object* v_log_3847_){
_start:
{
lean_object* v___x_3848_; lean_object* v___x_3849_; lean_object* v___x_3850_; lean_object* v___x_3851_; lean_object* v_unreported_3852_; lean_object* v___x_3854_; uint8_t v_isShared_3855_; uint8_t v_isSharedCheck_3861_; 
v___x_3848_ = lean_unsigned_to_nat(32u);
v___x_3849_ = lean_mk_empty_array_with_capacity(v___x_3848_);
lean_dec_ref(v___x_3849_);
v___x_3850_ = lean_unsigned_to_nat(0u);
v___x_3851_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__1, &l_Lean_instInhabitedMessageLog_default___closed__1_once, _init_l_Lean_instInhabitedMessageLog_default___closed__1);
v_unreported_3852_ = lean_ctor_get(v_log_3847_, 1);
v_isSharedCheck_3861_ = !lean_is_exclusive(v_log_3847_);
if (v_isSharedCheck_3861_ == 0)
{
lean_object* v_unused_3862_; lean_object* v_unused_3863_; 
v_unused_3862_ = lean_ctor_get(v_log_3847_, 2);
lean_dec(v_unused_3862_);
v_unused_3863_ = lean_ctor_get(v_log_3847_, 0);
lean_dec(v_unused_3863_);
v___x_3854_ = v_log_3847_;
v_isShared_3855_ = v_isSharedCheck_3861_;
goto v_resetjp_3853_;
}
else
{
lean_inc(v_unreported_3852_);
lean_dec(v_log_3847_);
v___x_3854_ = lean_box(0);
v_isShared_3855_ = v_isSharedCheck_3861_;
goto v_resetjp_3853_;
}
v_resetjp_3853_:
{
lean_object* v___x_3856_; lean_object* v___x_3857_; lean_object* v___x_3859_; 
v___x_3856_ = l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0(v_unreported_3852_, v___x_3851_, v___x_3850_);
lean_dec_ref(v_unreported_3852_);
v___x_3857_ = l_Lean_NameSet_empty;
if (v_isShared_3855_ == 0)
{
lean_ctor_set(v___x_3854_, 2, v___x_3857_);
lean_ctor_set(v___x_3854_, 1, v___x_3856_);
lean_ctor_set(v___x_3854_, 0, v___x_3851_);
v___x_3859_ = v___x_3854_;
goto v_reusejp_3858_;
}
else
{
lean_object* v_reuseFailAlloc_3860_; 
v_reuseFailAlloc_3860_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3860_, 0, v___x_3851_);
lean_ctor_set(v_reuseFailAlloc_3860_, 1, v___x_3856_);
lean_ctor_set(v_reuseFailAlloc_3860_, 2, v___x_3857_);
v___x_3859_ = v_reuseFailAlloc_3860_;
goto v_reusejp_3858_;
}
v_reusejp_3858_:
{
return v___x_3859_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___redArg(lean_object* v_inst_3864_, lean_object* v_log_3865_, lean_object* v_f_3866_){
_start:
{
lean_object* v_unreported_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; 
v_unreported_3867_ = lean_ctor_get(v_log_3865_, 1);
lean_inc_ref(v_unreported_3867_);
lean_dec_ref(v_log_3865_);
v___x_3868_ = lean_unsigned_to_nat(0u);
v___x_3869_ = l_Lean_PersistentArray_forM___redArg(v_inst_3864_, v_unreported_3867_, v_f_3866_, v___x_3868_);
return v___x_3869_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM(lean_object* v_m_3870_, lean_object* v_inst_3871_, lean_object* v_log_3872_, lean_object* v_f_3873_){
_start:
{
lean_object* v___x_3874_; 
v___x_3874_ = l_Lean_MessageLog_forM___redArg(v_inst_3871_, v_log_3872_, v_f_3873_);
return v___x_3874_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_toList(lean_object* v_log_3875_){
_start:
{
lean_object* v_unreported_3876_; lean_object* v___x_3877_; 
v_unreported_3876_ = lean_ctor_get(v_log_3875_, 1);
v___x_3877_ = l_Lean_PersistentArray_toList___redArg(v_unreported_3876_);
return v___x_3877_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_toList___boxed(lean_object* v_log_3878_){
_start:
{
lean_object* v_res_3879_; 
v_res_3879_ = l_Lean_MessageLog_toList(v_log_3878_);
lean_dec_ref(v_log_3878_);
return v_res_3879_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_toArray(lean_object* v_log_3880_){
_start:
{
lean_object* v_unreported_3881_; lean_object* v___x_3882_; 
v_unreported_3881_ = lean_ctor_get(v_log_3880_, 1);
v___x_3882_ = l_Lean_PersistentArray_toArray___redArg(v_unreported_3881_);
return v___x_3882_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_toArray___boxed(lean_object* v_log_3883_){
_start:
{
lean_object* v_res_3884_; 
v_res_3884_ = l_Lean_MessageLog_toArray(v_log_3883_);
lean_dec_ref(v_log_3883_);
return v_res_3884_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_nestD(lean_object* v_msg_3885_){
_start:
{
lean_object* v___x_3886_; lean_object* v___x_3887_; 
v___x_3886_ = lean_unsigned_to_nat(2u);
v___x_3887_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_3887_, 0, v___x_3886_);
lean_ctor_set(v___x_3887_, 1, v_msg_3885_);
return v___x_3887_;
}
}
LEAN_EXPORT lean_object* l_Lean_indentD(lean_object* v_msg_3888_){
_start:
{
lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; 
v___x_3889_ = ((lean_object*)(l_Lean_MessageData_ofList___closed__6));
v___x_3890_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3890_, 0, v___x_3889_);
lean_ctor_set(v___x_3890_, 1, v_msg_3888_);
v___x_3891_ = l_Lean_MessageData_nestD(v___x_3890_);
return v___x_3891_;
}
}
LEAN_EXPORT lean_object* l_Lean_indentExpr(lean_object* v_e_3892_){
_start:
{
lean_object* v___x_3893_; lean_object* v___x_3894_; 
v___x_3893_ = l_Lean_MessageData_ofExpr(v_e_3892_);
v___x_3894_ = l_Lean_indentD(v___x_3893_);
return v___x_3894_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_formatExpensively(lean_object* v_ctx_3895_, lean_object* v_msg_3896_){
_start:
{
lean_object* v_env_3898_; lean_object* v_mctx_3899_; lean_object* v_lctx_3900_; lean_object* v_opts_3901_; lean_object* v_currNamespace_3902_; lean_object* v_openDecls_3903_; lean_object* v___x_3904_; lean_object* v_msg_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; 
v_env_3898_ = lean_ctor_get(v_ctx_3895_, 0);
v_mctx_3899_ = lean_ctor_get(v_ctx_3895_, 1);
v_lctx_3900_ = lean_ctor_get(v_ctx_3895_, 2);
v_opts_3901_ = lean_ctor_get(v_ctx_3895_, 3);
v_currNamespace_3902_ = lean_ctor_get(v_ctx_3895_, 4);
v_openDecls_3903_ = lean_ctor_get(v_ctx_3895_, 5);
lean_inc(v_openDecls_3903_);
lean_inc(v_currNamespace_3902_);
v___x_3904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3904_, 0, v_currNamespace_3902_);
lean_ctor_set(v___x_3904_, 1, v_openDecls_3903_);
v_msg_3905_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_msg_3905_, 0, v___x_3904_);
lean_ctor_set(v_msg_3905_, 1, v_msg_3896_);
lean_inc_ref(v_opts_3901_);
lean_inc_ref(v_lctx_3900_);
lean_inc_ref(v_mctx_3899_);
lean_inc_ref(v_env_3898_);
v___x_3906_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3906_, 0, v_env_3898_);
lean_ctor_set(v___x_3906_, 1, v_mctx_3899_);
lean_ctor_set(v___x_3906_, 2, v_lctx_3900_);
lean_ctor_set(v___x_3906_, 3, v_opts_3901_);
v___x_3907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3907_, 0, v___x_3906_);
v___x_3908_ = l_Lean_MessageData_format(v_msg_3905_, v___x_3907_);
v___x_3909_ = l_Std_Format_defWidth;
v___x_3910_ = lean_unsigned_to_nat(0u);
v___x_3911_ = l_Std_Format_pretty(v___x_3908_, v___x_3909_, v___x_3910_, v___x_3910_);
return v___x_3911_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_formatExpensively___boxed(lean_object* v_ctx_3912_, lean_object* v_msg_3913_, lean_object* v_a_3914_){
_start:
{
lean_object* v_res_3915_; 
v_res_3915_ = l___private_Lean_Message_0__Lean_MessageData_formatExpensively(v_ctx_3912_, v_msg_3913_);
lean_dec_ref(v_ctx_3912_);
return v_res_3915_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___redArg(lean_object* v_s_3916_, lean_object* v_a_3917_, uint8_t v_b_3918_){
_start:
{
lean_object* v_str_3919_; lean_object* v_startInclusive_3920_; lean_object* v_endExclusive_3921_; lean_object* v___x_3922_; uint8_t v_decide_3923_; 
v_str_3919_ = lean_ctor_get(v_s_3916_, 0);
v_startInclusive_3920_ = lean_ctor_get(v_s_3916_, 1);
v_endExclusive_3921_ = lean_ctor_get(v_s_3916_, 2);
v___x_3922_ = lean_nat_sub(v_endExclusive_3921_, v_startInclusive_3920_);
v_decide_3923_ = lean_nat_dec_eq(v_a_3917_, v___x_3922_);
lean_dec(v___x_3922_);
if (v_decide_3923_ == 0)
{
lean_object* v___x_3924_; uint32_t v___x_3925_; uint32_t v___x_3926_; uint8_t v___x_3927_; 
v___x_3924_ = lean_nat_add(v_startInclusive_3920_, v_a_3917_);
lean_dec(v_a_3917_);
v___x_3925_ = lean_string_utf8_get_fast(v_str_3919_, v___x_3924_);
v___x_3926_ = 10;
v___x_3927_ = lean_uint32_dec_eq(v___x_3925_, v___x_3926_);
if (v___x_3927_ == 0)
{
lean_object* v___x_3928_; lean_object* v___x_3929_; 
v___x_3928_ = lean_string_utf8_next_fast(v_str_3919_, v___x_3924_);
lean_dec(v___x_3924_);
v___x_3929_ = lean_nat_sub(v___x_3928_, v_startInclusive_3920_);
v_a_3917_ = v___x_3929_;
v_b_3918_ = v___x_3927_;
goto _start;
}
else
{
lean_dec(v___x_3924_);
return v___x_3927_;
}
}
else
{
lean_dec(v_a_3917_);
return v_b_3918_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___redArg___boxed(lean_object* v_s_3931_, lean_object* v_a_3932_, lean_object* v_b_3933_){
_start:
{
uint8_t v_b_boxed_3934_; uint8_t v_res_3935_; lean_object* v_r_3936_; 
v_b_boxed_3934_ = lean_unbox(v_b_3933_);
v_res_3935_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___redArg(v_s_3931_, v_a_3932_, v_b_boxed_3934_);
lean_dec_ref(v_s_3931_);
v_r_3936_ = lean_box(v_res_3935_);
return v_r_3936_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_inlineExpr_spec__1(lean_object* v_s_3937_){
_start:
{
lean_object* v_searcher_3938_; uint8_t v___x_3939_; uint8_t v___x_3940_; 
v_searcher_3938_ = lean_unsigned_to_nat(0u);
v___x_3939_ = 0;
v___x_3940_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___redArg(v_s_3937_, v_searcher_3938_, v___x_3939_);
return v___x_3940_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_inlineExpr_spec__1___boxed(lean_object* v_s_3941_){
_start:
{
uint8_t v_res_3942_; lean_object* v_r_3943_; 
v_res_3942_ = l_String_Slice_contains___at___00Lean_inlineExpr_spec__1(v_s_3941_);
lean_dec_ref(v_s_3941_);
v_r_3943_ = lean_box(v_res_3942_);
return v_r_3943_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg(lean_object* v___x_3944_, lean_object* v_val_3945_, lean_object* v_a_3946_, lean_object* v_b_3947_){
_start:
{
uint8_t v_decide_3948_; 
v_decide_3948_ = lean_nat_dec_eq(v_a_3946_, v___x_3944_);
if (v_decide_3948_ == 0)
{
lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; 
v___x_3949_ = lean_string_utf8_next_fast(v_val_3945_, v_a_3946_);
lean_dec(v_a_3946_);
v___x_3950_ = lean_unsigned_to_nat(1u);
v___x_3951_ = lean_nat_add(v_b_3947_, v___x_3950_);
lean_dec(v_b_3947_);
v_a_3946_ = v___x_3949_;
v_b_3947_ = v___x_3951_;
goto _start;
}
else
{
lean_dec(v_a_3946_);
return v_b_3947_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg___boxed(lean_object* v___x_3953_, lean_object* v_val_3954_, lean_object* v_a_3955_, lean_object* v_b_3956_){
_start:
{
lean_object* v_res_3957_; 
v_res_3957_ = l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg(v___x_3953_, v_val_3954_, v_a_3955_, v_b_3956_);
lean_dec_ref(v_val_3954_);
lean_dec(v___x_3953_);
return v_res_3957_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExpr___lam__0(lean_object* v_e_3970_, lean_object* v_maxInlineLength_3971_, lean_object* v_ctx_3972_){
_start:
{
lean_object* v_msg_3974_; lean_object* v___x_3975_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; uint8_t v___x_3984_; 
v_msg_3974_ = l_Lean_MessageData_ofExpr(v_e_3970_);
lean_inc_ref(v_msg_3974_);
v___x_3975_ = l___private_Lean_Message_0__Lean_MessageData_formatExpensively(v_ctx_3972_, v_msg_3974_);
v___x_3980_ = lean_unsigned_to_nat(0u);
v___x_3981_ = lean_string_utf8_byte_size(v___x_3975_);
lean_inc_ref(v___x_3975_);
v___x_3982_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3982_, 0, v___x_3975_);
lean_ctor_set(v___x_3982_, 1, v___x_3980_);
lean_ctor_set(v___x_3982_, 2, v___x_3981_);
v___x_3983_ = l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg(v___x_3981_, v___x_3975_, v___x_3980_, v___x_3980_);
lean_dec_ref(v___x_3975_);
v___x_3984_ = lean_nat_dec_lt(v_maxInlineLength_3971_, v___x_3983_);
lean_dec(v___x_3983_);
if (v___x_3984_ == 0)
{
uint8_t v___x_3985_; 
v___x_3985_ = l_String_Slice_contains___at___00Lean_inlineExpr_spec__1(v___x_3982_);
lean_dec_ref_known(v___x_3982_, 3);
if (v___x_3985_ == 0)
{
lean_object* v___x_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; 
v___x_3986_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__3));
v___x_3987_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3987_, 0, v___x_3986_);
lean_ctor_set(v___x_3987_, 1, v_msg_3974_);
v___x_3988_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__6));
v___x_3989_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3989_, 0, v___x_3987_);
lean_ctor_set(v___x_3989_, 1, v___x_3988_);
return v___x_3989_;
}
else
{
goto v___jp_3976_;
}
}
else
{
lean_dec_ref_known(v___x_3982_, 3);
goto v___jp_3976_;
}
v___jp_3976_:
{
lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; 
v___x_3977_ = l_Lean_indentD(v_msg_3974_);
v___x_3978_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__0));
v___x_3979_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3979_, 0, v___x_3977_);
lean_ctor_set(v___x_3979_, 1, v___x_3978_);
return v___x_3979_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExpr___lam__0___boxed(lean_object* v_e_3990_, lean_object* v_maxInlineLength_3991_, lean_object* v_ctx_3992_, lean_object* v___y_3993_){
_start:
{
lean_object* v_res_3994_; 
v_res_3994_ = l_Lean_inlineExpr___lam__0(v_e_3990_, v_maxInlineLength_3991_, v_ctx_3992_);
lean_dec_ref(v_ctx_3992_);
lean_dec(v_maxInlineLength_3991_);
return v_res_3994_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExpr___lam__2(lean_object* v_e_3995_, lean_object* v_x_3996_){
_start:
{
lean_object* v___x_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; 
v___x_3998_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__3));
v___x_3999_ = l_Lean_MessageData_ofExpr(v_e_3995_);
v___x_4000_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4000_, 0, v___x_3998_);
lean_ctor_set(v___x_4000_, 1, v___x_3999_);
v___x_4001_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__6));
v___x_4002_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4002_, 0, v___x_4000_);
lean_ctor_set(v___x_4002_, 1, v___x_4001_);
return v___x_4002_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExpr___lam__2___boxed(lean_object* v_e_4003_, lean_object* v_x_4004_, lean_object* v___y_4005_){
_start:
{
lean_object* v_res_4006_; 
v_res_4006_ = l_Lean_inlineExpr___lam__2(v_e_4003_, v_x_4004_);
return v_res_4006_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExpr(lean_object* v_e_4007_, lean_object* v_maxInlineLength_4008_){
_start:
{
lean_object* v___f_4009_; lean_object* v___f_4010_; lean_object* v___f_4011_; lean_object* v___x_4012_; 
lean_inc_ref_n(v_e_4007_, 2);
v___f_4009_ = lean_alloc_closure((void*)(l_Lean_inlineExpr___lam__0___boxed), 4, 2);
lean_closure_set(v___f_4009_, 0, v_e_4007_);
lean_closure_set(v___f_4009_, 1, v_maxInlineLength_4008_);
v___f_4010_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofExpr___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4010_, 0, v_e_4007_);
v___f_4011_ = lean_alloc_closure((void*)(l_Lean_inlineExpr___lam__2___boxed), 3, 1);
lean_closure_set(v___f_4011_, 0, v_e_4007_);
v___x_4012_ = l_Lean_MessageData_lazy(v___f_4009_, v___f_4010_, v___f_4011_);
return v___x_4012_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0(lean_object* v___x_4013_, lean_object* v___x_4014_, lean_object* v_val_4015_, lean_object* v_inst_4016_, lean_object* v_R_4017_, lean_object* v_a_4018_, lean_object* v_b_4019_, lean_object* v_c_4020_){
_start:
{
lean_object* v___x_4021_; 
v___x_4021_ = l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg(v___x_4013_, v_val_4015_, v_a_4018_, v_b_4019_);
return v___x_4021_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___boxed(lean_object* v___x_4022_, lean_object* v___x_4023_, lean_object* v_val_4024_, lean_object* v_inst_4025_, lean_object* v_R_4026_, lean_object* v_a_4027_, lean_object* v_b_4028_, lean_object* v_c_4029_){
_start:
{
lean_object* v_res_4030_; 
v_res_4030_ = l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0(v___x_4022_, v___x_4023_, v_val_4024_, v_inst_4025_, v_R_4026_, v_a_4027_, v_b_4028_, v_c_4029_);
lean_dec_ref(v_val_4024_);
lean_dec_ref(v___x_4023_);
lean_dec(v___x_4022_);
return v_res_4030_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1(lean_object* v_s_4031_, lean_object* v_inst_4032_, lean_object* v_R_4033_, lean_object* v_a_4034_, uint8_t v_b_4035_, lean_object* v_c_4036_){
_start:
{
uint8_t v___x_4037_; 
v___x_4037_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___redArg(v_s_4031_, v_a_4034_, v_b_4035_);
return v___x_4037_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___boxed(lean_object* v_s_4038_, lean_object* v_inst_4039_, lean_object* v_R_4040_, lean_object* v_a_4041_, lean_object* v_b_4042_, lean_object* v_c_4043_){
_start:
{
uint8_t v_b_boxed_4044_; uint8_t v_res_4045_; lean_object* v_r_4046_; 
v_b_boxed_4044_ = lean_unbox(v_b_4042_);
v_res_4045_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1(v_s_4038_, v_inst_4039_, v_R_4040_, v_a_4041_, v_b_boxed_4044_, v_c_4043_);
lean_dec_ref(v_s_4038_);
v_r_4046_ = lean_box(v_res_4045_);
return v_r_4046_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing___lam__0(lean_object* v_e_4052_, lean_object* v_maxInlineLength_4053_, lean_object* v_ctx_4054_){
_start:
{
lean_object* v_msg_4056_; lean_object* v___x_4057_; lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; uint8_t v___x_4064_; 
v_msg_4056_ = l_Lean_MessageData_ofExpr(v_e_4052_);
lean_inc_ref(v_msg_4056_);
v___x_4057_ = l___private_Lean_Message_0__Lean_MessageData_formatExpensively(v_ctx_4054_, v_msg_4056_);
v___x_4060_ = lean_unsigned_to_nat(0u);
v___x_4061_ = lean_string_utf8_byte_size(v___x_4057_);
lean_inc_ref(v___x_4057_);
v___x_4062_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4062_, 0, v___x_4057_);
lean_ctor_set(v___x_4062_, 1, v___x_4060_);
lean_ctor_set(v___x_4062_, 2, v___x_4061_);
v___x_4063_ = l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg(v___x_4061_, v___x_4057_, v___x_4060_, v___x_4060_);
lean_dec_ref(v___x_4057_);
v___x_4064_ = lean_nat_dec_lt(v_maxInlineLength_4053_, v___x_4063_);
lean_dec(v___x_4063_);
if (v___x_4064_ == 0)
{
uint8_t v___x_4065_; 
v___x_4065_ = l_String_Slice_contains___at___00Lean_inlineExpr_spec__1(v___x_4062_);
lean_dec_ref_known(v___x_4062_, 3);
if (v___x_4065_ == 0)
{
lean_object* v___x_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; 
v___x_4066_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__3));
v___x_4067_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4067_, 0, v___x_4066_);
lean_ctor_set(v___x_4067_, 1, v_msg_4056_);
v___x_4068_ = ((lean_object*)(l_Lean_inlineExprTrailing___lam__0___closed__2));
v___x_4069_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4069_, 0, v___x_4067_);
lean_ctor_set(v___x_4069_, 1, v___x_4068_);
return v___x_4069_;
}
else
{
goto v___jp_4058_;
}
}
else
{
lean_dec_ref_known(v___x_4062_, 3);
goto v___jp_4058_;
}
v___jp_4058_:
{
lean_object* v___x_4059_; 
v___x_4059_ = l_Lean_indentD(v_msg_4056_);
return v___x_4059_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing___lam__0___boxed(lean_object* v_e_4070_, lean_object* v_maxInlineLength_4071_, lean_object* v_ctx_4072_, lean_object* v___y_4073_){
_start:
{
lean_object* v_res_4074_; 
v_res_4074_ = l_Lean_inlineExprTrailing___lam__0(v_e_4070_, v_maxInlineLength_4071_, v_ctx_4072_);
lean_dec_ref(v_ctx_4072_);
lean_dec(v_maxInlineLength_4071_);
return v_res_4074_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing___lam__2(lean_object* v_e_4075_, lean_object* v_x_4076_){
_start:
{
lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; 
v___x_4078_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__3));
v___x_4079_ = l_Lean_MessageData_ofExpr(v_e_4075_);
v___x_4080_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4080_, 0, v___x_4078_);
lean_ctor_set(v___x_4080_, 1, v___x_4079_);
v___x_4081_ = ((lean_object*)(l_Lean_inlineExprTrailing___lam__0___closed__2));
v___x_4082_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4082_, 0, v___x_4080_);
lean_ctor_set(v___x_4082_, 1, v___x_4081_);
return v___x_4082_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing___lam__2___boxed(lean_object* v_e_4083_, lean_object* v_x_4084_, lean_object* v___y_4085_){
_start:
{
lean_object* v_res_4086_; 
v_res_4086_ = l_Lean_inlineExprTrailing___lam__2(v_e_4083_, v_x_4084_);
return v_res_4086_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing(lean_object* v_e_4087_, lean_object* v_maxInlineLength_4088_){
_start:
{
lean_object* v___f_4089_; lean_object* v___f_4090_; lean_object* v___f_4091_; lean_object* v___x_4092_; 
lean_inc_ref_n(v_e_4087_, 2);
v___f_4089_ = lean_alloc_closure((void*)(l_Lean_inlineExprTrailing___lam__0___boxed), 4, 2);
lean_closure_set(v___f_4089_, 0, v_e_4087_);
lean_closure_set(v___f_4089_, 1, v_maxInlineLength_4088_);
v___f_4090_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofExpr___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4090_, 0, v_e_4087_);
v___f_4091_ = lean_alloc_closure((void*)(l_Lean_inlineExprTrailing___lam__2___boxed), 3, 1);
lean_closure_set(v___f_4091_, 0, v_e_4087_);
v___x_4092_ = l_Lean_MessageData_lazy(v___f_4089_, v___f_4090_, v___f_4091_);
return v___x_4092_;
}
}
LEAN_EXPORT lean_object* l_Lean_aquote(lean_object* v_msg_4103_){
_start:
{
lean_object* v___x_4104_; lean_object* v___x_4105_; lean_object* v___x_4106_; lean_object* v___x_4107_; 
v___x_4104_ = ((lean_object*)(l_Lean_aquote___closed__2));
v___x_4105_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4105_, 0, v___x_4104_);
lean_ctor_set(v___x_4105_, 1, v_msg_4103_);
v___x_4106_ = ((lean_object*)(l_Lean_aquote___closed__5));
v___x_4107_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4107_, 0, v___x_4105_);
lean_ctor_set(v___x_4107_, 1, v___x_4106_);
return v___x_4107_;
}
}
LEAN_EXPORT lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0(lean_object* v_inst_4108_, lean_object* v_inst_4109_, lean_object* v_msg_4110_){
_start:
{
lean_object* v___x_4111_; lean_object* v___x_4112_; 
v___x_4111_ = lean_apply_1(v_inst_4108_, v_msg_4110_);
v___x_4112_ = lean_apply_2(v_inst_4109_, lean_box(0), v___x_4111_);
return v___x_4112_;
}
}
LEAN_EXPORT lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg(lean_object* v_inst_4113_, lean_object* v_inst_4114_){
_start:
{
lean_object* v___f_4115_; 
v___f_4115_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4115_, 0, v_inst_4114_);
lean_closure_set(v___f_4115_, 1, v_inst_4113_);
return v___f_4115_;
}
}
LEAN_EXPORT lean_object* l_Lean_instAddMessageContextOfMonadLift(lean_object* v_m_4116_, lean_object* v_n_4117_, lean_object* v_inst_4118_, lean_object* v_inst_4119_){
_start:
{
lean_object* v___f_4120_; 
v___f_4120_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4120_, 0, v_inst_4119_);
lean_closure_set(v___f_4120_, 1, v_inst_4118_);
return v___f_4120_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_4121_; lean_object* v___x_4122_; lean_object* v___x_4123_; 
v___x_4121_ = lean_unsigned_to_nat(32u);
v___x_4122_ = lean_mk_empty_array_with_capacity(v___x_4121_);
v___x_4123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4123_, 0, v___x_4122_);
return v___x_4123_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__1(void){
_start:
{
size_t v___x_4124_; lean_object* v___x_4125_; lean_object* v___x_4126_; lean_object* v___x_4127_; lean_object* v___x_4128_; lean_object* v___x_4129_; 
v___x_4124_ = ((size_t)5ULL);
v___x_4125_ = lean_unsigned_to_nat(0u);
v___x_4126_ = lean_unsigned_to_nat(32u);
v___x_4127_ = lean_mk_empty_array_with_capacity(v___x_4126_);
v___x_4128_ = lean_obj_once(&l_Lean_addMessageContextPartial___redArg___lam__0___closed__0, &l_Lean_addMessageContextPartial___redArg___lam__0___closed__0_once, _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__0);
v___x_4129_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4129_, 0, v___x_4128_);
lean_ctor_set(v___x_4129_, 1, v___x_4127_);
lean_ctor_set(v___x_4129_, 2, v___x_4125_);
lean_ctor_set(v___x_4129_, 3, v___x_4125_);
lean_ctor_set_usize(v___x_4129_, 4, v___x_4124_);
return v___x_4129_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4130_; lean_object* v___x_4131_; lean_object* v___x_4132_; lean_object* v___x_4133_; 
v___x_4130_ = lean_box(1);
v___x_4131_ = lean_obj_once(&l_Lean_addMessageContextPartial___redArg___lam__0___closed__1, &l_Lean_addMessageContextPartial___redArg___lam__0___closed__1_once, _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__1);
v___x_4132_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1);
v___x_4133_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4133_, 0, v___x_4132_);
lean_ctor_set(v___x_4133_, 1, v___x_4131_);
lean_ctor_set(v___x_4133_, 2, v___x_4130_);
return v___x_4133_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___redArg___lam__0(lean_object* v_env_4134_, lean_object* v_msgData_4135_, lean_object* v_toPure_4136_, lean_object* v_opts_4137_){
_start:
{
lean_object* v___x_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; 
v___x_4138_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2);
v___x_4139_ = lean_obj_once(&l_Lean_addMessageContextPartial___redArg___lam__0___closed__2, &l_Lean_addMessageContextPartial___redArg___lam__0___closed__2_once, _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__2);
v___x_4140_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4140_, 0, v_env_4134_);
lean_ctor_set(v___x_4140_, 1, v___x_4138_);
lean_ctor_set(v___x_4140_, 2, v___x_4139_);
lean_ctor_set(v___x_4140_, 3, v_opts_4137_);
v___x_4141_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4141_, 0, v___x_4140_);
lean_ctor_set(v___x_4141_, 1, v_msgData_4135_);
v___x_4142_ = lean_apply_2(v_toPure_4136_, lean_box(0), v___x_4141_);
return v___x_4142_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___redArg___lam__1(lean_object* v_inst_4143_, lean_object* v_msgData_4144_, lean_object* v_toPure_4145_, lean_object* v_toBind_4146_, lean_object* v_____do__lift_4147_){
_start:
{
lean_object* v_getOptionsUnrestricted_4148_; uint8_t v___x_4149_; lean_object* v_env_4150_; lean_object* v___f_4151_; lean_object* v___x_4152_; 
v_getOptionsUnrestricted_4148_ = lean_ctor_get(v_inst_4143_, 1);
lean_inc(v_getOptionsUnrestricted_4148_);
lean_dec_ref(v_inst_4143_);
v___x_4149_ = 0;
v_env_4150_ = l_Lean_Environment_setRecordingDeps(v_____do__lift_4147_, v___x_4149_);
v___f_4151_ = lean_alloc_closure((void*)(l_Lean_addMessageContextPartial___redArg___lam__0), 4, 3);
lean_closure_set(v___f_4151_, 0, v_env_4150_);
lean_closure_set(v___f_4151_, 1, v_msgData_4144_);
lean_closure_set(v___f_4151_, 2, v_toPure_4145_);
v___x_4152_ = lean_apply_4(v_toBind_4146_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_4148_, v___f_4151_);
return v___x_4152_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___redArg(lean_object* v_inst_4153_, lean_object* v_inst_4154_, lean_object* v_inst_4155_, lean_object* v_msgData_4156_){
_start:
{
lean_object* v_toApplicative_4157_; lean_object* v_toBind_4158_; lean_object* v_getEnv_4159_; lean_object* v_toPure_4160_; lean_object* v___f_4161_; lean_object* v___x_4162_; 
v_toApplicative_4157_ = lean_ctor_get(v_inst_4153_, 0);
lean_inc_ref(v_toApplicative_4157_);
v_toBind_4158_ = lean_ctor_get(v_inst_4153_, 1);
lean_inc_n(v_toBind_4158_, 2);
lean_dec_ref(v_inst_4153_);
v_getEnv_4159_ = lean_ctor_get(v_inst_4154_, 0);
lean_inc(v_getEnv_4159_);
lean_dec_ref(v_inst_4154_);
v_toPure_4160_ = lean_ctor_get(v_toApplicative_4157_, 1);
lean_inc(v_toPure_4160_);
lean_dec_ref(v_toApplicative_4157_);
v___f_4161_ = lean_alloc_closure((void*)(l_Lean_addMessageContextPartial___redArg___lam__1), 5, 4);
lean_closure_set(v___f_4161_, 0, v_inst_4155_);
lean_closure_set(v___f_4161_, 1, v_msgData_4156_);
lean_closure_set(v___f_4161_, 2, v_toPure_4160_);
lean_closure_set(v___f_4161_, 3, v_toBind_4158_);
v___x_4162_ = lean_apply_4(v_toBind_4158_, lean_box(0), lean_box(0), v_getEnv_4159_, v___f_4161_);
return v___x_4162_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial(lean_object* v_m_4163_, lean_object* v_inst_4164_, lean_object* v_inst_4165_, lean_object* v_inst_4166_, lean_object* v_msgData_4167_){
_start:
{
lean_object* v___x_4168_; 
v___x_4168_ = l_Lean_addMessageContextPartial___redArg(v_inst_4164_, v_inst_4165_, v_inst_4166_, v_msgData_4167_);
return v___x_4168_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg___lam__0(lean_object* v_env_4169_, lean_object* v_mctx_4170_, lean_object* v_lctx_4171_, lean_object* v_msgData_4172_, lean_object* v_toPure_4173_, lean_object* v_opts_4174_){
_start:
{
lean_object* v___x_4175_; lean_object* v___x_4176_; lean_object* v___x_4177_; 
v___x_4175_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4175_, 0, v_env_4169_);
lean_ctor_set(v___x_4175_, 1, v_mctx_4170_);
lean_ctor_set(v___x_4175_, 2, v_lctx_4171_);
lean_ctor_set(v___x_4175_, 3, v_opts_4174_);
v___x_4176_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4176_, 0, v___x_4175_);
lean_ctor_set(v___x_4176_, 1, v_msgData_4172_);
v___x_4177_ = lean_apply_2(v_toPure_4173_, lean_box(0), v___x_4176_);
return v___x_4177_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg___lam__1(lean_object* v_inst_4178_, lean_object* v_env_4179_, lean_object* v_mctx_4180_, lean_object* v_msgData_4181_, lean_object* v_toPure_4182_, lean_object* v_toBind_4183_, lean_object* v_lctx_4184_){
_start:
{
lean_object* v_getOptionsUnrestricted_4185_; lean_object* v___f_4186_; lean_object* v___x_4187_; 
v_getOptionsUnrestricted_4185_ = lean_ctor_get(v_inst_4178_, 1);
lean_inc(v_getOptionsUnrestricted_4185_);
lean_dec_ref(v_inst_4178_);
v___f_4186_ = lean_alloc_closure((void*)(l_Lean_addMessageContextFull___redArg___lam__0), 6, 5);
lean_closure_set(v___f_4186_, 0, v_env_4179_);
lean_closure_set(v___f_4186_, 1, v_mctx_4180_);
lean_closure_set(v___f_4186_, 2, v_lctx_4184_);
lean_closure_set(v___f_4186_, 3, v_msgData_4181_);
lean_closure_set(v___f_4186_, 4, v_toPure_4182_);
v___x_4187_ = lean_apply_4(v_toBind_4183_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_4185_, v___f_4186_);
return v___x_4187_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg___lam__2(lean_object* v_inst_4188_, lean_object* v_env_4189_, lean_object* v_msgData_4190_, lean_object* v_toPure_4191_, lean_object* v_toBind_4192_, lean_object* v_inst_4193_, lean_object* v_mctx_4194_){
_start:
{
lean_object* v___f_4195_; lean_object* v___x_4196_; 
lean_inc(v_toBind_4192_);
v___f_4195_ = lean_alloc_closure((void*)(l_Lean_addMessageContextFull___redArg___lam__1), 7, 6);
lean_closure_set(v___f_4195_, 0, v_inst_4188_);
lean_closure_set(v___f_4195_, 1, v_env_4189_);
lean_closure_set(v___f_4195_, 2, v_mctx_4194_);
lean_closure_set(v___f_4195_, 3, v_msgData_4190_);
lean_closure_set(v___f_4195_, 4, v_toPure_4191_);
lean_closure_set(v___f_4195_, 5, v_toBind_4192_);
v___x_4196_ = lean_apply_4(v_toBind_4192_, lean_box(0), lean_box(0), v_inst_4193_, v___f_4195_);
return v___x_4196_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg___lam__3(lean_object* v_inst_4197_, lean_object* v_inst_4198_, lean_object* v_msgData_4199_, lean_object* v_toPure_4200_, lean_object* v_toBind_4201_, lean_object* v_inst_4202_, lean_object* v_____do__lift_4203_){
_start:
{
lean_object* v_getMCtx_4204_; uint8_t v___x_4205_; lean_object* v_env_4206_; lean_object* v___f_4207_; lean_object* v___x_4208_; 
v_getMCtx_4204_ = lean_ctor_get(v_inst_4197_, 0);
lean_inc(v_getMCtx_4204_);
lean_dec_ref(v_inst_4197_);
v___x_4205_ = 0;
v_env_4206_ = l_Lean_Environment_setRecordingDeps(v_____do__lift_4203_, v___x_4205_);
lean_inc(v_toBind_4201_);
v___f_4207_ = lean_alloc_closure((void*)(l_Lean_addMessageContextFull___redArg___lam__2), 7, 6);
lean_closure_set(v___f_4207_, 0, v_inst_4198_);
lean_closure_set(v___f_4207_, 1, v_env_4206_);
lean_closure_set(v___f_4207_, 2, v_msgData_4199_);
lean_closure_set(v___f_4207_, 3, v_toPure_4200_);
lean_closure_set(v___f_4207_, 4, v_toBind_4201_);
lean_closure_set(v___f_4207_, 5, v_inst_4202_);
v___x_4208_ = lean_apply_4(v_toBind_4201_, lean_box(0), lean_box(0), v_getMCtx_4204_, v___f_4207_);
return v___x_4208_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg(lean_object* v_inst_4209_, lean_object* v_inst_4210_, lean_object* v_inst_4211_, lean_object* v_inst_4212_, lean_object* v_inst_4213_, lean_object* v_msgData_4214_){
_start:
{
lean_object* v_toApplicative_4215_; lean_object* v_toBind_4216_; lean_object* v_getEnv_4217_; lean_object* v_toPure_4218_; lean_object* v___f_4219_; lean_object* v___x_4220_; 
v_toApplicative_4215_ = lean_ctor_get(v_inst_4209_, 0);
lean_inc_ref(v_toApplicative_4215_);
v_toBind_4216_ = lean_ctor_get(v_inst_4209_, 1);
lean_inc_n(v_toBind_4216_, 2);
lean_dec_ref(v_inst_4209_);
v_getEnv_4217_ = lean_ctor_get(v_inst_4210_, 0);
lean_inc(v_getEnv_4217_);
lean_dec_ref(v_inst_4210_);
v_toPure_4218_ = lean_ctor_get(v_toApplicative_4215_, 1);
lean_inc(v_toPure_4218_);
lean_dec_ref(v_toApplicative_4215_);
v___f_4219_ = lean_alloc_closure((void*)(l_Lean_addMessageContextFull___redArg___lam__3), 7, 6);
lean_closure_set(v___f_4219_, 0, v_inst_4211_);
lean_closure_set(v___f_4219_, 1, v_inst_4213_);
lean_closure_set(v___f_4219_, 2, v_msgData_4214_);
lean_closure_set(v___f_4219_, 3, v_toPure_4218_);
lean_closure_set(v___f_4219_, 4, v_toBind_4216_);
lean_closure_set(v___f_4219_, 5, v_inst_4212_);
v___x_4220_ = lean_apply_4(v_toBind_4216_, lean_box(0), lean_box(0), v_getEnv_4217_, v___f_4219_);
return v___x_4220_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull(lean_object* v_m_4221_, lean_object* v_inst_4222_, lean_object* v_inst_4223_, lean_object* v_inst_4224_, lean_object* v_inst_4225_, lean_object* v_inst_4226_, lean_object* v_msgData_4227_){
_start:
{
lean_object* v___x_4228_; 
v___x_4228_ = l_Lean_addMessageContextFull___redArg(v_inst_4222_, v_inst_4223_, v_inst_4224_, v_inst_4225_, v_inst_4226_, v_msgData_4227_);
return v___x_4228_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg(){
_start:
{
lean_object* v___x_4232_; 
v___x_4232_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg___closed__0));
return v___x_4232_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg___boxed(lean_object* v___dummy_4233_){
_start:
{
lean_object* v_res_4234_; 
v_res_4234_ = l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg();
return v_res_4234_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0(void){
_start:
{
lean_object* v___x_4235_; 
v___x_4235_ = l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg();
return v___x_4235_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0(lean_object* v_s_4236_){
_start:
{
lean_object* v___x_4237_; 
v___x_4237_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0);
return v___x_4237_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___boxed(lean_object* v_s_4238_){
_start:
{
lean_object* v_res_4239_; 
v_res_4239_ = l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0(v_s_4238_);
lean_dec_ref(v_s_4238_);
return v_res_4239_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___redArg(lean_object* v_str_4240_, lean_object* v___x_4241_, lean_object* v___x_4242_, lean_object* v_a_4243_, lean_object* v_b_4244_){
_start:
{
lean_object* v_it_4246_; lean_object* v_startInclusive_4247_; lean_object* v_endExclusive_4248_; 
if (!lean_is_scalar(v_a_4243_))
{
lean_object* v_currPos_4254_; lean_object* v_searcher_4255_; lean_object* v___x_4257_; uint8_t v_isShared_4258_; uint8_t v_isSharedCheck_4278_; 
v_currPos_4254_ = lean_ctor_get(v_a_4243_, 0);
v_searcher_4255_ = lean_ctor_get(v_a_4243_, 1);
v_isSharedCheck_4278_ = !lean_is_exclusive(v_a_4243_);
if (v_isSharedCheck_4278_ == 0)
{
v___x_4257_ = v_a_4243_;
v_isShared_4258_ = v_isSharedCheck_4278_;
goto v_resetjp_4256_;
}
else
{
lean_inc(v_searcher_4255_);
lean_inc(v_currPos_4254_);
lean_dec(v_a_4243_);
v___x_4257_ = lean_box(0);
v_isShared_4258_ = v_isSharedCheck_4278_;
goto v_resetjp_4256_;
}
v_resetjp_4256_:
{
uint8_t v_decide_4259_; 
v_decide_4259_ = lean_nat_dec_eq(v_searcher_4255_, v___x_4242_);
if (v_decide_4259_ == 0)
{
uint32_t v___x_4260_; uint32_t v___x_4261_; uint8_t v___x_4262_; 
v___x_4260_ = 10;
v___x_4261_ = lean_string_utf8_get_fast(v_str_4240_, v_searcher_4255_);
v___x_4262_ = lean_uint32_dec_eq(v___x_4261_, v___x_4260_);
if (v___x_4262_ == 0)
{
lean_object* v___x_4263_; lean_object* v___x_4265_; 
v___x_4263_ = lean_string_utf8_next_fast(v_str_4240_, v_searcher_4255_);
lean_dec(v_searcher_4255_);
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 1, v___x_4263_);
v___x_4265_ = v___x_4257_;
goto v_reusejp_4264_;
}
else
{
lean_object* v_reuseFailAlloc_4267_; 
v_reuseFailAlloc_4267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4267_, 0, v_currPos_4254_);
lean_ctor_set(v_reuseFailAlloc_4267_, 1, v___x_4263_);
v___x_4265_ = v_reuseFailAlloc_4267_;
goto v_reusejp_4264_;
}
v_reusejp_4264_:
{
v_a_4243_ = v___x_4265_;
goto _start;
}
}
else
{
lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v_slice_4271_; lean_object* v_nextIt_4273_; 
v___x_4268_ = lean_string_utf8_next_fast(v_str_4240_, v_searcher_4255_);
v___x_4269_ = lean_nat_sub(v___x_4268_, v_searcher_4255_);
v___x_4270_ = lean_nat_add(v_searcher_4255_, v___x_4269_);
lean_dec(v___x_4269_);
v_slice_4271_ = l_String_Slice_subslice_x21(v___x_4241_, v_currPos_4254_, v_searcher_4255_);
lean_inc(v___x_4270_);
if (v_isShared_4258_ == 0)
{
lean_ctor_set(v___x_4257_, 1, v___x_4270_);
lean_ctor_set(v___x_4257_, 0, v___x_4270_);
v_nextIt_4273_ = v___x_4257_;
goto v_reusejp_4272_;
}
else
{
lean_object* v_reuseFailAlloc_4276_; 
v_reuseFailAlloc_4276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4276_, 0, v___x_4270_);
lean_ctor_set(v_reuseFailAlloc_4276_, 1, v___x_4270_);
v_nextIt_4273_ = v_reuseFailAlloc_4276_;
goto v_reusejp_4272_;
}
v_reusejp_4272_:
{
lean_object* v_startInclusive_4274_; lean_object* v_endExclusive_4275_; 
v_startInclusive_4274_ = lean_ctor_get(v_slice_4271_, 0);
lean_inc(v_startInclusive_4274_);
v_endExclusive_4275_ = lean_ctor_get(v_slice_4271_, 1);
lean_inc(v_endExclusive_4275_);
lean_dec_ref(v_slice_4271_);
v_it_4246_ = v_nextIt_4273_;
v_startInclusive_4247_ = v_startInclusive_4274_;
v_endExclusive_4248_ = v_endExclusive_4275_;
goto v___jp_4245_;
}
}
}
else
{
lean_object* v___x_4277_; 
lean_del_object(v___x_4257_);
lean_dec(v_searcher_4255_);
v___x_4277_ = lean_box(1);
lean_inc(v___x_4242_);
v_it_4246_ = v___x_4277_;
v_startInclusive_4247_ = v_currPos_4254_;
v_endExclusive_4248_ = v___x_4242_;
goto v___jp_4245_;
}
}
}
else
{
lean_dec(v___x_4242_);
return v_b_4244_;
}
v___jp_4245_:
{
lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; 
v___x_4249_ = lean_string_utf8_extract_fast(v_str_4240_, v_startInclusive_4247_, v_endExclusive_4248_);
lean_dec(v_endExclusive_4248_);
lean_dec(v_startInclusive_4247_);
v___x_4250_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4250_, 0, v___x_4249_);
v___x_4251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4251_, 0, v___x_4250_);
v___x_4252_ = lean_array_push(v_b_4244_, v___x_4251_);
v_a_4243_ = v_it_4246_;
v_b_4244_ = v___x_4252_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___redArg___boxed(lean_object* v_str_4279_, lean_object* v___x_4280_, lean_object* v___x_4281_, lean_object* v_a_4282_, lean_object* v_b_4283_){
_start:
{
lean_object* v_res_4284_; 
v_res_4284_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___redArg(v_str_4279_, v___x_4280_, v___x_4281_, v_a_4282_, v_b_4283_);
lean_dec_ref(v___x_4280_);
lean_dec_ref(v_str_4279_);
return v_res_4284_;
}
}
LEAN_EXPORT lean_object* l_Lean_stringToMessageData(lean_object* v_str_4287_){
_start:
{
lean_object* v___x_4288_; lean_object* v___x_4289_; lean_object* v___x_4290_; lean_object* v_lines_4291_; lean_object* v___x_4292_; lean_object* v___x_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; 
v___x_4288_ = lean_unsigned_to_nat(0u);
v___x_4289_ = lean_string_utf8_byte_size(v_str_4287_);
lean_inc_ref(v_str_4287_);
v___x_4290_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4290_, 0, v_str_4287_);
lean_ctor_set(v___x_4290_, 1, v___x_4288_);
lean_ctor_set(v___x_4290_, 2, v___x_4289_);
v_lines_4291_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0);
v___x_4292_ = ((lean_object*)(l_Lean_stringToMessageData___closed__0));
v___x_4293_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___redArg(v_str_4287_, v___x_4290_, v___x_4289_, v_lines_4291_, v___x_4292_);
lean_dec_ref_known(v___x_4290_, 3);
lean_dec_ref(v_str_4287_);
v___x_4294_ = lean_array_to_list(v___x_4293_);
v___x_4295_ = ((lean_object*)(l_Lean_MessageData_ofList___closed__6));
v___x_4296_ = l_Lean_MessageData_joinSep(v___x_4294_, v___x_4295_);
return v___x_4296_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1(lean_object* v_str_4297_, lean_object* v___x_4298_, lean_object* v___x_4299_, lean_object* v_inst_4300_, lean_object* v_R_4301_, lean_object* v_a_4302_, lean_object* v_b_4303_){
_start:
{
lean_object* v___x_4304_; 
v___x_4304_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___redArg(v_str_4297_, v___x_4298_, v___x_4299_, v_a_4302_, v_b_4303_);
return v___x_4304_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___boxed(lean_object* v_str_4305_, lean_object* v___x_4306_, lean_object* v___x_4307_, lean_object* v_inst_4308_, lean_object* v_R_4309_, lean_object* v_a_4310_, lean_object* v_b_4311_){
_start:
{
lean_object* v_res_4312_; 
v_res_4312_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1(v_str_4305_, v___x_4306_, v___x_4307_, v_inst_4308_, v_R_4309_, v_a_4310_, v_b_4311_);
lean_dec_ref(v___x_4306_);
lean_dec_ref(v_str_4305_);
return v_res_4312_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOfToFormat___redArg(lean_object* v_inst_4313_){
_start:
{
lean_object* v___f_4314_; lean_object* v___x_4315_; 
v___f_4314_ = ((lean_object*)(l_Lean_MessageData_instCoeString___closed__0));
v___x_4315_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_4315_, 0, lean_box(0));
lean_closure_set(v___x_4315_, 1, lean_box(0));
lean_closure_set(v___x_4315_, 2, lean_box(0));
lean_closure_set(v___x_4315_, 3, v___f_4314_);
lean_closure_set(v___x_4315_, 4, v_inst_4313_);
return v___x_4315_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOfToFormat(lean_object* v_00_u03b1_4316_, lean_object* v_inst_4317_){
_start:
{
lean_object* v___x_4318_; 
v___x_4318_ = l_Lean_instToMessageDataOfToFormat___redArg(v_inst_4317_);
return v___x_4318_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataTSyntax___redArg(){
_start:
{
lean_object* v___f_4326_; 
v___f_4326_ = ((lean_object*)(l_Lean_MessageData_instCoeSyntax___closed__0));
return v___f_4326_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataTSyntax___redArg___boxed(lean_object* v___dummy_4327_){
_start:
{
lean_object* v_res_4328_; 
v_res_4328_ = l_Lean_instToMessageDataTSyntax___redArg();
return v_res_4328_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataTSyntax(lean_object* v_k_4329_){
_start:
{
lean_object* v___f_4330_; 
v___f_4330_ = ((lean_object*)(l_Lean_MessageData_instCoeSyntax___closed__0));
return v___f_4330_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataTSyntax___boxed(lean_object* v_k_4331_){
_start:
{
lean_object* v_res_4332_; 
v_res_4332_ = l_Lean_instToMessageDataTSyntax(v_k_4331_);
lean_dec(v_k_4331_);
return v_res_4332_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataList___redArg___lam__0(lean_object* v_inst_4337_, lean_object* v_as_4338_){
_start:
{
lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; 
v___x_4339_ = lean_box(0);
v___x_4340_ = l_List_mapTR_loop___redArg(v_inst_4337_, v_as_4338_, v___x_4339_);
v___x_4341_ = l_Lean_MessageData_ofList(v___x_4340_);
return v___x_4341_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataList___redArg(lean_object* v_inst_4342_){
_start:
{
lean_object* v___f_4343_; 
v___f_4343_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataList___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4343_, 0, v_inst_4342_);
return v___f_4343_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataList(lean_object* v_00_u03b1_4344_, lean_object* v_inst_4345_){
_start:
{
lean_object* v___f_4346_; 
v___f_4346_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataList___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4346_, 0, v_inst_4345_);
return v___f_4346_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataArray___redArg___lam__0(lean_object* v_inst_4347_, lean_object* v_as_4348_){
_start:
{
lean_object* v___x_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; 
v___x_4349_ = lean_array_to_list(v_as_4348_);
v___x_4350_ = lean_box(0);
v___x_4351_ = l_List_mapTR_loop___redArg(v_inst_4347_, v___x_4349_, v___x_4350_);
v___x_4352_ = l_Lean_MessageData_ofList(v___x_4351_);
return v___x_4352_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataArray___redArg(lean_object* v_inst_4353_){
_start:
{
lean_object* v___f_4354_; 
v___f_4354_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataArray___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4354_, 0, v_inst_4353_);
return v___f_4354_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataArray(lean_object* v_00_u03b1_4355_, lean_object* v_inst_4356_){
_start:
{
lean_object* v___f_4357_; 
v___f_4357_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataArray___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4357_, 0, v_inst_4356_);
return v___f_4357_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataSubarray___redArg___lam__0(lean_object* v_it_4358_, lean_object* v_acc_4359_, lean_object* v_recur_4360_){
_start:
{
lean_object* v_array_4361_; lean_object* v_start_4362_; lean_object* v_stop_4363_; lean_object* v___x_4365_; uint8_t v_isShared_4366_; uint8_t v_isSharedCheck_4376_; 
v_array_4361_ = lean_ctor_get(v_it_4358_, 0);
v_start_4362_ = lean_ctor_get(v_it_4358_, 1);
v_stop_4363_ = lean_ctor_get(v_it_4358_, 2);
v_isSharedCheck_4376_ = !lean_is_exclusive(v_it_4358_);
if (v_isSharedCheck_4376_ == 0)
{
v___x_4365_ = v_it_4358_;
v_isShared_4366_ = v_isSharedCheck_4376_;
goto v_resetjp_4364_;
}
else
{
lean_inc(v_stop_4363_);
lean_inc(v_start_4362_);
lean_inc(v_array_4361_);
lean_dec(v_it_4358_);
v___x_4365_ = lean_box(0);
v_isShared_4366_ = v_isSharedCheck_4376_;
goto v_resetjp_4364_;
}
v_resetjp_4364_:
{
uint8_t v___x_4367_; 
v___x_4367_ = lean_nat_dec_lt(v_start_4362_, v_stop_4363_);
if (v___x_4367_ == 0)
{
lean_del_object(v___x_4365_);
lean_dec(v_stop_4363_);
lean_dec(v_start_4362_);
lean_dec_ref(v_array_4361_);
lean_dec_ref(v_recur_4360_);
return v_acc_4359_;
}
else
{
lean_object* v___x_4368_; lean_object* v___x_4369_; lean_object* v___x_4371_; 
v___x_4368_ = lean_unsigned_to_nat(1u);
v___x_4369_ = lean_nat_add(v_start_4362_, v___x_4368_);
lean_inc_ref(v_array_4361_);
if (v_isShared_4366_ == 0)
{
lean_ctor_set(v___x_4365_, 1, v___x_4369_);
v___x_4371_ = v___x_4365_;
goto v_reusejp_4370_;
}
else
{
lean_object* v_reuseFailAlloc_4375_; 
v_reuseFailAlloc_4375_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4375_, 0, v_array_4361_);
lean_ctor_set(v_reuseFailAlloc_4375_, 1, v___x_4369_);
lean_ctor_set(v_reuseFailAlloc_4375_, 2, v_stop_4363_);
v___x_4371_ = v_reuseFailAlloc_4375_;
goto v_reusejp_4370_;
}
v_reusejp_4370_:
{
lean_object* v___x_4372_; lean_object* v___x_4373_; lean_object* v___x_4374_; 
v___x_4372_ = lean_array_fget(v_array_4361_, v_start_4362_);
lean_dec(v_start_4362_);
lean_dec_ref(v_array_4361_);
v___x_4373_ = lean_array_push(v_acc_4359_, v___x_4372_);
v___x_4374_ = lean_apply_3(v_recur_4360_, v___x_4371_, v___x_4373_, lean_box(0));
return v___x_4374_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataSubarray___redArg___lam__1(lean_object* v___f_4379_, lean_object* v_inst_4380_, lean_object* v_as_4381_){
_start:
{
lean_object* v___x_4382_; lean_object* v___x_4383_; lean_object* v___x_4384_; lean_object* v___x_4385_; lean_object* v___x_4386_; lean_object* v___x_4387_; 
v___x_4382_ = ((lean_object*)(l_Lean_instToMessageDataSubarray___redArg___lam__1___closed__0));
v___x_4383_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___redArg(v___f_4379_, v_as_4381_, v___x_4382_);
v___x_4384_ = lean_array_to_list(v___x_4383_);
v___x_4385_ = lean_box(0);
v___x_4386_ = l_List_mapTR_loop___redArg(v_inst_4380_, v___x_4384_, v___x_4385_);
v___x_4387_ = l_Lean_MessageData_ofList(v___x_4386_);
return v___x_4387_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataSubarray___redArg(lean_object* v_inst_4389_){
_start:
{
lean_object* v___f_4390_; lean_object* v___f_4391_; 
v___f_4390_ = ((lean_object*)(l_Lean_instToMessageDataSubarray___redArg___closed__0));
v___f_4391_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataSubarray___redArg___lam__1), 3, 2);
lean_closure_set(v___f_4391_, 0, v___f_4390_);
lean_closure_set(v___f_4391_, 1, v_inst_4389_);
return v___f_4391_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataSubarray(lean_object* v_00_u03b1_4392_, lean_object* v_inst_4393_){
_start:
{
lean_object* v___x_4394_; 
v___x_4394_ = l_Lean_instToMessageDataSubarray___redArg(v_inst_4393_);
return v___x_4394_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOption___redArg___lam__0(lean_object* v_inst_4404_, lean_object* v_x_4405_){
_start:
{
if (!lean_is_scalar(v_x_4405_))
{
lean_object* v_val_4407_; lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4412_; 
v_val_4407_ = lean_ctor_get(v_x_4405_, 0);
lean_inc(v_val_4407_);
lean_dec_ref_known(v_x_4405_, 1);
v___x_4408_ = ((lean_object*)(l_Lean_instToMessageDataOption___redArg___lam__0___closed__2));
v___x_4409_ = lean_apply_1(v_inst_4404_, v_val_4407_);
v___x_4410_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4410_, 0, v___x_4408_);
lean_ctor_set(v___x_4410_, 1, v___x_4409_);
v___x_4411_ = ((lean_object*)(l_Lean_instToMessageDataOption___redArg___lam__0___closed__4));
v___x_4412_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4412_, 0, v___x_4410_);
lean_ctor_set(v___x_4412_, 1, v___x_4411_);
return v___x_4412_;
}
else
{
lean_object* v___x_4406_; 
lean_dec_ref(v_inst_4404_);
v___x_4406_ = ((lean_object*)(l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__2));
return v___x_4406_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOption___redArg(lean_object* v_inst_4413_){
_start:
{
lean_object* v___f_4414_; 
v___f_4414_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataOption___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4414_, 0, v_inst_4413_);
return v___f_4414_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOption(lean_object* v_00_u03b1_4415_, lean_object* v_inst_4416_){
_start:
{
lean_object* v___f_4417_; 
v___f_4417_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataOption___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4417_, 0, v_inst_4416_);
return v___f_4417_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataProd___redArg___lam__0(lean_object* v_inst_4418_, lean_object* v_inst_4419_, lean_object* v_x_4420_){
_start:
{
lean_object* v_fst_4421_; lean_object* v_snd_4422_; lean_object* v___x_4424_; uint8_t v_isShared_4425_; uint8_t v_isSharedCheck_4436_; 
v_fst_4421_ = lean_ctor_get(v_x_4420_, 0);
v_snd_4422_ = lean_ctor_get(v_x_4420_, 1);
v_isSharedCheck_4436_ = !lean_is_exclusive(v_x_4420_);
if (v_isSharedCheck_4436_ == 0)
{
v___x_4424_ = v_x_4420_;
v_isShared_4425_ = v_isSharedCheck_4436_;
goto v_resetjp_4423_;
}
else
{
lean_inc(v_snd_4422_);
lean_inc(v_fst_4421_);
lean_dec(v_x_4420_);
v___x_4424_ = lean_box(0);
v_isShared_4425_ = v_isSharedCheck_4436_;
goto v_resetjp_4423_;
}
v_resetjp_4423_:
{
lean_object* v___x_4426_; lean_object* v___x_4427_; lean_object* v___x_4429_; 
v___x_4426_ = lean_apply_1(v_inst_4418_, v_fst_4421_);
v___x_4427_ = ((lean_object*)(l_Lean_MessageData_ofList___closed__5));
if (v_isShared_4425_ == 0)
{
lean_ctor_set_tag(v___x_4424_, 8);
lean_ctor_set(v___x_4424_, 1, v___x_4427_);
lean_ctor_set(v___x_4424_, 0, v___x_4426_);
v___x_4429_ = v___x_4424_;
goto v_reusejp_4428_;
}
else
{
lean_object* v_reuseFailAlloc_4435_; 
v_reuseFailAlloc_4435_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4435_, 0, v___x_4426_);
lean_ctor_set(v_reuseFailAlloc_4435_, 1, v___x_4427_);
v___x_4429_ = v_reuseFailAlloc_4435_;
goto v_reusejp_4428_;
}
v_reusejp_4428_:
{
lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; 
v___x_4430_ = ((lean_object*)(l_Lean_MessageData_ofList___closed__6));
v___x_4431_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4431_, 0, v___x_4429_);
lean_ctor_set(v___x_4431_, 1, v___x_4430_);
v___x_4432_ = lean_apply_1(v_inst_4419_, v_snd_4422_);
v___x_4433_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4433_, 0, v___x_4431_);
lean_ctor_set(v___x_4433_, 1, v___x_4432_);
v___x_4434_ = l_Lean_MessageData_paren(v___x_4433_);
return v___x_4434_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataProd___redArg(lean_object* v_inst_4437_, lean_object* v_inst_4438_){
_start:
{
lean_object* v___f_4439_; 
v___f_4439_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataProd___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4439_, 0, v_inst_4437_);
lean_closure_set(v___f_4439_, 1, v_inst_4438_);
return v___f_4439_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataProd(lean_object* v_00_u03b1_4440_, lean_object* v_00_u03b2_4441_, lean_object* v_inst_4442_, lean_object* v_inst_4443_){
_start:
{
lean_object* v___f_4444_; 
v___f_4444_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataProd___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4444_, 0, v_inst_4442_);
lean_closure_set(v___f_4444_, 1, v_inst_4443_);
return v___f_4444_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOptionExpr___lam__0(lean_object* v_x_4450_){
_start:
{
if (!lean_is_scalar(v_x_4450_))
{
lean_object* v_val_4452_; lean_object* v___x_4453_; 
v_val_4452_ = lean_ctor_get(v_x_4450_, 0);
lean_inc(v_val_4452_);
lean_dec_ref_known(v_x_4450_, 1);
v___x_4453_ = l_Lean_MessageData_ofExpr(v_val_4452_);
return v___x_4453_;
}
else
{
lean_object* v___x_4451_; 
v___x_4451_ = ((lean_object*)(l_Lean_instToMessageDataOptionExpr___lam__0___closed__2));
return v___x_4451_;
}
}
}
static lean_object* _init_l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__0(void){
_start:
{
lean_object* v___x_4487_; lean_object* v___x_4488_; 
v___x_4487_ = ((lean_object*)(l_Lean_instImpl___closed__1_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
v___x_4488_ = l_String_toRawSubstring_x27(v___x_4487_);
return v___x_4488_;
}
}
static lean_object* _init_l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__7(void){
_start:
{
lean_object* v___x_4503_; lean_object* v___x_4504_; 
v___x_4503_ = ((lean_object*)(l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__6));
v___x_4504_ = l_String_toRawSubstring_x27(v___x_4503_);
return v___x_4504_;
}
}
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1(lean_object* v_x_4518_, lean_object* v_a_4519_, lean_object* v_a_4520_){
_start:
{
lean_object* v___x_4521_; uint8_t v___x_4522_; 
v___x_4521_ = ((lean_object*)(l_Lean_termM_x21___00__closed__1));
lean_inc(v_x_4518_);
v___x_4522_ = l_Lean_Syntax_isOfKind(v_x_4518_, v___x_4521_);
if (v___x_4522_ == 0)
{
lean_object* v___x_4523_; lean_object* v___x_4524_; 
lean_dec(v_x_4518_);
v___x_4523_ = lean_box(1);
v___x_4524_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4524_, 0, v___x_4523_);
lean_ctor_set(v___x_4524_, 1, v_a_4520_);
return v___x_4524_;
}
else
{
lean_object* v_quotContext_4525_; lean_object* v_currMacroScope_4526_; lean_object* v_ref_4527_; lean_object* v___x_4528_; lean_object* v_interpStr_4529_; uint8_t v___x_4530_; lean_object* v___x_4531_; lean_object* v___x_4532_; lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; lean_object* v___x_4538_; lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; lean_object* v___x_4542_; 
v_quotContext_4525_ = lean_ctor_get(v_a_4519_, 1);
v_currMacroScope_4526_ = lean_ctor_get(v_a_4519_, 2);
v_ref_4527_ = lean_ctor_get(v_a_4519_, 5);
v___x_4528_ = lean_unsigned_to_nat(1u);
v_interpStr_4529_ = l_Lean_Syntax_getArg(v_x_4518_, v___x_4528_);
lean_dec(v_x_4518_);
v___x_4530_ = 0;
v___x_4531_ = l_Lean_SourceInfo_fromRef(v_ref_4527_, v___x_4530_);
v___x_4532_ = lean_obj_once(&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__0, &l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__0_once, _init_l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__0);
v___x_4533_ = ((lean_object*)(l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__1));
lean_inc_n(v_currMacroScope_4526_, 2);
lean_inc_n(v_quotContext_4525_, 2);
v___x_4534_ = l_Lean_addMacroScope(v_quotContext_4525_, v___x_4533_, v_currMacroScope_4526_);
v___x_4535_ = ((lean_object*)(l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__5));
lean_inc(v___x_4531_);
v___x_4536_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4536_, 0, v___x_4531_);
lean_ctor_set(v___x_4536_, 1, v___x_4532_);
lean_ctor_set(v___x_4536_, 2, v___x_4534_);
lean_ctor_set(v___x_4536_, 3, v___x_4535_);
v___x_4537_ = lean_obj_once(&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__7, &l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__7_once, _init_l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__7);
v___x_4538_ = ((lean_object*)(l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__8));
v___x_4539_ = l_Lean_addMacroScope(v_quotContext_4525_, v___x_4538_, v_currMacroScope_4526_);
v___x_4540_ = ((lean_object*)(l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__12));
v___x_4541_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4541_, 0, v___x_4531_);
lean_ctor_set(v___x_4541_, 1, v___x_4537_);
lean_ctor_set(v___x_4541_, 2, v___x_4539_);
lean_ctor_set(v___x_4541_, 3, v___x_4540_);
lean_inc_ref(v___x_4541_);
v___x_4542_ = l_Lean_TSyntax_expandInterpolatedStr(v_interpStr_4529_, v___x_4536_, v___x_4541_, v___x_4541_, v_a_4519_, v_a_4520_);
lean_dec(v_interpStr_4529_);
if (lean_ptr_tag(v___x_4542_) == 0)
{
lean_object* v_a_4543_; lean_object* v_a_4544_; lean_object* v___x_4546_; uint8_t v_isShared_4547_; uint8_t v_isSharedCheck_4551_; 
v_a_4543_ = lean_ctor_get(v___x_4542_, 0);
v_a_4544_ = lean_ctor_get(v___x_4542_, 1);
v_isSharedCheck_4551_ = !lean_is_exclusive(v___x_4542_);
if (v_isSharedCheck_4551_ == 0)
{
v___x_4546_ = v___x_4542_;
v_isShared_4547_ = v_isSharedCheck_4551_;
goto v_resetjp_4545_;
}
else
{
lean_inc(v_a_4544_);
lean_inc(v_a_4543_);
lean_dec(v___x_4542_);
v___x_4546_ = lean_box(0);
v_isShared_4547_ = v_isSharedCheck_4551_;
goto v_resetjp_4545_;
}
v_resetjp_4545_:
{
lean_object* v___x_4549_; 
if (v_isShared_4547_ == 0)
{
v___x_4549_ = v___x_4546_;
goto v_reusejp_4548_;
}
else
{
lean_object* v_reuseFailAlloc_4550_; 
v_reuseFailAlloc_4550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4550_, 0, v_a_4543_);
lean_ctor_set(v_reuseFailAlloc_4550_, 1, v_a_4544_);
v___x_4549_ = v_reuseFailAlloc_4550_;
goto v_reusejp_4548_;
}
v_reusejp_4548_:
{
return v___x_4549_;
}
}
}
else
{
lean_object* v_a_4552_; lean_object* v_a_4553_; lean_object* v___x_4555_; uint8_t v_isShared_4556_; uint8_t v_isSharedCheck_4560_; 
v_a_4552_ = lean_ctor_get(v___x_4542_, 0);
v_a_4553_ = lean_ctor_get(v___x_4542_, 1);
v_isSharedCheck_4560_ = !lean_is_exclusive(v___x_4542_);
if (v_isSharedCheck_4560_ == 0)
{
v___x_4555_ = v___x_4542_;
v_isShared_4556_ = v_isSharedCheck_4560_;
goto v_resetjp_4554_;
}
else
{
lean_inc(v_a_4553_);
lean_inc(v_a_4552_);
lean_dec(v___x_4542_);
v___x_4555_ = lean_box(0);
v_isShared_4556_ = v_isSharedCheck_4560_;
goto v_resetjp_4554_;
}
v_resetjp_4554_:
{
lean_object* v___x_4558_; 
if (v_isShared_4556_ == 0)
{
v___x_4558_ = v___x_4555_;
goto v_reusejp_4557_;
}
else
{
lean_object* v_reuseFailAlloc_4559_; 
v_reuseFailAlloc_4559_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4559_, 0, v_a_4552_);
lean_ctor_set(v_reuseFailAlloc_4559_, 1, v_a_4553_);
v___x_4558_ = v_reuseFailAlloc_4559_;
goto v_reusejp_4557_;
}
v_reusejp_4557_:
{
return v___x_4558_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___boxed(lean_object* v_x_4561_, lean_object* v_a_4562_, lean_object* v_a_4563_){
_start:
{
lean_object* v_res_4564_; 
v_res_4564_ = l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1(v_x_4561_, v_a_4562_, v_a_4563_);
lean_dec_ref(v_a_4562_);
return v_res_4564_;
}
}
static lean_object* _init_l_Lean_toMessageList___closed__1(void){
_start:
{
lean_object* v___x_4566_; lean_object* v___x_4567_; 
v___x_4566_ = ((lean_object*)(l_Lean_toMessageList___closed__0));
v___x_4567_ = l_Lean_stringToMessageData(v___x_4566_);
return v___x_4567_;
}
}
LEAN_EXPORT lean_object* l_Lean_toMessageList(lean_object* v_msgs_4568_){
_start:
{
lean_object* v___x_4569_; lean_object* v___x_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; 
v___x_4569_ = lean_array_to_list(v_msgs_4568_);
v___x_4570_ = lean_obj_once(&l_Lean_toMessageList___closed__1, &l_Lean_toMessageList___closed__1_once, _init_l_Lean_toMessageList___closed__1);
v___x_4571_ = l_Lean_MessageData_joinSep(v___x_4569_, v___x_4570_);
v___x_4572_ = l_Lean_indentD(v___x_4571_);
return v___x_4572_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(lean_object* v_env_4573_, lean_object* v_lctx_4574_, lean_object* v_opts_4575_, lean_object* v_msg_4576_){
_start:
{
lean_object* v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; 
v___x_4577_ = l_Lean_Environment_ofKernelEnv(v_env_4573_);
v___x_4578_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2);
v___x_4579_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4579_, 0, v___x_4577_);
lean_ctor_set(v___x_4579_, 1, v___x_4578_);
lean_ctor_set(v___x_4579_, 2, v_lctx_4574_);
lean_ctor_set(v___x_4579_, 3, v_opts_4575_);
v___x_4580_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4580_, 0, v___x_4579_);
lean_ctor_set(v___x_4580_, 1, v_msg_4576_);
return v___x_4580_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4582_; lean_object* v___x_4583_; 
v___x_4582_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___lam__0___closed__0));
v___x_4583_ = l_Lean_stringToMessageData(v___x_4582_);
return v___x_4583_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4585_; lean_object* v___x_4586_; 
v___x_4585_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___lam__0___closed__2));
v___x_4586_ = l_Lean_stringToMessageData(v___x_4585_);
return v___x_4586_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___lam__0___closed__5(void){
_start:
{
lean_object* v___x_4588_; lean_object* v___x_4589_; 
v___x_4588_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___lam__0___closed__4));
v___x_4589_ = l_Lean_stringToMessageData(v___x_4588_);
return v___x_4589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Kernel_Exception_toMessageData___lam__0(lean_object* v_givenType_4590_, lean_object* v_n_4591_, lean_object* v_expectedType_4592_){
_start:
{
lean_object* v___x_4593_; lean_object* v___x_4594_; lean_object* v___x_4595_; lean_object* v___x_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; 
v___x_4593_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___lam__0___closed__1, &l_Lean_Kernel_Exception_toMessageData___lam__0___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___lam__0___closed__1);
v___x_4594_ = l_Lean_MessageData_ofName(v_n_4591_);
v___x_4595_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4595_, 0, v___x_4593_);
lean_ctor_set(v___x_4595_, 1, v___x_4594_);
v___x_4596_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___lam__0___closed__3, &l_Lean_Kernel_Exception_toMessageData___lam__0___closed__3_once, _init_l_Lean_Kernel_Exception_toMessageData___lam__0___closed__3);
v___x_4597_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4597_, 0, v___x_4595_);
lean_ctor_set(v___x_4597_, 1, v___x_4596_);
v___x_4598_ = l_Lean_indentExpr(v_givenType_4590_);
v___x_4599_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4599_, 0, v___x_4597_);
lean_ctor_set(v___x_4599_, 1, v___x_4598_);
v___x_4600_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___lam__0___closed__5, &l_Lean_Kernel_Exception_toMessageData___lam__0___closed__5_once, _init_l_Lean_Kernel_Exception_toMessageData___lam__0___closed__5);
v___x_4601_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4601_, 0, v___x_4599_);
lean_ctor_set(v___x_4601_, 1, v___x_4600_);
v___x_4602_ = l_Lean_indentExpr(v_expectedType_4592_);
v___x_4603_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4603_, 0, v___x_4601_);
lean_ctor_set(v___x_4603_, 1, v___x_4602_);
return v___x_4603_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__0(void){
_start:
{
lean_object* v___x_4604_; lean_object* v___x_4605_; 
v___x_4604_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0);
v___x_4605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4605_, 0, v___x_4604_);
return v___x_4605_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__1(void){
_start:
{
lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; 
v___x_4606_ = lean_box(1);
v___x_4607_ = lean_obj_once(&l_Lean_addMessageContextPartial___redArg___lam__0___closed__1, &l_Lean_addMessageContextPartial___redArg___lam__0___closed__1_once, _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__1);
v___x_4608_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__0, &l_Lean_Kernel_Exception_toMessageData___closed__0_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__0);
v___x_4609_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4609_, 0, v___x_4608_);
lean_ctor_set(v___x_4609_, 1, v___x_4607_);
lean_ctor_set(v___x_4609_, 2, v___x_4606_);
return v___x_4609_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__3(void){
_start:
{
lean_object* v___x_4611_; lean_object* v___x_4612_; 
v___x_4611_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__2));
v___x_4612_ = l_Lean_stringToMessageData(v___x_4611_);
return v___x_4612_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__5(void){
_start:
{
lean_object* v___x_4614_; lean_object* v___x_4615_; 
v___x_4614_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__4));
v___x_4615_ = l_Lean_stringToMessageData(v___x_4614_);
return v___x_4615_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__7(void){
_start:
{
lean_object* v___x_4617_; lean_object* v___x_4618_; 
v___x_4617_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__6));
v___x_4618_ = l_Lean_stringToMessageData(v___x_4617_);
return v___x_4618_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__12(void){
_start:
{
lean_object* v___x_4625_; lean_object* v___x_4626_; 
v___x_4625_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__11));
v___x_4626_ = l_Lean_stringToMessageData(v___x_4625_);
return v___x_4626_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__14(void){
_start:
{
lean_object* v___x_4628_; lean_object* v___x_4629_; 
v___x_4628_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__13));
v___x_4629_ = l_Lean_stringToMessageData(v___x_4628_);
return v___x_4629_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__16(void){
_start:
{
lean_object* v___x_4631_; lean_object* v___x_4632_; 
v___x_4631_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__15));
v___x_4632_ = l_Lean_stringToMessageData(v___x_4631_);
return v___x_4632_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__18(void){
_start:
{
lean_object* v___x_4634_; lean_object* v___x_4635_; 
v___x_4634_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__17));
v___x_4635_ = l_Lean_stringToMessageData(v___x_4634_);
return v___x_4635_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__20(void){
_start:
{
lean_object* v___x_4637_; lean_object* v___x_4638_; 
v___x_4637_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__19));
v___x_4638_ = l_Lean_stringToMessageData(v___x_4637_);
return v___x_4638_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__22(void){
_start:
{
lean_object* v___x_4640_; lean_object* v___x_4641_; 
v___x_4640_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__21));
v___x_4641_ = l_Lean_stringToMessageData(v___x_4640_);
return v___x_4641_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__24(void){
_start:
{
lean_object* v___x_4643_; lean_object* v___x_4644_; 
v___x_4643_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__23));
v___x_4644_ = l_Lean_stringToMessageData(v___x_4643_);
return v___x_4644_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__26(void){
_start:
{
lean_object* v___x_4646_; lean_object* v___x_4647_; 
v___x_4646_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__25));
v___x_4647_ = l_Lean_stringToMessageData(v___x_4646_);
return v___x_4647_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__28(void){
_start:
{
lean_object* v___x_4649_; lean_object* v___x_4650_; 
v___x_4649_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__27));
v___x_4650_ = l_Lean_stringToMessageData(v___x_4649_);
return v___x_4650_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__30(void){
_start:
{
lean_object* v___x_4652_; lean_object* v___x_4653_; 
v___x_4652_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__29));
v___x_4653_ = l_Lean_stringToMessageData(v___x_4652_);
return v___x_4653_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__32(void){
_start:
{
lean_object* v___x_4655_; lean_object* v___x_4656_; 
v___x_4655_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__31));
v___x_4656_ = l_Lean_stringToMessageData(v___x_4655_);
return v___x_4656_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__34(void){
_start:
{
lean_object* v___x_4658_; lean_object* v___x_4659_; 
v___x_4658_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__33));
v___x_4659_ = l_Lean_stringToMessageData(v___x_4658_);
return v___x_4659_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__36(void){
_start:
{
lean_object* v___x_4661_; lean_object* v___x_4662_; 
v___x_4661_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__35));
v___x_4662_ = l_Lean_stringToMessageData(v___x_4661_);
return v___x_4662_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__38(void){
_start:
{
lean_object* v___x_4664_; lean_object* v___x_4665_; 
v___x_4664_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__37));
v___x_4665_ = l_Lean_stringToMessageData(v___x_4664_);
return v___x_4665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Kernel_Exception_toMessageData(lean_object* v_e_4686_, lean_object* v_opts_4687_){
_start:
{
switch(lean_obj_tag(v_e_4686_))
{
case 0:
{
lean_object* v_env_4688_; lean_object* v_name_4689_; lean_object* v___x_4691_; uint8_t v_isShared_4692_; uint8_t v_isSharedCheck_4702_; 
v_env_4688_ = lean_ctor_get(v_e_4686_, 0);
v_name_4689_ = lean_ctor_get(v_e_4686_, 1);
v_isSharedCheck_4702_ = !lean_is_exclusive(v_e_4686_);
if (v_isSharedCheck_4702_ == 0)
{
v___x_4691_ = v_e_4686_;
v_isShared_4692_ = v_isSharedCheck_4702_;
goto v_resetjp_4690_;
}
else
{
lean_inc(v_name_4689_);
lean_inc(v_env_4688_);
lean_dec(v_e_4686_);
v___x_4691_ = lean_box(0);
v_isShared_4692_ = v_isSharedCheck_4702_;
goto v_resetjp_4690_;
}
v_resetjp_4690_:
{
lean_object* v___x_4693_; lean_object* v___x_4694_; lean_object* v___x_4695_; lean_object* v___x_4697_; 
v___x_4693_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__1, &l_Lean_Kernel_Exception_toMessageData___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__1);
v___x_4694_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__3, &l_Lean_Kernel_Exception_toMessageData___closed__3_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__3);
v___x_4695_ = l_Lean_MessageData_ofName(v_name_4689_);
if (v_isShared_4692_ == 0)
{
lean_ctor_set_tag(v___x_4691_, 8);
lean_ctor_set(v___x_4691_, 1, v___x_4695_);
lean_ctor_set(v___x_4691_, 0, v___x_4694_);
v___x_4697_ = v___x_4691_;
goto v_reusejp_4696_;
}
else
{
lean_object* v_reuseFailAlloc_4701_; 
v_reuseFailAlloc_4701_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4701_, 0, v___x_4694_);
lean_ctor_set(v_reuseFailAlloc_4701_, 1, v___x_4695_);
v___x_4697_ = v_reuseFailAlloc_4701_;
goto v_reusejp_4696_;
}
v_reusejp_4696_:
{
lean_object* v___x_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; 
v___x_4698_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__5, &l_Lean_Kernel_Exception_toMessageData___closed__5_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__5);
v___x_4699_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4699_, 0, v___x_4697_);
lean_ctor_set(v___x_4699_, 1, v___x_4698_);
v___x_4700_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4688_, v___x_4693_, v_opts_4687_, v___x_4699_);
return v___x_4700_;
}
}
}
case 1:
{
lean_object* v_env_4703_; lean_object* v_name_4704_; lean_object* v___x_4706_; uint8_t v_isShared_4707_; uint8_t v_isSharedCheck_4718_; 
v_env_4703_ = lean_ctor_get(v_e_4686_, 0);
v_name_4704_ = lean_ctor_get(v_e_4686_, 1);
v_isSharedCheck_4718_ = !lean_is_exclusive(v_e_4686_);
if (v_isSharedCheck_4718_ == 0)
{
v___x_4706_ = v_e_4686_;
v_isShared_4707_ = v_isSharedCheck_4718_;
goto v_resetjp_4705_;
}
else
{
lean_inc(v_name_4704_);
lean_inc(v_env_4703_);
lean_dec(v_e_4686_);
v___x_4706_ = lean_box(0);
v_isShared_4707_ = v_isSharedCheck_4718_;
goto v_resetjp_4705_;
}
v_resetjp_4705_:
{
lean_object* v___x_4708_; lean_object* v___x_4709_; uint8_t v___x_4710_; lean_object* v___x_4711_; lean_object* v___x_4713_; 
v___x_4708_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__1, &l_Lean_Kernel_Exception_toMessageData___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__1);
v___x_4709_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__7, &l_Lean_Kernel_Exception_toMessageData___closed__7_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__7);
v___x_4710_ = 1;
v___x_4711_ = l_Lean_MessageData_ofConstName(v_name_4704_, v___x_4710_);
if (v_isShared_4707_ == 0)
{
lean_ctor_set_tag(v___x_4706_, 8);
lean_ctor_set(v___x_4706_, 1, v___x_4711_);
lean_ctor_set(v___x_4706_, 0, v___x_4709_);
v___x_4713_ = v___x_4706_;
goto v_reusejp_4712_;
}
else
{
lean_object* v_reuseFailAlloc_4717_; 
v_reuseFailAlloc_4717_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4717_, 0, v___x_4709_);
lean_ctor_set(v_reuseFailAlloc_4717_, 1, v___x_4711_);
v___x_4713_ = v_reuseFailAlloc_4717_;
goto v_reusejp_4712_;
}
v_reusejp_4712_:
{
lean_object* v___x_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; 
v___x_4714_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__5, &l_Lean_Kernel_Exception_toMessageData___closed__5_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__5);
v___x_4715_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4715_, 0, v___x_4713_);
lean_ctor_set(v___x_4715_, 1, v___x_4714_);
v___x_4716_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4703_, v___x_4708_, v_opts_4687_, v___x_4715_);
return v___x_4716_;
}
}
}
case 2:
{
lean_object* v_env_4719_; lean_object* v_decl_4720_; lean_object* v_givenType_4721_; lean_object* v___x_4722_; 
v_env_4719_ = lean_ctor_get(v_e_4686_, 0);
lean_inc_ref(v_env_4719_);
v_decl_4720_ = lean_ctor_get(v_e_4686_, 1);
lean_inc(v_decl_4720_);
v_givenType_4721_ = lean_ctor_get(v_e_4686_, 2);
lean_inc_ref(v_givenType_4721_);
lean_dec_ref_known(v_e_4686_, 3);
v___x_4722_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__1, &l_Lean_Kernel_Exception_toMessageData___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__1);
switch(lean_obj_tag(v_decl_4720_))
{
case 1:
{
lean_object* v_val_4723_; lean_object* v_toConstantVal_4724_; lean_object* v_name_4725_; lean_object* v_type_4726_; lean_object* v___x_4727_; lean_object* v___x_4728_; 
v_val_4723_ = lean_ctor_get(v_decl_4720_, 0);
lean_inc_ref(v_val_4723_);
lean_dec_ref_known(v_decl_4720_, 1);
v_toConstantVal_4724_ = lean_ctor_get(v_val_4723_, 0);
lean_inc_ref(v_toConstantVal_4724_);
lean_dec_ref(v_val_4723_);
v_name_4725_ = lean_ctor_get(v_toConstantVal_4724_, 0);
lean_inc(v_name_4725_);
v_type_4726_ = lean_ctor_get(v_toConstantVal_4724_, 2);
lean_inc_ref(v_type_4726_);
lean_dec_ref(v_toConstantVal_4724_);
v___x_4727_ = l_Lean_Kernel_Exception_toMessageData___lam__0(v_givenType_4721_, v_name_4725_, v_type_4726_);
v___x_4728_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4719_, v___x_4722_, v_opts_4687_, v___x_4727_);
return v___x_4728_;
}
case 2:
{
lean_object* v_val_4729_; lean_object* v_toConstantVal_4730_; lean_object* v_name_4731_; lean_object* v_type_4732_; lean_object* v___x_4733_; lean_object* v___x_4734_; 
v_val_4729_ = lean_ctor_get(v_decl_4720_, 0);
lean_inc_ref(v_val_4729_);
lean_dec_ref_known(v_decl_4720_, 1);
v_toConstantVal_4730_ = lean_ctor_get(v_val_4729_, 0);
lean_inc_ref(v_toConstantVal_4730_);
lean_dec_ref(v_val_4729_);
v_name_4731_ = lean_ctor_get(v_toConstantVal_4730_, 0);
lean_inc(v_name_4731_);
v_type_4732_ = lean_ctor_get(v_toConstantVal_4730_, 2);
lean_inc_ref(v_type_4732_);
lean_dec_ref(v_toConstantVal_4730_);
v___x_4733_ = l_Lean_Kernel_Exception_toMessageData___lam__0(v_givenType_4721_, v_name_4731_, v_type_4732_);
v___x_4734_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4719_, v___x_4722_, v_opts_4687_, v___x_4733_);
return v___x_4734_;
}
default: 
{
lean_object* v___x_4735_; lean_object* v___x_4736_; 
lean_dec_ref(v_givenType_4721_);
lean_dec(v_decl_4720_);
v___x_4735_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__10));
v___x_4736_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4719_, v___x_4722_, v_opts_4687_, v___x_4735_);
return v___x_4736_;
}
}
}
case 3:
{
lean_object* v_env_4737_; lean_object* v_name_4738_; lean_object* v___x_4739_; lean_object* v___x_4740_; uint8_t v___x_4741_; lean_object* v___x_4742_; lean_object* v___x_4743_; lean_object* v___x_4744_; lean_object* v___x_4745_; lean_object* v___x_4746_; 
v_env_4737_ = lean_ctor_get(v_e_4686_, 0);
lean_inc_ref(v_env_4737_);
v_name_4738_ = lean_ctor_get(v_e_4686_, 1);
lean_inc(v_name_4738_);
lean_dec_ref_known(v_e_4686_, 3);
v___x_4739_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__1, &l_Lean_Kernel_Exception_toMessageData___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__1);
v___x_4740_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__12, &l_Lean_Kernel_Exception_toMessageData___closed__12_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__12);
v___x_4741_ = 1;
v___x_4742_ = l_Lean_MessageData_ofConstName(v_name_4738_, v___x_4741_);
v___x_4743_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4743_, 0, v___x_4740_);
lean_ctor_set(v___x_4743_, 1, v___x_4742_);
v___x_4744_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__5, &l_Lean_Kernel_Exception_toMessageData___closed__5_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__5);
v___x_4745_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4745_, 0, v___x_4743_);
lean_ctor_set(v___x_4745_, 1, v___x_4744_);
v___x_4746_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4737_, v___x_4739_, v_opts_4687_, v___x_4745_);
return v___x_4746_;
}
case 4:
{
lean_object* v_env_4747_; lean_object* v_name_4748_; lean_object* v_expr_4749_; lean_object* v___x_4750_; lean_object* v___x_4751_; uint8_t v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4755_; lean_object* v___x_4756_; lean_object* v___x_4757_; lean_object* v___x_4758_; lean_object* v___x_4759_; 
v_env_4747_ = lean_ctor_get(v_e_4686_, 0);
lean_inc_ref(v_env_4747_);
v_name_4748_ = lean_ctor_get(v_e_4686_, 1);
lean_inc(v_name_4748_);
v_expr_4749_ = lean_ctor_get(v_e_4686_, 2);
lean_inc_ref(v_expr_4749_);
lean_dec_ref_known(v_e_4686_, 3);
v___x_4750_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__1, &l_Lean_Kernel_Exception_toMessageData___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__1);
v___x_4751_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__14, &l_Lean_Kernel_Exception_toMessageData___closed__14_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__14);
v___x_4752_ = 1;
v___x_4753_ = l_Lean_MessageData_ofConstName(v_name_4748_, v___x_4752_);
v___x_4754_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4754_, 0, v___x_4751_);
lean_ctor_set(v___x_4754_, 1, v___x_4753_);
v___x_4755_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__16, &l_Lean_Kernel_Exception_toMessageData___closed__16_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__16);
v___x_4756_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4756_, 0, v___x_4754_);
lean_ctor_set(v___x_4756_, 1, v___x_4755_);
v___x_4757_ = l_Lean_indentExpr(v_expr_4749_);
v___x_4758_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4758_, 0, v___x_4756_);
lean_ctor_set(v___x_4758_, 1, v___x_4757_);
v___x_4759_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4747_, v___x_4750_, v_opts_4687_, v___x_4758_);
return v___x_4759_;
}
case 5:
{
lean_object* v_env_4760_; lean_object* v_lctx_4761_; lean_object* v_expr_4762_; lean_object* v___x_4763_; lean_object* v___x_4764_; lean_object* v___x_4765_; lean_object* v___x_4766_; 
v_env_4760_ = lean_ctor_get(v_e_4686_, 0);
lean_inc_ref(v_env_4760_);
v_lctx_4761_ = lean_ctor_get(v_e_4686_, 1);
lean_inc_ref(v_lctx_4761_);
v_expr_4762_ = lean_ctor_get(v_e_4686_, 2);
lean_inc_ref(v_expr_4762_);
lean_dec_ref_known(v_e_4686_, 3);
v___x_4763_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__18, &l_Lean_Kernel_Exception_toMessageData___closed__18_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__18);
v___x_4764_ = l_Lean_indentExpr(v_expr_4762_);
v___x_4765_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4765_, 0, v___x_4763_);
lean_ctor_set(v___x_4765_, 1, v___x_4764_);
v___x_4766_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4760_, v_lctx_4761_, v_opts_4687_, v___x_4765_);
return v___x_4766_;
}
case 6:
{
lean_object* v_env_4767_; lean_object* v_lctx_4768_; lean_object* v_expr_4769_; lean_object* v___x_4770_; lean_object* v___x_4771_; lean_object* v___x_4772_; lean_object* v___x_4773_; 
v_env_4767_ = lean_ctor_get(v_e_4686_, 0);
lean_inc_ref(v_env_4767_);
v_lctx_4768_ = lean_ctor_get(v_e_4686_, 1);
lean_inc_ref(v_lctx_4768_);
v_expr_4769_ = lean_ctor_get(v_e_4686_, 2);
lean_inc_ref(v_expr_4769_);
lean_dec_ref_known(v_e_4686_, 3);
v___x_4770_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__20, &l_Lean_Kernel_Exception_toMessageData___closed__20_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__20);
v___x_4771_ = l_Lean_indentExpr(v_expr_4769_);
v___x_4772_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4772_, 0, v___x_4770_);
lean_ctor_set(v___x_4772_, 1, v___x_4771_);
v___x_4773_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4767_, v_lctx_4768_, v_opts_4687_, v___x_4772_);
return v___x_4773_;
}
case 7:
{
lean_object* v_env_4774_; lean_object* v_lctx_4775_; lean_object* v_name_4776_; lean_object* v___x_4777_; lean_object* v___x_4778_; lean_object* v___x_4779_; lean_object* v___x_4780_; lean_object* v___x_4781_; lean_object* v___x_4782_; 
v_env_4774_ = lean_ctor_get(v_e_4686_, 0);
lean_inc_ref(v_env_4774_);
v_lctx_4775_ = lean_ctor_get(v_e_4686_, 1);
lean_inc_ref(v_lctx_4775_);
v_name_4776_ = lean_ctor_get(v_e_4686_, 2);
lean_inc(v_name_4776_);
lean_dec_ref_known(v_e_4686_, 5);
v___x_4777_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__22, &l_Lean_Kernel_Exception_toMessageData___closed__22_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__22);
v___x_4778_ = l_Lean_MessageData_ofName(v_name_4776_);
v___x_4779_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4779_, 0, v___x_4777_);
lean_ctor_set(v___x_4779_, 1, v___x_4778_);
v___x_4780_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__5, &l_Lean_Kernel_Exception_toMessageData___closed__5_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__5);
v___x_4781_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4781_, 0, v___x_4779_);
lean_ctor_set(v___x_4781_, 1, v___x_4780_);
v___x_4782_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4774_, v_lctx_4775_, v_opts_4687_, v___x_4781_);
return v___x_4782_;
}
case 8:
{
lean_object* v_env_4783_; lean_object* v_lctx_4784_; lean_object* v_expr_4785_; lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; lean_object* v___x_4789_; 
v_env_4783_ = lean_ctor_get(v_e_4686_, 0);
lean_inc_ref(v_env_4783_);
v_lctx_4784_ = lean_ctor_get(v_e_4686_, 1);
lean_inc_ref(v_lctx_4784_);
v_expr_4785_ = lean_ctor_get(v_e_4686_, 2);
lean_inc_ref(v_expr_4785_);
lean_dec_ref_known(v_e_4686_, 4);
v___x_4786_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__24, &l_Lean_Kernel_Exception_toMessageData___closed__24_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__24);
v___x_4787_ = l_Lean_indentExpr(v_expr_4785_);
v___x_4788_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4788_, 0, v___x_4786_);
lean_ctor_set(v___x_4788_, 1, v___x_4787_);
v___x_4789_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4783_, v_lctx_4784_, v_opts_4687_, v___x_4788_);
return v___x_4789_;
}
case 9:
{
lean_object* v_env_4790_; lean_object* v_lctx_4791_; lean_object* v_app_4792_; lean_object* v_funType_4793_; lean_object* v_argType_4794_; lean_object* v___x_4795_; lean_object* v___x_4796_; lean_object* v___x_4797_; lean_object* v___x_4798_; lean_object* v___x_4799_; lean_object* v___x_4800_; lean_object* v___x_4801_; lean_object* v___x_4802_; lean_object* v___x_4803_; lean_object* v___x_4804_; lean_object* v___x_4805_; lean_object* v___x_4806_; 
v_env_4790_ = lean_ctor_get(v_e_4686_, 0);
lean_inc_ref(v_env_4790_);
v_lctx_4791_ = lean_ctor_get(v_e_4686_, 1);
lean_inc_ref(v_lctx_4791_);
v_app_4792_ = lean_ctor_get(v_e_4686_, 2);
lean_inc_ref(v_app_4792_);
v_funType_4793_ = lean_ctor_get(v_e_4686_, 3);
lean_inc_ref(v_funType_4793_);
v_argType_4794_ = lean_ctor_get(v_e_4686_, 4);
lean_inc_ref(v_argType_4794_);
lean_dec_ref_known(v_e_4686_, 5);
v___x_4795_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__26, &l_Lean_Kernel_Exception_toMessageData___closed__26_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__26);
v___x_4796_ = l_Lean_indentExpr(v_app_4792_);
v___x_4797_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4797_, 0, v___x_4795_);
lean_ctor_set(v___x_4797_, 1, v___x_4796_);
v___x_4798_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__28, &l_Lean_Kernel_Exception_toMessageData___closed__28_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__28);
v___x_4799_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4799_, 0, v___x_4797_);
lean_ctor_set(v___x_4799_, 1, v___x_4798_);
v___x_4800_ = l_Lean_indentExpr(v_argType_4794_);
v___x_4801_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4801_, 0, v___x_4799_);
lean_ctor_set(v___x_4801_, 1, v___x_4800_);
v___x_4802_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__30, &l_Lean_Kernel_Exception_toMessageData___closed__30_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__30);
v___x_4803_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4803_, 0, v___x_4801_);
lean_ctor_set(v___x_4803_, 1, v___x_4802_);
v___x_4804_ = l_Lean_indentExpr(v_funType_4793_);
v___x_4805_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4805_, 0, v___x_4803_);
lean_ctor_set(v___x_4805_, 1, v___x_4804_);
v___x_4806_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4790_, v_lctx_4791_, v_opts_4687_, v___x_4805_);
return v___x_4806_;
}
case 10:
{
lean_object* v_env_4807_; lean_object* v_lctx_4808_; lean_object* v_proj_4809_; lean_object* v___x_4810_; lean_object* v___x_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; 
v_env_4807_ = lean_ctor_get(v_e_4686_, 0);
lean_inc_ref(v_env_4807_);
v_lctx_4808_ = lean_ctor_get(v_e_4686_, 1);
lean_inc_ref(v_lctx_4808_);
v_proj_4809_ = lean_ctor_get(v_e_4686_, 2);
lean_inc_ref(v_proj_4809_);
lean_dec_ref_known(v_e_4686_, 3);
v___x_4810_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__32, &l_Lean_Kernel_Exception_toMessageData___closed__32_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__32);
v___x_4811_ = l_Lean_indentExpr(v_proj_4809_);
v___x_4812_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4812_, 0, v___x_4810_);
lean_ctor_set(v___x_4812_, 1, v___x_4811_);
v___x_4813_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4807_, v_lctx_4808_, v_opts_4687_, v___x_4812_);
return v___x_4813_;
}
case 11:
{
lean_object* v_env_4814_; lean_object* v_name_4815_; lean_object* v_type_4816_; lean_object* v___x_4817_; lean_object* v___x_4818_; uint8_t v___x_4819_; lean_object* v___x_4820_; lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___x_4823_; lean_object* v___x_4824_; lean_object* v___x_4825_; lean_object* v___x_4826_; 
v_env_4814_ = lean_ctor_get(v_e_4686_, 0);
lean_inc_ref(v_env_4814_);
v_name_4815_ = lean_ctor_get(v_e_4686_, 1);
lean_inc(v_name_4815_);
v_type_4816_ = lean_ctor_get(v_e_4686_, 2);
lean_inc_ref(v_type_4816_);
lean_dec_ref_known(v_e_4686_, 3);
v___x_4817_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__1, &l_Lean_Kernel_Exception_toMessageData___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__1);
v___x_4818_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__34, &l_Lean_Kernel_Exception_toMessageData___closed__34_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__34);
v___x_4819_ = 1;
v___x_4820_ = l_Lean_MessageData_ofConstName(v_name_4815_, v___x_4819_);
v___x_4821_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4821_, 0, v___x_4818_);
lean_ctor_set(v___x_4821_, 1, v___x_4820_);
v___x_4822_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__36, &l_Lean_Kernel_Exception_toMessageData___closed__36_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__36);
v___x_4823_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4823_, 0, v___x_4821_);
lean_ctor_set(v___x_4823_, 1, v___x_4822_);
v___x_4824_ = l_Lean_indentExpr(v_type_4816_);
v___x_4825_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4825_, 0, v___x_4823_);
lean_ctor_set(v___x_4825_, 1, v___x_4824_);
v___x_4826_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4814_, v___x_4817_, v_opts_4687_, v___x_4825_);
return v___x_4826_;
}
case 12:
{
lean_object* v_msg_4827_; lean_object* v___x_4828_; lean_object* v___x_4829_; lean_object* v___x_4830_; 
lean_dec_ref(v_opts_4687_);
v_msg_4827_ = lean_ctor_get(v_e_4686_, 0);
lean_inc_ref(v_msg_4827_);
lean_dec_ref_known(v_e_4686_, 1);
v___x_4828_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__38, &l_Lean_Kernel_Exception_toMessageData___closed__38_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__38);
v___x_4829_ = l_Lean_stringToMessageData(v_msg_4827_);
v___x_4830_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4830_, 0, v___x_4828_);
lean_ctor_set(v___x_4830_, 1, v___x_4829_);
return v___x_4830_;
}
case 13:
{
lean_object* v___x_4831_; 
lean_dec_ref(v_opts_4687_);
v___x_4831_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__41));
return v___x_4831_;
}
case 14:
{
lean_object* v___x_4832_; 
lean_dec_ref(v_opts_4687_);
v___x_4832_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__44));
return v___x_4832_;
}
case 15:
{
lean_object* v___x_4833_; 
lean_dec_ref(v_opts_4687_);
v___x_4833_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__47));
return v___x_4833_;
}
case 16:
{
lean_object* v___x_4834_; 
lean_dec_ref(v_opts_4687_);
v___x_4834_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__50));
return v___x_4834_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_toTraceElem___redArg(lean_object* v_inst_4835_, lean_object* v_e_4836_, lean_object* v_cls_4837_){
_start:
{
lean_object* v___x_4838_; double v___x_4839_; uint8_t v___x_4840_; lean_object* v___x_4841_; lean_object* v___x_4842_; lean_object* v___x_4843_; lean_object* v___x_4844_; lean_object* v___x_4845_; 
v___x_4838_ = lean_box(0);
v___x_4839_ = lean_float_of_bits(0ULL);
v___x_4840_ = 1;
v___x_4841_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__2));
v___x_4842_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4842_, 0, v_cls_4837_);
lean_ctor_set(v___x_4842_, 1, v___x_4838_);
lean_ctor_set(v___x_4842_, 2, v___x_4841_);
lean_ctor_set_float(v___x_4842_, sizeof(void*)*3, v___x_4839_);
lean_ctor_set_float(v___x_4842_, sizeof(void*)*3 + 8, v___x_4839_);
lean_ctor_set_uint8(v___x_4842_, sizeof(void*)*3 + 16, v___x_4840_);
v___x_4843_ = lean_apply_1(v_inst_4835_, v_e_4836_);
v___x_4844_ = ((lean_object*)(l_Lean_stringToMessageData___closed__0));
v___x_4845_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4845_, 0, v___x_4842_);
lean_ctor_set(v___x_4845_, 1, v___x_4843_);
lean_ctor_set(v___x_4845_, 2, v___x_4844_);
return v___x_4845_;
}
}
LEAN_EXPORT lean_object* l_Lean_toTraceElem(lean_object* v_00_u03b1_4846_, lean_object* v_inst_4847_, lean_object* v_e_4848_, lean_object* v_cls_4849_){
_start:
{
lean_object* v___x_4850_; 
v___x_4850_ = l_Lean_toTraceElem___redArg(v_inst_4847_, v_e_4848_, v_cls_4849_);
return v___x_4850_;
}
}
lean_object* runtime_initialize_Init_Data_Slice_Array(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_PPExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_Sorry(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Format_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Length(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Message(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Slice_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_PPExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_Sorry(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedMessageSeverity_default = _init_l_Lean_instInhabitedMessageSeverity_default();
l_Lean_instInhabitedMessageSeverity = _init_l_Lean_instInhabitedMessageSeverity();
l_Lean_instInhabitedTraceResult_default = _init_l_Lean_instInhabitedTraceResult_default();
l_Lean_instInhabitedTraceResult = _init_l_Lean_instInhabitedTraceResult();
res = l___private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_MessageData_maxTraceChildren = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_MessageData_maxTraceChildren);
lean_dec_ref(res);
l_Lean_instInhabitedMessageLog_default = _init_l_Lean_instInhabitedMessageLog_default();
lean_mark_persistent(l_Lean_instInhabitedMessageLog_default);
l_Lean_instInhabitedMessageLog = _init_l_Lean_instInhabitedMessageLog();
lean_mark_persistent(l_Lean_instInhabitedMessageLog);
l_Lean_MessageLog_empty = _init_l_Lean_MessageLog_empty();
lean_mark_persistent(l_Lean_MessageLog_empty);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Message(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Slice_Array(uint8_t builtin);
lean_object* initialize_Lean_Util_PPExt(uint8_t builtin);
lean_object* initialize_Lean_Util_Sorry(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_Format_Macro(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_String_Length(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Message(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Slice_Array(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_PPExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_Sorry(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Message(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Message(builtin);
}
#ifdef __cplusplus
}
#endif
