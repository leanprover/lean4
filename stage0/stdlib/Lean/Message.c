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
lean_object* l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lean_instFromJsonPosition_fromJson(lean_object*);
lean_object* l_Lean_Json_getBool_x3f(lean_object*);
lean_object* l_Lean_Json_getTag_x3f(lean_object*);
lean_object* l_Lean_Name_fromJson_x3f(lean_object*);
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
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_toList___redArg(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_List_getLast_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Option_fromJson_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValAs_x3f___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_instFromJsonMessageSeverity_fromJson(lean_object*);
static const lean_closure_object l_Lean_instFromJsonMessageSeverity___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonMessageSeverity_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHover___lam__0(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_();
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
static const lean_closure_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Json_getStr_x3f, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
static const lean_closure_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonPosition_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__11 = (const lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__11_value;
static const lean_closure_object l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Option_fromJson_x3f, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__11_value)} };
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
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage_fromJson(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__5___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_instFromJsonSerialMessage_fromJson(lean_object*);
static const lean_closure_object l_Lean_instFromJsonSerialMessage___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonSerialMessage_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Lean_instFromJsonMessageSeverity_fromJson(lean_object* v_json_202_){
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
return v___x_212_;
}
else
{
lean_object* v___x_213_; 
v___x_213_ = ((lean_object*)(l_Lean_instFromJsonMessageSeverity_fromJson___closed__4));
return v___x_213_;
}
}
else
{
lean_object* v___x_214_; 
lean_dec(v_val_205_);
v___x_214_ = ((lean_object*)(l_Lean_instFromJsonMessageSeverity_fromJson___closed__5));
return v___x_214_;
}
}
else
{
lean_object* v___x_215_; 
lean_dec(v_val_205_);
v___x_215_ = ((lean_object*)(l_Lean_instFromJsonMessageSeverity_fromJson___closed__6));
return v___x_215_;
}
}
else
{
lean_object* v___x_204_; 
v___x_204_ = ((lean_object*)(l_Lean_instFromJsonMessageSeverity_fromJson___closed__1));
return v___x_204_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_toString(uint8_t v_x_218_){
_start:
{
switch(v_x_218_)
{
case 0:
{
lean_object* v___x_219_; 
v___x_219_ = ((lean_object*)(l_Lean_instToJsonMessageSeverity_toJson___closed__0));
return v___x_219_;
}
case 1:
{
lean_object* v___x_220_; 
v___x_220_ = ((lean_object*)(l_Lean_instToJsonMessageSeverity_toJson___closed__2));
return v___x_220_;
}
case 2:
{
lean_object* v___x_221_; 
v___x_221_ = ((lean_object*)(l_Lean_instToJsonMessageSeverity_toJson___closed__4));
return v___x_221_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageSeverity_toString___boxed(lean_object* v_x_222_){
_start:
{
uint8_t v_x_28__boxed_223_; lean_object* v_res_224_; 
v_x_28__boxed_223_ = lean_unbox(v_x_222_);
v_res_224_ = l_Lean_MessageSeverity_toString(v_x_28__boxed_223_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorIdx___impl(uint8_t v_x_227_){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = lean_box(v_x_227_);
v___x_229_ = lean_obj_tag_nat(v___x_228_);
lean_dec(v___x_228_);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorIdx___impl___boxed(lean_object* v_x_230_){
_start:
{
uint8_t v_x_4__boxed_231_; lean_object* v_res_232_; 
v_x_4__boxed_231_ = lean_unbox(v_x_230_);
v_res_232_ = l_Lean_TraceResult_ctorIdx___impl(v_x_4__boxed_231_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorElim___redArg(lean_object* v_k_233_){
_start:
{
lean_inc(v_k_233_);
return v_k_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorElim___redArg___boxed(lean_object* v_k_234_){
_start:
{
lean_object* v_res_235_; 
v_res_235_ = l_Lean_TraceResult_ctorElim___redArg(v_k_234_);
lean_dec(v_k_234_);
return v_res_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorElim(lean_object* v_motive_236_, lean_object* v_ctorIdx_237_, uint8_t v_t_238_, lean_object* v_h_239_, lean_object* v_k_240_){
_start:
{
lean_inc(v_k_240_);
return v_k_240_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_ctorElim___boxed(lean_object* v_motive_241_, lean_object* v_ctorIdx_242_, lean_object* v_t_243_, lean_object* v_h_244_, lean_object* v_k_245_){
_start:
{
uint8_t v_t_boxed_246_; lean_object* v_res_247_; 
v_t_boxed_246_ = lean_unbox(v_t_243_);
v_res_247_ = l_Lean_TraceResult_ctorElim(v_motive_241_, v_ctorIdx_242_, v_t_boxed_246_, v_h_244_, v_k_245_);
lean_dec(v_k_245_);
lean_dec(v_ctorIdx_242_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_success_elim___redArg(lean_object* v_success_248_){
_start:
{
lean_inc(v_success_248_);
return v_success_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_success_elim___redArg___boxed(lean_object* v_success_249_){
_start:
{
lean_object* v_res_250_; 
v_res_250_ = l_Lean_TraceResult_success_elim___redArg(v_success_249_);
lean_dec(v_success_249_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_success_elim(lean_object* v_motive_251_, uint8_t v_t_252_, lean_object* v_h_253_, lean_object* v_success_254_){
_start:
{
lean_inc(v_success_254_);
return v_success_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_success_elim___boxed(lean_object* v_motive_255_, lean_object* v_t_256_, lean_object* v_h_257_, lean_object* v_success_258_){
_start:
{
uint8_t v_t_boxed_259_; lean_object* v_res_260_; 
v_t_boxed_259_ = lean_unbox(v_t_256_);
v_res_260_ = l_Lean_TraceResult_success_elim(v_motive_255_, v_t_boxed_259_, v_h_257_, v_success_258_);
lean_dec(v_success_258_);
return v_res_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_failure_elim___redArg(lean_object* v_failure_261_){
_start:
{
lean_inc(v_failure_261_);
return v_failure_261_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_failure_elim___redArg___boxed(lean_object* v_failure_262_){
_start:
{
lean_object* v_res_263_; 
v_res_263_ = l_Lean_TraceResult_failure_elim___redArg(v_failure_262_);
lean_dec(v_failure_262_);
return v_res_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_failure_elim(lean_object* v_motive_264_, uint8_t v_t_265_, lean_object* v_h_266_, lean_object* v_failure_267_){
_start:
{
lean_inc(v_failure_267_);
return v_failure_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_failure_elim___boxed(lean_object* v_motive_268_, lean_object* v_t_269_, lean_object* v_h_270_, lean_object* v_failure_271_){
_start:
{
uint8_t v_t_boxed_272_; lean_object* v_res_273_; 
v_t_boxed_272_ = lean_unbox(v_t_269_);
v_res_273_ = l_Lean_TraceResult_failure_elim(v_motive_268_, v_t_boxed_272_, v_h_270_, v_failure_271_);
lean_dec(v_failure_271_);
return v_res_273_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_error_elim___redArg(lean_object* v_error_274_){
_start:
{
lean_inc(v_error_274_);
return v_error_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_error_elim___redArg___boxed(lean_object* v_error_275_){
_start:
{
lean_object* v_res_276_; 
v_res_276_ = l_Lean_TraceResult_error_elim___redArg(v_error_275_);
lean_dec(v_error_275_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_error_elim(lean_object* v_motive_277_, uint8_t v_t_278_, lean_object* v_h_279_, lean_object* v_error_280_){
_start:
{
lean_inc(v_error_280_);
return v_error_280_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_error_elim___boxed(lean_object* v_motive_281_, lean_object* v_t_282_, lean_object* v_h_283_, lean_object* v_error_284_){
_start:
{
uint8_t v_t_boxed_285_; lean_object* v_res_286_; 
v_t_boxed_285_ = lean_unbox(v_t_282_);
v_res_286_ = l_Lean_TraceResult_error_elim(v_motive_281_, v_t_boxed_285_, v_h_283_, v_error_284_);
lean_dec(v_error_284_);
return v_res_286_;
}
}
static uint8_t _init_l_Lean_instInhabitedTraceResult_default(void){
_start:
{
uint8_t v___x_287_; 
v___x_287_ = 0;
return v___x_287_;
}
}
static uint8_t _init_l_Lean_instInhabitedTraceResult(void){
_start:
{
uint8_t v___x_288_; 
v___x_288_ = 0;
return v___x_288_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqTraceResult_beq(uint8_t v_x_289_, uint8_t v_y_290_){
_start:
{
lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; uint8_t v___x_295_; 
v___x_291_ = lean_box(v_x_289_);
v___x_292_ = lean_obj_tag_nat(v___x_291_);
lean_dec(v___x_291_);
v___x_293_ = lean_box(v_y_290_);
v___x_294_ = lean_obj_tag_nat(v___x_293_);
lean_dec(v___x_293_);
v___x_295_ = lean_nat_dec_eq(v___x_292_, v___x_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqTraceResult_beq___boxed(lean_object* v_x_296_, lean_object* v_y_297_){
_start:
{
uint8_t v_x_24__boxed_298_; uint8_t v_y_25__boxed_299_; uint8_t v_res_300_; lean_object* v_r_301_; 
v_x_24__boxed_298_ = lean_unbox(v_x_296_);
v_y_25__boxed_299_ = lean_unbox(v_y_297_);
v_res_300_ = l_Lean_instBEqTraceResult_beq(v_x_24__boxed_298_, v_y_25__boxed_299_);
v_r_301_ = lean_box(v_res_300_);
return v_r_301_;
}
}
static lean_object* _init_l_Lean_instReprTraceResult_repr___closed__6(void){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_313_ = lean_unsigned_to_nat(2u);
v___x_314_ = lean_nat_to_int(v___x_313_);
return v___x_314_;
}
}
static lean_object* _init_l_Lean_instReprTraceResult_repr___closed__7(void){
_start:
{
lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_315_ = lean_unsigned_to_nat(1u);
v___x_316_ = lean_nat_to_int(v___x_315_);
return v___x_316_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprTraceResult_repr(uint8_t v_x_317_, lean_object* v_prec_318_){
_start:
{
lean_object* v___y_320_; lean_object* v___y_327_; lean_object* v___y_334_; 
switch(v_x_317_)
{
case 0:
{
lean_object* v___x_340_; uint8_t v___x_341_; 
v___x_340_ = lean_unsigned_to_nat(1024u);
v___x_341_ = lean_nat_dec_le(v___x_340_, v_prec_318_);
if (v___x_341_ == 0)
{
lean_object* v___x_342_; 
v___x_342_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__6, &l_Lean_instReprTraceResult_repr___closed__6_once, _init_l_Lean_instReprTraceResult_repr___closed__6);
v___y_320_ = v___x_342_;
goto v___jp_319_;
}
else
{
lean_object* v___x_343_; 
v___x_343_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__7, &l_Lean_instReprTraceResult_repr___closed__7_once, _init_l_Lean_instReprTraceResult_repr___closed__7);
v___y_320_ = v___x_343_;
goto v___jp_319_;
}
}
case 1:
{
lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_344_ = lean_unsigned_to_nat(1024u);
v___x_345_ = lean_nat_dec_le(v___x_344_, v_prec_318_);
if (v___x_345_ == 0)
{
lean_object* v___x_346_; 
v___x_346_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__6, &l_Lean_instReprTraceResult_repr___closed__6_once, _init_l_Lean_instReprTraceResult_repr___closed__6);
v___y_327_ = v___x_346_;
goto v___jp_326_;
}
else
{
lean_object* v___x_347_; 
v___x_347_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__7, &l_Lean_instReprTraceResult_repr___closed__7_once, _init_l_Lean_instReprTraceResult_repr___closed__7);
v___y_327_ = v___x_347_;
goto v___jp_326_;
}
}
case 2:
{
lean_object* v___x_348_; uint8_t v___x_349_; 
v___x_348_ = lean_unsigned_to_nat(1024u);
v___x_349_ = lean_nat_dec_le(v___x_348_, v_prec_318_);
if (v___x_349_ == 0)
{
lean_object* v___x_350_; 
v___x_350_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__6, &l_Lean_instReprTraceResult_repr___closed__6_once, _init_l_Lean_instReprTraceResult_repr___closed__6);
v___y_334_ = v___x_350_;
goto v___jp_333_;
}
else
{
lean_object* v___x_351_; 
v___x_351_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__7, &l_Lean_instReprTraceResult_repr___closed__7_once, _init_l_Lean_instReprTraceResult_repr___closed__7);
v___y_334_ = v___x_351_;
goto v___jp_333_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_319_:
{
lean_object* v___x_321_; lean_object* v___x_322_; uint8_t v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_321_ = ((lean_object*)(l_Lean_instReprTraceResult_repr___closed__1));
lean_inc(v___y_320_);
v___x_322_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_322_, 0, v___y_320_);
lean_ctor_set(v___x_322_, 1, v___x_321_);
v___x_323_ = 0;
v___x_324_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_324_, 0, v___x_322_);
lean_ctor_set_uint8(v___x_324_, sizeof(void*)*1, v___x_323_);
v___x_325_ = l_Repr_addAppParen(v___x_324_, v_prec_318_);
return v___x_325_;
}
v___jp_326_:
{
lean_object* v___x_328_; lean_object* v___x_329_; uint8_t v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_328_ = ((lean_object*)(l_Lean_instReprTraceResult_repr___closed__3));
lean_inc(v___y_327_);
v___x_329_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_329_, 0, v___y_327_);
lean_ctor_set(v___x_329_, 1, v___x_328_);
v___x_330_ = 0;
v___x_331_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_331_, 0, v___x_329_);
lean_ctor_set_uint8(v___x_331_, sizeof(void*)*1, v___x_330_);
v___x_332_ = l_Repr_addAppParen(v___x_331_, v_prec_318_);
return v___x_332_;
}
v___jp_333_:
{
lean_object* v___x_335_; lean_object* v___x_336_; uint8_t v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_335_ = ((lean_object*)(l_Lean_instReprTraceResult_repr___closed__5));
lean_inc(v___y_334_);
v___x_336_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_336_, 0, v___y_334_);
lean_ctor_set(v___x_336_, 1, v___x_335_);
v___x_337_ = 0;
v___x_338_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_338_, 0, v___x_336_);
lean_ctor_set_uint8(v___x_338_, sizeof(void*)*1, v___x_337_);
v___x_339_ = l_Repr_addAppParen(v___x_338_, v_prec_318_);
return v___x_339_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprTraceResult_repr___boxed(lean_object* v_x_352_, lean_object* v_prec_353_){
_start:
{
uint8_t v_x_171__boxed_354_; lean_object* v_res_355_; 
v_x_171__boxed_354_ = lean_unbox(v_x_352_);
v_res_355_ = l_Lean_instReprTraceResult_repr(v_x_171__boxed_354_, v_prec_353_);
lean_dec(v_prec_353_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_toEmoji(uint8_t v_x_361_){
_start:
{
switch(v_x_361_)
{
case 0:
{
lean_object* v___x_362_; 
v___x_362_ = ((lean_object*)(l_Lean_TraceResult_toEmoji___closed__0));
return v___x_362_;
}
case 1:
{
lean_object* v___x_363_; 
v___x_363_ = ((lean_object*)(l_Lean_TraceResult_toEmoji___closed__1));
return v___x_363_;
}
case 2:
{
lean_object* v___x_364_; 
v___x_364_ = ((lean_object*)(l_Lean_TraceResult_toEmoji___closed__2));
return v___x_364_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_TraceResult_toEmoji___boxed(lean_object* v_x_365_){
_start:
{
uint8_t v_x_31__boxed_366_; lean_object* v_res_367_; 
v_x_31__boxed_366_ = lean_unbox(v_x_365_);
v_res_367_ = l_Lean_TraceResult_toEmoji(v_x_31__boxed_366_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorIdx___impl(lean_object* v_x_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = lean_obj_tag_nat(v_x_368_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorIdx___impl___boxed(lean_object* v_x_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_Lean_MessageData_ctorIdx___impl(v_x_370_);
lean_dec_ref(v_x_370_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorElim___redArg(lean_object* v_t_372_, lean_object* v_k_373_){
_start:
{
switch(lean_ptr_tag(v_t_372_))
{
case 0:
{
lean_object* v_a_374_; lean_object* v___x_375_; 
v_a_374_ = lean_ctor_get(v_t_372_, 0);
lean_inc(v_a_374_);
lean_dec_ref_known(v_t_372_, 1);
v___x_375_ = lean_apply_1(v_k_373_, v_a_374_);
return v___x_375_;
}
case 1:
{
lean_object* v_a_376_; lean_object* v___x_377_; 
v_a_376_ = lean_ctor_get(v_t_372_, 0);
lean_inc_ref(v_a_376_);
lean_dec_ref_known(v_t_372_, 1);
v___x_377_ = lean_apply_1(v_k_373_, v_a_376_);
return v___x_377_;
}
case 2:
{
lean_object* v_a_378_; lean_object* v___x_379_; 
v_a_378_ = lean_ctor_get(v_t_372_, 0);
lean_inc(v_a_378_);
lean_dec_ref_known(v_t_372_, 1);
v___x_379_ = lean_apply_1(v_k_373_, v_a_378_);
return v___x_379_;
}
case 6:
{
lean_object* v_a_380_; lean_object* v_a_381_; lean_object* v___x_382_; 
v_a_380_ = lean_ctor_get(v_t_372_, 0);
lean_inc(v_a_380_);
v_a_381_ = lean_ctor_get(v_t_372_, 1);
lean_inc_ref(v_a_381_);
lean_dec_ref_known(v_t_372_, 2);
v___x_382_ = lean_apply_2(v_k_373_, v_a_380_, v_a_381_);
return v___x_382_;
}
case 7:
{
lean_object* v_a_383_; lean_object* v___x_384_; 
v_a_383_ = lean_ctor_get(v_t_372_, 0);
lean_inc_ref(v_a_383_);
lean_dec_ref_known(v_t_372_, 1);
v___x_384_ = lean_apply_1(v_k_373_, v_a_383_);
return v___x_384_;
}
case 9:
{
lean_object* v_a_385_; lean_object* v_a_386_; lean_object* v___x_387_; 
v_a_385_ = lean_ctor_get(v_t_372_, 0);
lean_inc(v_a_385_);
v_a_386_ = lean_ctor_get(v_t_372_, 1);
lean_inc_ref(v_a_386_);
lean_dec_ref_known(v_t_372_, 2);
v___x_387_ = lean_apply_2(v_k_373_, v_a_385_, v_a_386_);
return v___x_387_;
}
case 10:
{
lean_object* v_data_388_; lean_object* v_msg_389_; lean_object* v_children_390_; lean_object* v___x_391_; 
v_data_388_ = lean_ctor_get(v_t_372_, 0);
lean_inc_ref(v_data_388_);
v_msg_389_ = lean_ctor_get(v_t_372_, 1);
lean_inc_ref(v_msg_389_);
v_children_390_ = lean_ctor_get(v_t_372_, 2);
lean_inc_ref(v_children_390_);
lean_dec_ref_known(v_t_372_, 3);
v___x_391_ = lean_apply_3(v_k_373_, v_data_388_, v_msg_389_, v_children_390_);
return v___x_391_;
}
case 12:
{
lean_object* v_a_392_; lean_object* v_a_393_; lean_object* v___x_394_; 
v_a_392_ = lean_ctor_get(v_t_372_, 0);
lean_inc(v_a_392_);
v_a_393_ = lean_ctor_get(v_t_372_, 1);
lean_inc_ref(v_a_393_);
lean_dec_ref_known(v_t_372_, 2);
v___x_394_ = lean_apply_2(v_k_373_, v_a_392_, v_a_393_);
return v___x_394_;
}
default: 
{
lean_object* v_a_395_; lean_object* v_a_396_; lean_object* v___x_397_; 
v_a_395_ = lean_ctor_get(v_t_372_, 0);
lean_inc_ref(v_a_395_);
v_a_396_ = lean_ctor_get(v_t_372_, 1);
lean_inc_ref(v_a_396_);
lean_dec_ref(v_t_372_);
v___x_397_ = lean_apply_2(v_k_373_, v_a_395_, v_a_396_);
return v___x_397_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorElim(lean_object* v_motive__1_398_, lean_object* v_ctorIdx_399_, lean_object* v_t_400_, lean_object* v_h_401_, lean_object* v_k_402_){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = l_Lean_MessageData_ctorElim___redArg(v_t_400_, v_k_402_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ctorElim___boxed(lean_object* v_motive__1_404_, lean_object* v_ctorIdx_405_, lean_object* v_t_406_, lean_object* v_h_407_, lean_object* v_k_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l_Lean_MessageData_ctorElim(v_motive__1_404_, v_ctorIdx_405_, v_t_406_, v_h_407_, v_k_408_);
lean_dec(v_ctorIdx_405_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofFormat_elim___redArg(lean_object* v_t_410_, lean_object* v_ofFormat_411_){
_start:
{
lean_object* v___x_412_; 
v___x_412_ = l_Lean_MessageData_ctorElim___redArg(v_t_410_, v_ofFormat_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofFormat_elim(lean_object* v_motive__1_413_, lean_object* v_t_414_, lean_object* v_h_415_, lean_object* v_ofFormat_416_){
_start:
{
lean_object* v___x_417_; 
v___x_417_ = l_Lean_MessageData_ctorElim___redArg(v_t_414_, v_ofFormat_416_);
return v___x_417_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofFormatWithInfos_elim___redArg(lean_object* v_t_418_, lean_object* v_ofFormatWithInfos_419_){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = l_Lean_MessageData_ctorElim___redArg(v_t_418_, v_ofFormatWithInfos_419_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofFormatWithInfos_elim(lean_object* v_motive__1_421_, lean_object* v_t_422_, lean_object* v_h_423_, lean_object* v_ofFormatWithInfos_424_){
_start:
{
lean_object* v___x_425_; 
v___x_425_ = l_Lean_MessageData_ctorElim___redArg(v_t_422_, v_ofFormatWithInfos_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofGoal_elim___redArg(lean_object* v_t_426_, lean_object* v_ofGoal_427_){
_start:
{
lean_object* v___x_428_; 
v___x_428_ = l_Lean_MessageData_ctorElim___redArg(v_t_426_, v_ofGoal_427_);
return v___x_428_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofGoal_elim(lean_object* v_motive__1_429_, lean_object* v_t_430_, lean_object* v_h_431_, lean_object* v_ofGoal_432_){
_start:
{
lean_object* v___x_433_; 
v___x_433_ = l_Lean_MessageData_ctorElim___redArg(v_t_430_, v_ofGoal_432_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofWidget_elim___redArg(lean_object* v_t_434_, lean_object* v_ofWidget_435_){
_start:
{
lean_object* v___x_436_; 
v___x_436_ = l_Lean_MessageData_ctorElim___redArg(v_t_434_, v_ofWidget_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofWidget_elim(lean_object* v_motive__1_437_, lean_object* v_t_438_, lean_object* v_h_439_, lean_object* v_ofWidget_440_){
_start:
{
lean_object* v___x_441_; 
v___x_441_ = l_Lean_MessageData_ctorElim___redArg(v_t_438_, v_ofWidget_440_);
return v___x_441_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withContext_elim___redArg(lean_object* v_t_442_, lean_object* v_withContext_443_){
_start:
{
lean_object* v___x_444_; 
v___x_444_ = l_Lean_MessageData_ctorElim___redArg(v_t_442_, v_withContext_443_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withContext_elim(lean_object* v_motive__1_445_, lean_object* v_t_446_, lean_object* v_h_447_, lean_object* v_withContext_448_){
_start:
{
lean_object* v___x_449_; 
v___x_449_ = l_Lean_MessageData_ctorElim___redArg(v_t_446_, v_withContext_448_);
return v___x_449_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withNamingContext_elim___redArg(lean_object* v_t_450_, lean_object* v_withNamingContext_451_){
_start:
{
lean_object* v___x_452_; 
v___x_452_ = l_Lean_MessageData_ctorElim___redArg(v_t_450_, v_withNamingContext_451_);
return v___x_452_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withNamingContext_elim(lean_object* v_motive__1_453_, lean_object* v_t_454_, lean_object* v_h_455_, lean_object* v_withNamingContext_456_){
_start:
{
lean_object* v___x_457_; 
v___x_457_ = l_Lean_MessageData_ctorElim___redArg(v_t_454_, v_withNamingContext_456_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_nest_elim___redArg(lean_object* v_t_458_, lean_object* v_nest_459_){
_start:
{
lean_object* v___x_460_; 
v___x_460_ = l_Lean_MessageData_ctorElim___redArg(v_t_458_, v_nest_459_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_nest_elim(lean_object* v_motive__1_461_, lean_object* v_t_462_, lean_object* v_h_463_, lean_object* v_nest_464_){
_start:
{
lean_object* v___x_465_; 
v___x_465_ = l_Lean_MessageData_ctorElim___redArg(v_t_462_, v_nest_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_group_elim___redArg(lean_object* v_t_466_, lean_object* v_group_467_){
_start:
{
lean_object* v___x_468_; 
v___x_468_ = l_Lean_MessageData_ctorElim___redArg(v_t_466_, v_group_467_);
return v___x_468_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_group_elim(lean_object* v_motive__1_469_, lean_object* v_t_470_, lean_object* v_h_471_, lean_object* v_group_472_){
_start:
{
lean_object* v___x_473_; 
v___x_473_ = l_Lean_MessageData_ctorElim___redArg(v_t_470_, v_group_472_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_compose_elim___redArg(lean_object* v_t_474_, lean_object* v_compose_475_){
_start:
{
lean_object* v___x_476_; 
v___x_476_ = l_Lean_MessageData_ctorElim___redArg(v_t_474_, v_compose_475_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_compose_elim(lean_object* v_motive__1_477_, lean_object* v_t_478_, lean_object* v_h_479_, lean_object* v_compose_480_){
_start:
{
lean_object* v___x_481_; 
v___x_481_ = l_Lean_MessageData_ctorElim___redArg(v_t_478_, v_compose_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_tagged_elim___redArg(lean_object* v_t_482_, lean_object* v_tagged_483_){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = l_Lean_MessageData_ctorElim___redArg(v_t_482_, v_tagged_483_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_tagged_elim(lean_object* v_motive__1_485_, lean_object* v_t_486_, lean_object* v_h_487_, lean_object* v_tagged_488_){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = l_Lean_MessageData_ctorElim___redArg(v_t_486_, v_tagged_488_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_trace_elim___redArg(lean_object* v_t_490_, lean_object* v_trace_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_Lean_MessageData_ctorElim___redArg(v_t_490_, v_trace_491_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_trace_elim(lean_object* v_motive__1_493_, lean_object* v_t_494_, lean_object* v_h_495_, lean_object* v_trace_496_){
_start:
{
lean_object* v___x_497_; 
v___x_497_ = l_Lean_MessageData_ctorElim___redArg(v_t_494_, v_trace_496_);
return v___x_497_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLazy_elim___redArg(lean_object* v_t_498_, lean_object* v_ofLazy_499_){
_start:
{
lean_object* v___x_500_; 
v___x_500_ = l_Lean_MessageData_ctorElim___redArg(v_t_498_, v_ofLazy_499_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLazy_elim(lean_object* v_motive__1_501_, lean_object* v_t_502_, lean_object* v_h_503_, lean_object* v_ofLazy_504_){
_start:
{
lean_object* v___x_505_; 
v___x_505_ = l_Lean_MessageData_ctorElim___redArg(v_t_502_, v_ofLazy_504_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofOriginatingSyntax_elim___redArg(lean_object* v_t_506_, lean_object* v_ofOriginatingSyntax_507_){
_start:
{
lean_object* v___x_508_; 
v___x_508_ = l_Lean_MessageData_ctorElim___redArg(v_t_506_, v_ofOriginatingSyntax_507_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofOriginatingSyntax_elim(lean_object* v_motive__1_509_, lean_object* v_t_510_, lean_object* v_h_511_, lean_object* v_ofOriginatingSyntax_512_){
_start:
{
lean_object* v___x_513_; 
v___x_513_ = l_Lean_MessageData_ctorElim___redArg(v_t_510_, v_ofOriginatingSyntax_512_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_lazy___lam__0(lean_object* v___x_525_, lean_object* v_onMissingContext_526_, lean_object* v_f_527_, lean_object* v_ctx_x3f_528_){
_start:
{
lean_object* v_msg_531_; 
if (!lean_is_scalar(v_ctx_x3f_528_))
{
lean_object* v_val_535_; lean_object* v___x_536_; 
lean_dec_ref(v_onMissingContext_526_);
v_val_535_ = lean_ctor_get(v_ctx_x3f_528_, 0);
lean_inc(v_val_535_);
lean_dec_ref_known(v_ctx_x3f_528_, 1);
v___x_536_ = lean_apply_2(v_f_527_, v_val_535_, lean_box(0));
v_msg_531_ = v___x_536_;
goto v___jp_530_;
}
else
{
lean_object* v___x_533_; lean_object* v___x_534_; 
lean_dec_ref(v_f_527_);
v___x_533_ = lean_box(0);
v___x_534_ = lean_apply_2(v_onMissingContext_526_, v___x_533_, lean_box(0));
v_msg_531_ = v___x_534_;
goto v___jp_530_;
}
v___jp_530_:
{
lean_object* v___x_532_; 
v___x_532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_532_, 0, v___x_525_);
lean_ctor_set(v___x_532_, 1, v_msg_531_);
return v___x_532_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_lazy___lam__0___boxed(lean_object* v___x_537_, lean_object* v_onMissingContext_538_, lean_object* v_f_539_, lean_object* v_ctx_x3f_540_, lean_object* v___y_541_){
_start:
{
lean_object* v_res_542_; 
v_res_542_ = l_Lean_MessageData_lazy___lam__0(v___x_537_, v_onMissingContext_538_, v_f_539_, v_ctx_x3f_540_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_lazy(lean_object* v_f_543_, lean_object* v_hasSyntheticSorry_544_, lean_object* v_onMissingContext_545_){
_start:
{
lean_object* v___x_546_; lean_object* v___f_547_; lean_object* v___x_548_; 
v___x_546_ = ((lean_object*)(l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
v___f_547_ = lean_alloc_closure((void*)(l_Lean_MessageData_lazy___lam__0___boxed), 5, 3);
lean_closure_set(v___f_547_, 0, v___x_546_);
lean_closure_set(v___f_547_, 1, v_onMissingContext_545_);
lean_closure_set(v___f_547_, 2, v_f_543_);
v___x_548_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_548_, 0, v___f_547_);
lean_ctor_set(v___x_548_, 1, v_hasSyntheticSorry_544_);
return v___x_548_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_hasTag(lean_object* v_p_549_, lean_object* v_x_550_){
_start:
{
switch(lean_ptr_tag(v_x_550_))
{
case 4:
{
lean_object* v_a_551_; 
v_a_551_ = lean_ctor_get(v_x_550_, 1);
lean_inc_ref(v_a_551_);
lean_dec_ref_known(v_x_550_, 2);
v_x_550_ = v_a_551_;
goto _start;
}
case 5:
{
lean_object* v_a_553_; 
v_a_553_ = lean_ctor_get(v_x_550_, 1);
lean_inc_ref(v_a_553_);
lean_dec_ref_known(v_x_550_, 2);
v_x_550_ = v_a_553_;
goto _start;
}
case 6:
{
lean_object* v_a_555_; 
v_a_555_ = lean_ctor_get(v_x_550_, 1);
lean_inc_ref(v_a_555_);
lean_dec_ref_known(v_x_550_, 2);
v_x_550_ = v_a_555_;
goto _start;
}
case 7:
{
lean_object* v_a_557_; 
v_a_557_ = lean_ctor_get(v_x_550_, 0);
lean_inc_ref(v_a_557_);
lean_dec_ref_known(v_x_550_, 1);
v_x_550_ = v_a_557_;
goto _start;
}
case 8:
{
lean_object* v_a_559_; lean_object* v_a_560_; uint8_t v___x_561_; 
v_a_559_ = lean_ctor_get(v_x_550_, 0);
lean_inc_ref(v_a_559_);
v_a_560_ = lean_ctor_get(v_x_550_, 1);
lean_inc_ref(v_a_560_);
lean_dec_ref_known(v_x_550_, 2);
lean_inc_ref(v_p_549_);
v___x_561_ = l_Lean_MessageData_hasTag(v_p_549_, v_a_559_);
if (v___x_561_ == 0)
{
v_x_550_ = v_a_560_;
goto _start;
}
else
{
lean_dec_ref(v_a_560_);
lean_dec_ref(v_p_549_);
return v___x_561_;
}
}
case 9:
{
lean_object* v_a_563_; lean_object* v_a_564_; lean_object* v___x_565_; uint8_t v___x_566_; 
v_a_563_ = lean_ctor_get(v_x_550_, 0);
lean_inc(v_a_563_);
v_a_564_ = lean_ctor_get(v_x_550_, 1);
lean_inc_ref(v_a_564_);
lean_dec_ref_known(v_x_550_, 2);
lean_inc_ref(v_p_549_);
v___x_565_ = lean_apply_1(v_p_549_, v_a_563_);
v___x_566_ = lean_unbox(v___x_565_);
if (v___x_566_ == 0)
{
v_x_550_ = v_a_564_;
goto _start;
}
else
{
uint8_t v___x_568_; 
lean_dec_ref(v_a_564_);
lean_dec_ref(v_p_549_);
v___x_568_ = lean_unbox(v___x_565_);
return v___x_568_;
}
}
case 10:
{
lean_object* v_data_569_; lean_object* v_msg_570_; lean_object* v_children_571_; lean_object* v_cls_572_; lean_object* v___x_573_; uint8_t v___x_574_; 
v_data_569_ = lean_ctor_get(v_x_550_, 0);
lean_inc_ref(v_data_569_);
v_msg_570_ = lean_ctor_get(v_x_550_, 1);
lean_inc_ref(v_msg_570_);
v_children_571_ = lean_ctor_get(v_x_550_, 2);
lean_inc_ref(v_children_571_);
lean_dec_ref_known(v_x_550_, 3);
v_cls_572_ = lean_ctor_get(v_data_569_, 0);
lean_inc(v_cls_572_);
lean_dec_ref(v_data_569_);
lean_inc_ref(v_p_549_);
v___x_573_ = lean_apply_1(v_p_549_, v_cls_572_);
v___x_574_ = lean_unbox(v___x_573_);
if (v___x_574_ == 0)
{
uint8_t v___x_575_; 
lean_inc_ref(v_p_549_);
v___x_575_ = l_Lean_MessageData_hasTag(v_p_549_, v_msg_570_);
if (v___x_575_ == 0)
{
lean_object* v___x_576_; lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_576_ = lean_unsigned_to_nat(0u);
v___x_577_ = lean_array_get_size(v_children_571_);
v___x_578_ = lean_nat_dec_lt(v___x_576_, v___x_577_);
if (v___x_578_ == 0)
{
lean_dec_ref(v_children_571_);
lean_dec_ref(v_p_549_);
return v___x_578_;
}
else
{
if (v___x_578_ == 0)
{
lean_dec_ref(v_children_571_);
lean_dec_ref(v_p_549_);
return v___x_578_;
}
else
{
size_t v___x_579_; size_t v___x_580_; uint8_t v___x_581_; 
v___x_579_ = ((size_t)0ULL);
v___x_580_ = lean_usize_of_nat(v___x_577_);
v___x_581_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MessageData_hasTag_spec__0(v_p_549_, v_children_571_, v___x_579_, v___x_580_);
lean_dec_ref(v_children_571_);
return v___x_581_;
}
}
}
else
{
lean_dec_ref(v_children_571_);
lean_dec_ref(v_p_549_);
return v___x_575_;
}
}
else
{
uint8_t v___x_582_; 
lean_dec_ref(v_children_571_);
lean_dec_ref(v_msg_570_);
lean_dec_ref(v_p_549_);
v___x_582_ = lean_unbox(v___x_573_);
return v___x_582_;
}
}
case 12:
{
lean_object* v_a_583_; 
v_a_583_ = lean_ctor_get(v_x_550_, 1);
lean_inc_ref(v_a_583_);
lean_dec_ref_known(v_x_550_, 2);
v_x_550_ = v_a_583_;
goto _start;
}
default: 
{
uint8_t v___x_585_; 
lean_dec_ref(v_x_550_);
lean_dec_ref(v_p_549_);
v___x_585_ = 0;
return v___x_585_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MessageData_hasTag_spec__0(lean_object* v_p_586_, lean_object* v_as_587_, size_t v_i_588_, size_t v_stop_589_){
_start:
{
uint8_t v___x_590_; 
v___x_590_ = lean_usize_dec_eq(v_i_588_, v_stop_589_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; uint8_t v___x_592_; 
v___x_591_ = lean_array_uget_borrowed(v_as_587_, v_i_588_);
lean_inc(v___x_591_);
lean_inc_ref(v_p_586_);
v___x_592_ = l_Lean_MessageData_hasTag(v_p_586_, v___x_591_);
if (v___x_592_ == 0)
{
size_t v___x_593_; size_t v___x_594_; 
v___x_593_ = ((size_t)1ULL);
v___x_594_ = lean_usize_add(v_i_588_, v___x_593_);
v_i_588_ = v___x_594_;
goto _start;
}
else
{
lean_dec_ref(v_p_586_);
return v___x_592_;
}
}
else
{
uint8_t v___x_596_; 
lean_dec_ref(v_p_586_);
v___x_596_ = 0;
return v___x_596_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MessageData_hasTag_spec__0___boxed(lean_object* v_p_597_, lean_object* v_as_598_, lean_object* v_i_599_, lean_object* v_stop_600_){
_start:
{
size_t v_i_boxed_601_; size_t v_stop_boxed_602_; uint8_t v_res_603_; lean_object* v_r_604_; 
v_i_boxed_601_ = lean_unbox_usize(v_i_599_);
lean_dec(v_i_599_);
v_stop_boxed_602_ = lean_unbox_usize(v_stop_600_);
lean_dec(v_stop_600_);
v_res_603_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_MessageData_hasTag_spec__0(v_p_597_, v_as_598_, v_i_boxed_601_, v_stop_boxed_602_);
lean_dec_ref(v_as_598_);
v_r_604_ = lean_box(v_res_603_);
return v_r_604_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_hasTag___boxed(lean_object* v_p_605_, lean_object* v_x_606_){
_start:
{
uint8_t v_res_607_; lean_object* v_r_608_; 
v_res_607_ = l_Lean_MessageData_hasTag(v_p_605_, v_x_606_);
v_r_608_ = lean_box(v_res_607_);
return v_r_608_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_kind(lean_object* v_x_609_){
_start:
{
switch(lean_ptr_tag(v_x_609_))
{
case 4:
{
lean_object* v_a_610_; 
v_a_610_ = lean_ctor_get(v_x_609_, 1);
v_x_609_ = v_a_610_;
goto _start;
}
case 5:
{
lean_object* v_a_612_; 
v_a_612_ = lean_ctor_get(v_x_609_, 1);
v_x_609_ = v_a_612_;
goto _start;
}
case 9:
{
lean_object* v_a_614_; 
v_a_614_ = lean_ctor_get(v_x_609_, 0);
lean_inc(v_a_614_);
return v_a_614_;
}
case 10:
{
lean_object* v_data_615_; lean_object* v_cls_616_; 
v_data_615_ = lean_ctor_get(v_x_609_, 0);
v_cls_616_ = lean_ctor_get(v_data_615_, 0);
lean_inc(v_cls_616_);
return v_cls_616_;
}
case 12:
{
lean_object* v_a_617_; 
v_a_617_ = lean_ctor_get(v_x_609_, 1);
v_x_609_ = v_a_617_;
goto _start;
}
default: 
{
lean_object* v___x_619_; 
v___x_619_ = lean_box(0);
return v___x_619_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_kind___boxed(lean_object* v_x_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l_Lean_MessageData_kind(v_x_620_);
lean_dec_ref(v_x_620_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_originatingSyntax_x3f(lean_object* v_x_622_){
_start:
{
if (lean_ptr_tag(v_x_622_) == 12)
{
lean_object* v_a_623_; lean_object* v_a_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_632_; 
v_a_623_ = lean_ctor_get(v_x_622_, 0);
v_a_624_ = lean_ctor_get(v_x_622_, 1);
v_isSharedCheck_632_ = !lean_is_exclusive(v_x_622_);
if (v_isSharedCheck_632_ == 0)
{
v___x_626_ = v_x_622_;
v_isShared_627_ = v_isSharedCheck_632_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_a_624_);
lean_inc(v_a_623_);
lean_dec(v_x_622_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_632_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v___x_628_; lean_object* v___x_630_; 
v___x_628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_628_, 0, v_a_623_);
if (v_isShared_627_ == 0)
{
lean_ctor_set_tag(v___x_626_, 0);
lean_ctor_set(v___x_626_, 0, v___x_628_);
v___x_630_ = v___x_626_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v___x_628_);
lean_ctor_set(v_reuseFailAlloc_631_, 1, v_a_624_);
v___x_630_ = v_reuseFailAlloc_631_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
return v___x_630_;
}
}
}
else
{
lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_633_ = lean_box(0);
v___x_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_634_, 0, v___x_633_);
lean_ctor_set(v___x_634_, 1, v_x_622_);
return v___x_634_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_isTrace(lean_object* v_x_635_){
_start:
{
switch(lean_ptr_tag(v_x_635_))
{
case 4:
{
lean_object* v_a_636_; 
v_a_636_ = lean_ctor_get(v_x_635_, 1);
v_x_635_ = v_a_636_;
goto _start;
}
case 5:
{
lean_object* v_a_638_; 
v_a_638_ = lean_ctor_get(v_x_635_, 1);
v_x_635_ = v_a_638_;
goto _start;
}
case 9:
{
lean_object* v_a_640_; 
v_a_640_ = lean_ctor_get(v_x_635_, 1);
v_x_635_ = v_a_640_;
goto _start;
}
case 10:
{
uint8_t v___x_642_; 
v___x_642_ = 1;
return v___x_642_;
}
case 12:
{
lean_object* v_a_643_; 
v_a_643_ = lean_ctor_get(v_x_635_, 1);
v_x_635_ = v_a_643_;
goto _start;
}
default: 
{
uint8_t v___x_645_; 
v___x_645_ = 0;
return v___x_645_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_isTrace___boxed(lean_object* v_x_646_){
_start:
{
uint8_t v_res_647_; lean_object* v_r_648_; 
v_res_647_ = l_Lean_MessageData_isTrace(v_x_646_);
lean_dec_ref(v_x_646_);
v_r_648_ = lean_box(v_res_647_);
return v_r_648_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_composePreservingKind(lean_object* v_x_649_, lean_object* v_x_650_){
_start:
{
switch(lean_ptr_tag(v_x_649_))
{
case 4:
{
lean_object* v_a_651_; lean_object* v_a_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_660_; 
v_a_651_ = lean_ctor_get(v_x_649_, 0);
v_a_652_ = lean_ctor_get(v_x_649_, 1);
v_isSharedCheck_660_ = !lean_is_exclusive(v_x_649_);
if (v_isSharedCheck_660_ == 0)
{
v___x_654_ = v_x_649_;
v_isShared_655_ = v_isSharedCheck_660_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_a_652_);
lean_inc(v_a_651_);
lean_dec(v_x_649_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_660_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_656_; lean_object* v___x_658_; 
v___x_656_ = l_Lean_MessageData_composePreservingKind(v_a_652_, v_x_650_);
if (v_isShared_655_ == 0)
{
lean_ctor_set(v___x_654_, 1, v___x_656_);
v___x_658_ = v___x_654_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v_a_651_);
lean_ctor_set(v_reuseFailAlloc_659_, 1, v___x_656_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
return v___x_658_;
}
}
}
case 5:
{
lean_object* v_a_661_; lean_object* v_a_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_670_; 
v_a_661_ = lean_ctor_get(v_x_649_, 0);
v_a_662_ = lean_ctor_get(v_x_649_, 1);
v_isSharedCheck_670_ = !lean_is_exclusive(v_x_649_);
if (v_isSharedCheck_670_ == 0)
{
v___x_664_ = v_x_649_;
v_isShared_665_ = v_isSharedCheck_670_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_a_662_);
lean_inc(v_a_661_);
lean_dec(v_x_649_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_670_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; lean_object* v___x_668_; 
v___x_666_ = l_Lean_MessageData_composePreservingKind(v_a_662_, v_x_650_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 1, v___x_666_);
v___x_668_ = v___x_664_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_a_661_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v___x_666_);
v___x_668_ = v_reuseFailAlloc_669_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
return v___x_668_;
}
}
}
case 9:
{
lean_object* v_a_671_; lean_object* v_a_672_; lean_object* v___x_674_; uint8_t v_isShared_675_; uint8_t v_isSharedCheck_680_; 
v_a_671_ = lean_ctor_get(v_x_649_, 0);
v_a_672_ = lean_ctor_get(v_x_649_, 1);
v_isSharedCheck_680_ = !lean_is_exclusive(v_x_649_);
if (v_isSharedCheck_680_ == 0)
{
v___x_674_ = v_x_649_;
v_isShared_675_ = v_isSharedCheck_680_;
goto v_resetjp_673_;
}
else
{
lean_inc(v_a_672_);
lean_inc(v_a_671_);
lean_dec(v_x_649_);
v___x_674_ = lean_box(0);
v_isShared_675_ = v_isSharedCheck_680_;
goto v_resetjp_673_;
}
v_resetjp_673_:
{
lean_object* v___x_677_; 
if (v_isShared_675_ == 0)
{
lean_ctor_set_tag(v___x_674_, 8);
lean_ctor_set(v___x_674_, 1, v_x_650_);
lean_ctor_set(v___x_674_, 0, v_a_672_);
v___x_677_ = v___x_674_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_a_672_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_x_650_);
v___x_677_ = v_reuseFailAlloc_679_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
lean_object* v___x_678_; 
v___x_678_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_678_, 0, v_a_671_);
lean_ctor_set(v___x_678_, 1, v___x_677_);
return v___x_678_;
}
}
}
case 12:
{
lean_object* v_a_681_; lean_object* v_a_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_690_; 
v_a_681_ = lean_ctor_get(v_x_649_, 0);
v_a_682_ = lean_ctor_get(v_x_649_, 1);
v_isSharedCheck_690_ = !lean_is_exclusive(v_x_649_);
if (v_isSharedCheck_690_ == 0)
{
v___x_684_ = v_x_649_;
v_isShared_685_ = v_isSharedCheck_690_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_a_682_);
lean_inc(v_a_681_);
lean_dec(v_x_649_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_690_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v___x_686_; lean_object* v___x_688_; 
v___x_686_ = l_Lean_MessageData_composePreservingKind(v_a_682_, v_x_650_);
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 1, v___x_686_);
v___x_688_ = v___x_684_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_a_681_);
lean_ctor_set(v_reuseFailAlloc_689_, 1, v___x_686_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
return v___x_688_;
}
}
}
default: 
{
lean_object* v___x_691_; 
v___x_691_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_691_, 0, v_x_649_);
lean_ctor_set(v___x_691_, 1, v_x_650_);
return v___x_691_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_mkPPContext(lean_object* v_nCtx_693_, lean_object* v_ctx_694_){
_start:
{
lean_object* v_env_695_; lean_object* v_mctx_696_; lean_object* v_lctx_697_; lean_object* v_opts_698_; lean_object* v_currNamespace_699_; lean_object* v_openDecls_700_; lean_object* v___x_701_; 
v_env_695_ = lean_ctor_get(v_ctx_694_, 0);
v_mctx_696_ = lean_ctor_get(v_ctx_694_, 1);
v_lctx_697_ = lean_ctor_get(v_ctx_694_, 2);
v_opts_698_ = lean_ctor_get(v_ctx_694_, 3);
v_currNamespace_699_ = lean_ctor_get(v_nCtx_693_, 0);
v_openDecls_700_ = lean_ctor_get(v_nCtx_693_, 1);
lean_inc(v_openDecls_700_);
lean_inc(v_currNamespace_699_);
lean_inc_ref(v_opts_698_);
lean_inc_ref(v_lctx_697_);
lean_inc_ref(v_mctx_696_);
lean_inc_ref(v_env_695_);
v___x_701_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_701_, 0, v_env_695_);
lean_ctor_set(v___x_701_, 1, v_mctx_696_);
lean_ctor_set(v___x_701_, 2, v_lctx_697_);
lean_ctor_set(v___x_701_, 3, v_opts_698_);
lean_ctor_set(v___x_701_, 4, v_currNamespace_699_);
lean_ctor_set(v___x_701_, 5, v_openDecls_700_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_mkPPContext___boxed(lean_object* v_nCtx_702_, lean_object* v_ctx_703_){
_start:
{
lean_object* v_res_704_; 
v_res_704_ = l_Lean_MessageData_mkPPContext(v_nCtx_702_, v_ctx_703_);
lean_dec_ref(v_ctx_703_);
lean_dec_ref(v_nCtx_702_);
return v_res_704_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_ofSyntax___lam__0(lean_object* v_x_705_){
_start:
{
uint8_t v___x_706_; 
v___x_706_ = 0;
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofSyntax___lam__0___boxed(lean_object* v_x_707_){
_start:
{
uint8_t v_res_708_; lean_object* v_r_709_; 
v_res_708_ = l_Lean_MessageData_ofSyntax___lam__0(v_x_707_);
lean_dec_ref(v_x_707_);
v_r_709_ = lean_box(v_res_708_);
return v_r_709_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofSyntax___lam__1(lean_object* v___x_710_, lean_object* v_stx_711_, lean_object* v_ctx_x3f_712_){
_start:
{
lean_object* v_fmt_715_; 
if (!lean_is_scalar(v_ctx_x3f_712_))
{
lean_object* v_val_723_; lean_object* v___x_724_; 
v_val_723_ = lean_ctor_get(v_ctx_x3f_712_, 0);
lean_inc(v_val_723_);
lean_dec_ref_known(v_ctx_x3f_712_, 1);
v___x_724_ = l_Lean_ppTerm(v_val_723_, v_stx_711_);
v_fmt_715_ = v___x_724_;
goto v___jp_714_;
}
else
{
lean_object* v___x_720_; uint8_t v___x_721_; lean_object* v___x_722_; 
v___x_720_ = lean_box(0);
v___x_721_ = 0;
v___x_722_ = l_Lean_Syntax_formatStx(v_stx_711_, v___x_720_, v___x_721_);
v_fmt_715_ = v___x_722_;
goto v___jp_714_;
}
v___jp_714_:
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v_msg_718_; lean_object* v___x_719_; 
v___x_716_ = lean_box(1);
v___x_717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_717_, 0, v_fmt_715_);
lean_ctor_set(v___x_717_, 1, v___x_716_);
v_msg_718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_msg_718_, 0, v___x_717_);
v___x_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_719_, 0, v___x_710_);
lean_ctor_set(v___x_719_, 1, v_msg_718_);
return v___x_719_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofSyntax___lam__1___boxed(lean_object* v___x_725_, lean_object* v_stx_726_, lean_object* v_ctx_x3f_727_, lean_object* v___y_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l_Lean_MessageData_ofSyntax___lam__1(v___x_725_, v_stx_726_, v_ctx_x3f_727_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofSyntax(lean_object* v_stx_731_){
_start:
{
lean_object* v___f_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v_stx_735_; lean_object* v___f_736_; lean_object* v___x_737_; 
v___f_732_ = ((lean_object*)(l_Lean_MessageData_ofSyntax___closed__0));
v___x_733_ = ((lean_object*)(l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
v___x_734_ = lean_box(0);
v_stx_735_ = l_Lean_Syntax_copyHeadTailInfoFrom(v_stx_731_, v___x_734_);
v___f_736_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofSyntax___lam__1___boxed), 4, 2);
lean_closure_set(v___f_736_, 0, v___x_733_);
lean_closure_set(v___f_736_, 1, v_stx_735_);
v___x_737_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_737_, 0, v___f_736_);
lean_ctor_set(v___x_737_, 1, v___f_732_);
return v___x_737_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_ofExpr___lam__0(lean_object* v_e_738_, lean_object* v_mctx_739_){
_start:
{
lean_object* v___x_740_; lean_object* v_fst_741_; uint8_t v___x_742_; 
v___x_740_ = l_Lean_instantiateMVarsCore(v_mctx_739_, v_e_738_);
v_fst_741_ = lean_ctor_get(v___x_740_, 0);
lean_inc(v_fst_741_);
lean_dec_ref(v___x_740_);
v___x_742_ = l_Lean_Expr_hasSyntheticSorry(v_fst_741_);
lean_dec(v_fst_741_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofExpr___lam__0___boxed(lean_object* v_e_743_, lean_object* v_mctx_744_){
_start:
{
uint8_t v_res_745_; lean_object* v_r_746_; 
v_res_745_ = l_Lean_MessageData_ofExpr___lam__0(v_e_743_, v_mctx_744_);
v_r_746_ = lean_box(v_res_745_);
return v_r_746_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofExpr___lam__1(lean_object* v___x_747_, lean_object* v_e_748_, lean_object* v_ctx_x3f_749_){
_start:
{
lean_object* v_val_752_; 
if (!lean_is_scalar(v_ctx_x3f_749_))
{
lean_object* v_val_759_; lean_object* v___x_760_; 
v_val_759_ = lean_ctor_get(v_ctx_x3f_749_, 0);
lean_inc(v_val_759_);
lean_dec_ref_known(v_ctx_x3f_749_, 1);
v___x_760_ = l_Lean_ppExprWithInfos(v_val_759_, v_e_748_);
v_val_752_ = v___x_760_;
goto v___jp_751_;
}
else
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_755_ = lean_expr_dbg_to_string(v_e_748_);
lean_dec_ref(v_e_748_);
v___x_756_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
v___x_757_ = lean_box(1);
v___x_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_758_, 0, v___x_756_);
lean_ctor_set(v___x_758_, 1, v___x_757_);
v_val_752_ = v___x_758_;
goto v___jp_751_;
}
v___jp_751_:
{
lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_753_, 0, v_val_752_);
v___x_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_754_, 0, v___x_747_);
lean_ctor_set(v___x_754_, 1, v___x_753_);
return v___x_754_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofExpr___lam__1___boxed(lean_object* v___x_761_, lean_object* v_e_762_, lean_object* v_ctx_x3f_763_, lean_object* v___y_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = l_Lean_MessageData_ofExpr___lam__1(v___x_761_, v_e_762_, v_ctx_x3f_763_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofExpr(lean_object* v_e_766_){
_start:
{
lean_object* v___f_767_; lean_object* v___x_768_; lean_object* v___f_769_; lean_object* v___x_770_; 
lean_inc_ref(v_e_766_);
v___f_767_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofExpr___lam__0___boxed), 2, 1);
lean_closure_set(v___f_767_, 0, v_e_766_);
v___x_768_ = ((lean_object*)(l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
v___f_769_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofExpr___lam__1___boxed), 4, 2);
lean_closure_set(v___f_769_, 0, v___x_768_);
lean_closure_set(v___f_769_, 1, v_e_766_);
v___x_770_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_770_, 0, v___f_769_);
lean_ctor_set(v___x_770_, 1, v___f_767_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel___lam__0(lean_object* v_x_771_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = lean_box(0);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel___lam__0___boxed(lean_object* v_x_773_){
_start:
{
lean_object* v_res_774_; 
v_res_774_ = l_Lean_MessageData_ofLevel___lam__0(v_x_773_);
lean_dec(v_x_773_);
return v_res_774_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel___lam__2(lean_object* v___x_775_, lean_object* v_l_776_, lean_object* v___f_777_, lean_object* v_ctx_x3f_778_){
_start:
{
lean_object* v_fmt_781_; 
if (!lean_is_scalar(v_ctx_x3f_778_))
{
lean_object* v_val_788_; lean_object* v___x_789_; 
lean_dec_ref(v___f_777_);
v_val_788_ = lean_ctor_get(v_ctx_x3f_778_, 0);
lean_inc(v_val_788_);
lean_dec_ref_known(v_ctx_x3f_778_, 1);
v___x_789_ = l_Lean_ppLevel(v_val_788_, v_l_776_);
v_fmt_781_ = v___x_789_;
goto v___jp_780_;
}
else
{
uint8_t v___x_786_; lean_object* v___x_787_; 
v___x_786_ = 1;
v___x_787_ = l_Lean_Level_format(v_l_776_, v___x_786_, v___f_777_);
v_fmt_781_ = v___x_787_;
goto v___jp_780_;
}
v___jp_780_:
{
lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v_msg_784_; lean_object* v___x_785_; 
v___x_782_ = lean_box(1);
v___x_783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_783_, 0, v_fmt_781_);
lean_ctor_set(v___x_783_, 1, v___x_782_);
v_msg_784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_msg_784_, 0, v___x_783_);
v___x_785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_785_, 0, v___x_775_);
lean_ctor_set(v___x_785_, 1, v_msg_784_);
return v___x_785_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel___lam__2___boxed(lean_object* v___x_790_, lean_object* v_l_791_, lean_object* v___f_792_, lean_object* v_ctx_x3f_793_, lean_object* v___y_794_){
_start:
{
lean_object* v_res_795_; 
v_res_795_ = l_Lean_MessageData_ofLevel___lam__2(v___x_790_, v_l_791_, v___f_792_, v_ctx_x3f_793_);
return v_res_795_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofLevel(lean_object* v_l_797_){
_start:
{
lean_object* v___f_798_; lean_object* v___f_799_; lean_object* v___x_800_; lean_object* v___f_801_; lean_object* v___x_802_; 
v___f_798_ = ((lean_object*)(l_Lean_MessageData_ofLevel___closed__0));
v___f_799_ = ((lean_object*)(l_Lean_MessageData_ofSyntax___closed__0));
v___x_800_ = ((lean_object*)(l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
v___f_801_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofLevel___lam__2___boxed), 5, 3);
lean_closure_set(v___f_801_, 0, v___x_800_);
lean_closure_set(v___f_801_, 1, v_l_797_);
lean_closure_set(v___f_801_, 2, v___f_798_);
v___x_802_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_802_, 0, v___f_801_);
lean_ctor_set(v___x_802_, 1, v___f_799_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofName(lean_object* v_n_803_){
_start:
{
uint8_t v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_804_ = 1;
v___x_805_ = l_Lean_Name_toString(v_n_803_, v___x_804_);
v___x_806_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_806_, 0, v___x_805_);
v___x_807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_807_, 0, v___x_806_);
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0(lean_object* v_o_811_, lean_object* v_k_812_, uint8_t v_v_813_){
_start:
{
lean_object* v_map_814_; uint8_t v_hasTrace_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_829_; 
v_map_814_ = lean_ctor_get(v_o_811_, 0);
v_hasTrace_815_ = lean_ctor_get_uint8(v_o_811_, sizeof(void*)*1);
v_isSharedCheck_829_ = !lean_is_exclusive(v_o_811_);
if (v_isSharedCheck_829_ == 0)
{
v___x_817_ = v_o_811_;
v_isShared_818_ = v_isSharedCheck_829_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_map_814_);
lean_dec(v_o_811_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_829_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_819_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_819_, 0, v_v_813_);
lean_inc(v_k_812_);
v___x_820_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_812_, v___x_819_, v_map_814_);
if (v_hasTrace_815_ == 0)
{
lean_object* v___x_821_; uint8_t v___x_822_; lean_object* v___x_824_; 
v___x_821_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0___closed__1));
v___x_822_ = l_Lean_Name_isPrefixOf(v___x_821_, v_k_812_);
lean_dec(v_k_812_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 0, v___x_820_);
v___x_824_ = v___x_817_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v___x_820_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
lean_ctor_set_uint8(v___x_824_, sizeof(void*)*1, v___x_822_);
return v___x_824_;
}
}
else
{
lean_object* v___x_827_; 
lean_dec(v_k_812_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 0, v___x_820_);
v___x_827_ = v___x_817_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v___x_820_);
lean_ctor_set_uint8(v_reuseFailAlloc_828_, sizeof(void*)*1, v_hasTrace_815_);
v___x_827_ = v_reuseFailAlloc_828_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
return v___x_827_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0___boxed(lean_object* v_o_830_, lean_object* v_k_831_, lean_object* v_v_832_){
_start:
{
uint8_t v_v_boxed_833_; lean_object* v_res_834_; 
v_v_boxed_833_ = lean_unbox(v_v_832_);
v_res_834_ = l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0(v_o_830_, v_k_831_, v_v_boxed_833_);
return v_res_834_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofConstName___lam__1(lean_object* v___x_840_, lean_object* v_constName_841_, uint8_t v_fullNames_842_, lean_object* v_ctx_x3f_843_){
_start:
{
lean_object* v_val_846_; lean_object* v___y_850_; 
if (!lean_is_scalar(v_ctx_x3f_843_))
{
if (v_fullNames_842_ == 0)
{
lean_object* v_val_856_; lean_object* v___x_857_; 
v_val_856_ = lean_ctor_get(v_ctx_x3f_843_, 0);
lean_inc(v_val_856_);
lean_dec_ref_known(v_ctx_x3f_843_, 1);
v___x_857_ = l_Lean_ppConstNameWithInfos(v_val_856_, v_constName_841_);
v___y_850_ = v___x_857_;
goto v___jp_849_;
}
else
{
lean_object* v_val_858_; lean_object* v_env_859_; lean_object* v_mctx_860_; lean_object* v_lctx_861_; lean_object* v_opts_862_; lean_object* v_currNamespace_863_; lean_object* v_openDecls_864_; lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_874_; 
v_val_858_ = lean_ctor_get(v_ctx_x3f_843_, 0);
lean_inc(v_val_858_);
lean_dec_ref_known(v_ctx_x3f_843_, 1);
v_env_859_ = lean_ctor_get(v_val_858_, 0);
v_mctx_860_ = lean_ctor_get(v_val_858_, 1);
v_lctx_861_ = lean_ctor_get(v_val_858_, 2);
v_opts_862_ = lean_ctor_get(v_val_858_, 3);
v_currNamespace_863_ = lean_ctor_get(v_val_858_, 4);
v_openDecls_864_ = lean_ctor_get(v_val_858_, 5);
v_isSharedCheck_874_ = !lean_is_exclusive(v_val_858_);
if (v_isSharedCheck_874_ == 0)
{
v___x_866_ = v_val_858_;
v_isShared_867_ = v_isSharedCheck_874_;
goto v_resetjp_865_;
}
else
{
lean_inc(v_openDecls_864_);
lean_inc(v_currNamespace_863_);
lean_inc(v_opts_862_);
lean_inc(v_lctx_861_);
lean_inc(v_mctx_860_);
lean_inc(v_env_859_);
lean_dec(v_val_858_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_874_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_871_; 
v___x_868_ = ((lean_object*)(l_Lean_MessageData_ofConstName___lam__1___closed__2));
v___x_869_ = l_Lean_Options_set___at___00Lean_MessageData_ofConstName_spec__0(v_opts_862_, v___x_868_, v_fullNames_842_);
if (v_isShared_867_ == 0)
{
lean_ctor_set(v___x_866_, 3, v___x_869_);
v___x_871_ = v___x_866_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_873_; 
v_reuseFailAlloc_873_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_873_, 0, v_env_859_);
lean_ctor_set(v_reuseFailAlloc_873_, 1, v_mctx_860_);
lean_ctor_set(v_reuseFailAlloc_873_, 2, v_lctx_861_);
lean_ctor_set(v_reuseFailAlloc_873_, 3, v___x_869_);
lean_ctor_set(v_reuseFailAlloc_873_, 4, v_currNamespace_863_);
lean_ctor_set(v_reuseFailAlloc_873_, 5, v_openDecls_864_);
v___x_871_ = v_reuseFailAlloc_873_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
lean_object* v___x_872_; 
v___x_872_ = l_Lean_ppConstNameWithInfos(v___x_871_, v_constName_841_);
v___y_850_ = v___x_872_;
goto v___jp_849_;
}
}
}
}
else
{
uint8_t v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v___x_851_ = 1;
v___x_852_ = l_Lean_Name_toString(v_constName_841_, v___x_851_);
v___x_853_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_853_, 0, v___x_852_);
v___x_854_ = lean_box(1);
v___x_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_855_, 0, v___x_853_);
lean_ctor_set(v___x_855_, 1, v___x_854_);
v_val_846_ = v___x_855_;
goto v___jp_845_;
}
v___jp_845_:
{
lean_object* v___x_847_; lean_object* v___x_848_; 
v___x_847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_847_, 0, v_val_846_);
v___x_848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_848_, 0, v___x_840_);
lean_ctor_set(v___x_848_, 1, v___x_847_);
return v___x_848_;
}
v___jp_849_:
{
v_val_846_ = v___y_850_;
goto v___jp_845_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofConstName___lam__1___boxed(lean_object* v___x_875_, lean_object* v_constName_876_, lean_object* v_fullNames_877_, lean_object* v_ctx_x3f_878_, lean_object* v___y_879_){
_start:
{
uint8_t v_fullNames_boxed_880_; lean_object* v_res_881_; 
v_fullNames_boxed_880_ = lean_unbox(v_fullNames_877_);
v_res_881_ = l_Lean_MessageData_ofConstName___lam__1(v___x_875_, v_constName_876_, v_fullNames_boxed_880_, v_ctx_x3f_878_);
return v_res_881_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofConstName(lean_object* v_constName_882_, uint8_t v_fullNames_883_){
_start:
{
lean_object* v___f_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___f_887_; lean_object* v___x_888_; 
v___f_884_ = ((lean_object*)(l_Lean_MessageData_ofSyntax___closed__0));
v___x_885_ = ((lean_object*)(l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
v___x_886_ = lean_box(v_fullNames_883_);
v___f_887_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofConstName___lam__1___boxed), 5, 3);
lean_closure_set(v___f_887_, 0, v___x_885_);
lean_closure_set(v___f_887_, 1, v_constName_882_);
lean_closure_set(v___f_887_, 2, v___x_886_);
v___x_888_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_888_, 0, v___f_887_);
lean_ctor_set(v___x_888_, 1, v___f_884_);
return v___x_888_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofConstName___boxed(lean_object* v_constName_889_, lean_object* v_fullNames_890_){
_start:
{
uint8_t v_fullNames_boxed_891_; lean_object* v_res_892_; 
v_fullNames_boxed_891_ = lean_unbox(v_fullNames_890_);
v_res_892_ = l_Lean_MessageData_ofConstName(v_constName_889_, v_fullNames_boxed_891_);
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHover___lam__0(lean_object* v_val_893_, lean_object* v___y_894_){
_start:
{
lean_object* v___x_896_; 
v___x_896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_896_, 0, v_val_893_);
return v___x_896_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHover___lam__0___boxed(lean_object* v_val_897_, lean_object* v___y_898_, lean_object* v___y_899_){
_start:
{
lean_object* v_res_900_; 
v_res_900_ = l_Lean_MessageData_withExprHover___lam__0(v_val_897_, v___y_898_);
lean_dec_ref(v___y_898_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0___redArg(lean_object* v_k_901_, lean_object* v_v_902_, lean_object* v_t_903_){
_start:
{
if (!lean_is_scalar(v_t_903_))
{
lean_object* v_size_904_; lean_object* v_k_905_; lean_object* v_v_906_; lean_object* v_l_907_; lean_object* v_r_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_1189_; 
v_size_904_ = lean_ctor_get(v_t_903_, 0);
v_k_905_ = lean_ctor_get(v_t_903_, 1);
v_v_906_ = lean_ctor_get(v_t_903_, 2);
v_l_907_ = lean_ctor_get(v_t_903_, 3);
v_r_908_ = lean_ctor_get(v_t_903_, 4);
v_isSharedCheck_1189_ = !lean_is_exclusive(v_t_903_);
if (v_isSharedCheck_1189_ == 0)
{
v___x_910_ = v_t_903_;
v_isShared_911_ = v_isSharedCheck_1189_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_r_908_);
lean_inc(v_l_907_);
lean_inc(v_v_906_);
lean_inc(v_k_905_);
lean_inc(v_size_904_);
lean_dec(v_t_903_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_1189_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
uint8_t v___x_912_; 
v___x_912_ = lean_nat_dec_lt(v_k_901_, v_k_905_);
if (v___x_912_ == 0)
{
uint8_t v___x_913_; 
v___x_913_ = lean_nat_dec_eq(v_k_901_, v_k_905_);
if (v___x_913_ == 0)
{
lean_object* v_impl_914_; lean_object* v___x_915_; 
lean_dec(v_size_904_);
v_impl_914_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0___redArg(v_k_901_, v_v_902_, v_r_908_);
v___x_915_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_907_))
{
lean_object* v_size_916_; lean_object* v_size_917_; lean_object* v_k_918_; lean_object* v_v_919_; lean_object* v_l_920_; lean_object* v_r_921_; lean_object* v___x_922_; lean_object* v___x_923_; uint8_t v___x_924_; 
v_size_916_ = lean_ctor_get(v_l_907_, 0);
v_size_917_ = lean_ctor_get(v_impl_914_, 0);
v_k_918_ = lean_ctor_get(v_impl_914_, 1);
v_v_919_ = lean_ctor_get(v_impl_914_, 2);
v_l_920_ = lean_ctor_get(v_impl_914_, 3);
lean_inc(v_l_920_);
v_r_921_ = lean_ctor_get(v_impl_914_, 4);
v___x_922_ = lean_unsigned_to_nat(3u);
v___x_923_ = lean_nat_mul(v___x_922_, v_size_916_);
v___x_924_ = lean_nat_dec_lt(v___x_923_, v_size_917_);
lean_dec(v___x_923_);
if (v___x_924_ == 0)
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_928_; 
lean_dec(v_l_920_);
v___x_925_ = lean_nat_add(v___x_915_, v_size_916_);
v___x_926_ = lean_nat_add(v___x_925_, v_size_917_);
lean_dec(v___x_925_);
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 4, v_impl_914_);
lean_ctor_set(v___x_910_, 0, v___x_926_);
v___x_928_ = v___x_910_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_929_; 
v_reuseFailAlloc_929_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_929_, 0, v___x_926_);
lean_ctor_set(v_reuseFailAlloc_929_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_929_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_929_, 3, v_l_907_);
lean_ctor_set(v_reuseFailAlloc_929_, 4, v_impl_914_);
v___x_928_ = v_reuseFailAlloc_929_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
return v___x_928_;
}
}
else
{
lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_993_; 
lean_inc(v_r_921_);
lean_inc(v_v_919_);
lean_inc(v_k_918_);
lean_inc(v_size_917_);
v_isSharedCheck_993_ = !lean_is_exclusive(v_impl_914_);
if (v_isSharedCheck_993_ == 0)
{
lean_object* v_unused_994_; lean_object* v_unused_995_; lean_object* v_unused_996_; lean_object* v_unused_997_; lean_object* v_unused_998_; 
v_unused_994_ = lean_ctor_get(v_impl_914_, 4);
lean_dec(v_unused_994_);
v_unused_995_ = lean_ctor_get(v_impl_914_, 3);
lean_dec(v_unused_995_);
v_unused_996_ = lean_ctor_get(v_impl_914_, 2);
lean_dec(v_unused_996_);
v_unused_997_ = lean_ctor_get(v_impl_914_, 1);
lean_dec(v_unused_997_);
v_unused_998_ = lean_ctor_get(v_impl_914_, 0);
lean_dec(v_unused_998_);
v___x_931_ = v_impl_914_;
v_isShared_932_ = v_isSharedCheck_993_;
goto v_resetjp_930_;
}
else
{
lean_dec(v_impl_914_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_993_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v_size_933_; lean_object* v_k_934_; lean_object* v_v_935_; lean_object* v_l_936_; lean_object* v_r_937_; lean_object* v_size_938_; lean_object* v___x_939_; lean_object* v___x_940_; uint8_t v___x_941_; 
v_size_933_ = lean_ctor_get(v_l_920_, 0);
v_k_934_ = lean_ctor_get(v_l_920_, 1);
v_v_935_ = lean_ctor_get(v_l_920_, 2);
v_l_936_ = lean_ctor_get(v_l_920_, 3);
v_r_937_ = lean_ctor_get(v_l_920_, 4);
v_size_938_ = lean_ctor_get(v_r_921_, 0);
v___x_939_ = lean_unsigned_to_nat(2u);
v___x_940_ = lean_nat_mul(v___x_939_, v_size_938_);
v___x_941_ = lean_nat_dec_lt(v_size_933_, v___x_940_);
lean_dec(v___x_940_);
if (v___x_941_ == 0)
{
lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_969_; 
lean_inc(v_r_937_);
lean_inc(v_l_936_);
lean_inc(v_v_935_);
lean_inc(v_k_934_);
v_isSharedCheck_969_ = !lean_is_exclusive(v_l_920_);
if (v_isSharedCheck_969_ == 0)
{
lean_object* v_unused_970_; lean_object* v_unused_971_; lean_object* v_unused_972_; lean_object* v_unused_973_; lean_object* v_unused_974_; 
v_unused_970_ = lean_ctor_get(v_l_920_, 4);
lean_dec(v_unused_970_);
v_unused_971_ = lean_ctor_get(v_l_920_, 3);
lean_dec(v_unused_971_);
v_unused_972_ = lean_ctor_get(v_l_920_, 2);
lean_dec(v_unused_972_);
v_unused_973_ = lean_ctor_get(v_l_920_, 1);
lean_dec(v_unused_973_);
v_unused_974_ = lean_ctor_get(v_l_920_, 0);
lean_dec(v_unused_974_);
v___x_943_ = v_l_920_;
v_isShared_944_ = v_isSharedCheck_969_;
goto v_resetjp_942_;
}
else
{
lean_dec(v_l_920_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_969_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___y_948_; lean_object* v___y_949_; lean_object* v___y_950_; lean_object* v___y_959_; 
v___x_945_ = lean_nat_add(v___x_915_, v_size_916_);
v___x_946_ = lean_nat_add(v___x_945_, v_size_917_);
lean_dec(v_size_917_);
if (!lean_is_scalar(v_l_936_))
{
lean_object* v_size_967_; 
v_size_967_ = lean_ctor_get(v_l_936_, 0);
lean_inc(v_size_967_);
v___y_959_ = v_size_967_;
goto v___jp_958_;
}
else
{
lean_object* v___x_968_; 
v___x_968_ = lean_unsigned_to_nat(0u);
v___y_959_ = v___x_968_;
goto v___jp_958_;
}
v___jp_947_:
{
lean_object* v___x_951_; lean_object* v___x_953_; 
v___x_951_ = lean_nat_add(v___y_949_, v___y_950_);
lean_dec(v___y_950_);
lean_dec(v___y_949_);
if (v_isShared_944_ == 0)
{
lean_ctor_set(v___x_943_, 4, v_r_921_);
lean_ctor_set(v___x_943_, 3, v_r_937_);
lean_ctor_set(v___x_943_, 2, v_v_919_);
lean_ctor_set(v___x_943_, 1, v_k_918_);
lean_ctor_set(v___x_943_, 0, v___x_951_);
v___x_953_ = v___x_943_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v___x_951_);
lean_ctor_set(v_reuseFailAlloc_957_, 1, v_k_918_);
lean_ctor_set(v_reuseFailAlloc_957_, 2, v_v_919_);
lean_ctor_set(v_reuseFailAlloc_957_, 3, v_r_937_);
lean_ctor_set(v_reuseFailAlloc_957_, 4, v_r_921_);
v___x_953_ = v_reuseFailAlloc_957_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
lean_object* v___x_955_; 
if (v_isShared_932_ == 0)
{
lean_ctor_set(v___x_931_, 4, v___x_953_);
lean_ctor_set(v___x_931_, 3, v___y_948_);
lean_ctor_set(v___x_931_, 2, v_v_935_);
lean_ctor_set(v___x_931_, 1, v_k_934_);
lean_ctor_set(v___x_931_, 0, v___x_946_);
v___x_955_ = v___x_931_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v___x_946_);
lean_ctor_set(v_reuseFailAlloc_956_, 1, v_k_934_);
lean_ctor_set(v_reuseFailAlloc_956_, 2, v_v_935_);
lean_ctor_set(v_reuseFailAlloc_956_, 3, v___y_948_);
lean_ctor_set(v_reuseFailAlloc_956_, 4, v___x_953_);
v___x_955_ = v_reuseFailAlloc_956_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
return v___x_955_;
}
}
}
v___jp_958_:
{
lean_object* v___x_960_; lean_object* v___x_962_; 
v___x_960_ = lean_nat_add(v___x_945_, v___y_959_);
lean_dec(v___y_959_);
lean_dec(v___x_945_);
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 4, v_l_936_);
lean_ctor_set(v___x_910_, 0, v___x_960_);
v___x_962_ = v___x_910_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v___x_960_);
lean_ctor_set(v_reuseFailAlloc_966_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_966_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_966_, 3, v_l_907_);
lean_ctor_set(v_reuseFailAlloc_966_, 4, v_l_936_);
v___x_962_ = v_reuseFailAlloc_966_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
lean_object* v___x_963_; 
v___x_963_ = lean_nat_add(v___x_915_, v_size_938_);
if (!lean_is_scalar(v_r_937_))
{
lean_object* v_size_964_; 
v_size_964_ = lean_ctor_get(v_r_937_, 0);
lean_inc(v_size_964_);
v___y_948_ = v___x_962_;
v___y_949_ = v___x_963_;
v___y_950_ = v_size_964_;
goto v___jp_947_;
}
else
{
lean_object* v___x_965_; 
v___x_965_ = lean_unsigned_to_nat(0u);
v___y_948_ = v___x_962_;
v___y_949_ = v___x_963_;
v___y_950_ = v___x_965_;
goto v___jp_947_;
}
}
}
}
}
else
{
lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_979_; 
lean_del_object(v___x_910_);
v___x_975_ = lean_nat_add(v___x_915_, v_size_916_);
v___x_976_ = lean_nat_add(v___x_975_, v_size_917_);
lean_dec(v_size_917_);
v___x_977_ = lean_nat_add(v___x_975_, v_size_933_);
lean_dec(v___x_975_);
lean_inc_ref(v_l_907_);
if (v_isShared_932_ == 0)
{
lean_ctor_set(v___x_931_, 4, v_l_920_);
lean_ctor_set(v___x_931_, 3, v_l_907_);
lean_ctor_set(v___x_931_, 2, v_v_906_);
lean_ctor_set(v___x_931_, 1, v_k_905_);
lean_ctor_set(v___x_931_, 0, v___x_977_);
v___x_979_ = v___x_931_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v___x_977_);
lean_ctor_set(v_reuseFailAlloc_992_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_992_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_992_, 3, v_l_907_);
lean_ctor_set(v_reuseFailAlloc_992_, 4, v_l_920_);
v___x_979_ = v_reuseFailAlloc_992_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_986_; 
v_isSharedCheck_986_ = !lean_is_exclusive(v_l_907_);
if (v_isSharedCheck_986_ == 0)
{
lean_object* v_unused_987_; lean_object* v_unused_988_; lean_object* v_unused_989_; lean_object* v_unused_990_; lean_object* v_unused_991_; 
v_unused_987_ = lean_ctor_get(v_l_907_, 4);
lean_dec(v_unused_987_);
v_unused_988_ = lean_ctor_get(v_l_907_, 3);
lean_dec(v_unused_988_);
v_unused_989_ = lean_ctor_get(v_l_907_, 2);
lean_dec(v_unused_989_);
v_unused_990_ = lean_ctor_get(v_l_907_, 1);
lean_dec(v_unused_990_);
v_unused_991_ = lean_ctor_get(v_l_907_, 0);
lean_dec(v_unused_991_);
v___x_981_ = v_l_907_;
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
else
{
lean_dec(v_l_907_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_984_; 
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 4, v_r_921_);
lean_ctor_set(v___x_981_, 3, v___x_979_);
lean_ctor_set(v___x_981_, 2, v_v_919_);
lean_ctor_set(v___x_981_, 1, v_k_918_);
lean_ctor_set(v___x_981_, 0, v___x_976_);
v___x_984_ = v___x_981_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v___x_976_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v_k_918_);
lean_ctor_set(v_reuseFailAlloc_985_, 2, v_v_919_);
lean_ctor_set(v_reuseFailAlloc_985_, 3, v___x_979_);
lean_ctor_set(v_reuseFailAlloc_985_, 4, v_r_921_);
v___x_984_ = v_reuseFailAlloc_985_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
return v___x_984_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_999_; 
v_l_999_ = lean_ctor_get(v_impl_914_, 3);
lean_inc(v_l_999_);
if (!lean_is_scalar(v_l_999_))
{
lean_object* v_r_1000_; lean_object* v_k_1001_; lean_object* v_v_1002_; lean_object* v___x_1004_; uint8_t v_isShared_1005_; uint8_t v_isSharedCheck_1025_; 
v_r_1000_ = lean_ctor_get(v_impl_914_, 4);
v_k_1001_ = lean_ctor_get(v_impl_914_, 1);
v_v_1002_ = lean_ctor_get(v_impl_914_, 2);
v_isSharedCheck_1025_ = !lean_is_exclusive(v_impl_914_);
if (v_isSharedCheck_1025_ == 0)
{
lean_object* v_unused_1026_; lean_object* v_unused_1027_; 
v_unused_1026_ = lean_ctor_get(v_impl_914_, 3);
lean_dec(v_unused_1026_);
v_unused_1027_ = lean_ctor_get(v_impl_914_, 0);
lean_dec(v_unused_1027_);
v___x_1004_ = v_impl_914_;
v_isShared_1005_ = v_isSharedCheck_1025_;
goto v_resetjp_1003_;
}
else
{
lean_inc(v_r_1000_);
lean_inc(v_v_1002_);
lean_inc(v_k_1001_);
lean_dec(v_impl_914_);
v___x_1004_ = lean_box(0);
v_isShared_1005_ = v_isSharedCheck_1025_;
goto v_resetjp_1003_;
}
v_resetjp_1003_:
{
lean_object* v_k_1006_; lean_object* v_v_1007_; lean_object* v___x_1009_; uint8_t v_isShared_1010_; uint8_t v_isSharedCheck_1021_; 
v_k_1006_ = lean_ctor_get(v_l_999_, 1);
v_v_1007_ = lean_ctor_get(v_l_999_, 2);
v_isSharedCheck_1021_ = !lean_is_exclusive(v_l_999_);
if (v_isSharedCheck_1021_ == 0)
{
lean_object* v_unused_1022_; lean_object* v_unused_1023_; lean_object* v_unused_1024_; 
v_unused_1022_ = lean_ctor_get(v_l_999_, 4);
lean_dec(v_unused_1022_);
v_unused_1023_ = lean_ctor_get(v_l_999_, 3);
lean_dec(v_unused_1023_);
v_unused_1024_ = lean_ctor_get(v_l_999_, 0);
lean_dec(v_unused_1024_);
v___x_1009_ = v_l_999_;
v_isShared_1010_ = v_isSharedCheck_1021_;
goto v_resetjp_1008_;
}
else
{
lean_inc(v_v_1007_);
lean_inc(v_k_1006_);
lean_dec(v_l_999_);
v___x_1009_ = lean_box(0);
v_isShared_1010_ = v_isSharedCheck_1021_;
goto v_resetjp_1008_;
}
v_resetjp_1008_:
{
lean_object* v___x_1011_; lean_object* v___x_1013_; 
v___x_1011_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1000_, 2);
if (v_isShared_1010_ == 0)
{
lean_ctor_set(v___x_1009_, 4, v_r_1000_);
lean_ctor_set(v___x_1009_, 3, v_r_1000_);
lean_ctor_set(v___x_1009_, 2, v_v_906_);
lean_ctor_set(v___x_1009_, 1, v_k_905_);
lean_ctor_set(v___x_1009_, 0, v___x_915_);
v___x_1013_ = v___x_1009_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1020_; 
v_reuseFailAlloc_1020_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1020_, 0, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_1020_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_1020_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_1020_, 3, v_r_1000_);
lean_ctor_set(v_reuseFailAlloc_1020_, 4, v_r_1000_);
v___x_1013_ = v_reuseFailAlloc_1020_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
lean_object* v___x_1015_; 
lean_inc(v_r_1000_);
if (v_isShared_1005_ == 0)
{
lean_ctor_set(v___x_1004_, 3, v_r_1000_);
lean_ctor_set(v___x_1004_, 0, v___x_915_);
v___x_1015_ = v___x_1004_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_1019_, 1, v_k_1001_);
lean_ctor_set(v_reuseFailAlloc_1019_, 2, v_v_1002_);
lean_ctor_set(v_reuseFailAlloc_1019_, 3, v_r_1000_);
lean_ctor_set(v_reuseFailAlloc_1019_, 4, v_r_1000_);
v___x_1015_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
lean_object* v___x_1017_; 
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 4, v___x_1015_);
lean_ctor_set(v___x_910_, 3, v___x_1013_);
lean_ctor_set(v___x_910_, 2, v_v_1007_);
lean_ctor_set(v___x_910_, 1, v_k_1006_);
lean_ctor_set(v___x_910_, 0, v___x_1011_);
v___x_1017_ = v___x_910_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1018_; 
v_reuseFailAlloc_1018_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1018_, 0, v___x_1011_);
lean_ctor_set(v_reuseFailAlloc_1018_, 1, v_k_1006_);
lean_ctor_set(v_reuseFailAlloc_1018_, 2, v_v_1007_);
lean_ctor_set(v_reuseFailAlloc_1018_, 3, v___x_1013_);
lean_ctor_set(v_reuseFailAlloc_1018_, 4, v___x_1015_);
v___x_1017_ = v_reuseFailAlloc_1018_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
return v___x_1017_;
}
}
}
}
}
}
else
{
lean_object* v_r_1028_; 
v_r_1028_ = lean_ctor_get(v_impl_914_, 4);
lean_inc(v_r_1028_);
if (!lean_is_scalar(v_r_1028_))
{
lean_object* v_k_1029_; lean_object* v_v_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1041_; 
v_k_1029_ = lean_ctor_get(v_impl_914_, 1);
v_v_1030_ = lean_ctor_get(v_impl_914_, 2);
v_isSharedCheck_1041_ = !lean_is_exclusive(v_impl_914_);
if (v_isSharedCheck_1041_ == 0)
{
lean_object* v_unused_1042_; lean_object* v_unused_1043_; lean_object* v_unused_1044_; 
v_unused_1042_ = lean_ctor_get(v_impl_914_, 4);
lean_dec(v_unused_1042_);
v_unused_1043_ = lean_ctor_get(v_impl_914_, 3);
lean_dec(v_unused_1043_);
v_unused_1044_ = lean_ctor_get(v_impl_914_, 0);
lean_dec(v_unused_1044_);
v___x_1032_ = v_impl_914_;
v_isShared_1033_ = v_isSharedCheck_1041_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_v_1030_);
lean_inc(v_k_1029_);
lean_dec(v_impl_914_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1041_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v___x_1034_; lean_object* v___x_1036_; 
v___x_1034_ = lean_unsigned_to_nat(3u);
if (v_isShared_1033_ == 0)
{
lean_ctor_set(v___x_1032_, 4, v_l_999_);
lean_ctor_set(v___x_1032_, 2, v_v_906_);
lean_ctor_set(v___x_1032_, 1, v_k_905_);
lean_ctor_set(v___x_1032_, 0, v___x_915_);
v___x_1036_ = v___x_1032_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_1040_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_1040_, 3, v_l_999_);
lean_ctor_set(v_reuseFailAlloc_1040_, 4, v_l_999_);
v___x_1036_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
lean_object* v___x_1038_; 
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 4, v_r_1028_);
lean_ctor_set(v___x_910_, 3, v___x_1036_);
lean_ctor_set(v___x_910_, 2, v_v_1030_);
lean_ctor_set(v___x_910_, 1, v_k_1029_);
lean_ctor_set(v___x_910_, 0, v___x_1034_);
v___x_1038_ = v___x_910_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v___x_1034_);
lean_ctor_set(v_reuseFailAlloc_1039_, 1, v_k_1029_);
lean_ctor_set(v_reuseFailAlloc_1039_, 2, v_v_1030_);
lean_ctor_set(v_reuseFailAlloc_1039_, 3, v___x_1036_);
lean_ctor_set(v_reuseFailAlloc_1039_, 4, v_r_1028_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
}
else
{
lean_object* v___x_1045_; lean_object* v___x_1047_; 
v___x_1045_ = lean_unsigned_to_nat(2u);
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 4, v_impl_914_);
lean_ctor_set(v___x_910_, 3, v_r_1028_);
lean_ctor_set(v___x_910_, 0, v___x_1045_);
v___x_1047_ = v___x_910_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1048_; 
v_reuseFailAlloc_1048_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1048_, 0, v___x_1045_);
lean_ctor_set(v_reuseFailAlloc_1048_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_1048_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_1048_, 3, v_r_1028_);
lean_ctor_set(v_reuseFailAlloc_1048_, 4, v_impl_914_);
v___x_1047_ = v_reuseFailAlloc_1048_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
return v___x_1047_;
}
}
}
}
}
else
{
lean_object* v___x_1050_; 
lean_dec(v_v_906_);
lean_dec(v_k_905_);
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 2, v_v_902_);
lean_ctor_set(v___x_910_, 1, v_k_901_);
v___x_1050_ = v___x_910_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1051_; 
v_reuseFailAlloc_1051_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1051_, 0, v_size_904_);
lean_ctor_set(v_reuseFailAlloc_1051_, 1, v_k_901_);
lean_ctor_set(v_reuseFailAlloc_1051_, 2, v_v_902_);
lean_ctor_set(v_reuseFailAlloc_1051_, 3, v_l_907_);
lean_ctor_set(v_reuseFailAlloc_1051_, 4, v_r_908_);
v___x_1050_ = v_reuseFailAlloc_1051_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
return v___x_1050_;
}
}
}
else
{
lean_object* v_impl_1052_; lean_object* v___x_1053_; 
lean_dec(v_size_904_);
v_impl_1052_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0___redArg(v_k_901_, v_v_902_, v_l_907_);
v___x_1053_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_908_))
{
lean_object* v_size_1054_; lean_object* v_size_1055_; lean_object* v_k_1056_; lean_object* v_v_1057_; lean_object* v_l_1058_; lean_object* v_r_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; uint8_t v___x_1062_; 
v_size_1054_ = lean_ctor_get(v_r_908_, 0);
v_size_1055_ = lean_ctor_get(v_impl_1052_, 0);
v_k_1056_ = lean_ctor_get(v_impl_1052_, 1);
v_v_1057_ = lean_ctor_get(v_impl_1052_, 2);
v_l_1058_ = lean_ctor_get(v_impl_1052_, 3);
v_r_1059_ = lean_ctor_get(v_impl_1052_, 4);
lean_inc(v_r_1059_);
v___x_1060_ = lean_unsigned_to_nat(3u);
v___x_1061_ = lean_nat_mul(v___x_1060_, v_size_1054_);
v___x_1062_ = lean_nat_dec_lt(v___x_1061_, v_size_1055_);
lean_dec(v___x_1061_);
if (v___x_1062_ == 0)
{
lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1066_; 
lean_dec(v_r_1059_);
v___x_1063_ = lean_nat_add(v___x_1053_, v_size_1055_);
v___x_1064_ = lean_nat_add(v___x_1063_, v_size_1054_);
lean_dec(v___x_1063_);
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 3, v_impl_1052_);
lean_ctor_set(v___x_910_, 0, v___x_1064_);
v___x_1066_ = v___x_910_;
goto v_reusejp_1065_;
}
else
{
lean_object* v_reuseFailAlloc_1067_; 
v_reuseFailAlloc_1067_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1067_, 0, v___x_1064_);
lean_ctor_set(v_reuseFailAlloc_1067_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_1067_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_1067_, 3, v_impl_1052_);
lean_ctor_set(v_reuseFailAlloc_1067_, 4, v_r_908_);
v___x_1066_ = v_reuseFailAlloc_1067_;
goto v_reusejp_1065_;
}
v_reusejp_1065_:
{
return v___x_1066_;
}
}
else
{
lean_object* v___x_1069_; uint8_t v_isShared_1070_; uint8_t v_isSharedCheck_1133_; 
lean_inc(v_l_1058_);
lean_inc(v_v_1057_);
lean_inc(v_k_1056_);
lean_inc(v_size_1055_);
v_isSharedCheck_1133_ = !lean_is_exclusive(v_impl_1052_);
if (v_isSharedCheck_1133_ == 0)
{
lean_object* v_unused_1134_; lean_object* v_unused_1135_; lean_object* v_unused_1136_; lean_object* v_unused_1137_; lean_object* v_unused_1138_; 
v_unused_1134_ = lean_ctor_get(v_impl_1052_, 4);
lean_dec(v_unused_1134_);
v_unused_1135_ = lean_ctor_get(v_impl_1052_, 3);
lean_dec(v_unused_1135_);
v_unused_1136_ = lean_ctor_get(v_impl_1052_, 2);
lean_dec(v_unused_1136_);
v_unused_1137_ = lean_ctor_get(v_impl_1052_, 1);
lean_dec(v_unused_1137_);
v_unused_1138_ = lean_ctor_get(v_impl_1052_, 0);
lean_dec(v_unused_1138_);
v___x_1069_ = v_impl_1052_;
v_isShared_1070_ = v_isSharedCheck_1133_;
goto v_resetjp_1068_;
}
else
{
lean_dec(v_impl_1052_);
v___x_1069_ = lean_box(0);
v_isShared_1070_ = v_isSharedCheck_1133_;
goto v_resetjp_1068_;
}
v_resetjp_1068_:
{
lean_object* v_size_1071_; lean_object* v_size_1072_; lean_object* v_k_1073_; lean_object* v_v_1074_; lean_object* v_l_1075_; lean_object* v_r_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; uint8_t v___x_1079_; 
v_size_1071_ = lean_ctor_get(v_l_1058_, 0);
v_size_1072_ = lean_ctor_get(v_r_1059_, 0);
v_k_1073_ = lean_ctor_get(v_r_1059_, 1);
v_v_1074_ = lean_ctor_get(v_r_1059_, 2);
v_l_1075_ = lean_ctor_get(v_r_1059_, 3);
v_r_1076_ = lean_ctor_get(v_r_1059_, 4);
v___x_1077_ = lean_unsigned_to_nat(2u);
v___x_1078_ = lean_nat_mul(v___x_1077_, v_size_1071_);
v___x_1079_ = lean_nat_dec_lt(v_size_1072_, v___x_1078_);
lean_dec(v___x_1078_);
if (v___x_1079_ == 0)
{
lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1108_; 
lean_inc(v_r_1076_);
lean_inc(v_l_1075_);
lean_inc(v_v_1074_);
lean_inc(v_k_1073_);
v_isSharedCheck_1108_ = !lean_is_exclusive(v_r_1059_);
if (v_isSharedCheck_1108_ == 0)
{
lean_object* v_unused_1109_; lean_object* v_unused_1110_; lean_object* v_unused_1111_; lean_object* v_unused_1112_; lean_object* v_unused_1113_; 
v_unused_1109_ = lean_ctor_get(v_r_1059_, 4);
lean_dec(v_unused_1109_);
v_unused_1110_ = lean_ctor_get(v_r_1059_, 3);
lean_dec(v_unused_1110_);
v_unused_1111_ = lean_ctor_get(v_r_1059_, 2);
lean_dec(v_unused_1111_);
v_unused_1112_ = lean_ctor_get(v_r_1059_, 1);
lean_dec(v_unused_1112_);
v_unused_1113_ = lean_ctor_get(v_r_1059_, 0);
lean_dec(v_unused_1113_);
v___x_1081_ = v_r_1059_;
v_isShared_1082_ = v_isSharedCheck_1108_;
goto v_resetjp_1080_;
}
else
{
lean_dec(v_r_1059_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1108_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___y_1086_; lean_object* v___y_1087_; lean_object* v___y_1088_; lean_object* v___x_1096_; lean_object* v___y_1098_; 
v___x_1083_ = lean_nat_add(v___x_1053_, v_size_1055_);
lean_dec(v_size_1055_);
v___x_1084_ = lean_nat_add(v___x_1083_, v_size_1054_);
lean_dec(v___x_1083_);
v___x_1096_ = lean_nat_add(v___x_1053_, v_size_1071_);
if (!lean_is_scalar(v_l_1075_))
{
lean_object* v_size_1106_; 
v_size_1106_ = lean_ctor_get(v_l_1075_, 0);
lean_inc(v_size_1106_);
v___y_1098_ = v_size_1106_;
goto v___jp_1097_;
}
else
{
lean_object* v___x_1107_; 
v___x_1107_ = lean_unsigned_to_nat(0u);
v___y_1098_ = v___x_1107_;
goto v___jp_1097_;
}
v___jp_1085_:
{
lean_object* v___x_1089_; lean_object* v___x_1091_; 
v___x_1089_ = lean_nat_add(v___y_1087_, v___y_1088_);
lean_dec(v___y_1088_);
lean_dec(v___y_1087_);
if (v_isShared_1082_ == 0)
{
lean_ctor_set(v___x_1081_, 4, v_r_908_);
lean_ctor_set(v___x_1081_, 3, v_r_1076_);
lean_ctor_set(v___x_1081_, 2, v_v_906_);
lean_ctor_set(v___x_1081_, 1, v_k_905_);
lean_ctor_set(v___x_1081_, 0, v___x_1089_);
v___x_1091_ = v___x_1081_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v___x_1089_);
lean_ctor_set(v_reuseFailAlloc_1095_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_1095_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_1095_, 3, v_r_1076_);
lean_ctor_set(v_reuseFailAlloc_1095_, 4, v_r_908_);
v___x_1091_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
lean_object* v___x_1093_; 
if (v_isShared_1070_ == 0)
{
lean_ctor_set(v___x_1069_, 4, v___x_1091_);
lean_ctor_set(v___x_1069_, 3, v___y_1086_);
lean_ctor_set(v___x_1069_, 2, v_v_1074_);
lean_ctor_set(v___x_1069_, 1, v_k_1073_);
lean_ctor_set(v___x_1069_, 0, v___x_1084_);
v___x_1093_ = v___x_1069_;
goto v_reusejp_1092_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v___x_1084_);
lean_ctor_set(v_reuseFailAlloc_1094_, 1, v_k_1073_);
lean_ctor_set(v_reuseFailAlloc_1094_, 2, v_v_1074_);
lean_ctor_set(v_reuseFailAlloc_1094_, 3, v___y_1086_);
lean_ctor_set(v_reuseFailAlloc_1094_, 4, v___x_1091_);
v___x_1093_ = v_reuseFailAlloc_1094_;
goto v_reusejp_1092_;
}
v_reusejp_1092_:
{
return v___x_1093_;
}
}
}
v___jp_1097_:
{
lean_object* v___x_1099_; lean_object* v___x_1101_; 
v___x_1099_ = lean_nat_add(v___x_1096_, v___y_1098_);
lean_dec(v___y_1098_);
lean_dec(v___x_1096_);
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 4, v_l_1075_);
lean_ctor_set(v___x_910_, 3, v_l_1058_);
lean_ctor_set(v___x_910_, 2, v_v_1057_);
lean_ctor_set(v___x_910_, 1, v_k_1056_);
lean_ctor_set(v___x_910_, 0, v___x_1099_);
v___x_1101_ = v___x_910_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v___x_1099_);
lean_ctor_set(v_reuseFailAlloc_1105_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1105_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1105_, 3, v_l_1058_);
lean_ctor_set(v_reuseFailAlloc_1105_, 4, v_l_1075_);
v___x_1101_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
lean_object* v___x_1102_; 
v___x_1102_ = lean_nat_add(v___x_1053_, v_size_1054_);
if (!lean_is_scalar(v_r_1076_))
{
lean_object* v_size_1103_; 
v_size_1103_ = lean_ctor_get(v_r_1076_, 0);
lean_inc(v_size_1103_);
v___y_1086_ = v___x_1101_;
v___y_1087_ = v___x_1102_;
v___y_1088_ = v_size_1103_;
goto v___jp_1085_;
}
else
{
lean_object* v___x_1104_; 
v___x_1104_ = lean_unsigned_to_nat(0u);
v___y_1086_ = v___x_1101_;
v___y_1087_ = v___x_1102_;
v___y_1088_ = v___x_1104_;
goto v___jp_1085_;
}
}
}
}
}
else
{
lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1119_; 
lean_del_object(v___x_910_);
v___x_1114_ = lean_nat_add(v___x_1053_, v_size_1055_);
lean_dec(v_size_1055_);
v___x_1115_ = lean_nat_add(v___x_1114_, v_size_1054_);
lean_dec(v___x_1114_);
v___x_1116_ = lean_nat_add(v___x_1053_, v_size_1054_);
v___x_1117_ = lean_nat_add(v___x_1116_, v_size_1072_);
lean_dec(v___x_1116_);
lean_inc_ref(v_r_908_);
if (v_isShared_1070_ == 0)
{
lean_ctor_set(v___x_1069_, 4, v_r_908_);
lean_ctor_set(v___x_1069_, 3, v_r_1059_);
lean_ctor_set(v___x_1069_, 2, v_v_906_);
lean_ctor_set(v___x_1069_, 1, v_k_905_);
lean_ctor_set(v___x_1069_, 0, v___x_1117_);
v___x_1119_ = v___x_1069_;
goto v_reusejp_1118_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v___x_1117_);
lean_ctor_set(v_reuseFailAlloc_1132_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_1132_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_1132_, 3, v_r_1059_);
lean_ctor_set(v_reuseFailAlloc_1132_, 4, v_r_908_);
v___x_1119_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1118_;
}
v_reusejp_1118_:
{
lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1126_; 
v_isSharedCheck_1126_ = !lean_is_exclusive(v_r_908_);
if (v_isSharedCheck_1126_ == 0)
{
lean_object* v_unused_1127_; lean_object* v_unused_1128_; lean_object* v_unused_1129_; lean_object* v_unused_1130_; lean_object* v_unused_1131_; 
v_unused_1127_ = lean_ctor_get(v_r_908_, 4);
lean_dec(v_unused_1127_);
v_unused_1128_ = lean_ctor_get(v_r_908_, 3);
lean_dec(v_unused_1128_);
v_unused_1129_ = lean_ctor_get(v_r_908_, 2);
lean_dec(v_unused_1129_);
v_unused_1130_ = lean_ctor_get(v_r_908_, 1);
lean_dec(v_unused_1130_);
v_unused_1131_ = lean_ctor_get(v_r_908_, 0);
lean_dec(v_unused_1131_);
v___x_1121_ = v_r_908_;
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
else
{
lean_dec(v_r_908_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1124_; 
if (v_isShared_1122_ == 0)
{
lean_ctor_set(v___x_1121_, 4, v___x_1119_);
lean_ctor_set(v___x_1121_, 3, v_l_1058_);
lean_ctor_set(v___x_1121_, 2, v_v_1057_);
lean_ctor_set(v___x_1121_, 1, v_k_1056_);
lean_ctor_set(v___x_1121_, 0, v___x_1115_);
v___x_1124_ = v___x_1121_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v___x_1115_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_k_1056_);
lean_ctor_set(v_reuseFailAlloc_1125_, 2, v_v_1057_);
lean_ctor_set(v_reuseFailAlloc_1125_, 3, v_l_1058_);
lean_ctor_set(v_reuseFailAlloc_1125_, 4, v___x_1119_);
v___x_1124_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
return v___x_1124_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_1139_; 
v_l_1139_ = lean_ctor_get(v_impl_1052_, 3);
if (!lean_is_scalar(v_l_1139_))
{
lean_object* v_r_1140_; lean_object* v_k_1141_; lean_object* v_v_1142_; lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1153_; 
lean_inc_ref(v_l_1139_);
v_r_1140_ = lean_ctor_get(v_impl_1052_, 4);
v_k_1141_ = lean_ctor_get(v_impl_1052_, 1);
v_v_1142_ = lean_ctor_get(v_impl_1052_, 2);
v_isSharedCheck_1153_ = !lean_is_exclusive(v_impl_1052_);
if (v_isSharedCheck_1153_ == 0)
{
lean_object* v_unused_1154_; lean_object* v_unused_1155_; 
v_unused_1154_ = lean_ctor_get(v_impl_1052_, 3);
lean_dec(v_unused_1154_);
v_unused_1155_ = lean_ctor_get(v_impl_1052_, 0);
lean_dec(v_unused_1155_);
v___x_1144_ = v_impl_1052_;
v_isShared_1145_ = v_isSharedCheck_1153_;
goto v_resetjp_1143_;
}
else
{
lean_inc(v_r_1140_);
lean_inc(v_v_1142_);
lean_inc(v_k_1141_);
lean_dec(v_impl_1052_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1153_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
lean_object* v___x_1146_; lean_object* v___x_1148_; 
v___x_1146_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1140_);
if (v_isShared_1145_ == 0)
{
lean_ctor_set(v___x_1144_, 3, v_r_1140_);
lean_ctor_set(v___x_1144_, 2, v_v_906_);
lean_ctor_set(v___x_1144_, 1, v_k_905_);
lean_ctor_set(v___x_1144_, 0, v___x_1053_);
v___x_1148_ = v___x_1144_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1152_; 
v_reuseFailAlloc_1152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1152_, 0, v___x_1053_);
lean_ctor_set(v_reuseFailAlloc_1152_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_1152_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_1152_, 3, v_r_1140_);
lean_ctor_set(v_reuseFailAlloc_1152_, 4, v_r_1140_);
v___x_1148_ = v_reuseFailAlloc_1152_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
lean_object* v___x_1150_; 
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 4, v___x_1148_);
lean_ctor_set(v___x_910_, 3, v_l_1139_);
lean_ctor_set(v___x_910_, 2, v_v_1142_);
lean_ctor_set(v___x_910_, 1, v_k_1141_);
lean_ctor_set(v___x_910_, 0, v___x_1146_);
v___x_1150_ = v___x_910_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v___x_1146_);
lean_ctor_set(v_reuseFailAlloc_1151_, 1, v_k_1141_);
lean_ctor_set(v_reuseFailAlloc_1151_, 2, v_v_1142_);
lean_ctor_set(v_reuseFailAlloc_1151_, 3, v_l_1139_);
lean_ctor_set(v_reuseFailAlloc_1151_, 4, v___x_1148_);
v___x_1150_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1149_;
}
v_reusejp_1149_:
{
return v___x_1150_;
}
}
}
}
else
{
lean_object* v_r_1156_; 
v_r_1156_ = lean_ctor_get(v_impl_1052_, 4);
lean_inc(v_r_1156_);
if (!lean_is_scalar(v_r_1156_))
{
lean_object* v_k_1157_; lean_object* v_v_1158_; lean_object* v___x_1160_; uint8_t v_isShared_1161_; uint8_t v_isSharedCheck_1181_; 
lean_inc(v_l_1139_);
v_k_1157_ = lean_ctor_get(v_impl_1052_, 1);
v_v_1158_ = lean_ctor_get(v_impl_1052_, 2);
v_isSharedCheck_1181_ = !lean_is_exclusive(v_impl_1052_);
if (v_isSharedCheck_1181_ == 0)
{
lean_object* v_unused_1182_; lean_object* v_unused_1183_; lean_object* v_unused_1184_; 
v_unused_1182_ = lean_ctor_get(v_impl_1052_, 4);
lean_dec(v_unused_1182_);
v_unused_1183_ = lean_ctor_get(v_impl_1052_, 3);
lean_dec(v_unused_1183_);
v_unused_1184_ = lean_ctor_get(v_impl_1052_, 0);
lean_dec(v_unused_1184_);
v___x_1160_ = v_impl_1052_;
v_isShared_1161_ = v_isSharedCheck_1181_;
goto v_resetjp_1159_;
}
else
{
lean_inc(v_v_1158_);
lean_inc(v_k_1157_);
lean_dec(v_impl_1052_);
v___x_1160_ = lean_box(0);
v_isShared_1161_ = v_isSharedCheck_1181_;
goto v_resetjp_1159_;
}
v_resetjp_1159_:
{
lean_object* v_k_1162_; lean_object* v_v_1163_; lean_object* v___x_1165_; uint8_t v_isShared_1166_; uint8_t v_isSharedCheck_1177_; 
v_k_1162_ = lean_ctor_get(v_r_1156_, 1);
v_v_1163_ = lean_ctor_get(v_r_1156_, 2);
v_isSharedCheck_1177_ = !lean_is_exclusive(v_r_1156_);
if (v_isSharedCheck_1177_ == 0)
{
lean_object* v_unused_1178_; lean_object* v_unused_1179_; lean_object* v_unused_1180_; 
v_unused_1178_ = lean_ctor_get(v_r_1156_, 4);
lean_dec(v_unused_1178_);
v_unused_1179_ = lean_ctor_get(v_r_1156_, 3);
lean_dec(v_unused_1179_);
v_unused_1180_ = lean_ctor_get(v_r_1156_, 0);
lean_dec(v_unused_1180_);
v___x_1165_ = v_r_1156_;
v_isShared_1166_ = v_isSharedCheck_1177_;
goto v_resetjp_1164_;
}
else
{
lean_inc(v_v_1163_);
lean_inc(v_k_1162_);
lean_dec(v_r_1156_);
v___x_1165_ = lean_box(0);
v_isShared_1166_ = v_isSharedCheck_1177_;
goto v_resetjp_1164_;
}
v_resetjp_1164_:
{
lean_object* v___x_1167_; lean_object* v___x_1169_; 
v___x_1167_ = lean_unsigned_to_nat(3u);
if (v_isShared_1166_ == 0)
{
lean_ctor_set(v___x_1165_, 4, v_l_1139_);
lean_ctor_set(v___x_1165_, 3, v_l_1139_);
lean_ctor_set(v___x_1165_, 2, v_v_1158_);
lean_ctor_set(v___x_1165_, 1, v_k_1157_);
lean_ctor_set(v___x_1165_, 0, v___x_1053_);
v___x_1169_ = v___x_1165_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1176_; 
v_reuseFailAlloc_1176_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1176_, 0, v___x_1053_);
lean_ctor_set(v_reuseFailAlloc_1176_, 1, v_k_1157_);
lean_ctor_set(v_reuseFailAlloc_1176_, 2, v_v_1158_);
lean_ctor_set(v_reuseFailAlloc_1176_, 3, v_l_1139_);
lean_ctor_set(v_reuseFailAlloc_1176_, 4, v_l_1139_);
v___x_1169_ = v_reuseFailAlloc_1176_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
lean_object* v___x_1171_; 
if (v_isShared_1161_ == 0)
{
lean_ctor_set(v___x_1160_, 4, v_l_1139_);
lean_ctor_set(v___x_1160_, 2, v_v_906_);
lean_ctor_set(v___x_1160_, 1, v_k_905_);
lean_ctor_set(v___x_1160_, 0, v___x_1053_);
v___x_1171_ = v___x_1160_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1175_; 
v_reuseFailAlloc_1175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1175_, 0, v___x_1053_);
lean_ctor_set(v_reuseFailAlloc_1175_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_1175_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_1175_, 3, v_l_1139_);
lean_ctor_set(v_reuseFailAlloc_1175_, 4, v_l_1139_);
v___x_1171_ = v_reuseFailAlloc_1175_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
lean_object* v___x_1173_; 
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 4, v___x_1171_);
lean_ctor_set(v___x_910_, 3, v___x_1169_);
lean_ctor_set(v___x_910_, 2, v_v_1163_);
lean_ctor_set(v___x_910_, 1, v_k_1162_);
lean_ctor_set(v___x_910_, 0, v___x_1167_);
v___x_1173_ = v___x_910_;
goto v_reusejp_1172_;
}
else
{
lean_object* v_reuseFailAlloc_1174_; 
v_reuseFailAlloc_1174_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1174_, 0, v___x_1167_);
lean_ctor_set(v_reuseFailAlloc_1174_, 1, v_k_1162_);
lean_ctor_set(v_reuseFailAlloc_1174_, 2, v_v_1163_);
lean_ctor_set(v_reuseFailAlloc_1174_, 3, v___x_1169_);
lean_ctor_set(v_reuseFailAlloc_1174_, 4, v___x_1171_);
v___x_1173_ = v_reuseFailAlloc_1174_;
goto v_reusejp_1172_;
}
v_reusejp_1172_:
{
return v___x_1173_;
}
}
}
}
}
}
else
{
lean_object* v___x_1185_; lean_object* v___x_1187_; 
v___x_1185_ = lean_unsigned_to_nat(2u);
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 4, v_r_1156_);
lean_ctor_set(v___x_910_, 3, v_impl_1052_);
lean_ctor_set(v___x_910_, 0, v___x_1185_);
v___x_1187_ = v___x_910_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v___x_1185_);
lean_ctor_set(v_reuseFailAlloc_1188_, 1, v_k_905_);
lean_ctor_set(v_reuseFailAlloc_1188_, 2, v_v_906_);
lean_ctor_set(v_reuseFailAlloc_1188_, 3, v_impl_1052_);
lean_ctor_set(v_reuseFailAlloc_1188_, 4, v_r_1156_);
v___x_1187_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
return v___x_1187_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___x_1190_ = lean_unsigned_to_nat(1u);
v___x_1191_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1191_, 0, v___x_1190_);
lean_ctor_set(v___x_1191_, 1, v_k_901_);
lean_ctor_set(v___x_1191_, 2, v_v_902_);
lean_ctor_set(v___x_1191_, 3, v_t_903_);
lean_ctor_set(v___x_1191_, 4, v_t_903_);
return v___x_1191_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___redArg(lean_object* v_as_x27_1192_, lean_object* v_b_1193_){
_start:
{
if (!lean_is_scalar(v_as_x27_1192_))
{
lean_object* v_head_1194_; lean_object* v_tail_1195_; lean_object* v_fst_1196_; lean_object* v_snd_1197_; lean_object* v_r_1198_; 
v_head_1194_ = lean_ctor_get(v_as_x27_1192_, 0);
v_tail_1195_ = lean_ctor_get(v_as_x27_1192_, 1);
v_fst_1196_ = lean_ctor_get(v_head_1194_, 0);
v_snd_1197_ = lean_ctor_get(v_head_1194_, 1);
lean_inc(v_snd_1197_);
lean_inc(v_fst_1196_);
v_r_1198_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0___redArg(v_fst_1196_, v_snd_1197_, v_b_1193_);
v_as_x27_1192_ = v_tail_1195_;
v_b_1193_ = v_r_1198_;
goto _start;
}
else
{
return v_b_1193_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___redArg___boxed(lean_object* v_as_x27_1200_, lean_object* v_b_1201_){
_start:
{
lean_object* v_res_1202_; 
v_res_1202_ = l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___redArg(v_as_x27_1200_, v_b_1201_);
lean_dec(v_as_x27_1200_);
return v_res_1202_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHover(lean_object* v_fmt_1211_, lean_object* v_expr_1212_, lean_object* v_lctx_1213_, lean_object* v_location_x3f_1214_, lean_object* v_docString_x3f_1215_, lean_object* v_mkDocString_x3f_1216_, uint8_t v_explicit_1217_){
_start:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; lean_object* v___x_1223_; lean_object* v___y_1225_; 
v___x_1218_ = lean_unsigned_to_nat(0u);
v___x_1219_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1219_, 0, v___x_1218_);
lean_ctor_set(v___x_1219_, 1, v_fmt_1211_);
v___x_1220_ = ((lean_object*)(l_Lean_MessageData_withExprHover___closed__3));
v___x_1221_ = lean_box(0);
v___x_1222_ = 0;
v___x_1223_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1223_, 0, v___x_1220_);
lean_ctor_set(v___x_1223_, 1, v_lctx_1213_);
lean_ctor_set(v___x_1223_, 2, v___x_1221_);
lean_ctor_set(v___x_1223_, 3, v_expr_1212_);
lean_ctor_set_uint8(v___x_1223_, sizeof(void*)*4, v___x_1222_);
lean_ctor_set_uint8(v___x_1223_, sizeof(void*)*4 + 1, v___x_1222_);
if (!lean_is_scalar(v_mkDocString_x3f_1216_))
{
lean_dec(v_docString_x3f_1215_);
v___y_1225_ = v_mkDocString_x3f_1216_;
goto v___jp_1224_;
}
else
{
if (!lean_is_scalar(v_docString_x3f_1215_))
{
lean_object* v_val_1235_; lean_object* v___x_1237_; uint8_t v_isShared_1238_; uint8_t v_isSharedCheck_1243_; 
v_val_1235_ = lean_ctor_get(v_docString_x3f_1215_, 0);
v_isSharedCheck_1243_ = !lean_is_exclusive(v_docString_x3f_1215_);
if (v_isSharedCheck_1243_ == 0)
{
v___x_1237_ = v_docString_x3f_1215_;
v_isShared_1238_ = v_isSharedCheck_1243_;
goto v_resetjp_1236_;
}
else
{
lean_inc(v_val_1235_);
lean_dec(v_docString_x3f_1215_);
v___x_1237_ = lean_box(0);
v_isShared_1238_ = v_isSharedCheck_1243_;
goto v_resetjp_1236_;
}
v_resetjp_1236_:
{
lean_object* v___f_1239_; lean_object* v___x_1241_; 
v___f_1239_ = lean_alloc_closure((void*)(l_Lean_MessageData_withExprHover___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1239_, 0, v_val_1235_);
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 0, v___f_1239_);
v___x_1241_ = v___x_1237_;
goto v_reusejp_1240_;
}
else
{
lean_object* v_reuseFailAlloc_1242_; 
v_reuseFailAlloc_1242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1242_, 0, v___f_1239_);
v___x_1241_ = v_reuseFailAlloc_1242_;
goto v_reusejp_1240_;
}
v_reusejp_1240_:
{
v___y_1225_ = v___x_1241_;
goto v___jp_1224_;
}
}
}
else
{
v___y_1225_ = v_mkDocString_x3f_1216_;
goto v___jp_1224_;
}
}
v___jp_1224_:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v_r_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1226_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1226_, 0, v___x_1223_);
lean_ctor_set(v___x_1226_, 1, v_location_x3f_1214_);
lean_ctor_set(v___x_1226_, 2, v___y_1225_);
lean_ctor_set_uint8(v___x_1226_, sizeof(void*)*3, v_explicit_1217_);
v___x_1227_ = lean_alloc_ctor(13, 1, 0);
lean_ctor_set(v___x_1227_, 0, v___x_1226_);
v___x_1228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1228_, 0, v___x_1218_);
lean_ctor_set(v___x_1228_, 1, v___x_1227_);
v___x_1229_ = lean_box(0);
v___x_1230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1230_, 0, v___x_1228_);
lean_ctor_set(v___x_1230_, 1, v___x_1229_);
v_r_1231_ = lean_box(1);
v___x_1232_ = l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___redArg(v___x_1230_, v_r_1231_);
lean_dec_ref_known(v___x_1230_, 2);
v___x_1233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1233_, 0, v___x_1219_);
lean_ctor_set(v___x_1233_, 1, v___x_1232_);
v___x_1234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1233_);
return v___x_1234_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHover___boxed(lean_object* v_fmt_1244_, lean_object* v_expr_1245_, lean_object* v_lctx_1246_, lean_object* v_location_x3f_1247_, lean_object* v_docString_x3f_1248_, lean_object* v_mkDocString_x3f_1249_, lean_object* v_explicit_1250_){
_start:
{
uint8_t v_explicit_boxed_1251_; lean_object* v_res_1252_; 
v_explicit_boxed_1251_ = lean_unbox(v_explicit_1250_);
v_res_1252_ = l_Lean_MessageData_withExprHover(v_fmt_1244_, v_expr_1245_, v_lctx_1246_, v_location_x3f_1247_, v_docString_x3f_1248_, v_mkDocString_x3f_1249_, v_explicit_boxed_1251_);
return v_res_1252_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0(lean_object* v_00_u03b2_1253_, lean_object* v_k_1254_, lean_object* v_v_1255_, lean_object* v_t_1256_, lean_object* v_hl_1257_){
_start:
{
lean_object* v___x_1258_; 
v___x_1258_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_MessageData_withExprHover_spec__0___redArg(v_k_1254_, v_v_1255_, v_t_1256_);
return v___x_1258_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1(lean_object* v_as_1259_, lean_object* v_as_x27_1260_, lean_object* v_b_1261_, lean_object* v_a_1262_){
_start:
{
lean_object* v___x_1263_; 
v___x_1263_ = l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___redArg(v_as_x27_1260_, v_b_1261_);
return v___x_1263_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1___boxed(lean_object* v_as_1264_, lean_object* v_as_x27_1265_, lean_object* v_b_1266_, lean_object* v_a_1267_){
_start:
{
lean_object* v_res_1268_; 
v_res_1268_ = l_List_forIn_x27_loop___at___00Lean_MessageData_withExprHover_spec__1(v_as_1264_, v_as_x27_1265_, v_b_1266_, v_a_1267_);
lean_dec(v_as_x27_1265_);
lean_dec(v_as_1264_);
return v_res_1268_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___redArg___lam__0(lean_object* v_fmt_1269_, lean_object* v_expr_1270_, lean_object* v_location_x3f_1271_, lean_object* v_docString_x3f_1272_, lean_object* v_mkDocString_x3f_1273_, uint8_t v_explicit_1274_, lean_object* v_toPure_1275_, lean_object* v_lctx_1276_){
_start:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; 
v___x_1277_ = l_Lean_MessageData_withExprHover(v_fmt_1269_, v_expr_1270_, v_lctx_1276_, v_location_x3f_1271_, v_docString_x3f_1272_, v_mkDocString_x3f_1273_, v_explicit_1274_);
v___x_1278_ = lean_apply_2(v_toPure_1275_, lean_box(0), v___x_1277_);
return v___x_1278_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___redArg___lam__0___boxed(lean_object* v_fmt_1279_, lean_object* v_expr_1280_, lean_object* v_location_x3f_1281_, lean_object* v_docString_x3f_1282_, lean_object* v_mkDocString_x3f_1283_, lean_object* v_explicit_1284_, lean_object* v_toPure_1285_, lean_object* v_lctx_1286_){
_start:
{
uint8_t v_explicit_boxed_1287_; lean_object* v_res_1288_; 
v_explicit_boxed_1287_ = lean_unbox(v_explicit_1284_);
v_res_1288_ = l_Lean_MessageData_withExprHoverM___redArg___lam__0(v_fmt_1279_, v_expr_1280_, v_location_x3f_1281_, v_docString_x3f_1282_, v_mkDocString_x3f_1283_, v_explicit_boxed_1287_, v_toPure_1285_, v_lctx_1286_);
return v_res_1288_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___redArg(lean_object* v_inst_1289_, lean_object* v_inst_1290_, lean_object* v_fmt_1291_, lean_object* v_expr_1292_, lean_object* v_lctx_x3f_1293_, lean_object* v_location_x3f_1294_, lean_object* v_docString_x3f_1295_, lean_object* v_mkDocString_x3f_1296_, uint8_t v_explicit_1297_){
_start:
{
lean_object* v_toApplicative_1298_; lean_object* v_toBind_1299_; lean_object* v_toPure_1300_; lean_object* v___x_1301_; lean_object* v___f_1302_; 
v_toApplicative_1298_ = lean_ctor_get(v_inst_1289_, 0);
lean_inc_ref(v_toApplicative_1298_);
v_toBind_1299_ = lean_ctor_get(v_inst_1289_, 1);
lean_inc(v_toBind_1299_);
lean_dec_ref(v_inst_1289_);
v_toPure_1300_ = lean_ctor_get(v_toApplicative_1298_, 1);
lean_inc_n(v_toPure_1300_, 2);
lean_dec_ref(v_toApplicative_1298_);
v___x_1301_ = lean_box(v_explicit_1297_);
v___f_1302_ = lean_alloc_closure((void*)(l_Lean_MessageData_withExprHoverM___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_1302_, 0, v_fmt_1291_);
lean_closure_set(v___f_1302_, 1, v_expr_1292_);
lean_closure_set(v___f_1302_, 2, v_location_x3f_1294_);
lean_closure_set(v___f_1302_, 3, v_docString_x3f_1295_);
lean_closure_set(v___f_1302_, 4, v_mkDocString_x3f_1296_);
lean_closure_set(v___f_1302_, 5, v___x_1301_);
lean_closure_set(v___f_1302_, 6, v_toPure_1300_);
if (!lean_is_scalar(v_lctx_x3f_1293_))
{
lean_object* v_val_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; 
lean_dec(v_inst_1290_);
v_val_1304_ = lean_ctor_get(v_lctx_x3f_1293_, 0);
lean_inc(v_val_1304_);
lean_dec_ref_known(v_lctx_x3f_1293_, 1);
v___x_1305_ = lean_apply_2(v_toPure_1300_, lean_box(0), v_val_1304_);
v___x_1306_ = lean_apply_4(v_toBind_1299_, lean_box(0), lean_box(0), v___x_1305_, v___f_1302_);
return v___x_1306_;
}
else
{
lean_object* v___x_1303_; 
lean_dec(v_toPure_1300_);
v___x_1303_ = lean_apply_4(v_toBind_1299_, lean_box(0), lean_box(0), v_inst_1290_, v___f_1302_);
return v___x_1303_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___redArg___boxed(lean_object* v_inst_1307_, lean_object* v_inst_1308_, lean_object* v_fmt_1309_, lean_object* v_expr_1310_, lean_object* v_lctx_x3f_1311_, lean_object* v_location_x3f_1312_, lean_object* v_docString_x3f_1313_, lean_object* v_mkDocString_x3f_1314_, lean_object* v_explicit_1315_){
_start:
{
uint8_t v_explicit_boxed_1316_; lean_object* v_res_1317_; 
v_explicit_boxed_1316_ = lean_unbox(v_explicit_1315_);
v_res_1317_ = l_Lean_MessageData_withExprHoverM___redArg(v_inst_1307_, v_inst_1308_, v_fmt_1309_, v_expr_1310_, v_lctx_x3f_1311_, v_location_x3f_1312_, v_docString_x3f_1313_, v_mkDocString_x3f_1314_, v_explicit_boxed_1316_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM(lean_object* v_m_1318_, lean_object* v_inst_1319_, lean_object* v_inst_1320_, lean_object* v_fmt_1321_, lean_object* v_expr_1322_, lean_object* v_lctx_x3f_1323_, lean_object* v_location_x3f_1324_, lean_object* v_docString_x3f_1325_, lean_object* v_mkDocString_x3f_1326_, uint8_t v_explicit_1327_){
_start:
{
lean_object* v___x_1328_; 
v___x_1328_ = l_Lean_MessageData_withExprHoverM___redArg(v_inst_1319_, v_inst_1320_, v_fmt_1321_, v_expr_1322_, v_lctx_x3f_1323_, v_location_x3f_1324_, v_docString_x3f_1325_, v_mkDocString_x3f_1326_, v_explicit_1327_);
return v___x_1328_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_withExprHoverM___boxed(lean_object* v_m_1329_, lean_object* v_inst_1330_, lean_object* v_inst_1331_, lean_object* v_fmt_1332_, lean_object* v_expr_1333_, lean_object* v_lctx_x3f_1334_, lean_object* v_location_x3f_1335_, lean_object* v_docString_x3f_1336_, lean_object* v_mkDocString_x3f_1337_, lean_object* v_explicit_1338_){
_start:
{
uint8_t v_explicit_boxed_1339_; lean_object* v_res_1340_; 
v_explicit_boxed_1339_ = lean_unbox(v_explicit_1338_);
v_res_1340_ = l_Lean_MessageData_withExprHoverM(v_m_1329_, v_inst_1330_, v_inst_1331_, v_fmt_1332_, v_expr_1333_, v_lctx_x3f_1334_, v_location_x3f_1335_, v_docString_x3f_1336_, v_mkDocString_x3f_1337_, v_explicit_boxed_1339_);
return v_res_1340_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofUserName___redArg___lam__0(lean_object* v_userName_1341_, lean_object* v_display_1342_, lean_object* v_toPure_1343_, lean_object* v_inst_1344_, lean_object* v_inst_1345_, lean_object* v_____do__lift_1346_){
_start:
{
lean_object* v___x_1347_; 
v___x_1347_ = l_Lean_LocalContext_findFromUserName_x3f(v_____do__lift_1346_, v_userName_1341_);
if (!lean_is_scalar(v___x_1347_))
{
lean_object* v_val_1350_; lean_object* v___x_1352_; uint8_t v_isShared_1353_; uint8_t v_isSharedCheck_1364_; 
lean_dec(v_toPure_1343_);
v_val_1350_ = lean_ctor_get(v___x_1347_, 0);
v_isSharedCheck_1364_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1364_ == 0)
{
v___x_1352_ = v___x_1347_;
v_isShared_1353_ = v_isSharedCheck_1364_;
goto v_resetjp_1351_;
}
else
{
lean_inc(v_val_1350_);
lean_dec(v___x_1347_);
v___x_1352_ = lean_box(0);
v_isShared_1353_ = v_isSharedCheck_1364_;
goto v_resetjp_1351_;
}
v_resetjp_1351_:
{
uint8_t v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1357_; 
v___x_1354_ = 1;
v___x_1355_ = l_Lean_Name_toString(v_display_1342_, v___x_1354_);
if (v_isShared_1353_ == 0)
{
lean_ctor_set_tag(v___x_1352_, 3);
lean_ctor_set(v___x_1352_, 0, v___x_1355_);
v___x_1357_ = v___x_1352_;
goto v_reusejp_1356_;
}
else
{
lean_object* v_reuseFailAlloc_1363_; 
v_reuseFailAlloc_1363_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1363_, 0, v___x_1355_);
v___x_1357_ = v_reuseFailAlloc_1363_;
goto v_reusejp_1356_;
}
v_reusejp_1356_:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; uint8_t v___x_1361_; lean_object* v___x_1362_; 
v___x_1358_ = l_Lean_LocalDecl_fvarId(v_val_1350_);
lean_dec(v_val_1350_);
v___x_1359_ = l_Lean_Expr_fvar___override(v___x_1358_);
v___x_1360_ = lean_box(0);
v___x_1361_ = 0;
v___x_1362_ = l_Lean_MessageData_withExprHoverM___redArg(v_inst_1344_, v_inst_1345_, v___x_1357_, v___x_1359_, v___x_1360_, v___x_1360_, v___x_1360_, v___x_1360_, v___x_1361_);
return v___x_1362_;
}
}
}
else
{
lean_object* v___x_1348_; lean_object* v___x_1349_; 
lean_dec(v_inst_1345_);
lean_dec_ref(v_inst_1344_);
v___x_1348_ = l_Lean_MessageData_ofName(v_display_1342_);
v___x_1349_ = lean_apply_2(v_toPure_1343_, lean_box(0), v___x_1348_);
return v___x_1349_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofUserName___redArg___lam__0___boxed(lean_object* v_userName_1365_, lean_object* v_display_1366_, lean_object* v_toPure_1367_, lean_object* v_inst_1368_, lean_object* v_inst_1369_, lean_object* v_____do__lift_1370_){
_start:
{
lean_object* v_res_1371_; 
v_res_1371_ = l_Lean_MessageData_ofUserName___redArg___lam__0(v_userName_1365_, v_display_1366_, v_toPure_1367_, v_inst_1368_, v_inst_1369_, v_____do__lift_1370_);
lean_dec_ref(v_____do__lift_1370_);
lean_dec(v_userName_1365_);
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofUserName___redArg(lean_object* v_inst_1372_, lean_object* v_inst_1373_, lean_object* v_userName_1374_){
_start:
{
lean_object* v_toApplicative_1375_; lean_object* v_toBind_1376_; lean_object* v_toPure_1377_; lean_object* v_display_1378_; lean_object* v___f_1379_; lean_object* v___x_1380_; 
v_toApplicative_1375_ = lean_ctor_get(v_inst_1372_, 0);
v_toBind_1376_ = lean_ctor_get(v_inst_1372_, 1);
lean_inc(v_toBind_1376_);
v_toPure_1377_ = lean_ctor_get(v_toApplicative_1375_, 1);
lean_inc(v_toPure_1377_);
lean_inc(v_userName_1374_);
v_display_1378_ = l_Lean_Name_simpMacroScopes(v_userName_1374_);
lean_inc(v_inst_1373_);
v___f_1379_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofUserName___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1379_, 0, v_userName_1374_);
lean_closure_set(v___f_1379_, 1, v_display_1378_);
lean_closure_set(v___f_1379_, 2, v_toPure_1377_);
lean_closure_set(v___f_1379_, 3, v_inst_1372_);
lean_closure_set(v___f_1379_, 4, v_inst_1373_);
v___x_1380_ = lean_apply_4(v_toBind_1376_, lean_box(0), lean_box(0), v_inst_1373_, v___f_1379_);
return v___x_1380_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofUserName(lean_object* v_m_1381_, lean_object* v_inst_1382_, lean_object* v_inst_1383_, lean_object* v_userName_1384_){
_start:
{
lean_object* v___x_1385_; 
v___x_1385_ = l_Lean_MessageData_ofUserName___redArg(v_inst_1382_, v_inst_1383_, v_userName_1384_);
return v___x_1385_;
}
}
static lean_object* _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0(void){
_start:
{
lean_object* v___x_1386_; 
v___x_1386_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1386_;
}
}
static lean_object* _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1(void){
_start:
{
lean_object* v___x_1387_; lean_object* v___x_1388_; 
v___x_1387_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0);
v___x_1388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1387_);
return v___x_1388_;
}
}
static lean_object* _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2(void){
_start:
{
lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; 
v___x_1389_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1);
v___x_1390_ = lean_unsigned_to_nat(0u);
v___x_1391_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1390_);
lean_ctor_set(v___x_1391_, 1, v___x_1390_);
lean_ctor_set(v___x_1391_, 2, v___x_1390_);
lean_ctor_set(v___x_1391_, 3, v___x_1390_);
lean_ctor_set(v___x_1391_, 4, v___x_1389_);
lean_ctor_set(v___x_1391_, 5, v___x_1389_);
lean_ctor_set(v___x_1391_, 6, v___x_1389_);
lean_ctor_set(v___x_1391_, 7, v___x_1389_);
lean_ctor_set(v___x_1391_, 8, v___x_1389_);
lean_ctor_set(v___x_1391_, 9, v___x_1389_);
lean_ctor_set(v___x_1391_, 10, v___x_1389_);
return v___x_1391_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(lean_object* v_mctx_x3f_1392_, lean_object* v_a_1393_){
_start:
{
switch(lean_ptr_tag(v_a_1393_))
{
case 11:
{
if (!lean_is_scalar(v_mctx_x3f_1392_))
{
lean_object* v_hasSyntheticSorry_1398_; lean_object* v_val_1399_; lean_object* v___x_1400_; uint8_t v___x_1401_; 
v_hasSyntheticSorry_1398_ = lean_ctor_get(v_a_1393_, 1);
lean_inc_ref(v_hasSyntheticSorry_1398_);
lean_dec_ref_known(v_a_1393_, 2);
v_val_1399_ = lean_ctor_get(v_mctx_x3f_1392_, 0);
lean_inc(v_val_1399_);
lean_dec_ref_known(v_mctx_x3f_1392_, 1);
v___x_1400_ = lean_apply_1(v_hasSyntheticSorry_1398_, v_val_1399_);
v___x_1401_ = lean_unbox(v___x_1400_);
return v___x_1401_;
}
else
{
lean_object* v_hasSyntheticSorry_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; uint8_t v___x_1397_; 
v_hasSyntheticSorry_1394_ = lean_ctor_get(v_a_1393_, 1);
lean_inc_ref(v_hasSyntheticSorry_1394_);
lean_dec_ref_known(v_a_1393_, 2);
v___x_1395_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2);
v___x_1396_ = lean_apply_1(v_hasSyntheticSorry_1394_, v___x_1395_);
v___x_1397_ = lean_unbox(v___x_1396_);
return v___x_1397_;
}
}
case 4:
{
lean_object* v_a_1402_; lean_object* v_a_1403_; lean_object* v_mctx_1404_; lean_object* v___x_1405_; 
lean_dec(v_mctx_x3f_1392_);
v_a_1402_ = lean_ctor_get(v_a_1393_, 0);
lean_inc_ref(v_a_1402_);
v_a_1403_ = lean_ctor_get(v_a_1393_, 1);
lean_inc_ref(v_a_1403_);
lean_dec_ref_known(v_a_1393_, 2);
v_mctx_1404_ = lean_ctor_get(v_a_1402_, 1);
lean_inc_ref(v_mctx_1404_);
lean_dec_ref(v_a_1402_);
v___x_1405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1405_, 0, v_mctx_1404_);
v_mctx_x3f_1392_ = v___x_1405_;
v_a_1393_ = v_a_1403_;
goto _start;
}
case 5:
{
lean_object* v_a_1407_; 
v_a_1407_ = lean_ctor_get(v_a_1393_, 1);
lean_inc_ref(v_a_1407_);
lean_dec_ref_known(v_a_1393_, 2);
v_a_1393_ = v_a_1407_;
goto _start;
}
case 6:
{
lean_object* v_a_1409_; 
v_a_1409_ = lean_ctor_get(v_a_1393_, 1);
lean_inc_ref(v_a_1409_);
lean_dec_ref_known(v_a_1393_, 2);
v_a_1393_ = v_a_1409_;
goto _start;
}
case 7:
{
lean_object* v_a_1411_; 
v_a_1411_ = lean_ctor_get(v_a_1393_, 0);
lean_inc_ref(v_a_1411_);
lean_dec_ref_known(v_a_1393_, 1);
v_a_1393_ = v_a_1411_;
goto _start;
}
case 8:
{
lean_object* v_a_1413_; lean_object* v_a_1414_; uint8_t v___x_1415_; 
v_a_1413_ = lean_ctor_get(v_a_1393_, 0);
lean_inc_ref(v_a_1413_);
v_a_1414_ = lean_ctor_get(v_a_1393_, 1);
lean_inc_ref(v_a_1414_);
lean_dec_ref_known(v_a_1393_, 2);
lean_inc(v_mctx_x3f_1392_);
v___x_1415_ = l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(v_mctx_x3f_1392_, v_a_1413_);
if (v___x_1415_ == 0)
{
v_a_1393_ = v_a_1414_;
goto _start;
}
else
{
lean_dec_ref(v_a_1414_);
lean_dec(v_mctx_x3f_1392_);
return v___x_1415_;
}
}
case 9:
{
lean_object* v_a_1417_; 
v_a_1417_ = lean_ctor_get(v_a_1393_, 1);
lean_inc_ref(v_a_1417_);
lean_dec_ref_known(v_a_1393_, 2);
v_a_1393_ = v_a_1417_;
goto _start;
}
case 12:
{
lean_object* v_a_1419_; 
v_a_1419_ = lean_ctor_get(v_a_1393_, 1);
lean_inc_ref(v_a_1419_);
lean_dec_ref_known(v_a_1393_, 2);
v_a_1393_ = v_a_1419_;
goto _start;
}
case 10:
{
lean_object* v_msg_1421_; lean_object* v_children_1422_; uint8_t v___x_1423_; 
v_msg_1421_ = lean_ctor_get(v_a_1393_, 1);
lean_inc_ref(v_msg_1421_);
v_children_1422_ = lean_ctor_get(v_a_1393_, 2);
lean_inc_ref(v_children_1422_);
lean_dec_ref_known(v_a_1393_, 3);
lean_inc(v_mctx_x3f_1392_);
v___x_1423_ = l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(v_mctx_x3f_1392_, v_msg_1421_);
if (v___x_1423_ == 0)
{
lean_object* v___x_1424_; lean_object* v___x_1425_; uint8_t v___x_1426_; 
v___x_1424_ = lean_unsigned_to_nat(0u);
v___x_1425_ = lean_array_get_size(v_children_1422_);
v___x_1426_ = lean_nat_dec_lt(v___x_1424_, v___x_1425_);
if (v___x_1426_ == 0)
{
lean_dec_ref(v_children_1422_);
lean_dec(v_mctx_x3f_1392_);
return v___x_1426_;
}
else
{
if (v___x_1426_ == 0)
{
lean_dec_ref(v_children_1422_);
lean_dec(v_mctx_x3f_1392_);
return v___x_1426_;
}
else
{
size_t v___x_1427_; size_t v___x_1428_; uint8_t v___x_1429_; 
v___x_1427_ = ((size_t)0ULL);
v___x_1428_ = lean_usize_of_nat(v___x_1425_);
v___x_1429_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit_spec__0(v_mctx_x3f_1392_, v_children_1422_, v___x_1427_, v___x_1428_);
lean_dec_ref(v_children_1422_);
return v___x_1429_;
}
}
}
else
{
lean_dec_ref(v_children_1422_);
lean_dec(v_mctx_x3f_1392_);
return v___x_1423_;
}
}
default: 
{
uint8_t v___x_1430_; 
lean_dec_ref(v_a_1393_);
lean_dec(v_mctx_x3f_1392_);
v___x_1430_ = 0;
return v___x_1430_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit_spec__0(lean_object* v_mctx_x3f_1431_, lean_object* v_as_1432_, size_t v_i_1433_, size_t v_stop_1434_){
_start:
{
uint8_t v___x_1435_; 
v___x_1435_ = lean_usize_dec_eq(v_i_1433_, v_stop_1434_);
if (v___x_1435_ == 0)
{
lean_object* v___x_1436_; uint8_t v___x_1437_; 
v___x_1436_ = lean_array_uget_borrowed(v_as_1432_, v_i_1433_);
lean_inc(v___x_1436_);
lean_inc(v_mctx_x3f_1431_);
v___x_1437_ = l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(v_mctx_x3f_1431_, v___x_1436_);
if (v___x_1437_ == 0)
{
size_t v___x_1438_; size_t v___x_1439_; 
v___x_1438_ = ((size_t)1ULL);
v___x_1439_ = lean_usize_add(v_i_1433_, v___x_1438_);
v_i_1433_ = v___x_1439_;
goto _start;
}
else
{
lean_dec(v_mctx_x3f_1431_);
return v___x_1437_;
}
}
else
{
uint8_t v___x_1441_; 
lean_dec(v_mctx_x3f_1431_);
v___x_1441_ = 0;
return v___x_1441_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit_spec__0___boxed(lean_object* v_mctx_x3f_1442_, lean_object* v_as_1443_, lean_object* v_i_1444_, lean_object* v_stop_1445_){
_start:
{
size_t v_i_boxed_1446_; size_t v_stop_boxed_1447_; uint8_t v_res_1448_; lean_object* v_r_1449_; 
v_i_boxed_1446_ = lean_unbox_usize(v_i_1444_);
lean_dec(v_i_1444_);
v_stop_boxed_1447_ = lean_unbox_usize(v_stop_1445_);
lean_dec(v_stop_1445_);
v_res_1448_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit_spec__0(v_mctx_x3f_1442_, v_as_1443_, v_i_boxed_1446_, v_stop_boxed_1447_);
lean_dec_ref(v_as_1443_);
v_r_1449_ = lean_box(v_res_1448_);
return v_r_1449_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___boxed(lean_object* v_mctx_x3f_1450_, lean_object* v_a_1451_){
_start:
{
uint8_t v_res_1452_; lean_object* v_r_1453_; 
v_res_1452_ = l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(v_mctx_x3f_1450_, v_a_1451_);
v_r_1453_ = lean_box(v_res_1452_);
return v_r_1453_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object* v_msg_1454_){
_start:
{
lean_object* v___x_1455_; uint8_t v___x_1456_; 
v___x_1455_ = lean_box(0);
v___x_1456_ = l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit(v___x_1455_, v_msg_1454_);
return v___x_1456_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_hasSyntheticSorry___boxed(lean_object* v_msg_1457_){
_start:
{
uint8_t v_res_1458_; lean_object* v_r_1459_; 
v_res_1458_ = l_Lean_MessageData_hasSyntheticSorry(v_msg_1457_);
v_r_1459_ = lean_box(v_res_1458_);
return v_r_1459_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__spec__0(lean_object* v_name_1460_, lean_object* v_decl_1461_, lean_object* v_ref_1462_){
_start:
{
lean_object* v_defValue_1464_; lean_object* v_descr_1465_; lean_object* v_deprecation_x3f_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; 
v_defValue_1464_ = lean_ctor_get(v_decl_1461_, 0);
v_descr_1465_ = lean_ctor_get(v_decl_1461_, 1);
v_deprecation_x3f_1466_ = lean_ctor_get(v_decl_1461_, 2);
lean_inc(v_defValue_1464_);
v___x_1467_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1467_, 0, v_defValue_1464_);
lean_inc(v_deprecation_x3f_1466_);
lean_inc_ref(v_descr_1465_);
lean_inc_n(v_name_1460_, 2);
v___x_1468_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1468_, 0, v_name_1460_);
lean_ctor_set(v___x_1468_, 1, v_ref_1462_);
lean_ctor_set(v___x_1468_, 2, v___x_1467_);
lean_ctor_set(v___x_1468_, 3, v_descr_1465_);
lean_ctor_set(v___x_1468_, 4, v_deprecation_x3f_1466_);
v___x_1469_ = lean_register_option(v_name_1460_, v___x_1468_);
if (lean_ptr_tag(v___x_1469_) == 0)
{
lean_object* v___x_1471_; uint8_t v_isShared_1472_; uint8_t v_isSharedCheck_1477_; 
v_isSharedCheck_1477_ = !lean_is_exclusive(v___x_1469_);
if (v_isSharedCheck_1477_ == 0)
{
lean_object* v_unused_1478_; 
v_unused_1478_ = lean_ctor_get(v___x_1469_, 0);
lean_dec(v_unused_1478_);
v___x_1471_ = v___x_1469_;
v_isShared_1472_ = v_isSharedCheck_1477_;
goto v_resetjp_1470_;
}
else
{
lean_dec(v___x_1469_);
v___x_1471_ = lean_box(0);
v_isShared_1472_ = v_isSharedCheck_1477_;
goto v_resetjp_1470_;
}
v_resetjp_1470_:
{
lean_object* v___x_1473_; lean_object* v___x_1475_; 
lean_inc(v_defValue_1464_);
v___x_1473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1473_, 0, v_name_1460_);
lean_ctor_set(v___x_1473_, 1, v_defValue_1464_);
if (v_isShared_1472_ == 0)
{
lean_ctor_set(v___x_1471_, 0, v___x_1473_);
v___x_1475_ = v___x_1471_;
goto v_reusejp_1474_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v___x_1473_);
v___x_1475_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1474_;
}
v_reusejp_1474_:
{
return v___x_1475_;
}
}
}
else
{
lean_object* v_a_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1486_; 
lean_dec(v_name_1460_);
v_a_1479_ = lean_ctor_get(v___x_1469_, 0);
v_isSharedCheck_1486_ = !lean_is_exclusive(v___x_1469_);
if (v_isSharedCheck_1486_ == 0)
{
v___x_1481_ = v___x_1469_;
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_a_1479_);
lean_dec(v___x_1469_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v___x_1484_; 
if (v_isShared_1482_ == 0)
{
v___x_1484_ = v___x_1481_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v_a_1479_);
v___x_1484_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
return v___x_1484_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_1487_, lean_object* v_decl_1488_, lean_object* v_ref_1489_, lean_object* v_a_1490_){
_start:
{
lean_object* v_res_1491_; 
v_res_1491_ = l_Lean_Option_register___at___00__private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__spec__0(v_name_1487_, v_decl_1488_, v_ref_1489_);
lean_dec_ref(v_decl_1488_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; 
v___x_1505_ = ((lean_object*)(l___private_Lean_Message_0__Lean_MessageData_initFn___closed__1_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_));
v___x_1506_ = ((lean_object*)(l___private_Lean_Message_0__Lean_MessageData_initFn___closed__3_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_));
v___x_1507_ = ((lean_object*)(l___private_Lean_Message_0__Lean_MessageData_initFn___closed__4_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_));
v___x_1508_ = l_Lean_Option_register___at___00__private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4__spec__0(v___x_1505_, v___x_1506_, v___x_1507_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4____boxed(lean_object* v_a_1509_){
_start:
{
lean_object* v_res_1510_; 
v_res_1510_ = l___private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_();
return v_res_1510_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_MessageData_formatAux_spec__0(lean_object* v_a_1511_){
_start:
{
lean_object* v___x_1512_; 
v___x_1512_ = lean_nat_to_int(v_a_1511_);
return v___x_1512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_MessageData_formatAux_spec__3(lean_object* v_opts_1513_, lean_object* v_opt_1514_){
_start:
{
lean_object* v_name_1515_; lean_object* v_defValue_1516_; lean_object* v_map_1517_; lean_object* v___x_1518_; 
v_name_1515_ = lean_ctor_get(v_opt_1514_, 0);
v_defValue_1516_ = lean_ctor_get(v_opt_1514_, 1);
v_map_1517_ = lean_ctor_get(v_opts_1513_, 0);
v___x_1518_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1517_, v_name_1515_);
if (!lean_is_scalar(v___x_1518_))
{
lean_object* v_val_1519_; 
v_val_1519_ = lean_ctor_get(v___x_1518_, 0);
lean_inc(v_val_1519_);
lean_dec_ref_known(v___x_1518_, 1);
if (lean_obj_tag(v_val_1519_) == 3)
{
lean_object* v_v_1520_; 
v_v_1520_ = lean_ctor_get(v_val_1519_, 0);
lean_inc(v_v_1520_);
lean_dec_ref_known(v_val_1519_, 1);
return v_v_1520_;
}
else
{
lean_dec(v_val_1519_);
lean_inc(v_defValue_1516_);
return v_defValue_1516_;
}
}
else
{
lean_inc(v_defValue_1516_);
return v_defValue_1516_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_MessageData_formatAux_spec__3___boxed(lean_object* v_opts_1521_, lean_object* v_opt_1522_){
_start:
{
lean_object* v_res_1523_; 
v_res_1523_ = l_Lean_Option_get___at___00Lean_MessageData_formatAux_spec__3(v_opts_1521_, v_opt_1522_);
lean_dec_ref(v_opt_1522_);
lean_dec_ref(v_opts_1521_);
return v_res_1523_;
}
}
static lean_object* _init_l_panic___at___00Lean_MessageData_formatAux_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; 
v___x_1524_ = lean_box(0);
v___x_1525_ = l_instMonadBaseIO;
v___x_1526_ = l_instInhabitedOfMonad___redArg(v___x_1525_, v___x_1524_);
return v___x_1526_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_MessageData_formatAux_spec__4(lean_object* v_msg_1527_){
_start:
{
lean_object* v___x_1529_; lean_object* v___x_1471__overap_1530_; lean_object* v___x_1531_; 
v___x_1529_ = lean_obj_once(&l_panic___at___00Lean_MessageData_formatAux_spec__4___closed__0, &l_panic___at___00Lean_MessageData_formatAux_spec__4___closed__0_once, _init_l_panic___at___00Lean_MessageData_formatAux_spec__4___closed__0);
v___x_1471__overap_1530_ = lean_panic_fn_borrowed(v___x_1529_, v_msg_1527_);
v___x_1531_ = lean_apply_1(v___x_1471__overap_1530_, lean_box(0));
return v___x_1531_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_MessageData_formatAux_spec__4___boxed(lean_object* v_msg_1532_, lean_object* v___y_1533_){
_start:
{
lean_object* v_res_1534_; 
v_res_1534_ = l_panic___at___00Lean_MessageData_formatAux_spec__4(v_msg_1532_);
return v_res_1534_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_MessageData_formatAux_spec__2_spec__2(lean_object* v_x_1535_, lean_object* v_x_1536_, lean_object* v_x_1537_){
_start:
{
if (!lean_is_scalar(v_x_1537_))
{
lean_object* v_head_1538_; lean_object* v_tail_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1548_; 
v_head_1538_ = lean_ctor_get(v_x_1537_, 0);
v_tail_1539_ = lean_ctor_get(v_x_1537_, 1);
v_isSharedCheck_1548_ = !lean_is_exclusive(v_x_1537_);
if (v_isSharedCheck_1548_ == 0)
{
v___x_1541_ = v_x_1537_;
v_isShared_1542_ = v_isSharedCheck_1548_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_tail_1539_);
lean_inc(v_head_1538_);
lean_dec(v_x_1537_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1548_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1544_; 
lean_inc(v_x_1535_);
if (v_isShared_1542_ == 0)
{
lean_ctor_set_tag(v___x_1541_, 5);
lean_ctor_set(v___x_1541_, 1, v_x_1535_);
lean_ctor_set(v___x_1541_, 0, v_x_1536_);
v___x_1544_ = v___x_1541_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1547_; 
v_reuseFailAlloc_1547_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1547_, 0, v_x_1536_);
lean_ctor_set(v_reuseFailAlloc_1547_, 1, v_x_1535_);
v___x_1544_ = v_reuseFailAlloc_1547_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
lean_object* v___x_1545_; 
v___x_1545_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1544_);
lean_ctor_set(v___x_1545_, 1, v_head_1538_);
v_x_1536_ = v___x_1545_;
v_x_1537_ = v_tail_1539_;
goto _start;
}
}
}
else
{
lean_dec(v_x_1535_);
return v_x_1536_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_MessageData_formatAux_spec__2(lean_object* v_x_1549_, lean_object* v_x_1550_){
_start:
{
if (!lean_is_scalar(v_x_1549_))
{
lean_object* v_tail_1552_; 
v_tail_1552_ = lean_ctor_get(v_x_1549_, 1);
if (!lean_is_scalar(v_tail_1552_))
{
lean_object* v_head_1554_; lean_object* v___x_1555_; 
lean_inc_ref(v_tail_1552_);
v_head_1554_ = lean_ctor_get(v_x_1549_, 0);
lean_inc(v_head_1554_);
lean_dec_ref_known(v_x_1549_, 2);
v___x_1555_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_MessageData_formatAux_spec__2_spec__2(v_x_1550_, v_head_1554_, v_tail_1552_);
return v___x_1555_;
}
else
{
lean_object* v_head_1553_; 
lean_dec(v_x_1550_);
v_head_1553_ = lean_ctor_get(v_x_1549_, 0);
lean_inc(v_head_1553_);
lean_dec_ref_known(v_x_1549_, 2);
return v_head_1553_;
}
}
else
{
lean_object* v___x_1551_; 
lean_dec(v_x_1550_);
v___x_1551_ = lean_box(0);
return v___x_1551_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_formatAux(lean_object* v_x_1576_, lean_object* v_x_1577_, lean_object* v_x_1578_){
_start:
{
lean_object* v___y_1581_; lean_object* v___y_1582_; lean_object* v_children_1583_; 
switch(lean_ptr_tag(v_x_1578_))
{
case 0:
{
lean_object* v_a_1592_; 
lean_dec(v_x_1577_);
lean_dec_ref(v_x_1576_);
v_a_1592_ = lean_ctor_get(v_x_1578_, 0);
lean_inc(v_a_1592_);
lean_dec_ref_known(v_x_1578_, 1);
return v_a_1592_;
}
case 1:
{
lean_object* v_a_1593_; lean_object* v_fmt_1594_; 
lean_dec(v_x_1577_);
lean_dec_ref(v_x_1576_);
v_a_1593_ = lean_ctor_get(v_x_1578_, 0);
lean_inc_ref(v_a_1593_);
lean_dec_ref_known(v_x_1578_, 1);
v_fmt_1594_ = lean_ctor_get(v_a_1593_, 0);
lean_inc(v_fmt_1594_);
lean_dec_ref(v_a_1593_);
return v_fmt_1594_;
}
case 2:
{
if (!lean_is_scalar(v_x_1577_))
{
lean_object* v_a_1597_; lean_object* v_val_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; 
v_a_1597_ = lean_ctor_get(v_x_1578_, 0);
lean_inc(v_a_1597_);
lean_dec_ref_known(v_x_1578_, 1);
v_val_1598_ = lean_ctor_get(v_x_1577_, 0);
lean_inc(v_val_1598_);
lean_dec_ref_known(v_x_1577_, 1);
v___x_1599_ = l_Lean_MessageData_mkPPContext(v_x_1576_, v_val_1598_);
lean_dec(v_val_1598_);
lean_dec_ref(v_x_1576_);
v___x_1600_ = l_Lean_ppGoal(v___x_1599_, v_a_1597_);
return v___x_1600_;
}
else
{
lean_object* v_a_1595_; lean_object* v___x_1596_; 
lean_dec_ref(v_x_1576_);
v_a_1595_ = lean_ctor_get(v_x_1578_, 0);
lean_inc(v_a_1595_);
lean_dec_ref_known(v_x_1578_, 1);
v___x_1596_ = l_Lean_formatRawGoal(v_a_1595_);
return v___x_1596_;
}
}
case 4:
{
lean_object* v_a_1601_; lean_object* v_a_1602_; lean_object* v___x_1603_; 
lean_dec(v_x_1577_);
v_a_1601_ = lean_ctor_get(v_x_1578_, 0);
lean_inc_ref(v_a_1601_);
v_a_1602_ = lean_ctor_get(v_x_1578_, 1);
lean_inc_ref(v_a_1602_);
lean_dec_ref_known(v_x_1578_, 2);
v___x_1603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1603_, 0, v_a_1601_);
v_x_1577_ = v___x_1603_;
v_x_1578_ = v_a_1602_;
goto _start;
}
case 5:
{
lean_object* v_a_1605_; lean_object* v_a_1606_; 
lean_dec_ref(v_x_1576_);
v_a_1605_ = lean_ctor_get(v_x_1578_, 0);
lean_inc_ref(v_a_1605_);
v_a_1606_ = lean_ctor_get(v_x_1578_, 1);
lean_inc_ref(v_a_1606_);
lean_dec_ref_known(v_x_1578_, 2);
v_x_1576_ = v_a_1605_;
v_x_1578_ = v_a_1606_;
goto _start;
}
case 6:
{
lean_object* v_a_1608_; lean_object* v_a_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1618_; 
v_a_1608_ = lean_ctor_get(v_x_1578_, 0);
v_a_1609_ = lean_ctor_get(v_x_1578_, 1);
v_isSharedCheck_1618_ = !lean_is_exclusive(v_x_1578_);
if (v_isSharedCheck_1618_ == 0)
{
v___x_1611_ = v_x_1578_;
v_isShared_1612_ = v_isSharedCheck_1618_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_a_1609_);
lean_inc(v_a_1608_);
lean_dec(v_x_1578_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1618_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1616_; 
v___x_1613_ = l_Lean_MessageData_formatAux(v_x_1576_, v_x_1577_, v_a_1609_);
v___x_1614_ = lean_nat_to_int(v_a_1608_);
if (v_isShared_1612_ == 0)
{
lean_ctor_set_tag(v___x_1611_, 4);
lean_ctor_set(v___x_1611_, 1, v___x_1613_);
lean_ctor_set(v___x_1611_, 0, v___x_1614_);
v___x_1616_ = v___x_1611_;
goto v_reusejp_1615_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___x_1614_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v___x_1613_);
v___x_1616_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1615_;
}
v_reusejp_1615_:
{
return v___x_1616_;
}
}
}
case 7:
{
lean_object* v_a_1619_; lean_object* v___x_1620_; uint8_t v___x_1621_; lean_object* v___x_1622_; 
v_a_1619_ = lean_ctor_get(v_x_1578_, 0);
lean_inc_ref(v_a_1619_);
lean_dec_ref_known(v_x_1578_, 1);
v___x_1620_ = l_Lean_MessageData_formatAux(v_x_1576_, v_x_1577_, v_a_1619_);
v___x_1621_ = 0;
v___x_1622_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1622_, 0, v___x_1620_);
lean_ctor_set_uint8(v___x_1622_, sizeof(void*)*1, v___x_1621_);
return v___x_1622_;
}
case 8:
{
lean_object* v_a_1623_; lean_object* v_a_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1633_; 
v_a_1623_ = lean_ctor_get(v_x_1578_, 0);
v_a_1624_ = lean_ctor_get(v_x_1578_, 1);
v_isSharedCheck_1633_ = !lean_is_exclusive(v_x_1578_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1626_ = v_x_1578_;
v_isShared_1627_ = v_isSharedCheck_1633_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_a_1624_);
lean_inc(v_a_1623_);
lean_dec(v_x_1578_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1633_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1631_; 
lean_inc(v_x_1577_);
lean_inc_ref(v_x_1576_);
v___x_1628_ = l_Lean_MessageData_formatAux(v_x_1576_, v_x_1577_, v_a_1623_);
v___x_1629_ = l_Lean_MessageData_formatAux(v_x_1576_, v_x_1577_, v_a_1624_);
if (v_isShared_1627_ == 0)
{
lean_ctor_set_tag(v___x_1626_, 5);
lean_ctor_set(v___x_1626_, 1, v___x_1629_);
lean_ctor_set(v___x_1626_, 0, v___x_1628_);
v___x_1631_ = v___x_1626_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v___x_1628_);
lean_ctor_set(v_reuseFailAlloc_1632_, 1, v___x_1629_);
v___x_1631_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
return v___x_1631_;
}
}
}
case 10:
{
lean_object* v_data_1634_; lean_object* v_msg_1635_; lean_object* v_children_1636_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v_cls_1661_; lean_object* v_result_x3f_1662_; double v_startTime_1663_; double v_stopTime_1664_; lean_object* v_msg_1666_; uint8_t v___x_1681_; 
v_data_1634_ = lean_ctor_get(v_x_1578_, 0);
lean_inc_ref(v_data_1634_);
v_msg_1635_ = lean_ctor_get(v_x_1578_, 1);
lean_inc_ref(v_msg_1635_);
v_children_1636_ = lean_ctor_get(v_x_1578_, 2);
lean_inc_ref(v_children_1636_);
lean_dec_ref_known(v_x_1578_, 3);
v_cls_1661_ = lean_ctor_get(v_data_1634_, 0);
lean_inc(v_cls_1661_);
v_result_x3f_1662_ = lean_ctor_get(v_data_1634_, 1);
lean_inc(v_result_x3f_1662_);
v_startTime_1663_ = lean_ctor_get_float(v_data_1634_, sizeof(void*)*3);
v_stopTime_1664_ = lean_ctor_get_float(v_data_1634_, sizeof(void*)*3 + 8);
lean_dec_ref(v_data_1634_);
v___x_1681_ = l_Lean_Name_isAnonymous(v_cls_1661_);
if (v___x_1681_ == 0)
{
lean_object* v___x_1682_; uint8_t v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v_msg_1688_; double v___x_1689_; uint8_t v___x_1690_; 
v___x_1682_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__6));
v___x_1683_ = 1;
v___x_1684_ = l_Lean_Name_toString(v_cls_1661_, v___x_1683_);
v___x_1685_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1684_);
v___x_1686_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1686_, 0, v___x_1682_);
lean_ctor_set(v___x_1686_, 1, v___x_1685_);
v___x_1687_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__8));
v_msg_1688_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_msg_1688_, 0, v___x_1686_);
lean_ctor_set(v_msg_1688_, 1, v___x_1687_);
v___x_1689_ = lean_float_of_bits(0ULL);
v___x_1690_ = lean_float_beq(v_startTime_1663_, v___x_1689_);
if (v___x_1690_ == 0)
{
lean_object* v___x_1691_; lean_object* v___x_1692_; double v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v_msg_1697_; 
v___x_1691_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__10));
v___x_1692_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1692_, 0, v_msg_1688_);
lean_ctor_set(v___x_1692_, 1, v___x_1691_);
v___x_1693_ = lean_float_sub(v_stopTime_1664_, v_startTime_1663_);
v___x_1694_ = lean_float_to_string(v___x_1693_);
v___x_1695_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1695_, 0, v___x_1694_);
v___x_1696_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1696_, 0, v___x_1692_);
lean_ctor_set(v___x_1696_, 1, v___x_1695_);
v_msg_1697_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_msg_1697_, 0, v___x_1696_);
lean_ctor_set(v_msg_1697_, 1, v___x_1687_);
v_msg_1666_ = v_msg_1697_;
goto v___jp_1665_;
}
else
{
v_msg_1666_ = v_msg_1688_;
goto v___jp_1665_;
}
}
else
{
size_t v_sz_1698_; size_t v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; 
lean_dec(v_result_x3f_1662_);
lean_dec(v_cls_1661_);
lean_dec_ref(v_msg_1635_);
v_sz_1698_ = lean_array_size(v_children_1636_);
v___x_1699_ = ((size_t)0ULL);
v___x_1700_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageData_formatAux_spec__1(v_x_1576_, v_x_1577_, v_sz_1698_, v___x_1699_, v_children_1636_);
v___x_1701_ = lean_array_to_list(v___x_1700_);
v___x_1702_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__1));
v___x_1703_ = l_Std_Format_joinSep___at___00Lean_MessageData_formatAux_spec__2(v___x_1701_, v___x_1702_);
return v___x_1703_;
}
v___jp_1637_:
{
lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; 
v___x_1640_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__2));
v___x_1641_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1641_, 0, v___y_1638_);
lean_ctor_set(v___x_1641_, 1, v___x_1640_);
v___x_1642_ = lean_obj_once(&l_Lean_instReprTraceResult_repr___closed__6, &l_Lean_instReprTraceResult_repr___closed__6_once, _init_l_Lean_instReprTraceResult_repr___closed__6);
v___x_1643_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1643_, 0, v___x_1642_);
lean_ctor_set(v___x_1643_, 1, v___y_1639_);
v___x_1644_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1644_, 0, v___x_1641_);
lean_ctor_set(v___x_1644_, 1, v___x_1643_);
if (!lean_is_scalar(v_x_1577_))
{
lean_object* v_val_1645_; lean_object* v_opts_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; uint8_t v___x_1650_; 
v_val_1645_ = lean_ctor_get(v_x_1577_, 0);
v_opts_1646_ = lean_ctor_get(v_val_1645_, 3);
v___x_1647_ = l_Lean_MessageData_maxTraceChildren;
v___x_1648_ = l_Lean_Option_get___at___00Lean_MessageData_formatAux_spec__3(v_opts_1646_, v___x_1647_);
v___x_1649_ = lean_unsigned_to_nat(0u);
v___x_1650_ = lean_nat_dec_lt(v___x_1649_, v___x_1648_);
if (v___x_1650_ == 0)
{
lean_dec(v___x_1648_);
v___y_1581_ = v___x_1642_;
v___y_1582_ = v___x_1644_;
v_children_1583_ = v_children_1636_;
goto v___jp_1580_;
}
else
{
lean_object* v___x_1651_; uint8_t v___x_1652_; 
v___x_1651_ = lean_array_get_size(v_children_1636_);
v___x_1652_ = lean_nat_dec_lt(v___x_1648_, v___x_1651_);
if (v___x_1652_ == 0)
{
lean_dec(v___x_1648_);
v___y_1581_ = v___x_1642_;
v___y_1582_ = v___x_1644_;
v_children_1583_ = v_children_1636_;
goto v___jp_1580_;
}
else
{
lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; 
lean_inc(v___x_1648_);
v___x_1653_ = l_Array_extract___redArg(v_children_1636_, v___x_1649_, v___x_1648_);
lean_dec_ref(v_children_1636_);
v___x_1654_ = lean_nat_sub(v___x_1651_, v___x_1648_);
lean_dec(v___x_1648_);
v___x_1655_ = l_Nat_reprFast(v___x_1654_);
lean_dec(v___x_1654_);
v___x_1656_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1656_, 0, v___x_1655_);
v___x_1657_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__4));
v___x_1658_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1656_);
lean_ctor_set(v___x_1658_, 1, v___x_1657_);
v___x_1659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1659_, 0, v___x_1658_);
v___x_1660_ = lean_array_push(v___x_1653_, v___x_1659_);
v___y_1581_ = v___x_1642_;
v___y_1582_ = v___x_1644_;
v_children_1583_ = v___x_1660_;
goto v___jp_1580_;
}
}
}
else
{
v___y_1581_ = v___x_1642_;
v___y_1582_ = v___x_1644_;
v_children_1583_ = v_children_1636_;
goto v___jp_1580_;
}
}
v___jp_1665_:
{
lean_object* v___x_1667_; 
lean_inc(v_x_1577_);
lean_inc_ref(v_x_1576_);
v___x_1667_ = l_Lean_MessageData_formatAux(v_x_1576_, v_x_1577_, v_msg_1635_);
if (!lean_is_scalar(v_result_x3f_1662_))
{
lean_object* v_val_1668_; lean_object* v___x_1670_; uint8_t v_isShared_1671_; uint8_t v_isSharedCheck_1680_; 
v_val_1668_ = lean_ctor_get(v_result_x3f_1662_, 0);
v_isSharedCheck_1680_ = !lean_is_exclusive(v_result_x3f_1662_);
if (v_isSharedCheck_1680_ == 0)
{
v___x_1670_ = v_result_x3f_1662_;
v_isShared_1671_ = v_isSharedCheck_1680_;
goto v_resetjp_1669_;
}
else
{
lean_inc(v_val_1668_);
lean_dec(v_result_x3f_1662_);
v___x_1670_ = lean_box(0);
v_isShared_1671_ = v_isSharedCheck_1680_;
goto v_resetjp_1669_;
}
v_resetjp_1669_:
{
uint8_t v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1675_; 
v___x_1672_ = lean_unbox(v_val_1668_);
lean_dec(v_val_1668_);
v___x_1673_ = l_Lean_TraceResult_toEmoji(v___x_1672_);
if (v_isShared_1671_ == 0)
{
lean_ctor_set_tag(v___x_1670_, 3);
lean_ctor_set(v___x_1670_, 0, v___x_1673_);
v___x_1675_ = v___x_1670_;
goto v_reusejp_1674_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v___x_1673_);
v___x_1675_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1674_;
}
v_reusejp_1674_:
{
lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; 
v___x_1676_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__2));
v___x_1677_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1675_);
lean_ctor_set(v___x_1677_, 1, v___x_1676_);
v___x_1678_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1678_, 0, v___x_1677_);
lean_ctor_set(v___x_1678_, 1, v___x_1667_);
v___y_1638_ = v_msg_1666_;
v___y_1639_ = v___x_1678_;
goto v___jp_1637_;
}
}
}
else
{
v___y_1638_ = v_msg_1666_;
v___y_1639_ = v___x_1667_;
goto v___jp_1637_;
}
}
}
case 11:
{
lean_object* v_f_1704_; lean_object* v___x_1705_; lean_object* v___y_1707_; 
v_f_1704_ = lean_ctor_get(v_x_1578_, 0);
lean_inc_ref(v_f_1704_);
lean_dec_ref_known(v_x_1578_, 2);
v___x_1705_ = ((lean_object*)(l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
if (!lean_is_scalar(v_x_1577_))
{
lean_object* v_val_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; 
v_val_1724_ = lean_ctor_get(v_x_1577_, 0);
v___x_1725_ = l_Lean_MessageData_mkPPContext(v_x_1576_, v_val_1724_);
v___x_1726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1725_);
v___y_1707_ = v___x_1726_;
goto v___jp_1706_;
}
else
{
lean_object* v___x_1723_; 
v___x_1723_ = lean_box(0);
v___y_1707_ = v___x_1723_;
goto v___jp_1706_;
}
v___jp_1706_:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1708_ = lean_apply_2(v_f_1704_, v___y_1707_, lean_box(0));
v___x_1709_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v___x_1708_, v___x_1705_);
if (lean_obj_tag(v___x_1709_) == 1)
{
lean_object* v_val_1710_; 
lean_dec(v___x_1708_);
v_val_1710_ = lean_ctor_get(v___x_1709_, 0);
lean_inc(v_val_1710_);
lean_dec_ref_known(v___x_1709_, 1);
v_x_1578_ = v_val_1710_;
goto _start;
}
else
{
lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; uint8_t v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
lean_dec(v___x_1709_);
lean_dec(v_x_1577_);
lean_dec_ref(v_x_1576_);
v___x_1712_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__11));
v___x_1713_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__12));
v___x_1714_ = lean_unsigned_to_nat(412u);
v___x_1715_ = lean_unsigned_to_nat(8u);
v___x_1716_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__13));
v___x_1717_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v___x_1708_);
lean_dec(v___x_1708_);
v___x_1718_ = 1;
v___x_1719_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1717_, v___x_1718_);
v___x_1720_ = lean_string_append(v___x_1716_, v___x_1719_);
lean_dec_ref(v___x_1719_);
v___x_1721_ = l_mkPanicMessageWithDecl(v___x_1712_, v___x_1713_, v___x_1714_, v___x_1715_, v___x_1720_);
lean_dec_ref(v___x_1720_);
v___x_1722_ = l_panic___at___00Lean_MessageData_formatAux_spec__4(v___x_1721_);
return v___x_1722_;
}
}
}
default: 
{
lean_object* v_a_1727_; 
v_a_1727_ = lean_ctor_get(v_x_1578_, 1);
lean_inc_ref(v_a_1727_);
lean_dec_ref(v_x_1578_);
v_x_1578_ = v_a_1727_;
goto _start;
}
}
v___jp_1580_:
{
size_t v_sz_1584_; size_t v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; 
v_sz_1584_ = lean_array_size(v_children_1583_);
v___x_1585_ = ((size_t)0ULL);
v___x_1586_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageData_formatAux_spec__1(v_x_1576_, v_x_1577_, v_sz_1584_, v___x_1585_, v_children_1583_);
v___x_1587_ = lean_array_to_list(v___x_1586_);
v___x_1588_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1588_, 0, v___y_1582_);
lean_ctor_set(v___x_1588_, 1, v___x_1587_);
v___x_1589_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__1));
v___x_1590_ = l_Std_Format_joinSep___at___00Lean_MessageData_formatAux_spec__2(v___x_1588_, v___x_1589_);
lean_inc(v___y_1581_);
v___x_1591_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1591_, 0, v___y_1581_);
lean_ctor_set(v___x_1591_, 1, v___x_1590_);
return v___x_1591_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageData_formatAux_spec__1(lean_object* v_x_1729_, lean_object* v_x_1730_, size_t v_sz_1731_, size_t v_i_1732_, lean_object* v_bs_1733_){
_start:
{
uint8_t v___x_1735_; 
v___x_1735_ = lean_usize_dec_lt(v_i_1732_, v_sz_1731_);
if (v___x_1735_ == 0)
{
lean_dec(v_x_1730_);
lean_dec_ref(v_x_1729_);
return v_bs_1733_;
}
else
{
lean_object* v_v_1736_; lean_object* v___x_1737_; lean_object* v_bs_x27_1738_; lean_object* v___x_1739_; size_t v___x_1740_; size_t v___x_1741_; lean_object* v___x_1742_; 
v_v_1736_ = lean_array_uget(v_bs_1733_, v_i_1732_);
v___x_1737_ = lean_unsigned_to_nat(0u);
v_bs_x27_1738_ = lean_array_uset(v_bs_1733_, v_i_1732_, v___x_1737_);
lean_inc(v_x_1730_);
lean_inc_ref(v_x_1729_);
v___x_1739_ = l_Lean_MessageData_formatAux(v_x_1729_, v_x_1730_, v_v_1736_);
v___x_1740_ = ((size_t)1ULL);
v___x_1741_ = lean_usize_add(v_i_1732_, v___x_1740_);
v___x_1742_ = lean_array_uset(v_bs_x27_1738_, v_i_1732_, v___x_1739_);
v_i_1732_ = v___x_1741_;
v_bs_1733_ = v___x_1742_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageData_formatAux_spec__1___boxed(lean_object* v_x_1744_, lean_object* v_x_1745_, lean_object* v_sz_1746_, lean_object* v_i_1747_, lean_object* v_bs_1748_, lean_object* v___y_1749_){
_start:
{
size_t v_sz_boxed_1750_; size_t v_i_boxed_1751_; lean_object* v_res_1752_; 
v_sz_boxed_1750_ = lean_unbox_usize(v_sz_1746_);
lean_dec(v_sz_1746_);
v_i_boxed_1751_ = lean_unbox_usize(v_i_1747_);
lean_dec(v_i_1747_);
v_res_1752_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageData_formatAux_spec__1(v_x_1744_, v_x_1745_, v_sz_boxed_1750_, v_i_boxed_1751_, v_bs_1748_);
return v_res_1752_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_formatAux___boxed(lean_object* v_x_1753_, lean_object* v_x_1754_, lean_object* v_x_1755_, lean_object* v_a_1756_){
_start:
{
lean_object* v_res_1757_; 
v_res_1757_ = l_Lean_MessageData_formatAux(v_x_1753_, v_x_1754_, v_x_1755_);
return v_res_1757_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_format(lean_object* v_msgData_1761_, lean_object* v_ctx_x3f_1762_){
_start:
{
lean_object* v___x_1764_; lean_object* v___x_1765_; 
v___x_1764_ = ((lean_object*)(l_Lean_MessageData_format___closed__0));
v___x_1765_ = l_Lean_MessageData_formatAux(v___x_1764_, v_ctx_x3f_1762_, v_msgData_1761_);
return v___x_1765_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_format___boxed(lean_object* v_msgData_1766_, lean_object* v_ctx_x3f_1767_, lean_object* v_a_1768_){
_start:
{
lean_object* v_res_1769_; 
v_res_1769_ = l_Lean_MessageData_format(v_msgData_1766_, v_ctx_x3f_1767_);
return v_res_1769_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_toString(lean_object* v_msgData_1770_){
_start:
{
lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; 
v___x_1772_ = lean_box(0);
v___x_1773_ = l_Lean_MessageData_format(v_msgData_1770_, v___x_1772_);
v___x_1774_ = l_Std_Format_defWidth;
v___x_1775_ = lean_unsigned_to_nat(0u);
v___x_1776_ = l_Std_Format_pretty(v___x_1773_, v___x_1774_, v___x_1775_, v___x_1775_);
return v___x_1776_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_toString___boxed(lean_object* v_msgData_1777_, lean_object* v_a_1778_){
_start:
{
lean_object* v_res_1779_; 
v_res_1779_ = l_Lean_MessageData_toString(v_msgData_1777_);
return v_res_1779_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instAppend___lam__0(lean_object* v_a_1780_, lean_object* v_a_1781_){
_start:
{
lean_object* v___x_1782_; 
v___x_1782_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1782_, 0, v_a_1780_);
lean_ctor_set(v___x_1782_, 1, v_a_1781_);
return v___x_1782_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeString___lam__0(lean_object* v_a_1785_){
_start:
{
lean_object* v___x_1786_; 
v___x_1786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1786_, 0, v_a_1785_);
return v___x_1786_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeString___lam__1(lean_object* v_s_1787_){
_start:
{
lean_object* v___x_1788_; 
v___x_1788_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1788_, 0, v_s_1787_);
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeMVarId___lam__0(lean_object* v_a_1804_){
_start:
{
lean_object* v___x_1805_; 
v___x_1805_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1805_, 0, v_a_1804_);
return v___x_1805_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeOptionExpr___lam__0(lean_object* v_o_1813_){
_start:
{
if (!lean_is_scalar(v_o_1813_))
{
lean_object* v_val_1815_; lean_object* v___x_1816_; 
v_val_1815_ = lean_ctor_get(v_o_1813_, 0);
lean_inc(v_val_1815_);
lean_dec_ref_known(v_o_1813_, 1);
v___x_1816_ = l_Lean_MessageData_ofExpr(v_val_1815_);
return v___x_1816_;
}
else
{
lean_object* v___x_1814_; 
v___x_1814_ = ((lean_object*)(l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__2));
return v___x_1814_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_arrayExpr_toMessageData(lean_object* v_es_1826_, lean_object* v_i_1827_, lean_object* v_acc_1828_){
_start:
{
lean_object* v___y_1830_; lean_object* v___x_1834_; uint8_t v___x_1835_; 
v___x_1834_ = lean_array_get_size(v_es_1826_);
v___x_1835_ = lean_nat_dec_lt(v_i_1827_, v___x_1834_);
if (v___x_1835_ == 0)
{
lean_object* v___x_1836_; lean_object* v___x_1837_; 
lean_dec(v_i_1827_);
v___x_1836_ = ((lean_object*)(l_Lean_MessageData_arrayExpr_toMessageData___closed__0));
v___x_1837_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1837_, 0, v_acc_1828_);
lean_ctor_set(v___x_1837_, 1, v___x_1836_);
return v___x_1837_;
}
else
{
lean_object* v_e_1838_; lean_object* v___x_1839_; uint8_t v___x_1840_; 
v_e_1838_ = lean_array_fget_borrowed(v_es_1826_, v_i_1827_);
v___x_1839_ = lean_unsigned_to_nat(0u);
v___x_1840_ = lean_nat_dec_eq(v_i_1827_, v___x_1839_);
if (v___x_1840_ == 0)
{
lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; 
v___x_1841_ = ((lean_object*)(l_Lean_MessageData_arrayExpr_toMessageData___closed__3));
v___x_1842_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1842_, 0, v_acc_1828_);
lean_ctor_set(v___x_1842_, 1, v___x_1841_);
lean_inc(v_e_1838_);
v___x_1843_ = l_Lean_MessageData_ofExpr(v_e_1838_);
v___x_1844_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1842_);
lean_ctor_set(v___x_1844_, 1, v___x_1843_);
v___y_1830_ = v___x_1844_;
goto v___jp_1829_;
}
else
{
lean_object* v___x_1845_; lean_object* v___x_1846_; 
lean_inc(v_e_1838_);
v___x_1845_ = l_Lean_MessageData_ofExpr(v_e_1838_);
v___x_1846_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1846_, 0, v_acc_1828_);
lean_ctor_set(v___x_1846_, 1, v___x_1845_);
v___y_1830_ = v___x_1846_;
goto v___jp_1829_;
}
}
v___jp_1829_:
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1831_ = lean_unsigned_to_nat(1u);
v___x_1832_ = lean_nat_add(v_i_1827_, v___x_1831_);
lean_dec(v_i_1827_);
v_i_1827_ = v___x_1832_;
v_acc_1828_ = v___y_1830_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_arrayExpr_toMessageData___boxed(lean_object* v_es_1847_, lean_object* v_i_1848_, lean_object* v_acc_1849_){
_start:
{
lean_object* v_res_1850_; 
v_res_1850_ = l_Lean_MessageData_arrayExpr_toMessageData(v_es_1847_, v_i_1848_, v_acc_1849_);
lean_dec_ref(v_es_1847_);
return v_res_1850_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeArrayExpr___lam__0(lean_object* v_es_1856_){
_start:
{
lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; 
v___x_1857_ = lean_unsigned_to_nat(0u);
v___x_1858_ = ((lean_object*)(l_Lean_MessageData_instCoeArrayExpr___lam__0___closed__2));
v___x_1859_ = l_Lean_MessageData_arrayExpr_toMessageData(v_es_1856_, v___x_1857_, v___x_1858_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeArrayExpr___lam__0___boxed(lean_object* v_es_1860_){
_start:
{
lean_object* v_res_1861_; 
v_res_1861_ = l_Lean_MessageData_instCoeArrayExpr___lam__0(v_es_1860_);
lean_dec_ref(v_es_1860_);
return v_res_1861_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_bracket(lean_object* v_l_1864_, lean_object* v_f_1865_, lean_object* v_r_1866_){
_start:
{
lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; 
v___x_1867_ = lean_string_length(v_l_1864_);
v___x_1868_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1868_, 0, v_l_1864_);
v___x_1869_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1869_, 0, v___x_1868_);
v___x_1870_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1870_, 0, v___x_1869_);
lean_ctor_set(v___x_1870_, 1, v_f_1865_);
v___x_1871_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1871_, 0, v_r_1866_);
v___x_1872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1872_, 0, v___x_1871_);
v___x_1873_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1870_);
lean_ctor_set(v___x_1873_, 1, v___x_1872_);
v___x_1874_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1867_);
lean_ctor_set(v___x_1874_, 1, v___x_1873_);
v___x_1875_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1874_);
return v___x_1875_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_paren(lean_object* v_f_1876_){
_start:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; 
v___x_1877_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__3));
v___x_1878_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__4));
v___x_1879_ = l_Lean_MessageData_bracket(v___x_1877_, v_f_1876_, v___x_1878_);
return v___x_1879_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_sbracket(lean_object* v_f_1880_){
_start:
{
lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; 
v___x_1881_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__5));
v___x_1882_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__7));
v___x_1883_ = l_Lean_MessageData_bracket(v___x_1881_, v_f_1880_, v___x_1882_);
return v___x_1883_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_joinSep(lean_object* v_x_1884_, lean_object* v_x_1885_){
_start:
{
if (!lean_is_scalar(v_x_1884_))
{
lean_object* v_tail_1887_; 
v_tail_1887_ = lean_ctor_get(v_x_1884_, 1);
if (lean_obj_tag(v_tail_1887_) == 0)
{
lean_object* v_head_1888_; 
lean_dec_ref(v_x_1885_);
v_head_1888_ = lean_ctor_get(v_x_1884_, 0);
lean_inc(v_head_1888_);
lean_dec_ref_known(v_x_1884_, 2);
return v_head_1888_;
}
else
{
lean_object* v_head_1889_; lean_object* v___x_1891_; uint8_t v_isShared_1892_; uint8_t v_isSharedCheck_1898_; 
lean_inc(v_tail_1887_);
v_head_1889_ = lean_ctor_get(v_x_1884_, 0);
v_isSharedCheck_1898_ = !lean_is_exclusive(v_x_1884_);
if (v_isSharedCheck_1898_ == 0)
{
lean_object* v_unused_1899_; 
v_unused_1899_ = lean_ctor_get(v_x_1884_, 1);
lean_dec(v_unused_1899_);
v___x_1891_ = v_x_1884_;
v_isShared_1892_ = v_isSharedCheck_1898_;
goto v_resetjp_1890_;
}
else
{
lean_inc(v_head_1889_);
lean_dec(v_x_1884_);
v___x_1891_ = lean_box(0);
v_isShared_1892_ = v_isSharedCheck_1898_;
goto v_resetjp_1890_;
}
v_resetjp_1890_:
{
lean_object* v___x_1894_; 
lean_inc_ref(v_x_1885_);
if (v_isShared_1892_ == 0)
{
lean_ctor_set_tag(v___x_1891_, 8);
lean_ctor_set(v___x_1891_, 1, v_x_1885_);
v___x_1894_ = v___x_1891_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1897_; 
v_reuseFailAlloc_1897_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1897_, 0, v_head_1889_);
lean_ctor_set(v_reuseFailAlloc_1897_, 1, v_x_1885_);
v___x_1894_ = v_reuseFailAlloc_1897_;
goto v_reusejp_1893_;
}
v_reusejp_1893_:
{
lean_object* v___x_1895_; lean_object* v___x_1896_; 
v___x_1895_ = l_Lean_MessageData_joinSep(v_tail_1887_, v_x_1885_);
v___x_1896_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1896_, 0, v___x_1894_);
lean_ctor_set(v___x_1896_, 1, v___x_1895_);
return v___x_1896_;
}
}
}
}
else
{
lean_object* v___x_1886_; 
lean_dec_ref(v_x_1885_);
v___x_1886_ = ((lean_object*)(l_Lean_instInhabitedMessageData_default___closed__0));
return v___x_1886_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofList(lean_object* v_x_1915_){
_start:
{
if (lean_obj_tag(v_x_1915_) == 0)
{
lean_object* v___x_1916_; 
v___x_1916_ = ((lean_object*)(l_Lean_MessageData_ofList___closed__2));
return v___x_1916_;
}
else
{
lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
v___x_1917_ = ((lean_object*)(l_Lean_MessageData_ofList___closed__7));
v___x_1918_ = l_Lean_MessageData_joinSep(v_x_1915_, v___x_1917_);
v___x_1919_ = l_Lean_MessageData_sbracket(v___x_1918_);
return v___x_1919_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_ofArray(lean_object* v_msgs_1920_){
_start:
{
lean_object* v___x_1921_; lean_object* v___x_1922_; 
v___x_1921_ = lean_array_to_list(v_msgs_1920_);
v___x_1922_ = l_Lean_MessageData_ofList(v___x_1921_);
return v___x_1922_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_orList(lean_object* v_xs_1938_){
_start:
{
if (!lean_is_scalar(v_xs_1938_))
{
lean_object* v_tail_1940_; 
v_tail_1940_ = lean_ctor_get(v_xs_1938_, 1);
lean_inc(v_tail_1940_);
if (!lean_is_scalar(v_tail_1940_))
{
lean_object* v_tail_1942_; 
v_tail_1942_ = lean_ctor_get(v_tail_1940_, 1);
if (lean_obj_tag(v_tail_1942_) == 0)
{
lean_object* v_head_1943_; lean_object* v___x_1945_; uint8_t v_isShared_1946_; uint8_t v_isSharedCheck_1960_; 
v_head_1943_ = lean_ctor_get(v_xs_1938_, 0);
v_isSharedCheck_1960_ = !lean_is_exclusive(v_xs_1938_);
if (v_isSharedCheck_1960_ == 0)
{
lean_object* v_unused_1961_; 
v_unused_1961_ = lean_ctor_get(v_xs_1938_, 1);
lean_dec(v_unused_1961_);
v___x_1945_ = v_xs_1938_;
v_isShared_1946_ = v_isSharedCheck_1960_;
goto v_resetjp_1944_;
}
else
{
lean_inc(v_head_1943_);
lean_dec(v_xs_1938_);
v___x_1945_ = lean_box(0);
v_isShared_1946_ = v_isSharedCheck_1960_;
goto v_resetjp_1944_;
}
v_resetjp_1944_:
{
lean_object* v_head_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1958_; 
v_head_1947_ = lean_ctor_get(v_tail_1940_, 0);
v_isSharedCheck_1958_ = !lean_is_exclusive(v_tail_1940_);
if (v_isSharedCheck_1958_ == 0)
{
lean_object* v_unused_1959_; 
v_unused_1959_ = lean_ctor_get(v_tail_1940_, 1);
lean_dec(v_unused_1959_);
v___x_1949_ = v_tail_1940_;
v_isShared_1950_ = v_isSharedCheck_1958_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_head_1947_);
lean_dec(v_tail_1940_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1958_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1951_; lean_object* v___x_1953_; 
v___x_1951_ = ((lean_object*)(l_Lean_MessageData_orList___closed__5));
if (v_isShared_1950_ == 0)
{
lean_ctor_set_tag(v___x_1949_, 8);
lean_ctor_set(v___x_1949_, 1, v___x_1951_);
lean_ctor_set(v___x_1949_, 0, v_head_1943_);
v___x_1953_ = v___x_1949_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v_head_1943_);
lean_ctor_set(v_reuseFailAlloc_1957_, 1, v___x_1951_);
v___x_1953_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
lean_object* v___x_1955_; 
if (v_isShared_1946_ == 0)
{
lean_ctor_set_tag(v___x_1945_, 8);
lean_ctor_set(v___x_1945_, 1, v_head_1947_);
lean_ctor_set(v___x_1945_, 0, v___x_1953_);
v___x_1955_ = v___x_1945_;
goto v_reusejp_1954_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v___x_1953_);
lean_ctor_set(v_reuseFailAlloc_1956_, 1, v_head_1947_);
v___x_1955_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1954_;
}
v_reusejp_1954_:
{
return v___x_1955_;
}
}
}
}
}
else
{
lean_object* v___x_1963_; uint8_t v_isShared_1964_; uint8_t v_isSharedCheck_1985_; 
v_isSharedCheck_1985_ = !lean_is_exclusive(v_tail_1940_);
if (v_isSharedCheck_1985_ == 0)
{
lean_object* v_unused_1986_; lean_object* v_unused_1987_; 
v_unused_1986_ = lean_ctor_get(v_tail_1940_, 1);
lean_dec(v_unused_1986_);
v_unused_1987_ = lean_ctor_get(v_tail_1940_, 0);
lean_dec(v_unused_1987_);
v___x_1963_ = v_tail_1940_;
v_isShared_1964_ = v_isSharedCheck_1985_;
goto v_resetjp_1962_;
}
else
{
lean_dec(v_tail_1940_);
v___x_1963_ = lean_box(0);
v_isShared_1964_ = v_isSharedCheck_1985_;
goto v_resetjp_1962_;
}
v_resetjp_1962_:
{
lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1973_; 
v___x_1965_ = ((lean_object*)(l_Lean_instInhabitedMessageData_default));
lean_inc_ref(v_xs_1938_);
v___x_1966_ = lean_array_mk(v_xs_1938_);
v___x_1967_ = lean_array_pop(v___x_1966_);
v___x_1968_ = lean_array_to_list(v___x_1967_);
v___x_1969_ = ((lean_object*)(l_Lean_MessageData_arrayExpr_toMessageData___closed__3));
v___x_1970_ = l_Lean_MessageData_joinSep(v___x_1968_, v___x_1969_);
v___x_1971_ = ((lean_object*)(l_Lean_MessageData_orList___closed__8));
if (v_isShared_1964_ == 0)
{
lean_ctor_set_tag(v___x_1963_, 8);
lean_ctor_set(v___x_1963_, 1, v___x_1971_);
lean_ctor_set(v___x_1963_, 0, v___x_1970_);
v___x_1973_ = v___x_1963_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v___x_1970_);
lean_ctor_set(v_reuseFailAlloc_1984_, 1, v___x_1971_);
v___x_1973_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
lean_object* v___x_1974_; lean_object* v___x_1976_; uint8_t v_isShared_1977_; uint8_t v_isSharedCheck_1981_; 
v___x_1974_ = l_List_getLast_x21___redArg(v___x_1965_, v_xs_1938_);
v_isSharedCheck_1981_ = !lean_is_exclusive(v_xs_1938_);
if (v_isSharedCheck_1981_ == 0)
{
lean_object* v_unused_1982_; lean_object* v_unused_1983_; 
v_unused_1982_ = lean_ctor_get(v_xs_1938_, 1);
lean_dec(v_unused_1982_);
v_unused_1983_ = lean_ctor_get(v_xs_1938_, 0);
lean_dec(v_unused_1983_);
v___x_1976_ = v_xs_1938_;
v_isShared_1977_ = v_isSharedCheck_1981_;
goto v_resetjp_1975_;
}
else
{
lean_dec(v_xs_1938_);
v___x_1976_ = lean_box(0);
v_isShared_1977_ = v_isSharedCheck_1981_;
goto v_resetjp_1975_;
}
v_resetjp_1975_:
{
lean_object* v___x_1979_; 
if (v_isShared_1977_ == 0)
{
lean_ctor_set_tag(v___x_1976_, 8);
lean_ctor_set(v___x_1976_, 1, v___x_1974_);
lean_ctor_set(v___x_1976_, 0, v___x_1973_);
v___x_1979_ = v___x_1976_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v___x_1973_);
lean_ctor_set(v_reuseFailAlloc_1980_, 1, v___x_1974_);
v___x_1979_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
return v___x_1979_;
}
}
}
}
}
}
else
{
lean_object* v_head_1941_; 
v_head_1941_ = lean_ctor_get(v_xs_1938_, 0);
lean_inc(v_head_1941_);
lean_dec_ref_known(v_xs_1938_, 2);
return v_head_1941_;
}
}
else
{
lean_object* v___x_1939_; 
v___x_1939_ = ((lean_object*)(l_Lean_MessageData_orList___closed__2));
return v___x_1939_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_andList(lean_object* v_xs_1998_){
_start:
{
if (!lean_is_scalar(v_xs_1998_))
{
lean_object* v_tail_2000_; 
v_tail_2000_ = lean_ctor_get(v_xs_1998_, 1);
lean_inc(v_tail_2000_);
if (!lean_is_scalar(v_tail_2000_))
{
lean_object* v_tail_2002_; 
v_tail_2002_ = lean_ctor_get(v_tail_2000_, 1);
if (lean_obj_tag(v_tail_2002_) == 0)
{
lean_object* v_head_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2020_; 
v_head_2003_ = lean_ctor_get(v_xs_1998_, 0);
v_isSharedCheck_2020_ = !lean_is_exclusive(v_xs_1998_);
if (v_isSharedCheck_2020_ == 0)
{
lean_object* v_unused_2021_; 
v_unused_2021_ = lean_ctor_get(v_xs_1998_, 1);
lean_dec(v_unused_2021_);
v___x_2005_ = v_xs_1998_;
v_isShared_2006_ = v_isSharedCheck_2020_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_head_2003_);
lean_dec(v_xs_1998_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2020_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v_head_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2018_; 
v_head_2007_ = lean_ctor_get(v_tail_2000_, 0);
v_isSharedCheck_2018_ = !lean_is_exclusive(v_tail_2000_);
if (v_isSharedCheck_2018_ == 0)
{
lean_object* v_unused_2019_; 
v_unused_2019_ = lean_ctor_get(v_tail_2000_, 1);
lean_dec(v_unused_2019_);
v___x_2009_ = v_tail_2000_;
v_isShared_2010_ = v_isSharedCheck_2018_;
goto v_resetjp_2008_;
}
else
{
lean_inc(v_head_2007_);
lean_dec(v_tail_2000_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2018_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2011_; lean_object* v___x_2013_; 
v___x_2011_ = ((lean_object*)(l_Lean_MessageData_andList___closed__2));
if (v_isShared_2010_ == 0)
{
lean_ctor_set_tag(v___x_2009_, 8);
lean_ctor_set(v___x_2009_, 1, v___x_2011_);
lean_ctor_set(v___x_2009_, 0, v_head_2003_);
v___x_2013_ = v___x_2009_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2017_; 
v_reuseFailAlloc_2017_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2017_, 0, v_head_2003_);
lean_ctor_set(v_reuseFailAlloc_2017_, 1, v___x_2011_);
v___x_2013_ = v_reuseFailAlloc_2017_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
lean_object* v___x_2015_; 
if (v_isShared_2006_ == 0)
{
lean_ctor_set_tag(v___x_2005_, 8);
lean_ctor_set(v___x_2005_, 1, v_head_2007_);
lean_ctor_set(v___x_2005_, 0, v___x_2013_);
v___x_2015_ = v___x_2005_;
goto v_reusejp_2014_;
}
else
{
lean_object* v_reuseFailAlloc_2016_; 
v_reuseFailAlloc_2016_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2016_, 0, v___x_2013_);
lean_ctor_set(v_reuseFailAlloc_2016_, 1, v_head_2007_);
v___x_2015_ = v_reuseFailAlloc_2016_;
goto v_reusejp_2014_;
}
v_reusejp_2014_:
{
return v___x_2015_;
}
}
}
}
}
else
{
lean_object* v___x_2023_; uint8_t v_isShared_2024_; uint8_t v_isSharedCheck_2045_; 
v_isSharedCheck_2045_ = !lean_is_exclusive(v_tail_2000_);
if (v_isSharedCheck_2045_ == 0)
{
lean_object* v_unused_2046_; lean_object* v_unused_2047_; 
v_unused_2046_ = lean_ctor_get(v_tail_2000_, 1);
lean_dec(v_unused_2046_);
v_unused_2047_ = lean_ctor_get(v_tail_2000_, 0);
lean_dec(v_unused_2047_);
v___x_2023_ = v_tail_2000_;
v_isShared_2024_ = v_isSharedCheck_2045_;
goto v_resetjp_2022_;
}
else
{
lean_dec(v_tail_2000_);
v___x_2023_ = lean_box(0);
v_isShared_2024_ = v_isSharedCheck_2045_;
goto v_resetjp_2022_;
}
v_resetjp_2022_:
{
lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2033_; 
v___x_2025_ = ((lean_object*)(l_Lean_instInhabitedMessageData_default));
lean_inc_ref(v_xs_1998_);
v___x_2026_ = lean_array_mk(v_xs_1998_);
v___x_2027_ = lean_array_pop(v___x_2026_);
v___x_2028_ = lean_array_to_list(v___x_2027_);
v___x_2029_ = ((lean_object*)(l_Lean_MessageData_arrayExpr_toMessageData___closed__3));
v___x_2030_ = l_Lean_MessageData_joinSep(v___x_2028_, v___x_2029_);
v___x_2031_ = ((lean_object*)(l_Lean_MessageData_andList___closed__5));
if (v_isShared_2024_ == 0)
{
lean_ctor_set_tag(v___x_2023_, 8);
lean_ctor_set(v___x_2023_, 1, v___x_2031_);
lean_ctor_set(v___x_2023_, 0, v___x_2030_);
v___x_2033_ = v___x_2023_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v___x_2030_);
lean_ctor_set(v_reuseFailAlloc_2044_, 1, v___x_2031_);
v___x_2033_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
lean_object* v___x_2034_; lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2041_; 
v___x_2034_ = l_List_getLast_x21___redArg(v___x_2025_, v_xs_1998_);
v_isSharedCheck_2041_ = !lean_is_exclusive(v_xs_1998_);
if (v_isSharedCheck_2041_ == 0)
{
lean_object* v_unused_2042_; lean_object* v_unused_2043_; 
v_unused_2042_ = lean_ctor_get(v_xs_1998_, 1);
lean_dec(v_unused_2042_);
v_unused_2043_ = lean_ctor_get(v_xs_1998_, 0);
lean_dec(v_unused_2043_);
v___x_2036_ = v_xs_1998_;
v_isShared_2037_ = v_isSharedCheck_2041_;
goto v_resetjp_2035_;
}
else
{
lean_dec(v_xs_1998_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2041_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
lean_object* v___x_2039_; 
if (v_isShared_2037_ == 0)
{
lean_ctor_set_tag(v___x_2036_, 8);
lean_ctor_set(v___x_2036_, 1, v___x_2034_);
lean_ctor_set(v___x_2036_, 0, v___x_2033_);
v___x_2039_ = v___x_2036_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v___x_2033_);
lean_ctor_set(v_reuseFailAlloc_2040_, 1, v___x_2034_);
v___x_2039_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
return v___x_2039_;
}
}
}
}
}
}
else
{
lean_object* v_head_2001_; 
v_head_2001_ = lean_ctor_get(v_xs_1998_, 0);
lean_inc(v_head_2001_);
lean_dec_ref_known(v_xs_1998_, 2);
return v_head_2001_;
}
}
else
{
lean_object* v___x_1999_; 
v___x_1999_ = ((lean_object*)(l_Lean_MessageData_orList___closed__2));
return v___x_1999_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_note(lean_object* v_note_2058_){
_start:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; 
v___x_2059_ = ((lean_object*)(l_Lean_MessageData_note___closed__4));
v___x_2060_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2060_, 0, v___x_2059_);
lean_ctor_set(v___x_2060_, 1, v_note_2058_);
return v___x_2060_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_hint_x27(lean_object* v_hint_2069_){
_start:
{
lean_object* v___x_2070_; lean_object* v___x_2071_; 
v___x_2070_ = ((lean_object*)(l_Lean_MessageData_hint_x27___closed__3));
v___x_2071_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2071_, 0, v___x_2070_);
lean_ctor_set(v___x_2071_, 1, v_hint_2069_);
return v___x_2071_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_instCoeListExpr___lam__0(lean_object* v_es_2074_){
_start:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; 
v___x_2075_ = ((lean_object*)(l_Lean_MessageData_instCoeExpr___closed__0));
v___x_2076_ = lean_box(0);
v___x_2077_ = l_List_mapTR_loop___redArg(v___x_2075_, v_es_2074_, v___x_2076_);
v___x_2078_ = l_Lean_MessageData_ofList(v___x_2077_);
return v___x_2078_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBaseMessage_default___redArg(lean_object* v_inst_2081_){
_start:
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; uint8_t v___x_2085_; uint8_t v___x_2086_; lean_object* v___x_2087_; 
v___x_2082_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__2));
v___x_2083_ = l_Lean_instInhabitedPosition_default;
v___x_2084_ = lean_box(0);
v___x_2085_ = 0;
v___x_2086_ = 2;
v___x_2087_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2087_, 0, v___x_2082_);
lean_ctor_set(v___x_2087_, 1, v___x_2083_);
lean_ctor_set(v___x_2087_, 2, v___x_2084_);
lean_ctor_set(v___x_2087_, 3, v___x_2082_);
lean_ctor_set(v___x_2087_, 4, v_inst_2081_);
lean_ctor_set_uint8(v___x_2087_, sizeof(void*)*5, v___x_2085_);
lean_ctor_set_uint8(v___x_2087_, sizeof(void*)*5 + 1, v___x_2086_);
lean_ctor_set_uint8(v___x_2087_, sizeof(void*)*5 + 2, v___x_2085_);
return v___x_2087_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBaseMessage_default(lean_object* v_00_u03b1_2088_, lean_object* v_inst_2089_){
_start:
{
lean_object* v___x_2090_; 
v___x_2090_ = l_Lean_instInhabitedBaseMessage_default___redArg(v_inst_2089_);
return v___x_2090_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBaseMessage___redArg(lean_object* v_inst_2091_){
_start:
{
lean_object* v___x_2092_; 
v___x_2092_ = l_Lean_instInhabitedBaseMessage_default___redArg(v_inst_2091_);
return v___x_2092_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBaseMessage(lean_object* v_a_2093_, lean_object* v_inst_2094_){
_start:
{
lean_object* v___x_2095_; 
v___x_2095_ = l_Lean_instInhabitedBaseMessage_default___redArg(v_inst_2094_);
return v___x_2095_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonBaseMessage_toJson___redArg(lean_object* v_inst_2108_, lean_object* v_x_2109_){
_start:
{
lean_object* v_fileName_2110_; lean_object* v_pos_2111_; lean_object* v_endPos_2112_; uint8_t v_keepFullRange_2113_; uint8_t v_severity_2114_; uint8_t v_isSilent_2115_; lean_object* v_caption_2116_; lean_object* v_data_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; 
v_fileName_2110_ = lean_ctor_get(v_x_2109_, 0);
lean_inc_ref(v_fileName_2110_);
v_pos_2111_ = lean_ctor_get(v_x_2109_, 1);
lean_inc_ref(v_pos_2111_);
v_endPos_2112_ = lean_ctor_get(v_x_2109_, 2);
lean_inc(v_endPos_2112_);
v_keepFullRange_2113_ = lean_ctor_get_uint8(v_x_2109_, sizeof(void*)*5);
v_severity_2114_ = lean_ctor_get_uint8(v_x_2109_, sizeof(void*)*5 + 1);
v_isSilent_2115_ = lean_ctor_get_uint8(v_x_2109_, sizeof(void*)*5 + 2);
v_caption_2116_ = lean_ctor_get(v_x_2109_, 3);
lean_inc_ref(v_caption_2116_);
v_data_2117_ = lean_ctor_get(v_x_2109_, 4);
lean_inc(v_data_2117_);
lean_dec_ref(v_x_2109_);
v___x_2118_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__0));
v___x_2119_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1));
v___x_2120_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2120_, 0, v_fileName_2110_);
v___x_2121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2119_);
lean_ctor_set(v___x_2121_, 1, v___x_2120_);
v___x_2122_ = lean_box(0);
v___x_2123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2121_);
lean_ctor_set(v___x_2123_, 1, v___x_2122_);
v___x_2124_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2));
v___x_2125_ = l_Lean_instToJsonPosition_toJson(v_pos_2111_);
v___x_2126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2126_, 0, v___x_2124_);
lean_ctor_set(v___x_2126_, 1, v___x_2125_);
v___x_2127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2127_, 0, v___x_2126_);
lean_ctor_set(v___x_2127_, 1, v___x_2122_);
v___x_2128_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3));
v___x_2129_ = l_Lean_Option_toJson___redArg(v___x_2118_, v_endPos_2112_);
v___x_2130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2130_, 0, v___x_2128_);
lean_ctor_set(v___x_2130_, 1, v___x_2129_);
v___x_2131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2131_, 0, v___x_2130_);
lean_ctor_set(v___x_2131_, 1, v___x_2122_);
v___x_2132_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4));
v___x_2133_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2133_, 0, v_keepFullRange_2113_);
v___x_2134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2134_, 0, v___x_2132_);
lean_ctor_set(v___x_2134_, 1, v___x_2133_);
v___x_2135_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2135_, 0, v___x_2134_);
lean_ctor_set(v___x_2135_, 1, v___x_2122_);
v___x_2136_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5));
v___x_2137_ = l_Lean_instToJsonMessageSeverity_toJson(v_severity_2114_);
v___x_2138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2138_, 0, v___x_2136_);
lean_ctor_set(v___x_2138_, 1, v___x_2137_);
v___x_2139_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2139_, 0, v___x_2138_);
lean_ctor_set(v___x_2139_, 1, v___x_2122_);
v___x_2140_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6));
v___x_2141_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2141_, 0, v_isSilent_2115_);
v___x_2142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2142_, 0, v___x_2140_);
lean_ctor_set(v___x_2142_, 1, v___x_2141_);
v___x_2143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2143_, 0, v___x_2142_);
lean_ctor_set(v___x_2143_, 1, v___x_2122_);
v___x_2144_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7));
v___x_2145_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2145_, 0, v_caption_2116_);
v___x_2146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2146_, 0, v___x_2144_);
lean_ctor_set(v___x_2146_, 1, v___x_2145_);
v___x_2147_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2147_, 0, v___x_2146_);
lean_ctor_set(v___x_2147_, 1, v___x_2122_);
v___x_2148_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8));
v___x_2149_ = lean_apply_1(v_inst_2108_, v_data_2117_);
v___x_2150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2150_, 0, v___x_2148_);
lean_ctor_set(v___x_2150_, 1, v___x_2149_);
v___x_2151_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2151_, 0, v___x_2150_);
lean_ctor_set(v___x_2151_, 1, v___x_2122_);
v___x_2152_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2152_, 0, v___x_2151_);
lean_ctor_set(v___x_2152_, 1, v___x_2122_);
v___x_2153_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2153_, 0, v___x_2147_);
lean_ctor_set(v___x_2153_, 1, v___x_2152_);
v___x_2154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2154_, 0, v___x_2143_);
lean_ctor_set(v___x_2154_, 1, v___x_2153_);
v___x_2155_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2155_, 0, v___x_2139_);
lean_ctor_set(v___x_2155_, 1, v___x_2154_);
v___x_2156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2135_);
lean_ctor_set(v___x_2156_, 1, v___x_2155_);
v___x_2157_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2131_);
lean_ctor_set(v___x_2157_, 1, v___x_2156_);
v___x_2158_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2158_, 0, v___x_2127_);
lean_ctor_set(v___x_2158_, 1, v___x_2157_);
v___x_2159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2159_, 0, v___x_2123_);
lean_ctor_set(v___x_2159_, 1, v___x_2158_);
v___x_2160_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__9));
v___x_2161_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__10));
v___x_2162_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go(lean_box(0), lean_box(0), v___x_2160_, v___x_2159_, v___x_2161_);
v___x_2163_ = l_Lean_Json_mkObj(v___x_2162_);
lean_dec(v___x_2162_);
return v___x_2163_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonBaseMessage_toJson(lean_object* v_00_u03b1_2164_, lean_object* v_inst_2165_, lean_object* v_x_2166_){
_start:
{
lean_object* v___x_2167_; 
v___x_2167_ = l_Lean_instToJsonBaseMessage_toJson___redArg(v_inst_2165_, v_x_2166_);
return v___x_2167_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonBaseMessage___redArg(lean_object* v_inst_2168_){
_start:
{
lean_object* v___x_2169_; 
v___x_2169_ = lean_alloc_closure((void*)(l_Lean_instToJsonBaseMessage_toJson), 3, 2);
lean_closure_set(v___x_2169_, 0, lean_box(0));
lean_closure_set(v___x_2169_, 1, v_inst_2168_);
return v___x_2169_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonBaseMessage(lean_object* v_00_u03b1_2170_, lean_object* v_inst_2171_){
_start:
{
lean_object* v___x_2172_; 
v___x_2172_ = lean_alloc_closure((void*)(l_Lean_instToJsonBaseMessage_toJson), 3, 2);
lean_closure_set(v___x_2172_, 0, lean_box(0));
lean_closure_set(v___x_2172_, 1, v_inst_2171_);
return v___x_2172_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__3(void){
_start:
{
uint8_t v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; 
v___x_2178_ = 1;
v___x_2179_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__2));
v___x_2180_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2179_, v___x_2178_);
return v___x_2180_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5(void){
_start:
{
lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; 
v___x_2182_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__4));
v___x_2183_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__3, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__3_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__3);
v___x_2184_ = lean_string_append(v___x_2183_, v___x_2182_);
return v___x_2184_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7(void){
_start:
{
uint8_t v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; 
v___x_2187_ = 1;
v___x_2188_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__6));
v___x_2189_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2188_, v___x_2187_);
return v___x_2189_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__8(void){
_start:
{
lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; 
v___x_2190_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7);
v___x_2191_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2192_ = lean_string_append(v___x_2191_, v___x_2190_);
return v___x_2192_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__10(void){
_start:
{
lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; 
v___x_2194_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2195_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__8, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__8_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__8);
v___x_2196_ = lean_string_append(v___x_2195_, v___x_2194_);
return v___x_2196_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14(void){
_start:
{
uint8_t v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
v___x_2202_ = 1;
v___x_2203_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__13));
v___x_2204_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2203_, v___x_2202_);
return v___x_2204_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__15(void){
_start:
{
lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; 
v___x_2205_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14);
v___x_2206_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2207_ = lean_string_append(v___x_2206_, v___x_2205_);
return v___x_2207_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__16(void){
_start:
{
lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; 
v___x_2208_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2209_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__15, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__15_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__15);
v___x_2210_ = lean_string_append(v___x_2209_, v___x_2208_);
return v___x_2210_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18(void){
_start:
{
uint8_t v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2213_ = 1;
v___x_2214_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__17));
v___x_2215_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2214_, v___x_2213_);
return v___x_2215_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__19(void){
_start:
{
lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; 
v___x_2216_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18);
v___x_2217_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2218_ = lean_string_append(v___x_2217_, v___x_2216_);
return v___x_2218_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__20(void){
_start:
{
lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; 
v___x_2219_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2220_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__19, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__19_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__19);
v___x_2221_ = lean_string_append(v___x_2220_, v___x_2219_);
return v___x_2221_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23(void){
_start:
{
uint8_t v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; 
v___x_2225_ = 1;
v___x_2226_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__22));
v___x_2227_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2226_, v___x_2225_);
return v___x_2227_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__24(void){
_start:
{
lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
v___x_2228_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23);
v___x_2229_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2230_ = lean_string_append(v___x_2229_, v___x_2228_);
return v___x_2230_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__25(void){
_start:
{
lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; 
v___x_2231_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2232_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__24, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__24_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__24);
v___x_2233_ = lean_string_append(v___x_2232_, v___x_2231_);
return v___x_2233_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27(void){
_start:
{
uint8_t v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2236_ = 1;
v___x_2237_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__26));
v___x_2238_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2237_, v___x_2236_);
return v___x_2238_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__28(void){
_start:
{
lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; 
v___x_2239_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27);
v___x_2240_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2241_ = lean_string_append(v___x_2240_, v___x_2239_);
return v___x_2241_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__29(void){
_start:
{
lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; 
v___x_2242_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2243_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__28, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__28_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__28);
v___x_2244_ = lean_string_append(v___x_2243_, v___x_2242_);
return v___x_2244_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31(void){
_start:
{
uint8_t v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; 
v___x_2247_ = 1;
v___x_2248_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__30));
v___x_2249_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2248_, v___x_2247_);
return v___x_2249_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__32(void){
_start:
{
lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; 
v___x_2250_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31);
v___x_2251_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2252_ = lean_string_append(v___x_2251_, v___x_2250_);
return v___x_2252_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__33(void){
_start:
{
lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
v___x_2253_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2254_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__32, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__32_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__32);
v___x_2255_ = lean_string_append(v___x_2254_, v___x_2253_);
return v___x_2255_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35(void){
_start:
{
uint8_t v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; 
v___x_2258_ = 1;
v___x_2259_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__34));
v___x_2260_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2259_, v___x_2258_);
return v___x_2260_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__36(void){
_start:
{
lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; 
v___x_2261_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35);
v___x_2262_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2263_ = lean_string_append(v___x_2262_, v___x_2261_);
return v___x_2263_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__37(void){
_start:
{
lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; 
v___x_2264_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2265_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__36, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__36_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__36);
v___x_2266_ = lean_string_append(v___x_2265_, v___x_2264_);
return v___x_2266_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39(void){
_start:
{
uint8_t v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; 
v___x_2269_ = 1;
v___x_2270_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__38));
v___x_2271_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2270_, v___x_2269_);
return v___x_2271_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__40(void){
_start:
{
lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; 
v___x_2272_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39);
v___x_2273_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__5);
v___x_2274_ = lean_string_append(v___x_2273_, v___x_2272_);
return v___x_2274_;
}
}
static lean_object* _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__41(void){
_start:
{
lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; 
v___x_2275_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2276_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__40, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__40_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__40);
v___x_2277_ = lean_string_append(v___x_2276_, v___x_2275_);
return v___x_2277_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage_fromJson___redArg(lean_object* v_inst_2278_, lean_object* v_json_2279_){
_start:
{
lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v___x_2280_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__0));
v___x_2281_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1));
lean_inc(v_json_2279_);
v___x_2282_ = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2279_, v___x_2280_, v___x_2281_);
if (lean_ptr_tag(v___x_2282_) == 0)
{
lean_object* v_a_2283_; lean_object* v___x_2285_; uint8_t v_isShared_2286_; uint8_t v_isSharedCheck_2292_; 
lean_dec(v_json_2279_);
lean_dec_ref(v_inst_2278_);
v_a_2283_ = lean_ctor_get(v___x_2282_, 0);
v_isSharedCheck_2292_ = !lean_is_exclusive(v___x_2282_);
if (v_isSharedCheck_2292_ == 0)
{
v___x_2285_ = v___x_2282_;
v_isShared_2286_ = v_isSharedCheck_2292_;
goto v_resetjp_2284_;
}
else
{
lean_inc(v_a_2283_);
lean_dec(v___x_2282_);
v___x_2285_ = lean_box(0);
v_isShared_2286_ = v_isSharedCheck_2292_;
goto v_resetjp_2284_;
}
v_resetjp_2284_:
{
lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2290_; 
v___x_2287_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__10, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__10_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__10);
v___x_2288_ = lean_string_append(v___x_2287_, v_a_2283_);
lean_dec(v_a_2283_);
if (v_isShared_2286_ == 0)
{
lean_ctor_set(v___x_2285_, 0, v___x_2288_);
v___x_2290_ = v___x_2285_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v___x_2288_);
v___x_2290_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
return v___x_2290_;
}
}
}
else
{
lean_object* v_a_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; 
v_a_2293_ = lean_ctor_get(v___x_2282_, 0);
lean_inc(v_a_2293_);
lean_dec_ref_known(v___x_2282_, 1);
v___x_2294_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__11));
v___x_2295_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__12));
v___x_2296_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2));
lean_inc(v_json_2279_);
v___x_2297_ = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2279_, v___x_2294_, v___x_2296_);
if (lean_ptr_tag(v___x_2297_) == 0)
{
lean_object* v_a_2298_; lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2307_; 
lean_dec(v_a_2293_);
lean_dec(v_json_2279_);
lean_dec_ref(v_inst_2278_);
v_a_2298_ = lean_ctor_get(v___x_2297_, 0);
v_isSharedCheck_2307_ = !lean_is_exclusive(v___x_2297_);
if (v_isSharedCheck_2307_ == 0)
{
v___x_2300_ = v___x_2297_;
v_isShared_2301_ = v_isSharedCheck_2307_;
goto v_resetjp_2299_;
}
else
{
lean_inc(v_a_2298_);
lean_dec(v___x_2297_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2307_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2305_; 
v___x_2302_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__16, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__16_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__16);
v___x_2303_ = lean_string_append(v___x_2302_, v_a_2298_);
lean_dec(v_a_2298_);
if (v_isShared_2301_ == 0)
{
lean_ctor_set(v___x_2300_, 0, v___x_2303_);
v___x_2305_ = v___x_2300_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v___x_2303_);
v___x_2305_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
return v___x_2305_;
}
}
}
else
{
lean_object* v_a_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; 
v_a_2308_ = lean_ctor_get(v___x_2297_, 0);
lean_inc(v_a_2308_);
lean_dec_ref_known(v___x_2297_, 1);
v___x_2309_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3));
lean_inc(v_json_2279_);
v___x_2310_ = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2279_, v___x_2295_, v___x_2309_);
if (lean_ptr_tag(v___x_2310_) == 0)
{
lean_object* v_a_2311_; lean_object* v___x_2313_; uint8_t v_isShared_2314_; uint8_t v_isSharedCheck_2320_; 
lean_dec(v_a_2308_);
lean_dec(v_a_2293_);
lean_dec(v_json_2279_);
lean_dec_ref(v_inst_2278_);
v_a_2311_ = lean_ctor_get(v___x_2310_, 0);
v_isSharedCheck_2320_ = !lean_is_exclusive(v___x_2310_);
if (v_isSharedCheck_2320_ == 0)
{
v___x_2313_ = v___x_2310_;
v_isShared_2314_ = v_isSharedCheck_2320_;
goto v_resetjp_2312_;
}
else
{
lean_inc(v_a_2311_);
lean_dec(v___x_2310_);
v___x_2313_ = lean_box(0);
v_isShared_2314_ = v_isSharedCheck_2320_;
goto v_resetjp_2312_;
}
v_resetjp_2312_:
{
lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2318_; 
v___x_2315_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__20, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__20_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__20);
v___x_2316_ = lean_string_append(v___x_2315_, v_a_2311_);
lean_dec(v_a_2311_);
if (v_isShared_2314_ == 0)
{
lean_ctor_set(v___x_2313_, 0, v___x_2316_);
v___x_2318_ = v___x_2313_;
goto v_reusejp_2317_;
}
else
{
lean_object* v_reuseFailAlloc_2319_; 
v_reuseFailAlloc_2319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2319_, 0, v___x_2316_);
v___x_2318_ = v_reuseFailAlloc_2319_;
goto v_reusejp_2317_;
}
v_reusejp_2317_:
{
return v___x_2318_;
}
}
}
else
{
lean_object* v_a_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; 
v_a_2321_ = lean_ctor_get(v___x_2310_, 0);
lean_inc(v_a_2321_);
lean_dec_ref_known(v___x_2310_, 1);
v___x_2322_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__21));
v___x_2323_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4));
lean_inc(v_json_2279_);
v___x_2324_ = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2279_, v___x_2322_, v___x_2323_);
if (lean_ptr_tag(v___x_2324_) == 0)
{
lean_object* v_a_2325_; lean_object* v___x_2327_; uint8_t v_isShared_2328_; uint8_t v_isSharedCheck_2334_; 
lean_dec(v_a_2321_);
lean_dec(v_a_2308_);
lean_dec(v_a_2293_);
lean_dec(v_json_2279_);
lean_dec_ref(v_inst_2278_);
v_a_2325_ = lean_ctor_get(v___x_2324_, 0);
v_isSharedCheck_2334_ = !lean_is_exclusive(v___x_2324_);
if (v_isSharedCheck_2334_ == 0)
{
v___x_2327_ = v___x_2324_;
v_isShared_2328_ = v_isSharedCheck_2334_;
goto v_resetjp_2326_;
}
else
{
lean_inc(v_a_2325_);
lean_dec(v___x_2324_);
v___x_2327_ = lean_box(0);
v_isShared_2328_ = v_isSharedCheck_2334_;
goto v_resetjp_2326_;
}
v_resetjp_2326_:
{
lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2332_; 
v___x_2329_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__25, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__25_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__25);
v___x_2330_ = lean_string_append(v___x_2329_, v_a_2325_);
lean_dec(v_a_2325_);
if (v_isShared_2328_ == 0)
{
lean_ctor_set(v___x_2327_, 0, v___x_2330_);
v___x_2332_ = v___x_2327_;
goto v_reusejp_2331_;
}
else
{
lean_object* v_reuseFailAlloc_2333_; 
v_reuseFailAlloc_2333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2333_, 0, v___x_2330_);
v___x_2332_ = v_reuseFailAlloc_2333_;
goto v_reusejp_2331_;
}
v_reusejp_2331_:
{
return v___x_2332_;
}
}
}
else
{
lean_object* v_a_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; 
v_a_2335_ = lean_ctor_get(v___x_2324_, 0);
lean_inc(v_a_2335_);
lean_dec_ref_known(v___x_2324_, 1);
v___x_2336_ = ((lean_object*)(l_Lean_instFromJsonMessageSeverity___closed__0));
v___x_2337_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5));
lean_inc(v_json_2279_);
v___x_2338_ = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2279_, v___x_2336_, v___x_2337_);
if (lean_ptr_tag(v___x_2338_) == 0)
{
lean_object* v_a_2339_; lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2348_; 
lean_dec(v_a_2335_);
lean_dec(v_a_2321_);
lean_dec(v_a_2308_);
lean_dec(v_a_2293_);
lean_dec(v_json_2279_);
lean_dec_ref(v_inst_2278_);
v_a_2339_ = lean_ctor_get(v___x_2338_, 0);
v_isSharedCheck_2348_ = !lean_is_exclusive(v___x_2338_);
if (v_isSharedCheck_2348_ == 0)
{
v___x_2341_ = v___x_2338_;
v_isShared_2342_ = v_isSharedCheck_2348_;
goto v_resetjp_2340_;
}
else
{
lean_inc(v_a_2339_);
lean_dec(v___x_2338_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2348_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2346_; 
v___x_2343_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__29, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__29_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__29);
v___x_2344_ = lean_string_append(v___x_2343_, v_a_2339_);
lean_dec(v_a_2339_);
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 0, v___x_2344_);
v___x_2346_ = v___x_2341_;
goto v_reusejp_2345_;
}
else
{
lean_object* v_reuseFailAlloc_2347_; 
v_reuseFailAlloc_2347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2347_, 0, v___x_2344_);
v___x_2346_ = v_reuseFailAlloc_2347_;
goto v_reusejp_2345_;
}
v_reusejp_2345_:
{
return v___x_2346_;
}
}
}
else
{
lean_object* v_a_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; 
v_a_2349_ = lean_ctor_get(v___x_2338_, 0);
lean_inc(v_a_2349_);
lean_dec_ref_known(v___x_2338_, 1);
v___x_2350_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6));
lean_inc(v_json_2279_);
v___x_2351_ = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2279_, v___x_2322_, v___x_2350_);
if (lean_ptr_tag(v___x_2351_) == 0)
{
lean_object* v_a_2352_; lean_object* v___x_2354_; uint8_t v_isShared_2355_; uint8_t v_isSharedCheck_2361_; 
lean_dec(v_a_2349_);
lean_dec(v_a_2335_);
lean_dec(v_a_2321_);
lean_dec(v_a_2308_);
lean_dec(v_a_2293_);
lean_dec(v_json_2279_);
lean_dec_ref(v_inst_2278_);
v_a_2352_ = lean_ctor_get(v___x_2351_, 0);
v_isSharedCheck_2361_ = !lean_is_exclusive(v___x_2351_);
if (v_isSharedCheck_2361_ == 0)
{
v___x_2354_ = v___x_2351_;
v_isShared_2355_ = v_isSharedCheck_2361_;
goto v_resetjp_2353_;
}
else
{
lean_inc(v_a_2352_);
lean_dec(v___x_2351_);
v___x_2354_ = lean_box(0);
v_isShared_2355_ = v_isSharedCheck_2361_;
goto v_resetjp_2353_;
}
v_resetjp_2353_:
{
lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2359_; 
v___x_2356_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__33, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__33_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__33);
v___x_2357_ = lean_string_append(v___x_2356_, v_a_2352_);
lean_dec(v_a_2352_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set(v___x_2354_, 0, v___x_2357_);
v___x_2359_ = v___x_2354_;
goto v_reusejp_2358_;
}
else
{
lean_object* v_reuseFailAlloc_2360_; 
v_reuseFailAlloc_2360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2360_, 0, v___x_2357_);
v___x_2359_ = v_reuseFailAlloc_2360_;
goto v_reusejp_2358_;
}
v_reusejp_2358_:
{
return v___x_2359_;
}
}
}
else
{
lean_object* v_a_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; 
v_a_2362_ = lean_ctor_get(v___x_2351_, 0);
lean_inc(v_a_2362_);
lean_dec_ref_known(v___x_2351_, 1);
v___x_2363_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7));
lean_inc(v_json_2279_);
v___x_2364_ = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2279_, v___x_2280_, v___x_2363_);
if (lean_ptr_tag(v___x_2364_) == 0)
{
lean_object* v_a_2365_; lean_object* v___x_2367_; uint8_t v_isShared_2368_; uint8_t v_isSharedCheck_2374_; 
lean_dec(v_a_2362_);
lean_dec(v_a_2349_);
lean_dec(v_a_2335_);
lean_dec(v_a_2321_);
lean_dec(v_a_2308_);
lean_dec(v_a_2293_);
lean_dec(v_json_2279_);
lean_dec_ref(v_inst_2278_);
v_a_2365_ = lean_ctor_get(v___x_2364_, 0);
v_isSharedCheck_2374_ = !lean_is_exclusive(v___x_2364_);
if (v_isSharedCheck_2374_ == 0)
{
v___x_2367_ = v___x_2364_;
v_isShared_2368_ = v_isSharedCheck_2374_;
goto v_resetjp_2366_;
}
else
{
lean_inc(v_a_2365_);
lean_dec(v___x_2364_);
v___x_2367_ = lean_box(0);
v_isShared_2368_ = v_isSharedCheck_2374_;
goto v_resetjp_2366_;
}
v_resetjp_2366_:
{
lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2372_; 
v___x_2369_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__37, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__37_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__37);
v___x_2370_ = lean_string_append(v___x_2369_, v_a_2365_);
lean_dec(v_a_2365_);
if (v_isShared_2368_ == 0)
{
lean_ctor_set(v___x_2367_, 0, v___x_2370_);
v___x_2372_ = v___x_2367_;
goto v_reusejp_2371_;
}
else
{
lean_object* v_reuseFailAlloc_2373_; 
v_reuseFailAlloc_2373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2373_, 0, v___x_2370_);
v___x_2372_ = v_reuseFailAlloc_2373_;
goto v_reusejp_2371_;
}
v_reusejp_2371_:
{
return v___x_2372_;
}
}
}
else
{
lean_object* v_a_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; 
v_a_2375_ = lean_ctor_get(v___x_2364_, 0);
lean_inc(v_a_2375_);
lean_dec_ref_known(v___x_2364_, 1);
v___x_2376_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8));
v___x_2377_ = l_Lean_Json_getObjValAs_x3f___redArg(v_json_2279_, v_inst_2278_, v___x_2376_);
if (lean_ptr_tag(v___x_2377_) == 0)
{
lean_object* v_a_2378_; lean_object* v___x_2380_; uint8_t v_isShared_2381_; uint8_t v_isSharedCheck_2387_; 
lean_dec(v_a_2375_);
lean_dec(v_a_2362_);
lean_dec(v_a_2349_);
lean_dec(v_a_2335_);
lean_dec(v_a_2321_);
lean_dec(v_a_2308_);
lean_dec(v_a_2293_);
v_a_2378_ = lean_ctor_get(v___x_2377_, 0);
v_isSharedCheck_2387_ = !lean_is_exclusive(v___x_2377_);
if (v_isSharedCheck_2387_ == 0)
{
v___x_2380_ = v___x_2377_;
v_isShared_2381_ = v_isSharedCheck_2387_;
goto v_resetjp_2379_;
}
else
{
lean_inc(v_a_2378_);
lean_dec(v___x_2377_);
v___x_2380_ = lean_box(0);
v_isShared_2381_ = v_isSharedCheck_2387_;
goto v_resetjp_2379_;
}
v_resetjp_2379_:
{
lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2385_; 
v___x_2382_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__41, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__41_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__41);
v___x_2383_ = lean_string_append(v___x_2382_, v_a_2378_);
lean_dec(v_a_2378_);
if (v_isShared_2381_ == 0)
{
lean_ctor_set(v___x_2380_, 0, v___x_2383_);
v___x_2385_ = v___x_2380_;
goto v_reusejp_2384_;
}
else
{
lean_object* v_reuseFailAlloc_2386_; 
v_reuseFailAlloc_2386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2386_, 0, v___x_2383_);
v___x_2385_ = v_reuseFailAlloc_2386_;
goto v_reusejp_2384_;
}
v_reusejp_2384_:
{
return v___x_2385_;
}
}
}
else
{
lean_object* v_a_2388_; lean_object* v___x_2390_; uint8_t v_isShared_2391_; uint8_t v_isSharedCheck_2399_; 
v_a_2388_ = lean_ctor_get(v___x_2377_, 0);
v_isSharedCheck_2399_ = !lean_is_exclusive(v___x_2377_);
if (v_isSharedCheck_2399_ == 0)
{
v___x_2390_ = v___x_2377_;
v_isShared_2391_ = v_isSharedCheck_2399_;
goto v_resetjp_2389_;
}
else
{
lean_inc(v_a_2388_);
lean_dec(v___x_2377_);
v___x_2390_ = lean_box(0);
v_isShared_2391_ = v_isSharedCheck_2399_;
goto v_resetjp_2389_;
}
v_resetjp_2389_:
{
lean_object* v___x_2392_; uint8_t v___x_2393_; uint8_t v___x_2394_; uint8_t v___x_2395_; lean_object* v___x_2397_; 
v___x_2392_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2392_, 0, v_a_2293_);
lean_ctor_set(v___x_2392_, 1, v_a_2308_);
lean_ctor_set(v___x_2392_, 2, v_a_2321_);
lean_ctor_set(v___x_2392_, 3, v_a_2375_);
lean_ctor_set(v___x_2392_, 4, v_a_2388_);
v___x_2393_ = lean_unbox(v_a_2335_);
lean_dec(v_a_2335_);
lean_ctor_set_uint8(v___x_2392_, sizeof(void*)*5, v___x_2393_);
v___x_2394_ = lean_unbox(v_a_2349_);
lean_dec(v_a_2349_);
lean_ctor_set_uint8(v___x_2392_, sizeof(void*)*5 + 1, v___x_2394_);
v___x_2395_ = lean_unbox(v_a_2362_);
lean_dec(v_a_2362_);
lean_ctor_set_uint8(v___x_2392_, sizeof(void*)*5 + 2, v___x_2395_);
if (v_isShared_2391_ == 0)
{
lean_ctor_set(v___x_2390_, 0, v___x_2392_);
v___x_2397_ = v___x_2390_;
goto v_reusejp_2396_;
}
else
{
lean_object* v_reuseFailAlloc_2398_; 
v_reuseFailAlloc_2398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2398_, 0, v___x_2392_);
v___x_2397_ = v_reuseFailAlloc_2398_;
goto v_reusejp_2396_;
}
v_reusejp_2396_:
{
return v___x_2397_;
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
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage_fromJson(lean_object* v_00_u03b1_2400_, lean_object* v_inst_2401_, lean_object* v_json_2402_){
_start:
{
lean_object* v___x_2403_; 
v___x_2403_ = l_Lean_instFromJsonBaseMessage_fromJson___redArg(v_inst_2401_, v_json_2402_);
return v___x_2403_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage___redArg(lean_object* v_inst_2404_){
_start:
{
lean_object* v___x_2405_; 
v___x_2405_ = lean_alloc_closure((void*)(l_Lean_instFromJsonBaseMessage_fromJson), 3, 2);
lean_closure_set(v___x_2405_, 0, lean_box(0));
lean_closure_set(v___x_2405_, 1, v_inst_2404_);
return v___x_2405_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonBaseMessage(lean_object* v_00_u03b1_2406_, lean_object* v_inst_2407_){
_start:
{
lean_object* v___x_2408_; 
v___x_2408_ = lean_alloc_closure((void*)(l_Lean_instFromJsonBaseMessage_fromJson), 3, 2);
lean_closure_set(v___x_2408_, 0, lean_box(0));
lean_closure_set(v___x_2408_, 1, v_inst_2407_);
return v___x_2408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_toJson___at___00Lean_instToJsonSerialMessage_toJson_spec__0(lean_object* v_x_2409_){
_start:
{
if (!lean_is_scalar(v_x_2409_))
{
lean_object* v_val_2411_; lean_object* v___x_2412_; 
v_val_2411_ = lean_ctor_get(v_x_2409_, 0);
lean_inc(v_val_2411_);
lean_dec_ref_known(v_x_2409_, 1);
v___x_2412_ = l_Lean_instToJsonPosition_toJson(v_val_2411_);
return v___x_2412_;
}
else
{
lean_object* v___x_2410_; 
v___x_2410_ = lean_box(0);
return v___x_2410_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonSerialMessage_toJson_spec__1(lean_object* v_a_2413_, lean_object* v_a_2414_){
_start:
{
if (!lean_is_scalar(v_a_2413_))
{
lean_object* v_head_2416_; lean_object* v_tail_2417_; lean_object* v___x_2418_; 
v_head_2416_ = lean_ctor_get(v_a_2413_, 0);
lean_inc(v_head_2416_);
v_tail_2417_ = lean_ctor_get(v_a_2413_, 1);
lean_inc(v_tail_2417_);
lean_dec_ref_known(v_a_2413_, 2);
v___x_2418_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_2414_, v_head_2416_);
v_a_2413_ = v_tail_2417_;
v_a_2414_ = v___x_2418_;
goto _start;
}
else
{
lean_object* v___x_2415_; 
v___x_2415_ = lean_array_to_list(v_a_2414_);
return v___x_2415_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToJsonSerialMessage_toJson(lean_object* v_x_2421_){
_start:
{
lean_object* v_toBaseMessage_2422_; lean_object* v_kind_2423_; lean_object* v___x_2425_; uint8_t v_isShared_2426_; uint8_t v_isSharedCheck_2488_; 
v_toBaseMessage_2422_ = lean_ctor_get(v_x_2421_, 0);
v_kind_2423_ = lean_ctor_get(v_x_2421_, 1);
v_isSharedCheck_2488_ = !lean_is_exclusive(v_x_2421_);
if (v_isSharedCheck_2488_ == 0)
{
v___x_2425_ = v_x_2421_;
v_isShared_2426_ = v_isSharedCheck_2488_;
goto v_resetjp_2424_;
}
else
{
lean_inc(v_kind_2423_);
lean_inc(v_toBaseMessage_2422_);
lean_dec(v_x_2421_);
v___x_2425_ = lean_box(0);
v_isShared_2426_ = v_isSharedCheck_2488_;
goto v_resetjp_2424_;
}
v_resetjp_2424_:
{
lean_object* v_fileName_2427_; lean_object* v_pos_2428_; lean_object* v_endPos_2429_; uint8_t v_keepFullRange_2430_; uint8_t v_severity_2431_; uint8_t v_isSilent_2432_; lean_object* v_caption_2433_; lean_object* v_data_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2438_; 
v_fileName_2427_ = lean_ctor_get(v_toBaseMessage_2422_, 0);
lean_inc_ref(v_fileName_2427_);
v_pos_2428_ = lean_ctor_get(v_toBaseMessage_2422_, 1);
lean_inc_ref(v_pos_2428_);
v_endPos_2429_ = lean_ctor_get(v_toBaseMessage_2422_, 2);
lean_inc(v_endPos_2429_);
v_keepFullRange_2430_ = lean_ctor_get_uint8(v_toBaseMessage_2422_, sizeof(void*)*5);
v_severity_2431_ = lean_ctor_get_uint8(v_toBaseMessage_2422_, sizeof(void*)*5 + 1);
v_isSilent_2432_ = lean_ctor_get_uint8(v_toBaseMessage_2422_, sizeof(void*)*5 + 2);
v_caption_2433_ = lean_ctor_get(v_toBaseMessage_2422_, 3);
lean_inc_ref(v_caption_2433_);
v_data_2434_ = lean_ctor_get(v_toBaseMessage_2422_, 4);
lean_inc(v_data_2434_);
lean_dec_ref(v_toBaseMessage_2422_);
v___x_2435_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1));
v___x_2436_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2436_, 0, v_fileName_2427_);
if (v_isShared_2426_ == 0)
{
lean_ctor_set(v___x_2425_, 1, v___x_2436_);
lean_ctor_set(v___x_2425_, 0, v___x_2435_);
v___x_2438_ = v___x_2425_;
goto v_reusejp_2437_;
}
else
{
lean_object* v_reuseFailAlloc_2487_; 
v_reuseFailAlloc_2487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2487_, 0, v___x_2435_);
lean_ctor_set(v_reuseFailAlloc_2487_, 1, v___x_2436_);
v___x_2438_ = v_reuseFailAlloc_2487_;
goto v_reusejp_2437_;
}
v_reusejp_2437_:
{
lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; uint8_t v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; 
v___x_2439_ = lean_box(0);
v___x_2440_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2440_, 0, v___x_2438_);
lean_ctor_set(v___x_2440_, 1, v___x_2439_);
v___x_2441_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2));
v___x_2442_ = l_Lean_instToJsonPosition_toJson(v_pos_2428_);
v___x_2443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2441_);
lean_ctor_set(v___x_2443_, 1, v___x_2442_);
v___x_2444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2444_, 0, v___x_2443_);
lean_ctor_set(v___x_2444_, 1, v___x_2439_);
v___x_2445_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3));
v___x_2446_ = l_Lean_Option_toJson___at___00Lean_instToJsonSerialMessage_toJson_spec__0(v_endPos_2429_);
v___x_2447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2447_, 0, v___x_2445_);
lean_ctor_set(v___x_2447_, 1, v___x_2446_);
v___x_2448_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2448_, 0, v___x_2447_);
lean_ctor_set(v___x_2448_, 1, v___x_2439_);
v___x_2449_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4));
v___x_2450_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2450_, 0, v_keepFullRange_2430_);
v___x_2451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2451_, 0, v___x_2449_);
lean_ctor_set(v___x_2451_, 1, v___x_2450_);
v___x_2452_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2452_, 0, v___x_2451_);
lean_ctor_set(v___x_2452_, 1, v___x_2439_);
v___x_2453_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5));
v___x_2454_ = l_Lean_instToJsonMessageSeverity_toJson(v_severity_2431_);
v___x_2455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2455_, 0, v___x_2453_);
lean_ctor_set(v___x_2455_, 1, v___x_2454_);
v___x_2456_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2456_, 0, v___x_2455_);
lean_ctor_set(v___x_2456_, 1, v___x_2439_);
v___x_2457_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6));
v___x_2458_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2458_, 0, v_isSilent_2432_);
v___x_2459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2459_, 0, v___x_2457_);
lean_ctor_set(v___x_2459_, 1, v___x_2458_);
v___x_2460_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2460_, 0, v___x_2459_);
lean_ctor_set(v___x_2460_, 1, v___x_2439_);
v___x_2461_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7));
v___x_2462_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2462_, 0, v_caption_2433_);
v___x_2463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2463_, 0, v___x_2461_);
lean_ctor_set(v___x_2463_, 1, v___x_2462_);
v___x_2464_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2463_);
lean_ctor_set(v___x_2464_, 1, v___x_2439_);
v___x_2465_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8));
v___x_2466_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2466_, 0, v_data_2434_);
v___x_2467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2467_, 0, v___x_2465_);
lean_ctor_set(v___x_2467_, 1, v___x_2466_);
v___x_2468_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2467_);
lean_ctor_set(v___x_2468_, 1, v___x_2439_);
v___x_2469_ = ((lean_object*)(l_Lean_instToJsonSerialMessage_toJson___closed__0));
v___x_2470_ = 1;
v___x_2471_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_kind_2423_, v___x_2470_);
v___x_2472_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2472_, 0, v___x_2471_);
v___x_2473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2469_);
lean_ctor_set(v___x_2473_, 1, v___x_2472_);
v___x_2474_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2473_);
lean_ctor_set(v___x_2474_, 1, v___x_2439_);
v___x_2475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2474_);
lean_ctor_set(v___x_2475_, 1, v___x_2439_);
v___x_2476_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2476_, 0, v___x_2468_);
lean_ctor_set(v___x_2476_, 1, v___x_2475_);
v___x_2477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2477_, 0, v___x_2464_);
lean_ctor_set(v___x_2477_, 1, v___x_2476_);
v___x_2478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2460_);
lean_ctor_set(v___x_2478_, 1, v___x_2477_);
v___x_2479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2479_, 0, v___x_2456_);
lean_ctor_set(v___x_2479_, 1, v___x_2478_);
v___x_2480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2480_, 0, v___x_2452_);
lean_ctor_set(v___x_2480_, 1, v___x_2479_);
v___x_2481_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2481_, 0, v___x_2448_);
lean_ctor_set(v___x_2481_, 1, v___x_2480_);
v___x_2482_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2482_, 0, v___x_2444_);
lean_ctor_set(v___x_2482_, 1, v___x_2481_);
v___x_2483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2483_, 0, v___x_2440_);
lean_ctor_set(v___x_2483_, 1, v___x_2482_);
v___x_2484_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__10));
v___x_2485_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonSerialMessage_toJson_spec__1(v___x_2483_, v___x_2484_);
v___x_2486_ = l_Lean_Json_mkObj(v___x_2485_);
lean_dec(v___x_2485_);
return v___x_2486_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0(lean_object* v_j_2491_, lean_object* v_k_2492_){
_start:
{
lean_object* v___x_2493_; lean_object* v___x_2494_; 
v___x_2493_ = l_Lean_Json_getObjValD(v_j_2491_, v_k_2492_);
v___x_2494_ = l_Lean_Json_getStr_x3f(v___x_2493_);
return v___x_2494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0___boxed(lean_object* v_j_2495_, lean_object* v_k_2496_){
_start:
{
lean_object* v_res_2497_; 
v_res_2497_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0(v_j_2495_, v_k_2496_);
lean_dec_ref(v_k_2496_);
return v_res_2497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__1(lean_object* v_j_2498_, lean_object* v_k_2499_){
_start:
{
lean_object* v___x_2500_; lean_object* v___x_2501_; 
v___x_2500_ = l_Lean_Json_getObjValD(v_j_2498_, v_k_2499_);
v___x_2501_ = l_Lean_instFromJsonPosition_fromJson(v___x_2500_);
return v___x_2501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__1___boxed(lean_object* v_j_2502_, lean_object* v_k_2503_){
_start:
{
lean_object* v_res_2504_; 
v_res_2504_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__1(v_j_2502_, v_k_2503_);
lean_dec_ref(v_k_2503_);
return v_res_2504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3(lean_object* v_j_2505_, lean_object* v_k_2506_){
_start:
{
lean_object* v___x_2507_; lean_object* v___x_2508_; 
v___x_2507_ = l_Lean_Json_getObjValD(v_j_2505_, v_k_2506_);
v___x_2508_ = l_Lean_Json_getBool_x3f(v___x_2507_);
lean_dec(v___x_2507_);
return v___x_2508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3___boxed(lean_object* v_j_2509_, lean_object* v_k_2510_){
_start:
{
lean_object* v_res_2511_; 
v_res_2511_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3(v_j_2509_, v_k_2510_);
lean_dec_ref(v_k_2510_);
return v_res_2511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__4(lean_object* v_j_2512_, lean_object* v_k_2513_){
_start:
{
lean_object* v___x_2514_; lean_object* v___x_2515_; 
v___x_2514_ = l_Lean_Json_getObjValD(v_j_2512_, v_k_2513_);
v___x_2515_ = l_Lean_instFromJsonMessageSeverity_fromJson(v___x_2514_);
return v___x_2515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__4___boxed(lean_object* v_j_2516_, lean_object* v_k_2517_){
_start:
{
lean_object* v_res_2518_; 
v_res_2518_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__4(v_j_2516_, v_k_2517_);
lean_dec_ref(v_k_2517_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__5(lean_object* v_j_2519_, lean_object* v_k_2520_){
_start:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; 
v___x_2521_ = l_Lean_Json_getObjValD(v_j_2519_, v_k_2520_);
v___x_2522_ = l_Lean_Name_fromJson_x3f(v___x_2521_);
return v___x_2522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__5___boxed(lean_object* v_j_2523_, lean_object* v_k_2524_){
_start:
{
lean_object* v_res_2525_; 
v_res_2525_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__5(v_j_2523_, v_k_2524_);
lean_dec_ref(v_k_2524_);
return v_res_2525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2(lean_object* v_x_2528_){
_start:
{
if (lean_obj_tag(v_x_2528_) == 0)
{
lean_object* v___x_2529_; 
v___x_2529_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2___closed__0));
return v___x_2529_;
}
else
{
lean_object* v___x_2530_; 
v___x_2530_ = l_Lean_instFromJsonPosition_fromJson(v_x_2528_);
if (lean_ptr_tag(v___x_2530_) == 0)
{
lean_object* v_a_2531_; lean_object* v___x_2533_; uint8_t v_isShared_2534_; uint8_t v_isSharedCheck_2538_; 
v_a_2531_ = lean_ctor_get(v___x_2530_, 0);
v_isSharedCheck_2538_ = !lean_is_exclusive(v___x_2530_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2533_ = v___x_2530_;
v_isShared_2534_ = v_isSharedCheck_2538_;
goto v_resetjp_2532_;
}
else
{
lean_inc(v_a_2531_);
lean_dec(v___x_2530_);
v___x_2533_ = lean_box(0);
v_isShared_2534_ = v_isSharedCheck_2538_;
goto v_resetjp_2532_;
}
v_resetjp_2532_:
{
lean_object* v___x_2536_; 
if (v_isShared_2534_ == 0)
{
v___x_2536_ = v___x_2533_;
goto v_reusejp_2535_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v_a_2531_);
v___x_2536_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2535_;
}
v_reusejp_2535_:
{
return v___x_2536_;
}
}
}
else
{
lean_object* v_a_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2547_; 
v_a_2539_ = lean_ctor_get(v___x_2530_, 0);
v_isSharedCheck_2547_ = !lean_is_exclusive(v___x_2530_);
if (v_isSharedCheck_2547_ == 0)
{
v___x_2541_ = v___x_2530_;
v_isShared_2542_ = v_isSharedCheck_2547_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_a_2539_);
lean_dec(v___x_2530_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2547_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v___x_2543_; lean_object* v___x_2545_; 
v___x_2543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2543_, 0, v_a_2539_);
if (v_isShared_2542_ == 0)
{
lean_ctor_set(v___x_2541_, 0, v___x_2543_);
v___x_2545_ = v___x_2541_;
goto v_reusejp_2544_;
}
else
{
lean_object* v_reuseFailAlloc_2546_; 
v_reuseFailAlloc_2546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2546_, 0, v___x_2543_);
v___x_2545_ = v_reuseFailAlloc_2546_;
goto v_reusejp_2544_;
}
v_reusejp_2544_:
{
return v___x_2545_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2(lean_object* v_j_2548_, lean_object* v_k_2549_){
_start:
{
lean_object* v___x_2550_; lean_object* v___x_2551_; 
v___x_2550_ = l_Lean_Json_getObjValD(v_j_2548_, v_k_2549_);
v___x_2551_ = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2_spec__2(v___x_2550_);
return v___x_2551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2___boxed(lean_object* v_j_2552_, lean_object* v_k_2553_){
_start:
{
lean_object* v_res_2554_; 
v_res_2554_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2(v_j_2552_, v_k_2553_);
lean_dec_ref(v_k_2553_);
return v_res_2554_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__2(void){
_start:
{
uint8_t v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; 
v___x_2559_ = 1;
v___x_2560_ = ((lean_object*)(l_Lean_instFromJsonSerialMessage_fromJson___closed__1));
v___x_2561_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2560_, v___x_2559_);
return v___x_2561_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3(void){
_start:
{
lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; 
v___x_2562_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__4));
v___x_2563_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__2, &l_Lean_instFromJsonSerialMessage_fromJson___closed__2_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__2);
v___x_2564_ = lean_string_append(v___x_2563_, v___x_2562_);
return v___x_2564_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__4(void){
_start:
{
lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; 
v___x_2565_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__7);
v___x_2566_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2567_ = lean_string_append(v___x_2566_, v___x_2565_);
return v___x_2567_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__5(void){
_start:
{
lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; 
v___x_2568_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2569_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__4, &l_Lean_instFromJsonSerialMessage_fromJson___closed__4_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__4);
v___x_2570_ = lean_string_append(v___x_2569_, v___x_2568_);
return v___x_2570_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__6(void){
_start:
{
lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; 
v___x_2571_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__14);
v___x_2572_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2573_ = lean_string_append(v___x_2572_, v___x_2571_);
return v___x_2573_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; 
v___x_2574_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2575_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__6, &l_Lean_instFromJsonSerialMessage_fromJson___closed__6_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__6);
v___x_2576_ = lean_string_append(v___x_2575_, v___x_2574_);
return v___x_2576_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__8(void){
_start:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; 
v___x_2577_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__18);
v___x_2578_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2579_ = lean_string_append(v___x_2578_, v___x_2577_);
return v___x_2579_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__9(void){
_start:
{
lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; 
v___x_2580_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2581_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__8, &l_Lean_instFromJsonSerialMessage_fromJson___closed__8_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__8);
v___x_2582_ = lean_string_append(v___x_2581_, v___x_2580_);
return v___x_2582_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__10(void){
_start:
{
lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; 
v___x_2583_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__23);
v___x_2584_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2585_ = lean_string_append(v___x_2584_, v___x_2583_);
return v___x_2585_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__11(void){
_start:
{
lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; 
v___x_2586_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2587_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__10, &l_Lean_instFromJsonSerialMessage_fromJson___closed__10_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__10);
v___x_2588_ = lean_string_append(v___x_2587_, v___x_2586_);
return v___x_2588_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__12(void){
_start:
{
lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; 
v___x_2589_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__27);
v___x_2590_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2591_ = lean_string_append(v___x_2590_, v___x_2589_);
return v___x_2591_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__13(void){
_start:
{
lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; 
v___x_2592_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2593_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__12, &l_Lean_instFromJsonSerialMessage_fromJson___closed__12_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__12);
v___x_2594_ = lean_string_append(v___x_2593_, v___x_2592_);
return v___x_2594_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__14(void){
_start:
{
lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; 
v___x_2595_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__31);
v___x_2596_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2597_ = lean_string_append(v___x_2596_, v___x_2595_);
return v___x_2597_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__15(void){
_start:
{
lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; 
v___x_2598_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2599_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__14, &l_Lean_instFromJsonSerialMessage_fromJson___closed__14_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__14);
v___x_2600_ = lean_string_append(v___x_2599_, v___x_2598_);
return v___x_2600_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__16(void){
_start:
{
lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; 
v___x_2601_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__35);
v___x_2602_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2603_ = lean_string_append(v___x_2602_, v___x_2601_);
return v___x_2603_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__17(void){
_start:
{
lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; 
v___x_2604_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2605_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__16, &l_Lean_instFromJsonSerialMessage_fromJson___closed__16_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__16);
v___x_2606_ = lean_string_append(v___x_2605_, v___x_2604_);
return v___x_2606_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__18(void){
_start:
{
lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; 
v___x_2607_ = lean_obj_once(&l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39, &l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39_once, _init_l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__39);
v___x_2608_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2609_ = lean_string_append(v___x_2608_, v___x_2607_);
return v___x_2609_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__19(void){
_start:
{
lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; 
v___x_2610_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2611_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__18, &l_Lean_instFromJsonSerialMessage_fromJson___closed__18_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__18);
v___x_2612_ = lean_string_append(v___x_2611_, v___x_2610_);
return v___x_2612_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__21(void){
_start:
{
uint8_t v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; 
v___x_2615_ = 1;
v___x_2616_ = ((lean_object*)(l_Lean_instFromJsonSerialMessage_fromJson___closed__20));
v___x_2617_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2616_, v___x_2615_);
return v___x_2617_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__22(void){
_start:
{
lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; 
v___x_2618_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__21, &l_Lean_instFromJsonSerialMessage_fromJson___closed__21_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__21);
v___x_2619_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__3, &l_Lean_instFromJsonSerialMessage_fromJson___closed__3_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__3);
v___x_2620_ = lean_string_append(v___x_2619_, v___x_2618_);
return v___x_2620_;
}
}
static lean_object* _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__23(void){
_start:
{
lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; 
v___x_2621_ = ((lean_object*)(l_Lean_instFromJsonBaseMessage_fromJson___redArg___closed__9));
v___x_2622_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__22, &l_Lean_instFromJsonSerialMessage_fromJson___closed__22_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__22);
v___x_2623_ = lean_string_append(v___x_2622_, v___x_2621_);
return v___x_2623_;
}
}
LEAN_EXPORT lean_object* l_Lean_instFromJsonSerialMessage_fromJson(lean_object* v_json_2624_){
_start:
{
lean_object* v___x_2625_; lean_object* v___x_2626_; 
v___x_2625_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1));
lean_inc(v_json_2624_);
v___x_2626_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0(v_json_2624_, v___x_2625_);
if (lean_ptr_tag(v___x_2626_) == 0)
{
lean_object* v_a_2627_; lean_object* v___x_2629_; uint8_t v_isShared_2630_; uint8_t v_isSharedCheck_2636_; 
lean_dec(v_json_2624_);
v_a_2627_ = lean_ctor_get(v___x_2626_, 0);
v_isSharedCheck_2636_ = !lean_is_exclusive(v___x_2626_);
if (v_isSharedCheck_2636_ == 0)
{
v___x_2629_ = v___x_2626_;
v_isShared_2630_ = v_isSharedCheck_2636_;
goto v_resetjp_2628_;
}
else
{
lean_inc(v_a_2627_);
lean_dec(v___x_2626_);
v___x_2629_ = lean_box(0);
v_isShared_2630_ = v_isSharedCheck_2636_;
goto v_resetjp_2628_;
}
v_resetjp_2628_:
{
lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2634_; 
v___x_2631_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__5, &l_Lean_instFromJsonSerialMessage_fromJson___closed__5_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__5);
v___x_2632_ = lean_string_append(v___x_2631_, v_a_2627_);
lean_dec(v_a_2627_);
if (v_isShared_2630_ == 0)
{
lean_ctor_set(v___x_2629_, 0, v___x_2632_);
v___x_2634_ = v___x_2629_;
goto v_reusejp_2633_;
}
else
{
lean_object* v_reuseFailAlloc_2635_; 
v_reuseFailAlloc_2635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2635_, 0, v___x_2632_);
v___x_2634_ = v_reuseFailAlloc_2635_;
goto v_reusejp_2633_;
}
v_reusejp_2633_:
{
return v___x_2634_;
}
}
}
else
{
lean_object* v_a_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; 
v_a_2637_ = lean_ctor_get(v___x_2626_, 0);
lean_inc(v_a_2637_);
lean_dec_ref_known(v___x_2626_, 1);
v___x_2638_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2));
lean_inc(v_json_2624_);
v___x_2639_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__1(v_json_2624_, v___x_2638_);
if (lean_ptr_tag(v___x_2639_) == 0)
{
lean_object* v_a_2640_; lean_object* v___x_2642_; uint8_t v_isShared_2643_; uint8_t v_isSharedCheck_2649_; 
lean_dec(v_a_2637_);
lean_dec(v_json_2624_);
v_a_2640_ = lean_ctor_get(v___x_2639_, 0);
v_isSharedCheck_2649_ = !lean_is_exclusive(v___x_2639_);
if (v_isSharedCheck_2649_ == 0)
{
v___x_2642_ = v___x_2639_;
v_isShared_2643_ = v_isSharedCheck_2649_;
goto v_resetjp_2641_;
}
else
{
lean_inc(v_a_2640_);
lean_dec(v___x_2639_);
v___x_2642_ = lean_box(0);
v_isShared_2643_ = v_isSharedCheck_2649_;
goto v_resetjp_2641_;
}
v_resetjp_2641_:
{
lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2647_; 
v___x_2644_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__7, &l_Lean_instFromJsonSerialMessage_fromJson___closed__7_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__7);
v___x_2645_ = lean_string_append(v___x_2644_, v_a_2640_);
lean_dec(v_a_2640_);
if (v_isShared_2643_ == 0)
{
lean_ctor_set(v___x_2642_, 0, v___x_2645_);
v___x_2647_ = v___x_2642_;
goto v_reusejp_2646_;
}
else
{
lean_object* v_reuseFailAlloc_2648_; 
v_reuseFailAlloc_2648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2648_, 0, v___x_2645_);
v___x_2647_ = v_reuseFailAlloc_2648_;
goto v_reusejp_2646_;
}
v_reusejp_2646_:
{
return v___x_2647_;
}
}
}
else
{
lean_object* v_a_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; 
v_a_2650_ = lean_ctor_get(v___x_2639_, 0);
lean_inc(v_a_2650_);
lean_dec_ref_known(v___x_2639_, 1);
v___x_2651_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3));
lean_inc(v_json_2624_);
v___x_2652_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__2(v_json_2624_, v___x_2651_);
if (lean_ptr_tag(v___x_2652_) == 0)
{
lean_object* v_a_2653_; lean_object* v___x_2655_; uint8_t v_isShared_2656_; uint8_t v_isSharedCheck_2662_; 
lean_dec(v_a_2650_);
lean_dec(v_a_2637_);
lean_dec(v_json_2624_);
v_a_2653_ = lean_ctor_get(v___x_2652_, 0);
v_isSharedCheck_2662_ = !lean_is_exclusive(v___x_2652_);
if (v_isSharedCheck_2662_ == 0)
{
v___x_2655_ = v___x_2652_;
v_isShared_2656_ = v_isSharedCheck_2662_;
goto v_resetjp_2654_;
}
else
{
lean_inc(v_a_2653_);
lean_dec(v___x_2652_);
v___x_2655_ = lean_box(0);
v_isShared_2656_ = v_isSharedCheck_2662_;
goto v_resetjp_2654_;
}
v_resetjp_2654_:
{
lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2660_; 
v___x_2657_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__9, &l_Lean_instFromJsonSerialMessage_fromJson___closed__9_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__9);
v___x_2658_ = lean_string_append(v___x_2657_, v_a_2653_);
lean_dec(v_a_2653_);
if (v_isShared_2656_ == 0)
{
lean_ctor_set(v___x_2655_, 0, v___x_2658_);
v___x_2660_ = v___x_2655_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2661_; 
v_reuseFailAlloc_2661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2661_, 0, v___x_2658_);
v___x_2660_ = v_reuseFailAlloc_2661_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
return v___x_2660_;
}
}
}
else
{
lean_object* v_a_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; 
v_a_2663_ = lean_ctor_get(v___x_2652_, 0);
lean_inc(v_a_2663_);
lean_dec_ref_known(v___x_2652_, 1);
v___x_2664_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4));
lean_inc(v_json_2624_);
v___x_2665_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3(v_json_2624_, v___x_2664_);
if (lean_ptr_tag(v___x_2665_) == 0)
{
lean_object* v_a_2666_; lean_object* v___x_2668_; uint8_t v_isShared_2669_; uint8_t v_isSharedCheck_2675_; 
lean_dec(v_a_2663_);
lean_dec(v_a_2650_);
lean_dec(v_a_2637_);
lean_dec(v_json_2624_);
v_a_2666_ = lean_ctor_get(v___x_2665_, 0);
v_isSharedCheck_2675_ = !lean_is_exclusive(v___x_2665_);
if (v_isSharedCheck_2675_ == 0)
{
v___x_2668_ = v___x_2665_;
v_isShared_2669_ = v_isSharedCheck_2675_;
goto v_resetjp_2667_;
}
else
{
lean_inc(v_a_2666_);
lean_dec(v___x_2665_);
v___x_2668_ = lean_box(0);
v_isShared_2669_ = v_isSharedCheck_2675_;
goto v_resetjp_2667_;
}
v_resetjp_2667_:
{
lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2673_; 
v___x_2670_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__11, &l_Lean_instFromJsonSerialMessage_fromJson___closed__11_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__11);
v___x_2671_ = lean_string_append(v___x_2670_, v_a_2666_);
lean_dec(v_a_2666_);
if (v_isShared_2669_ == 0)
{
lean_ctor_set(v___x_2668_, 0, v___x_2671_);
v___x_2673_ = v___x_2668_;
goto v_reusejp_2672_;
}
else
{
lean_object* v_reuseFailAlloc_2674_; 
v_reuseFailAlloc_2674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2674_, 0, v___x_2671_);
v___x_2673_ = v_reuseFailAlloc_2674_;
goto v_reusejp_2672_;
}
v_reusejp_2672_:
{
return v___x_2673_;
}
}
}
else
{
lean_object* v_a_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; 
v_a_2676_ = lean_ctor_get(v___x_2665_, 0);
lean_inc(v_a_2676_);
lean_dec_ref_known(v___x_2665_, 1);
v___x_2677_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5));
lean_inc(v_json_2624_);
v___x_2678_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__4(v_json_2624_, v___x_2677_);
if (lean_ptr_tag(v___x_2678_) == 0)
{
lean_object* v_a_2679_; lean_object* v___x_2681_; uint8_t v_isShared_2682_; uint8_t v_isSharedCheck_2688_; 
lean_dec(v_a_2676_);
lean_dec(v_a_2663_);
lean_dec(v_a_2650_);
lean_dec(v_a_2637_);
lean_dec(v_json_2624_);
v_a_2679_ = lean_ctor_get(v___x_2678_, 0);
v_isSharedCheck_2688_ = !lean_is_exclusive(v___x_2678_);
if (v_isSharedCheck_2688_ == 0)
{
v___x_2681_ = v___x_2678_;
v_isShared_2682_ = v_isSharedCheck_2688_;
goto v_resetjp_2680_;
}
else
{
lean_inc(v_a_2679_);
lean_dec(v___x_2678_);
v___x_2681_ = lean_box(0);
v_isShared_2682_ = v_isSharedCheck_2688_;
goto v_resetjp_2680_;
}
v_resetjp_2680_:
{
lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2686_; 
v___x_2683_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__13, &l_Lean_instFromJsonSerialMessage_fromJson___closed__13_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__13);
v___x_2684_ = lean_string_append(v___x_2683_, v_a_2679_);
lean_dec(v_a_2679_);
if (v_isShared_2682_ == 0)
{
lean_ctor_set(v___x_2681_, 0, v___x_2684_);
v___x_2686_ = v___x_2681_;
goto v_reusejp_2685_;
}
else
{
lean_object* v_reuseFailAlloc_2687_; 
v_reuseFailAlloc_2687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2687_, 0, v___x_2684_);
v___x_2686_ = v_reuseFailAlloc_2687_;
goto v_reusejp_2685_;
}
v_reusejp_2685_:
{
return v___x_2686_;
}
}
}
else
{
lean_object* v_a_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; 
v_a_2689_ = lean_ctor_get(v___x_2678_, 0);
lean_inc(v_a_2689_);
lean_dec_ref_known(v___x_2678_, 1);
v___x_2690_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6));
lean_inc(v_json_2624_);
v___x_2691_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__3(v_json_2624_, v___x_2690_);
if (lean_ptr_tag(v___x_2691_) == 0)
{
lean_object* v_a_2692_; lean_object* v___x_2694_; uint8_t v_isShared_2695_; uint8_t v_isSharedCheck_2701_; 
lean_dec(v_a_2689_);
lean_dec(v_a_2676_);
lean_dec(v_a_2663_);
lean_dec(v_a_2650_);
lean_dec(v_a_2637_);
lean_dec(v_json_2624_);
v_a_2692_ = lean_ctor_get(v___x_2691_, 0);
v_isSharedCheck_2701_ = !lean_is_exclusive(v___x_2691_);
if (v_isSharedCheck_2701_ == 0)
{
v___x_2694_ = v___x_2691_;
v_isShared_2695_ = v_isSharedCheck_2701_;
goto v_resetjp_2693_;
}
else
{
lean_inc(v_a_2692_);
lean_dec(v___x_2691_);
v___x_2694_ = lean_box(0);
v_isShared_2695_ = v_isSharedCheck_2701_;
goto v_resetjp_2693_;
}
v_resetjp_2693_:
{
lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2699_; 
v___x_2696_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__15, &l_Lean_instFromJsonSerialMessage_fromJson___closed__15_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__15);
v___x_2697_ = lean_string_append(v___x_2696_, v_a_2692_);
lean_dec(v_a_2692_);
if (v_isShared_2695_ == 0)
{
lean_ctor_set(v___x_2694_, 0, v___x_2697_);
v___x_2699_ = v___x_2694_;
goto v_reusejp_2698_;
}
else
{
lean_object* v_reuseFailAlloc_2700_; 
v_reuseFailAlloc_2700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2700_, 0, v___x_2697_);
v___x_2699_ = v_reuseFailAlloc_2700_;
goto v_reusejp_2698_;
}
v_reusejp_2698_:
{
return v___x_2699_;
}
}
}
else
{
lean_object* v_a_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; 
v_a_2702_ = lean_ctor_get(v___x_2691_, 0);
lean_inc(v_a_2702_);
lean_dec_ref_known(v___x_2691_, 1);
v___x_2703_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7));
lean_inc(v_json_2624_);
v___x_2704_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0(v_json_2624_, v___x_2703_);
if (lean_ptr_tag(v___x_2704_) == 0)
{
lean_object* v_a_2705_; lean_object* v___x_2707_; uint8_t v_isShared_2708_; uint8_t v_isSharedCheck_2714_; 
lean_dec(v_a_2702_);
lean_dec(v_a_2689_);
lean_dec(v_a_2676_);
lean_dec(v_a_2663_);
lean_dec(v_a_2650_);
lean_dec(v_a_2637_);
lean_dec(v_json_2624_);
v_a_2705_ = lean_ctor_get(v___x_2704_, 0);
v_isSharedCheck_2714_ = !lean_is_exclusive(v___x_2704_);
if (v_isSharedCheck_2714_ == 0)
{
v___x_2707_ = v___x_2704_;
v_isShared_2708_ = v_isSharedCheck_2714_;
goto v_resetjp_2706_;
}
else
{
lean_inc(v_a_2705_);
lean_dec(v___x_2704_);
v___x_2707_ = lean_box(0);
v_isShared_2708_ = v_isSharedCheck_2714_;
goto v_resetjp_2706_;
}
v_resetjp_2706_:
{
lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2712_; 
v___x_2709_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__17, &l_Lean_instFromJsonSerialMessage_fromJson___closed__17_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__17);
v___x_2710_ = lean_string_append(v___x_2709_, v_a_2705_);
lean_dec(v_a_2705_);
if (v_isShared_2708_ == 0)
{
lean_ctor_set(v___x_2707_, 0, v___x_2710_);
v___x_2712_ = v___x_2707_;
goto v_reusejp_2711_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v___x_2710_);
v___x_2712_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2711_;
}
v_reusejp_2711_:
{
return v___x_2712_;
}
}
}
else
{
lean_object* v_a_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; 
v_a_2715_ = lean_ctor_get(v___x_2704_, 0);
lean_inc(v_a_2715_);
lean_dec_ref_known(v___x_2704_, 1);
v___x_2716_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8));
lean_inc(v_json_2624_);
v___x_2717_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__0(v_json_2624_, v___x_2716_);
if (lean_ptr_tag(v___x_2717_) == 0)
{
lean_object* v_a_2718_; lean_object* v___x_2720_; uint8_t v_isShared_2721_; uint8_t v_isSharedCheck_2727_; 
lean_dec(v_a_2715_);
lean_dec(v_a_2702_);
lean_dec(v_a_2689_);
lean_dec(v_a_2676_);
lean_dec(v_a_2663_);
lean_dec(v_a_2650_);
lean_dec(v_a_2637_);
lean_dec(v_json_2624_);
v_a_2718_ = lean_ctor_get(v___x_2717_, 0);
v_isSharedCheck_2727_ = !lean_is_exclusive(v___x_2717_);
if (v_isSharedCheck_2727_ == 0)
{
v___x_2720_ = v___x_2717_;
v_isShared_2721_ = v_isSharedCheck_2727_;
goto v_resetjp_2719_;
}
else
{
lean_inc(v_a_2718_);
lean_dec(v___x_2717_);
v___x_2720_ = lean_box(0);
v_isShared_2721_ = v_isSharedCheck_2727_;
goto v_resetjp_2719_;
}
v_resetjp_2719_:
{
lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2725_; 
v___x_2722_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__19, &l_Lean_instFromJsonSerialMessage_fromJson___closed__19_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__19);
v___x_2723_ = lean_string_append(v___x_2722_, v_a_2718_);
lean_dec(v_a_2718_);
if (v_isShared_2721_ == 0)
{
lean_ctor_set(v___x_2720_, 0, v___x_2723_);
v___x_2725_ = v___x_2720_;
goto v_reusejp_2724_;
}
else
{
lean_object* v_reuseFailAlloc_2726_; 
v_reuseFailAlloc_2726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2726_, 0, v___x_2723_);
v___x_2725_ = v_reuseFailAlloc_2726_;
goto v_reusejp_2724_;
}
v_reusejp_2724_:
{
return v___x_2725_;
}
}
}
else
{
lean_object* v_a_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; 
v_a_2728_ = lean_ctor_get(v___x_2717_, 0);
lean_inc(v_a_2728_);
lean_dec_ref_known(v___x_2717_, 1);
v___x_2729_ = ((lean_object*)(l_Lean_instToJsonSerialMessage_toJson___closed__0));
v___x_2730_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_instFromJsonSerialMessage_fromJson_spec__5(v_json_2624_, v___x_2729_);
if (lean_ptr_tag(v___x_2730_) == 0)
{
lean_object* v_a_2731_; lean_object* v___x_2733_; uint8_t v_isShared_2734_; uint8_t v_isSharedCheck_2740_; 
lean_dec(v_a_2728_);
lean_dec(v_a_2715_);
lean_dec(v_a_2702_);
lean_dec(v_a_2689_);
lean_dec(v_a_2676_);
lean_dec(v_a_2663_);
lean_dec(v_a_2650_);
lean_dec(v_a_2637_);
v_a_2731_ = lean_ctor_get(v___x_2730_, 0);
v_isSharedCheck_2740_ = !lean_is_exclusive(v___x_2730_);
if (v_isSharedCheck_2740_ == 0)
{
v___x_2733_ = v___x_2730_;
v_isShared_2734_ = v_isSharedCheck_2740_;
goto v_resetjp_2732_;
}
else
{
lean_inc(v_a_2731_);
lean_dec(v___x_2730_);
v___x_2733_ = lean_box(0);
v_isShared_2734_ = v_isSharedCheck_2740_;
goto v_resetjp_2732_;
}
v_resetjp_2732_:
{
lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2738_; 
v___x_2735_ = lean_obj_once(&l_Lean_instFromJsonSerialMessage_fromJson___closed__23, &l_Lean_instFromJsonSerialMessage_fromJson___closed__23_once, _init_l_Lean_instFromJsonSerialMessage_fromJson___closed__23);
v___x_2736_ = lean_string_append(v___x_2735_, v_a_2731_);
lean_dec(v_a_2731_);
if (v_isShared_2734_ == 0)
{
lean_ctor_set(v___x_2733_, 0, v___x_2736_);
v___x_2738_ = v___x_2733_;
goto v_reusejp_2737_;
}
else
{
lean_object* v_reuseFailAlloc_2739_; 
v_reuseFailAlloc_2739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2739_, 0, v___x_2736_);
v___x_2738_ = v_reuseFailAlloc_2739_;
goto v_reusejp_2737_;
}
v_reusejp_2737_:
{
return v___x_2738_;
}
}
}
else
{
lean_object* v_a_2741_; lean_object* v___x_2743_; uint8_t v_isShared_2744_; uint8_t v_isSharedCheck_2753_; 
v_a_2741_ = lean_ctor_get(v___x_2730_, 0);
v_isSharedCheck_2753_ = !lean_is_exclusive(v___x_2730_);
if (v_isSharedCheck_2753_ == 0)
{
v___x_2743_ = v___x_2730_;
v_isShared_2744_ = v_isSharedCheck_2753_;
goto v_resetjp_2742_;
}
else
{
lean_inc(v_a_2741_);
lean_dec(v___x_2730_);
v___x_2743_ = lean_box(0);
v_isShared_2744_ = v_isSharedCheck_2753_;
goto v_resetjp_2742_;
}
v_resetjp_2742_:
{
lean_object* v___x_2745_; uint8_t v___x_2746_; uint8_t v___x_2747_; uint8_t v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2751_; 
v___x_2745_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2745_, 0, v_a_2637_);
lean_ctor_set(v___x_2745_, 1, v_a_2650_);
lean_ctor_set(v___x_2745_, 2, v_a_2663_);
lean_ctor_set(v___x_2745_, 3, v_a_2715_);
lean_ctor_set(v___x_2745_, 4, v_a_2728_);
v___x_2746_ = lean_unbox(v_a_2676_);
lean_dec(v_a_2676_);
lean_ctor_set_uint8(v___x_2745_, sizeof(void*)*5, v___x_2746_);
v___x_2747_ = lean_unbox(v_a_2689_);
lean_dec(v_a_2689_);
lean_ctor_set_uint8(v___x_2745_, sizeof(void*)*5 + 1, v___x_2747_);
v___x_2748_ = lean_unbox(v_a_2702_);
lean_dec(v_a_2702_);
lean_ctor_set_uint8(v___x_2745_, sizeof(void*)*5 + 2, v___x_2748_);
v___x_2749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2749_, 0, v___x_2745_);
lean_ctor_set(v___x_2749_, 1, v_a_2741_);
if (v_isShared_2744_ == 0)
{
lean_ctor_set(v___x_2743_, 0, v___x_2749_);
v___x_2751_ = v___x_2743_;
goto v_reusejp_2750_;
}
else
{
lean_object* v_reuseFailAlloc_2752_; 
v_reuseFailAlloc_2752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2752_, 0, v___x_2749_);
v___x_2751_ = v_reuseFailAlloc_2752_;
goto v_reusejp_2750_;
}
v_reusejp_2750_:
{
return v___x_2751_;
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
}
}
LEAN_EXPORT lean_object* l_Lean_kindOfErrorName(lean_object* v_errorName_2758_){
_start:
{
lean_object* v___x_2759_; lean_object* v___x_2760_; 
v___x_2759_ = ((lean_object*)(l_Lean_errorNameSuffix___closed__0));
v___x_2760_ = l_Lean_Name_str___override(v_errorName_2758_, v___x_2759_);
return v___x_2760_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_tagWithErrorName(lean_object* v_msg_2761_, lean_object* v_name_2762_){
_start:
{
lean_object* v___x_2763_; lean_object* v___x_2764_; 
v___x_2763_ = l_Lean_kindOfErrorName(v_name_2762_);
v___x_2764_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2764_, 0, v___x_2763_);
lean_ctor_set(v___x_2764_, 1, v_msg_2761_);
return v___x_2764_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix(lean_object* v_a_2766_){
_start:
{
switch(lean_obj_tag(v_a_2766_))
{
case 0:
{
return v_a_2766_;
}
case 1:
{
lean_object* v_pre_2767_; lean_object* v_str_2768_; lean_object* v_p_x27_2769_; uint8_t v___x_2770_; 
v_pre_2767_ = lean_ctor_get(v_a_2766_, 0);
lean_inc(v_pre_2767_);
v_str_2768_ = lean_ctor_get(v_a_2766_, 1);
lean_inc_ref(v_str_2768_);
lean_dec_ref_known(v_a_2766_, 2);
v_p_x27_2769_ = l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix(v_pre_2767_);
v___x_2770_ = l_Lean_Name_isAnonymous(v_p_x27_2769_);
if (v___x_2770_ == 0)
{
lean_object* v___x_2771_; 
v___x_2771_ = l_Lean_Name_str___override(v_p_x27_2769_, v_str_2768_);
return v___x_2771_;
}
else
{
lean_object* v___x_2772_; uint8_t v___x_2773_; 
v___x_2772_ = ((lean_object*)(l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix___closed__0));
v___x_2773_ = lean_string_dec_eq(v_str_2768_, v___x_2772_);
if (v___x_2773_ == 0)
{
lean_object* v___x_2774_; 
v___x_2774_ = l_Lean_Name_str___override(v_p_x27_2769_, v_str_2768_);
return v___x_2774_;
}
else
{
lean_object* v___x_2775_; 
lean_dec(v_p_x27_2769_);
lean_dec_ref(v_str_2768_);
v___x_2775_ = lean_box(0);
return v___x_2775_;
}
}
}
case 2:
{
lean_object* v_pre_2776_; lean_object* v_i_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; 
v_pre_2776_ = lean_ctor_get(v_a_2766_, 0);
lean_inc(v_pre_2776_);
v_i_2777_ = lean_ctor_get(v_a_2766_, 1);
lean_inc(v_i_2777_);
lean_dec_ref_known(v_a_2766_, 2);
v___x_2778_ = l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix(v_pre_2776_);
v___x_2779_ = l_Lean_Name_num___override(v___x_2778_, v_i_2777_);
return v___x_2779_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_stripNestedTags(lean_object* v_x_2780_){
_start:
{
switch(lean_ptr_tag(v_x_2780_))
{
case 4:
{
lean_object* v_a_2781_; lean_object* v_a_2782_; lean_object* v___x_2784_; uint8_t v_isShared_2785_; uint8_t v_isSharedCheck_2790_; 
v_a_2781_ = lean_ctor_get(v_x_2780_, 0);
v_a_2782_ = lean_ctor_get(v_x_2780_, 1);
v_isSharedCheck_2790_ = !lean_is_exclusive(v_x_2780_);
if (v_isSharedCheck_2790_ == 0)
{
v___x_2784_ = v_x_2780_;
v_isShared_2785_ = v_isSharedCheck_2790_;
goto v_resetjp_2783_;
}
else
{
lean_inc(v_a_2782_);
lean_inc(v_a_2781_);
lean_dec(v_x_2780_);
v___x_2784_ = lean_box(0);
v_isShared_2785_ = v_isSharedCheck_2790_;
goto v_resetjp_2783_;
}
v_resetjp_2783_:
{
lean_object* v___x_2786_; lean_object* v___x_2788_; 
v___x_2786_ = l_Lean_MessageData_stripNestedTags(v_a_2782_);
if (v_isShared_2785_ == 0)
{
lean_ctor_set(v___x_2784_, 1, v___x_2786_);
v___x_2788_ = v___x_2784_;
goto v_reusejp_2787_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v_a_2781_);
lean_ctor_set(v_reuseFailAlloc_2789_, 1, v___x_2786_);
v___x_2788_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2787_;
}
v_reusejp_2787_:
{
return v___x_2788_;
}
}
}
case 5:
{
lean_object* v_a_2791_; lean_object* v_a_2792_; lean_object* v___x_2794_; uint8_t v_isShared_2795_; uint8_t v_isSharedCheck_2800_; 
v_a_2791_ = lean_ctor_get(v_x_2780_, 0);
v_a_2792_ = lean_ctor_get(v_x_2780_, 1);
v_isSharedCheck_2800_ = !lean_is_exclusive(v_x_2780_);
if (v_isSharedCheck_2800_ == 0)
{
v___x_2794_ = v_x_2780_;
v_isShared_2795_ = v_isSharedCheck_2800_;
goto v_resetjp_2793_;
}
else
{
lean_inc(v_a_2792_);
lean_inc(v_a_2791_);
lean_dec(v_x_2780_);
v___x_2794_ = lean_box(0);
v_isShared_2795_ = v_isSharedCheck_2800_;
goto v_resetjp_2793_;
}
v_resetjp_2793_:
{
lean_object* v___x_2796_; lean_object* v___x_2798_; 
v___x_2796_ = l_Lean_MessageData_stripNestedTags(v_a_2792_);
if (v_isShared_2795_ == 0)
{
lean_ctor_set(v___x_2794_, 1, v___x_2796_);
v___x_2798_ = v___x_2794_;
goto v_reusejp_2797_;
}
else
{
lean_object* v_reuseFailAlloc_2799_; 
v_reuseFailAlloc_2799_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2799_, 0, v_a_2791_);
lean_ctor_set(v_reuseFailAlloc_2799_, 1, v___x_2796_);
v___x_2798_ = v_reuseFailAlloc_2799_;
goto v_reusejp_2797_;
}
v_reusejp_2797_:
{
return v___x_2798_;
}
}
}
case 9:
{
lean_object* v_a_2801_; lean_object* v_a_2802_; lean_object* v___x_2804_; uint8_t v_isShared_2805_; uint8_t v_isSharedCheck_2810_; 
v_a_2801_ = lean_ctor_get(v_x_2780_, 0);
v_a_2802_ = lean_ctor_get(v_x_2780_, 1);
v_isSharedCheck_2810_ = !lean_is_exclusive(v_x_2780_);
if (v_isSharedCheck_2810_ == 0)
{
v___x_2804_ = v_x_2780_;
v_isShared_2805_ = v_isSharedCheck_2810_;
goto v_resetjp_2803_;
}
else
{
lean_inc(v_a_2802_);
lean_inc(v_a_2801_);
lean_dec(v_x_2780_);
v___x_2804_ = lean_box(0);
v_isShared_2805_ = v_isSharedCheck_2810_;
goto v_resetjp_2803_;
}
v_resetjp_2803_:
{
lean_object* v___x_2806_; lean_object* v___x_2808_; 
v___x_2806_ = l___private_Lean_Message_0__Lean_MessageData_stripNestedTags_stripNestedNamePrefix(v_a_2801_);
if (v_isShared_2805_ == 0)
{
lean_ctor_set(v___x_2804_, 0, v___x_2806_);
v___x_2808_ = v___x_2804_;
goto v_reusejp_2807_;
}
else
{
lean_object* v_reuseFailAlloc_2809_; 
v_reuseFailAlloc_2809_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2809_, 0, v___x_2806_);
lean_ctor_set(v_reuseFailAlloc_2809_, 1, v_a_2802_);
v___x_2808_ = v_reuseFailAlloc_2809_;
goto v_reusejp_2807_;
}
v_reusejp_2807_:
{
return v___x_2808_;
}
}
}
case 12:
{
lean_object* v_a_2811_; lean_object* v_a_2812_; lean_object* v___x_2814_; uint8_t v_isShared_2815_; uint8_t v_isSharedCheck_2820_; 
v_a_2811_ = lean_ctor_get(v_x_2780_, 0);
v_a_2812_ = lean_ctor_get(v_x_2780_, 1);
v_isSharedCheck_2820_ = !lean_is_exclusive(v_x_2780_);
if (v_isSharedCheck_2820_ == 0)
{
v___x_2814_ = v_x_2780_;
v_isShared_2815_ = v_isSharedCheck_2820_;
goto v_resetjp_2813_;
}
else
{
lean_inc(v_a_2812_);
lean_inc(v_a_2811_);
lean_dec(v_x_2780_);
v___x_2814_ = lean_box(0);
v_isShared_2815_ = v_isSharedCheck_2820_;
goto v_resetjp_2813_;
}
v_resetjp_2813_:
{
lean_object* v___x_2816_; lean_object* v___x_2818_; 
v___x_2816_ = l_Lean_MessageData_stripNestedTags(v_a_2812_);
if (v_isShared_2815_ == 0)
{
lean_ctor_set(v___x_2814_, 1, v___x_2816_);
v___x_2818_ = v___x_2814_;
goto v_reusejp_2817_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v_a_2811_);
lean_ctor_set(v_reuseFailAlloc_2819_, 1, v___x_2816_);
v___x_2818_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2817_;
}
v_reusejp_2817_:
{
return v___x_2818_;
}
}
}
default: 
{
return v_x_2780_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_errorNameOfKind_x3f(lean_object* v_x_2821_){
_start:
{
if (lean_obj_tag(v_x_2821_) == 1)
{
lean_object* v_pre_2822_; lean_object* v_str_2823_; lean_object* v___x_2824_; uint8_t v___x_2825_; 
v_pre_2822_ = lean_ctor_get(v_x_2821_, 0);
v_str_2823_ = lean_ctor_get(v_x_2821_, 1);
v___x_2824_ = ((lean_object*)(l_Lean_errorNameSuffix___closed__0));
v___x_2825_ = lean_string_dec_eq(v_str_2823_, v___x_2824_);
if (v___x_2825_ == 0)
{
lean_object* v___x_2826_; 
v___x_2826_ = lean_box(0);
return v___x_2826_;
}
else
{
lean_object* v___x_2827_; 
lean_inc(v_pre_2822_);
v___x_2827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2827_, 0, v_pre_2822_);
return v___x_2827_;
}
}
else
{
lean_object* v___x_2828_; 
v___x_2828_ = lean_box(0);
return v___x_2828_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_errorNameOfKind_x3f___boxed(lean_object* v_x_2829_){
_start:
{
lean_object* v_res_2830_; 
v_res_2830_ = l_Lean_errorNameOfKind_x3f(v_x_2829_);
lean_dec(v_x_2829_);
return v_res_2830_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_errorName_x3f(lean_object* v_msg_2831_){
_start:
{
lean_object* v___x_2832_; lean_object* v___x_2833_; 
v___x_2832_ = l_Lean_MessageData_kind(v_msg_2831_);
v___x_2833_ = l_Lean_errorNameOfKind_x3f(v___x_2832_);
lean_dec(v___x_2832_);
return v___x_2833_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_errorName_x3f___boxed(lean_object* v_msg_2834_){
_start:
{
lean_object* v_res_2835_; 
v_res_2835_ = l_Lean_MessageData_errorName_x3f(v_msg_2834_);
lean_dec_ref(v_msg_2834_);
return v_res_2835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_errorName_x3f(lean_object* v_msg_2836_){
_start:
{
lean_object* v_data_2837_; lean_object* v___x_2838_; 
v_data_2837_ = lean_ctor_get(v_msg_2836_, 4);
v___x_2838_ = l_Lean_MessageData_errorName_x3f(v_data_2837_);
return v___x_2838_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_errorName_x3f___boxed(lean_object* v_msg_2839_){
_start:
{
lean_object* v_res_2840_; 
v_res_2840_ = l_Lean_Message_errorName_x3f(v_msg_2839_);
lean_dec_ref(v_msg_2839_);
return v_res_2840_;
}
}
LEAN_EXPORT lean_object* l_Lean_SerialMessage_toMessage(lean_object* v_msg_2841_){
_start:
{
lean_object* v_toBaseMessage_2842_; lean_object* v_fileName_2843_; lean_object* v_pos_2844_; lean_object* v_endPos_2845_; uint8_t v_keepFullRange_2846_; uint8_t v_severity_2847_; uint8_t v_isSilent_2848_; lean_object* v_caption_2849_; lean_object* v_data_2850_; lean_object* v___x_2852_; uint8_t v_isShared_2853_; uint8_t v_isSharedCheck_2859_; 
v_toBaseMessage_2842_ = lean_ctor_get(v_msg_2841_, 0);
lean_inc_ref(v_toBaseMessage_2842_);
lean_dec_ref(v_msg_2841_);
v_fileName_2843_ = lean_ctor_get(v_toBaseMessage_2842_, 0);
v_pos_2844_ = lean_ctor_get(v_toBaseMessage_2842_, 1);
v_endPos_2845_ = lean_ctor_get(v_toBaseMessage_2842_, 2);
v_keepFullRange_2846_ = lean_ctor_get_uint8(v_toBaseMessage_2842_, sizeof(void*)*5);
v_severity_2847_ = lean_ctor_get_uint8(v_toBaseMessage_2842_, sizeof(void*)*5 + 1);
v_isSilent_2848_ = lean_ctor_get_uint8(v_toBaseMessage_2842_, sizeof(void*)*5 + 2);
v_caption_2849_ = lean_ctor_get(v_toBaseMessage_2842_, 3);
v_data_2850_ = lean_ctor_get(v_toBaseMessage_2842_, 4);
v_isSharedCheck_2859_ = !lean_is_exclusive(v_toBaseMessage_2842_);
if (v_isSharedCheck_2859_ == 0)
{
v___x_2852_ = v_toBaseMessage_2842_;
v_isShared_2853_ = v_isSharedCheck_2859_;
goto v_resetjp_2851_;
}
else
{
lean_inc(v_data_2850_);
lean_inc(v_caption_2849_);
lean_inc(v_endPos_2845_);
lean_inc(v_pos_2844_);
lean_inc(v_fileName_2843_);
lean_dec(v_toBaseMessage_2842_);
v___x_2852_ = lean_box(0);
v_isShared_2853_ = v_isSharedCheck_2859_;
goto v_resetjp_2851_;
}
v_resetjp_2851_:
{
lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2857_; 
v___x_2854_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2854_, 0, v_data_2850_);
v___x_2855_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2855_, 0, v___x_2854_);
if (v_isShared_2853_ == 0)
{
lean_ctor_set(v___x_2852_, 4, v___x_2855_);
v___x_2857_ = v___x_2852_;
goto v_reusejp_2856_;
}
else
{
lean_object* v_reuseFailAlloc_2858_; 
v_reuseFailAlloc_2858_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_2858_, 0, v_fileName_2843_);
lean_ctor_set(v_reuseFailAlloc_2858_, 1, v_pos_2844_);
lean_ctor_set(v_reuseFailAlloc_2858_, 2, v_endPos_2845_);
lean_ctor_set(v_reuseFailAlloc_2858_, 3, v_caption_2849_);
lean_ctor_set(v_reuseFailAlloc_2858_, 4, v___x_2855_);
lean_ctor_set_uint8(v_reuseFailAlloc_2858_, sizeof(void*)*5, v_keepFullRange_2846_);
lean_ctor_set_uint8(v_reuseFailAlloc_2858_, sizeof(void*)*5 + 1, v_severity_2847_);
lean_ctor_set_uint8(v_reuseFailAlloc_2858_, sizeof(void*)*5 + 2, v_isSilent_2848_);
v___x_2857_ = v_reuseFailAlloc_2858_;
goto v_reusejp_2856_;
}
v_reusejp_2856_:
{
return v___x_2857_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SerialMessage_toString(lean_object* v_msg_2865_, uint8_t v_includeEndPos_2866_){
_start:
{
lean_object* v___y_2868_; lean_object* v___y_2872_; uint32_t v___y_2873_; lean_object* v___y_2877_; lean_object* v_str_2880_; lean_object* v_toBaseMessage_2889_; lean_object* v_kind_2890_; lean_object* v_fileName_2891_; lean_object* v_pos_2892_; lean_object* v_endPos_2893_; uint8_t v_severity_2894_; lean_object* v_caption_2895_; lean_object* v_data_2896_; lean_object* v___y_2898_; lean_object* v_str_2899_; lean_object* v___y_2907_; 
v_toBaseMessage_2889_ = lean_ctor_get(v_msg_2865_, 0);
lean_inc_ref(v_toBaseMessage_2889_);
v_kind_2890_ = lean_ctor_get(v_msg_2865_, 1);
lean_inc(v_kind_2890_);
lean_dec_ref(v_msg_2865_);
v_fileName_2891_ = lean_ctor_get(v_toBaseMessage_2889_, 0);
lean_inc_ref(v_fileName_2891_);
v_pos_2892_ = lean_ctor_get(v_toBaseMessage_2889_, 1);
lean_inc_ref(v_pos_2892_);
v_endPos_2893_ = lean_ctor_get(v_toBaseMessage_2889_, 2);
lean_inc(v_endPos_2893_);
v_severity_2894_ = lean_ctor_get_uint8(v_toBaseMessage_2889_, sizeof(void*)*5 + 1);
v_caption_2895_ = lean_ctor_get(v_toBaseMessage_2889_, 3);
lean_inc_ref(v_caption_2895_);
v_data_2896_ = lean_ctor_get(v_toBaseMessage_2889_, 4);
lean_inc(v_data_2896_);
lean_dec_ref(v_toBaseMessage_2889_);
if (v_includeEndPos_2866_ == 0)
{
lean_object* v___x_2913_; 
lean_dec(v_endPos_2893_);
v___x_2913_ = lean_box(0);
v___y_2907_ = v___x_2913_;
goto v___jp_2906_;
}
else
{
v___y_2907_ = v_endPos_2893_;
goto v___jp_2906_;
}
v___jp_2867_:
{
lean_object* v___x_2869_; lean_object* v_str_2870_; 
v___x_2869_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__0));
v_str_2870_ = lean_string_append(v___y_2868_, v___x_2869_);
return v_str_2870_;
}
v___jp_2871_:
{
uint32_t v___x_2874_; uint8_t v___x_2875_; 
v___x_2874_ = 10;
v___x_2875_ = lean_uint32_dec_eq(v___y_2873_, v___x_2874_);
if (v___x_2875_ == 0)
{
v___y_2868_ = v___y_2872_;
goto v___jp_2867_;
}
else
{
return v___y_2872_;
}
}
v___jp_2876_:
{
uint32_t v___x_2878_; 
v___x_2878_ = 65;
v___y_2872_ = v___y_2877_;
v___y_2873_ = v___x_2878_;
goto v___jp_2871_;
}
v___jp_2879_:
{
lean_object* v___x_2881_; lean_object* v___x_2882_; uint8_t v___x_2883_; 
v___x_2881_ = lean_string_utf8_byte_size(v_str_2880_);
v___x_2882_ = lean_unsigned_to_nat(0u);
v___x_2883_ = lean_nat_dec_eq(v___x_2881_, v___x_2882_);
if (v___x_2883_ == 0)
{
lean_object* v___x_2884_; lean_object* v___x_2885_; 
lean_inc_ref(v_str_2880_);
v___x_2884_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2884_, 0, v_str_2880_);
lean_ctor_set(v___x_2884_, 1, v___x_2882_);
lean_ctor_set(v___x_2884_, 2, v___x_2881_);
v___x_2885_ = l_String_Slice_Pos_prev_x3f(v___x_2884_, v___x_2881_);
lean_dec_ref_known(v___x_2884_, 3);
if (!lean_is_scalar(v___x_2885_))
{
lean_object* v_val_2886_; uint8_t v_decide_2887_; 
v_val_2886_ = lean_ctor_get(v___x_2885_, 0);
lean_inc(v_val_2886_);
lean_dec_ref_known(v___x_2885_, 1);
v_decide_2887_ = lean_nat_dec_eq(v_val_2886_, v___x_2881_);
if (v_decide_2887_ == 0)
{
uint32_t v___x_2888_; 
v___x_2888_ = lean_string_utf8_get_fast(v_str_2880_, v_val_2886_);
lean_dec(v_val_2886_);
v___y_2872_ = v_str_2880_;
v___y_2873_ = v___x_2888_;
goto v___jp_2871_;
}
else
{
lean_dec(v_val_2886_);
v___y_2877_ = v_str_2880_;
goto v___jp_2876_;
}
}
else
{
v___y_2877_ = v_str_2880_;
goto v___jp_2876_;
}
}
else
{
v___y_2868_ = v_str_2880_;
goto v___jp_2867_;
}
}
v___jp_2897_:
{
switch(v_severity_2894_)
{
case 0:
{
lean_dec(v___y_2898_);
lean_dec_ref(v_pos_2892_);
lean_dec_ref(v_fileName_2891_);
lean_dec(v_kind_2890_);
v_str_2880_ = v_str_2899_;
goto v___jp_2879_;
}
case 1:
{
lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v_str_2902_; 
v___x_2900_ = ((lean_object*)(l_Lean_SerialMessage_toString___closed__0));
v___x_2901_ = l_Lean_errorNameOfKind_x3f(v_kind_2890_);
lean_dec(v_kind_2890_);
v_str_2902_ = l_Lean_mkErrorStringWithPos(v_fileName_2891_, v_pos_2892_, v_str_2899_, v___y_2898_, v___x_2900_, v___x_2901_);
lean_dec(v___y_2898_);
lean_dec_ref(v_str_2899_);
lean_dec_ref(v_pos_2892_);
v_str_2880_ = v_str_2902_;
goto v___jp_2879_;
}
case 2:
{
lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v_str_2905_; 
v___x_2903_ = ((lean_object*)(l_Lean_SerialMessage_toString___closed__1));
v___x_2904_ = l_Lean_errorNameOfKind_x3f(v_kind_2890_);
lean_dec(v_kind_2890_);
v_str_2905_ = l_Lean_mkErrorStringWithPos(v_fileName_2891_, v_pos_2892_, v_str_2899_, v___y_2898_, v___x_2903_, v___x_2904_);
lean_dec(v___y_2898_);
lean_dec_ref(v_str_2899_);
lean_dec_ref(v_pos_2892_);
v_str_2880_ = v_str_2905_;
goto v___jp_2879_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_2906_:
{
lean_object* v___x_2908_; uint8_t v___x_2909_; 
v___x_2908_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__2));
v___x_2909_ = lean_string_dec_eq(v_caption_2895_, v___x_2908_);
if (v___x_2909_ == 0)
{
lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v_str_2912_; 
v___x_2910_ = ((lean_object*)(l_Lean_SerialMessage_toString___closed__2));
v___x_2911_ = lean_string_append(v_caption_2895_, v___x_2910_);
v_str_2912_ = lean_string_append(v___x_2911_, v_data_2896_);
lean_dec(v_data_2896_);
v___y_2898_ = v___y_2907_;
v_str_2899_ = v_str_2912_;
goto v___jp_2897_;
}
else
{
lean_dec_ref(v_caption_2895_);
v___y_2898_ = v___y_2907_;
v_str_2899_ = v_data_2896_;
goto v___jp_2897_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SerialMessage_toString___boxed(lean_object* v_msg_2914_, lean_object* v_includeEndPos_2915_){
_start:
{
uint8_t v_includeEndPos_boxed_2916_; lean_object* v_res_2917_; 
v_includeEndPos_boxed_2916_ = lean_unbox(v_includeEndPos_2915_);
v_res_2917_ = l_Lean_SerialMessage_toString(v_msg_2914_, v_includeEndPos_boxed_2916_);
return v_res_2917_;
}
}
LEAN_EXPORT lean_object* l_Lean_SerialMessage_instToString___lam__0(lean_object* v_msg_2918_){
_start:
{
uint8_t v___x_2919_; lean_object* v___x_2920_; 
v___x_2919_ = 0;
v___x_2920_ = l_Lean_SerialMessage_toString(v_msg_2918_, v___x_2919_);
return v___x_2920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_kind(lean_object* v_msg_2923_){
_start:
{
lean_object* v_data_2924_; lean_object* v___x_2925_; 
v_data_2924_ = lean_ctor_get(v_msg_2923_, 4);
v___x_2925_ = l_Lean_MessageData_kind(v_data_2924_);
return v___x_2925_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_kind___boxed(lean_object* v_msg_2926_){
_start:
{
lean_object* v_res_2927_; 
v_res_2927_ = l_Lean_Message_kind(v_msg_2926_);
lean_dec_ref(v_msg_2926_);
return v_res_2927_;
}
}
LEAN_EXPORT uint8_t l_Lean_Message_isTrace(lean_object* v_msg_2928_){
_start:
{
lean_object* v_data_2929_; uint8_t v___x_2930_; 
v_data_2929_ = lean_ctor_get(v_msg_2928_, 4);
v___x_2930_ = l_Lean_MessageData_isTrace(v_data_2929_);
return v___x_2930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_isTrace___boxed(lean_object* v_msg_2931_){
_start:
{
uint8_t v_res_2932_; lean_object* v_r_2933_; 
v_res_2932_ = l_Lean_Message_isTrace(v_msg_2931_);
lean_dec_ref(v_msg_2931_);
v_r_2933_ = lean_box(v_res_2932_);
return v_r_2933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_serialize(lean_object* v_msg_2934_){
_start:
{
lean_object* v_fileName_2936_; lean_object* v_pos_2937_; lean_object* v_endPos_2938_; uint8_t v_keepFullRange_2939_; uint8_t v_severity_2940_; uint8_t v_isSilent_2941_; lean_object* v_caption_2942_; lean_object* v_data_2943_; lean_object* v___x_2945_; uint8_t v_isShared_2946_; uint8_t v_isSharedCheck_2953_; 
v_fileName_2936_ = lean_ctor_get(v_msg_2934_, 0);
v_pos_2937_ = lean_ctor_get(v_msg_2934_, 1);
v_endPos_2938_ = lean_ctor_get(v_msg_2934_, 2);
v_keepFullRange_2939_ = lean_ctor_get_uint8(v_msg_2934_, sizeof(void*)*5);
v_severity_2940_ = lean_ctor_get_uint8(v_msg_2934_, sizeof(void*)*5 + 1);
v_isSilent_2941_ = lean_ctor_get_uint8(v_msg_2934_, sizeof(void*)*5 + 2);
v_caption_2942_ = lean_ctor_get(v_msg_2934_, 3);
v_data_2943_ = lean_ctor_get(v_msg_2934_, 4);
v_isSharedCheck_2953_ = !lean_is_exclusive(v_msg_2934_);
if (v_isSharedCheck_2953_ == 0)
{
v___x_2945_ = v_msg_2934_;
v_isShared_2946_ = v_isSharedCheck_2953_;
goto v_resetjp_2944_;
}
else
{
lean_inc(v_data_2943_);
lean_inc(v_caption_2942_);
lean_inc(v_endPos_2938_);
lean_inc(v_pos_2937_);
lean_inc(v_fileName_2936_);
lean_dec(v_msg_2934_);
v___x_2945_ = lean_box(0);
v_isShared_2946_ = v_isSharedCheck_2953_;
goto v_resetjp_2944_;
}
v_resetjp_2944_:
{
lean_object* v___x_2947_; lean_object* v___x_2949_; 
lean_inc(v_data_2943_);
v___x_2947_ = l_Lean_MessageData_toString(v_data_2943_);
if (v_isShared_2946_ == 0)
{
lean_ctor_set(v___x_2945_, 4, v___x_2947_);
v___x_2949_ = v___x_2945_;
goto v_reusejp_2948_;
}
else
{
lean_object* v_reuseFailAlloc_2952_; 
v_reuseFailAlloc_2952_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_2952_, 0, v_fileName_2936_);
lean_ctor_set(v_reuseFailAlloc_2952_, 1, v_pos_2937_);
lean_ctor_set(v_reuseFailAlloc_2952_, 2, v_endPos_2938_);
lean_ctor_set(v_reuseFailAlloc_2952_, 3, v_caption_2942_);
lean_ctor_set(v_reuseFailAlloc_2952_, 4, v___x_2947_);
lean_ctor_set_uint8(v_reuseFailAlloc_2952_, sizeof(void*)*5, v_keepFullRange_2939_);
lean_ctor_set_uint8(v_reuseFailAlloc_2952_, sizeof(void*)*5 + 1, v_severity_2940_);
lean_ctor_set_uint8(v_reuseFailAlloc_2952_, sizeof(void*)*5 + 2, v_isSilent_2941_);
v___x_2949_ = v_reuseFailAlloc_2952_;
goto v_reusejp_2948_;
}
v_reusejp_2948_:
{
lean_object* v___x_2950_; lean_object* v___x_2951_; 
v___x_2950_ = l_Lean_MessageData_kind(v_data_2943_);
lean_dec(v_data_2943_);
v___x_2951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2951_, 0, v___x_2949_);
lean_ctor_set(v___x_2951_, 1, v___x_2950_);
return v___x_2951_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Message_serialize___boxed(lean_object* v_msg_2954_, lean_object* v_a_2955_){
_start:
{
lean_object* v_res_2956_; 
v_res_2956_ = l_Lean_Message_serialize(v_msg_2954_);
return v_res_2956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_toString(lean_object* v_msg_2957_, uint8_t v_includeEndPos_2958_){
_start:
{
lean_object* v_fileName_2960_; lean_object* v_pos_2961_; lean_object* v_endPos_2962_; uint8_t v_severity_2963_; lean_object* v_caption_2964_; lean_object* v_data_2965_; lean_object* v___x_2966_; lean_object* v___y_2968_; lean_object* v___y_2972_; uint32_t v___y_2973_; lean_object* v___y_2977_; lean_object* v_str_2980_; lean_object* v___x_2989_; lean_object* v___y_2991_; lean_object* v_str_2992_; lean_object* v___y_3000_; 
v_fileName_2960_ = lean_ctor_get(v_msg_2957_, 0);
lean_inc_ref(v_fileName_2960_);
v_pos_2961_ = lean_ctor_get(v_msg_2957_, 1);
lean_inc_ref(v_pos_2961_);
v_endPos_2962_ = lean_ctor_get(v_msg_2957_, 2);
lean_inc(v_endPos_2962_);
v_severity_2963_ = lean_ctor_get_uint8(v_msg_2957_, sizeof(void*)*5 + 1);
v_caption_2964_ = lean_ctor_get(v_msg_2957_, 3);
lean_inc_ref(v_caption_2964_);
v_data_2965_ = lean_ctor_get(v_msg_2957_, 4);
lean_inc_n(v_data_2965_, 2);
lean_dec_ref(v_msg_2957_);
v___x_2966_ = l_Lean_MessageData_toString(v_data_2965_);
v___x_2989_ = l_Lean_MessageData_kind(v_data_2965_);
lean_dec(v_data_2965_);
if (v_includeEndPos_2958_ == 0)
{
lean_object* v___x_3006_; 
lean_dec(v_endPos_2962_);
v___x_3006_ = lean_box(0);
v___y_3000_ = v___x_3006_;
goto v___jp_2999_;
}
else
{
v___y_3000_ = v_endPos_2962_;
goto v___jp_2999_;
}
v___jp_2967_:
{
lean_object* v___x_2969_; lean_object* v_str_2970_; 
v___x_2969_ = ((lean_object*)(l_Lean_MessageData_formatAux___closed__0));
v_str_2970_ = lean_string_append(v___y_2968_, v___x_2969_);
return v_str_2970_;
}
v___jp_2971_:
{
uint32_t v___x_2974_; uint8_t v___x_2975_; 
v___x_2974_ = 10;
v___x_2975_ = lean_uint32_dec_eq(v___y_2973_, v___x_2974_);
if (v___x_2975_ == 0)
{
v___y_2968_ = v___y_2972_;
goto v___jp_2967_;
}
else
{
return v___y_2972_;
}
}
v___jp_2976_:
{
uint32_t v___x_2978_; 
v___x_2978_ = 65;
v___y_2972_ = v___y_2977_;
v___y_2973_ = v___x_2978_;
goto v___jp_2971_;
}
v___jp_2979_:
{
lean_object* v___x_2981_; lean_object* v___x_2982_; uint8_t v___x_2983_; 
v___x_2981_ = lean_string_utf8_byte_size(v_str_2980_);
v___x_2982_ = lean_unsigned_to_nat(0u);
v___x_2983_ = lean_nat_dec_eq(v___x_2981_, v___x_2982_);
if (v___x_2983_ == 0)
{
lean_object* v___x_2984_; lean_object* v___x_2985_; 
lean_inc_ref(v_str_2980_);
v___x_2984_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2984_, 0, v_str_2980_);
lean_ctor_set(v___x_2984_, 1, v___x_2982_);
lean_ctor_set(v___x_2984_, 2, v___x_2981_);
v___x_2985_ = l_String_Slice_Pos_prev_x3f(v___x_2984_, v___x_2981_);
lean_dec_ref_known(v___x_2984_, 3);
if (!lean_is_scalar(v___x_2985_))
{
lean_object* v_val_2986_; uint8_t v_decide_2987_; 
v_val_2986_ = lean_ctor_get(v___x_2985_, 0);
lean_inc(v_val_2986_);
lean_dec_ref_known(v___x_2985_, 1);
v_decide_2987_ = lean_nat_dec_eq(v_val_2986_, v___x_2981_);
if (v_decide_2987_ == 0)
{
uint32_t v___x_2988_; 
v___x_2988_ = lean_string_utf8_get_fast(v_str_2980_, v_val_2986_);
lean_dec(v_val_2986_);
v___y_2972_ = v_str_2980_;
v___y_2973_ = v___x_2988_;
goto v___jp_2971_;
}
else
{
lean_dec(v_val_2986_);
v___y_2977_ = v_str_2980_;
goto v___jp_2976_;
}
}
else
{
v___y_2977_ = v_str_2980_;
goto v___jp_2976_;
}
}
else
{
v___y_2968_ = v_str_2980_;
goto v___jp_2967_;
}
}
v___jp_2990_:
{
switch(v_severity_2963_)
{
case 0:
{
lean_dec(v___y_2991_);
lean_dec(v___x_2989_);
lean_dec_ref(v_pos_2961_);
lean_dec_ref(v_fileName_2960_);
v_str_2980_ = v_str_2992_;
goto v___jp_2979_;
}
case 1:
{
lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v_str_2995_; 
v___x_2993_ = ((lean_object*)(l_Lean_SerialMessage_toString___closed__0));
v___x_2994_ = l_Lean_errorNameOfKind_x3f(v___x_2989_);
lean_dec(v___x_2989_);
v_str_2995_ = l_Lean_mkErrorStringWithPos(v_fileName_2960_, v_pos_2961_, v_str_2992_, v___y_2991_, v___x_2993_, v___x_2994_);
lean_dec(v___y_2991_);
lean_dec_ref(v_str_2992_);
lean_dec_ref(v_pos_2961_);
v_str_2980_ = v_str_2995_;
goto v___jp_2979_;
}
case 2:
{
lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v_str_2998_; 
v___x_2996_ = ((lean_object*)(l_Lean_SerialMessage_toString___closed__1));
v___x_2997_ = l_Lean_errorNameOfKind_x3f(v___x_2989_);
lean_dec(v___x_2989_);
v_str_2998_ = l_Lean_mkErrorStringWithPos(v_fileName_2960_, v_pos_2961_, v_str_2992_, v___y_2991_, v___x_2996_, v___x_2997_);
lean_dec(v___y_2991_);
lean_dec_ref(v_str_2992_);
lean_dec_ref(v_pos_2961_);
v_str_2980_ = v_str_2998_;
goto v___jp_2979_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_2999_:
{
lean_object* v___x_3001_; uint8_t v___x_3002_; 
v___x_3001_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__2));
v___x_3002_ = lean_string_dec_eq(v_caption_2964_, v___x_3001_);
if (v___x_3002_ == 0)
{
lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v_str_3005_; 
v___x_3003_ = ((lean_object*)(l_Lean_SerialMessage_toString___closed__2));
v___x_3004_ = lean_string_append(v_caption_2964_, v___x_3003_);
v_str_3005_ = lean_string_append(v___x_3004_, v___x_2966_);
lean_dec_ref(v___x_2966_);
v___y_2991_ = v___y_3000_;
v_str_2992_ = v_str_3005_;
goto v___jp_2990_;
}
else
{
lean_dec_ref(v_caption_2964_);
v___y_2991_ = v___y_3000_;
v_str_2992_ = v___x_2966_;
goto v___jp_2990_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Message_toString___boxed(lean_object* v_msg_3007_, lean_object* v_includeEndPos_3008_, lean_object* v_a_3009_){
_start:
{
uint8_t v_includeEndPos_boxed_3010_; lean_object* v_res_3011_; 
v_includeEndPos_boxed_3010_ = lean_unbox(v_includeEndPos_3008_);
v_res_3011_ = l_Lean_Message_toString(v_msg_3007_, v_includeEndPos_boxed_3010_);
return v_res_3011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_toJson(lean_object* v_msg_3012_){
_start:
{
lean_object* v_fileName_3014_; lean_object* v_pos_3015_; lean_object* v_endPos_3016_; uint8_t v_keepFullRange_3017_; uint8_t v_severity_3018_; uint8_t v_isSilent_3019_; lean_object* v_caption_3020_; lean_object* v_data_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; uint8_t v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; 
v_fileName_3014_ = lean_ctor_get(v_msg_3012_, 0);
lean_inc_ref(v_fileName_3014_);
v_pos_3015_ = lean_ctor_get(v_msg_3012_, 1);
lean_inc_ref(v_pos_3015_);
v_endPos_3016_ = lean_ctor_get(v_msg_3012_, 2);
lean_inc(v_endPos_3016_);
v_keepFullRange_3017_ = lean_ctor_get_uint8(v_msg_3012_, sizeof(void*)*5);
v_severity_3018_ = lean_ctor_get_uint8(v_msg_3012_, sizeof(void*)*5 + 1);
v_isSilent_3019_ = lean_ctor_get_uint8(v_msg_3012_, sizeof(void*)*5 + 2);
v_caption_3020_ = lean_ctor_get(v_msg_3012_, 3);
lean_inc_ref(v_caption_3020_);
v_data_3021_ = lean_ctor_get(v_msg_3012_, 4);
lean_inc_n(v_data_3021_, 2);
lean_dec_ref(v_msg_3012_);
v___x_3022_ = l_Lean_MessageData_toString(v_data_3021_);
v___x_3023_ = l_Lean_MessageData_kind(v_data_3021_);
lean_dec(v_data_3021_);
v___x_3024_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__1));
v___x_3025_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3025_, 0, v_fileName_3014_);
v___x_3026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3026_, 0, v___x_3024_);
lean_ctor_set(v___x_3026_, 1, v___x_3025_);
v___x_3027_ = lean_box(0);
v___x_3028_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3028_, 0, v___x_3026_);
lean_ctor_set(v___x_3028_, 1, v___x_3027_);
v___x_3029_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__2));
v___x_3030_ = l_Lean_instToJsonPosition_toJson(v_pos_3015_);
v___x_3031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3031_, 0, v___x_3029_);
lean_ctor_set(v___x_3031_, 1, v___x_3030_);
v___x_3032_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3032_, 0, v___x_3031_);
lean_ctor_set(v___x_3032_, 1, v___x_3027_);
v___x_3033_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__3));
v___x_3034_ = l_Lean_Option_toJson___at___00Lean_instToJsonSerialMessage_toJson_spec__0(v_endPos_3016_);
v___x_3035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3035_, 0, v___x_3033_);
lean_ctor_set(v___x_3035_, 1, v___x_3034_);
v___x_3036_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3036_, 0, v___x_3035_);
lean_ctor_set(v___x_3036_, 1, v___x_3027_);
v___x_3037_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__4));
v___x_3038_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_3038_, 0, v_keepFullRange_3017_);
v___x_3039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3039_, 0, v___x_3037_);
lean_ctor_set(v___x_3039_, 1, v___x_3038_);
v___x_3040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3040_, 0, v___x_3039_);
lean_ctor_set(v___x_3040_, 1, v___x_3027_);
v___x_3041_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__5));
v___x_3042_ = l_Lean_instToJsonMessageSeverity_toJson(v_severity_3018_);
v___x_3043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3043_, 0, v___x_3041_);
lean_ctor_set(v___x_3043_, 1, v___x_3042_);
v___x_3044_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3044_, 0, v___x_3043_);
lean_ctor_set(v___x_3044_, 1, v___x_3027_);
v___x_3045_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__6));
v___x_3046_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_3046_, 0, v_isSilent_3019_);
v___x_3047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3047_, 0, v___x_3045_);
lean_ctor_set(v___x_3047_, 1, v___x_3046_);
v___x_3048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3048_, 0, v___x_3047_);
lean_ctor_set(v___x_3048_, 1, v___x_3027_);
v___x_3049_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__7));
v___x_3050_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3050_, 0, v_caption_3020_);
v___x_3051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3051_, 0, v___x_3049_);
lean_ctor_set(v___x_3051_, 1, v___x_3050_);
v___x_3052_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3052_, 0, v___x_3051_);
lean_ctor_set(v___x_3052_, 1, v___x_3027_);
v___x_3053_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__8));
v___x_3054_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3054_, 0, v___x_3022_);
v___x_3055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3055_, 0, v___x_3053_);
lean_ctor_set(v___x_3055_, 1, v___x_3054_);
v___x_3056_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3056_, 0, v___x_3055_);
lean_ctor_set(v___x_3056_, 1, v___x_3027_);
v___x_3057_ = ((lean_object*)(l_Lean_instToJsonSerialMessage_toJson___closed__0));
v___x_3058_ = 1;
v___x_3059_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3023_, v___x_3058_);
v___x_3060_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3060_, 0, v___x_3059_);
v___x_3061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3061_, 0, v___x_3057_);
lean_ctor_set(v___x_3061_, 1, v___x_3060_);
v___x_3062_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3062_, 0, v___x_3061_);
lean_ctor_set(v___x_3062_, 1, v___x_3027_);
v___x_3063_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3063_, 0, v___x_3062_);
lean_ctor_set(v___x_3063_, 1, v___x_3027_);
v___x_3064_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3064_, 0, v___x_3056_);
lean_ctor_set(v___x_3064_, 1, v___x_3063_);
v___x_3065_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3065_, 0, v___x_3052_);
lean_ctor_set(v___x_3065_, 1, v___x_3064_);
v___x_3066_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3066_, 0, v___x_3048_);
lean_ctor_set(v___x_3066_, 1, v___x_3065_);
v___x_3067_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3067_, 0, v___x_3044_);
lean_ctor_set(v___x_3067_, 1, v___x_3066_);
v___x_3068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3068_, 0, v___x_3040_);
lean_ctor_set(v___x_3068_, 1, v___x_3067_);
v___x_3069_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3069_, 0, v___x_3036_);
lean_ctor_set(v___x_3069_, 1, v___x_3068_);
v___x_3070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3070_, 0, v___x_3032_);
lean_ctor_set(v___x_3070_, 1, v___x_3069_);
v___x_3071_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3071_, 0, v___x_3028_);
lean_ctor_set(v___x_3071_, 1, v___x_3070_);
v___x_3072_ = ((lean_object*)(l_Lean_instToJsonBaseMessage_toJson___redArg___closed__10));
v___x_3073_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_instToJsonSerialMessage_toJson_spec__1(v___x_3071_, v___x_3072_);
v___x_3074_ = l_Lean_Json_mkObj(v___x_3073_);
lean_dec(v___x_3073_);
return v___x_3074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Message_toJson___boxed(lean_object* v_msg_3075_, lean_object* v_a_3076_){
_start:
{
lean_object* v_res_3077_; 
v_res_3077_ = l_Lean_Message_toJson(v_msg_3075_);
return v_res_3077_;
}
}
static lean_object* _init_l_Lean_instInhabitedMessageLog_default___closed__0(void){
_start:
{
lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; 
v___x_3078_ = lean_unsigned_to_nat(32u);
v___x_3079_ = lean_mk_empty_array_with_capacity(v___x_3078_);
v___x_3080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3080_, 0, v___x_3079_);
return v___x_3080_;
}
}
static lean_object* _init_l_Lean_instInhabitedMessageLog_default___closed__1(void){
_start:
{
size_t v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v___x_3086_; 
v___x_3081_ = ((size_t)5ULL);
v___x_3082_ = lean_unsigned_to_nat(0u);
v___x_3083_ = lean_unsigned_to_nat(32u);
v___x_3084_ = lean_mk_empty_array_with_capacity(v___x_3083_);
v___x_3085_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__0, &l_Lean_instInhabitedMessageLog_default___closed__0_once, _init_l_Lean_instInhabitedMessageLog_default___closed__0);
v___x_3086_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3086_, 0, v___x_3085_);
lean_ctor_set(v___x_3086_, 1, v___x_3084_);
lean_ctor_set(v___x_3086_, 2, v___x_3082_);
lean_ctor_set(v___x_3086_, 3, v___x_3082_);
lean_ctor_set_usize(v___x_3086_, 4, v___x_3081_);
return v___x_3086_;
}
}
static lean_object* _init_l_Lean_instInhabitedMessageLog_default___closed__2(void){
_start:
{
lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; 
v___x_3087_ = l_Lean_NameSet_empty;
v___x_3088_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__1, &l_Lean_instInhabitedMessageLog_default___closed__1_once, _init_l_Lean_instInhabitedMessageLog_default___closed__1);
v___x_3089_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3089_, 0, v___x_3088_);
lean_ctor_set(v___x_3089_, 1, v___x_3088_);
lean_ctor_set(v___x_3089_, 2, v___x_3087_);
return v___x_3089_;
}
}
static lean_object* _init_l_Lean_instInhabitedMessageLog_default(void){
_start:
{
lean_object* v___x_3090_; 
v___x_3090_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__2, &l_Lean_instInhabitedMessageLog_default___closed__2_once, _init_l_Lean_instInhabitedMessageLog_default___closed__2);
return v___x_3090_;
}
}
static lean_object* _init_l_Lean_instInhabitedMessageLog(void){
_start:
{
lean_object* v___x_3091_; 
v___x_3091_ = l_Lean_instInhabitedMessageLog_default;
return v___x_3091_;
}
}
static lean_object* _init_l_Lean_MessageLog_empty(void){
_start:
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; 
v___x_3092_ = lean_unsigned_to_nat(32u);
v___x_3093_ = lean_mk_empty_array_with_capacity(v___x_3092_);
lean_dec_ref(v___x_3093_);
v___x_3094_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__2, &l_Lean_instInhabitedMessageLog_default___closed__2_once, _init_l_Lean_instInhabitedMessageLog_default___closed__2);
return v___x_3094_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_msgs(lean_object* v_self_3095_){
_start:
{
lean_object* v_unreported_3096_; 
v_unreported_3096_ = lean_ctor_get(v_self_3095_, 1);
lean_inc_ref(v_unreported_3096_);
return v_unreported_3096_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_msgs___boxed(lean_object* v_self_3097_){
_start:
{
lean_object* v_res_3098_; 
v_res_3098_ = l_Lean_MessageLog_msgs(v_self_3097_);
lean_dec_ref(v_self_3097_);
return v_res_3098_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_reportedPlusUnreported(lean_object* v_x_3099_){
_start:
{
lean_object* v_reported_3100_; lean_object* v_unreported_3101_; lean_object* v___x_3102_; 
v_reported_3100_ = lean_ctor_get(v_x_3099_, 0);
lean_inc_ref(v_reported_3100_);
v_unreported_3101_ = lean_ctor_get(v_x_3099_, 1);
lean_inc_ref(v_unreported_3101_);
lean_dec_ref(v_x_3099_);
v___x_3102_ = l_Lean_PersistentArray_append___redArg(v_reported_3100_, v_unreported_3101_);
lean_dec_ref(v_unreported_3101_);
return v___x_3102_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageLog_hasUnreported(lean_object* v_log_3103_){
_start:
{
lean_object* v_unreported_3104_; uint8_t v___x_3105_; 
v_unreported_3104_ = lean_ctor_get(v_log_3103_, 1);
v___x_3105_ = l_Lean_PersistentArray_isEmpty___redArg(v_unreported_3104_);
if (v___x_3105_ == 0)
{
uint8_t v___x_3106_; 
v___x_3106_ = 1;
return v___x_3106_;
}
else
{
uint8_t v___x_3107_; 
v___x_3107_ = 0;
return v___x_3107_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_hasUnreported___boxed(lean_object* v_log_3108_){
_start:
{
uint8_t v_res_3109_; lean_object* v_r_3110_; 
v_res_3109_ = l_Lean_MessageLog_hasUnreported(v_log_3108_);
lean_dec_ref(v_log_3108_);
v_r_3110_ = lean_box(v_res_3109_);
return v_r_3110_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_add(lean_object* v_msg_3111_, lean_object* v_log_3112_){
_start:
{
lean_object* v_reported_3113_; lean_object* v_unreported_3114_; lean_object* v_loggedKinds_3115_; lean_object* v___x_3117_; uint8_t v_isShared_3118_; uint8_t v_isSharedCheck_3123_; 
v_reported_3113_ = lean_ctor_get(v_log_3112_, 0);
v_unreported_3114_ = lean_ctor_get(v_log_3112_, 1);
v_loggedKinds_3115_ = lean_ctor_get(v_log_3112_, 2);
v_isSharedCheck_3123_ = !lean_is_exclusive(v_log_3112_);
if (v_isSharedCheck_3123_ == 0)
{
v___x_3117_ = v_log_3112_;
v_isShared_3118_ = v_isSharedCheck_3123_;
goto v_resetjp_3116_;
}
else
{
lean_inc(v_loggedKinds_3115_);
lean_inc(v_unreported_3114_);
lean_inc(v_reported_3113_);
lean_dec(v_log_3112_);
v___x_3117_ = lean_box(0);
v_isShared_3118_ = v_isSharedCheck_3123_;
goto v_resetjp_3116_;
}
v_resetjp_3116_:
{
lean_object* v___x_3119_; lean_object* v___x_3121_; 
v___x_3119_ = l_Lean_PersistentArray_push___redArg(v_unreported_3114_, v_msg_3111_);
if (v_isShared_3118_ == 0)
{
lean_ctor_set(v___x_3117_, 1, v___x_3119_);
v___x_3121_ = v___x_3117_;
goto v_reusejp_3120_;
}
else
{
lean_object* v_reuseFailAlloc_3122_; 
v_reuseFailAlloc_3122_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3122_, 0, v_reported_3113_);
lean_ctor_set(v_reuseFailAlloc_3122_, 1, v___x_3119_);
lean_ctor_set(v_reuseFailAlloc_3122_, 2, v_loggedKinds_3115_);
v___x_3121_ = v_reuseFailAlloc_3122_;
goto v_reusejp_3120_;
}
v_reusejp_3120_:
{
return v___x_3121_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0(lean_object* v_b_u2082_3126_, lean_object* v_x_3127_){
_start:
{
if (!lean_is_scalar(v_x_3127_))
{
lean_object* v___x_3129_; 
v___x_3129_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0___closed__0));
return v___x_3129_;
}
else
{
lean_object* v___x_3128_; 
v___x_3128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3128_, 0, v_b_u2082_3126_);
return v___x_3128_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0___boxed(lean_object* v_b_u2082_3130_, lean_object* v_x_3131_){
_start:
{
lean_object* v_res_3132_; 
v_res_3132_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0(v_b_u2082_3130_, v_x_3131_);
lean_dec(v_x_3131_);
return v_res_3132_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg(lean_object* v_b_u2082_3133_, lean_object* v_k_3134_, lean_object* v_t_3135_){
_start:
{
if (!lean_is_scalar(v_t_3135_))
{
lean_object* v_size_3136_; lean_object* v_k_3137_; lean_object* v_v_3138_; lean_object* v_l_3139_; lean_object* v_r_3140_; lean_object* v___x_3142_; uint8_t v_isShared_3143_; uint8_t v_isSharedCheck_3155_; 
v_size_3136_ = lean_ctor_get(v_t_3135_, 0);
v_k_3137_ = lean_ctor_get(v_t_3135_, 1);
v_v_3138_ = lean_ctor_get(v_t_3135_, 2);
v_l_3139_ = lean_ctor_get(v_t_3135_, 3);
v_r_3140_ = lean_ctor_get(v_t_3135_, 4);
v_isSharedCheck_3155_ = !lean_is_exclusive(v_t_3135_);
if (v_isSharedCheck_3155_ == 0)
{
v___x_3142_ = v_t_3135_;
v_isShared_3143_ = v_isSharedCheck_3155_;
goto v_resetjp_3141_;
}
else
{
lean_inc(v_r_3140_);
lean_inc(v_l_3139_);
lean_inc(v_v_3138_);
lean_inc(v_k_3137_);
lean_inc(v_size_3136_);
lean_dec(v_t_3135_);
v___x_3142_ = lean_box(0);
v_isShared_3143_ = v_isSharedCheck_3155_;
goto v_resetjp_3141_;
}
v_resetjp_3141_:
{
uint8_t v___x_3144_; 
v___x_3144_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_3134_, v_k_3137_);
switch(v___x_3144_)
{
case 0:
{
lean_object* v_impl_3145_; lean_object* v___x_3146_; 
lean_del_object(v___x_3142_);
lean_dec(v_size_3136_);
v_impl_3145_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg(v_b_u2082_3133_, v_k_3134_, v_l_3139_);
v___x_3146_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_3137_, v_v_3138_, v_impl_3145_, v_r_3140_);
return v___x_3146_;
}
case 1:
{
lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v_val_3149_; lean_object* v___x_3151_; 
lean_dec(v_k_3137_);
v___x_3147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3147_, 0, v_v_3138_);
v___x_3148_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0(v_b_u2082_3133_, v___x_3147_);
lean_dec_ref_known(v___x_3147_, 1);
v_val_3149_ = lean_ctor_get(v___x_3148_, 0);
lean_inc(v_val_3149_);
lean_dec(v___x_3148_);
if (v_isShared_3143_ == 0)
{
lean_ctor_set(v___x_3142_, 2, v_val_3149_);
lean_ctor_set(v___x_3142_, 1, v_k_3134_);
v___x_3151_ = v___x_3142_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3152_; 
v_reuseFailAlloc_3152_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3152_, 0, v_size_3136_);
lean_ctor_set(v_reuseFailAlloc_3152_, 1, v_k_3134_);
lean_ctor_set(v_reuseFailAlloc_3152_, 2, v_val_3149_);
lean_ctor_set(v_reuseFailAlloc_3152_, 3, v_l_3139_);
lean_ctor_set(v_reuseFailAlloc_3152_, 4, v_r_3140_);
v___x_3151_ = v_reuseFailAlloc_3152_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
return v___x_3151_;
}
}
case 2:
{
lean_object* v_impl_3153_; lean_object* v___x_3154_; 
lean_del_object(v___x_3142_);
lean_dec(v_size_3136_);
v_impl_3153_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg(v_b_u2082_3133_, v_k_3134_, v_r_3140_);
v___x_3154_ = l_Std_DTreeMap_Internal_Impl_balance___redArg(v_k_3137_, v_v_3138_, v_l_3139_, v_impl_3153_);
return v___x_3154_;
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v_val_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; 
v___x_3156_ = lean_box(0);
v___x_3157_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg___lam__0(v_b_u2082_3133_, v___x_3156_);
v_val_3158_ = lean_ctor_get(v___x_3157_, 0);
lean_inc(v_val_3158_);
lean_dec(v___x_3157_);
v___x_3159_ = lean_unsigned_to_nat(1u);
v___x_3160_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3160_, 0, v___x_3159_);
lean_ctor_set(v___x_3160_, 1, v_k_3134_);
lean_ctor_set(v___x_3160_, 2, v_val_3158_);
lean_ctor_set(v___x_3160_, 3, v_t_3135_);
lean_ctor_set(v___x_3160_, 4, v_t_3135_);
return v___x_3160_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_MessageLog_append_spec__1_spec__1(lean_object* v_init_3161_, lean_object* v_x_3162_){
_start:
{
if (!lean_is_scalar(v_x_3162_))
{
lean_object* v_k_3163_; lean_object* v_v_3164_; lean_object* v_l_3165_; lean_object* v_r_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; 
v_k_3163_ = lean_ctor_get(v_x_3162_, 1);
lean_inc(v_k_3163_);
v_v_3164_ = lean_ctor_get(v_x_3162_, 2);
lean_inc(v_v_3164_);
v_l_3165_ = lean_ctor_get(v_x_3162_, 3);
lean_inc(v_l_3165_);
v_r_3166_ = lean_ctor_get(v_x_3162_, 4);
lean_inc(v_r_3166_);
lean_dec_ref_known(v_x_3162_, 5);
v___x_3167_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_MessageLog_append_spec__1_spec__1(v_init_3161_, v_l_3165_);
v___x_3168_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg(v_v_3164_, v_k_3163_, v___x_3167_);
v_init_3161_ = v___x_3168_;
v_x_3162_ = v_r_3166_;
goto _start;
}
else
{
return v_init_3161_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_append(lean_object* v_l_u2081_3170_, lean_object* v_l_u2082_3171_){
_start:
{
lean_object* v_reported_3172_; lean_object* v_unreported_3173_; lean_object* v_loggedKinds_3174_; lean_object* v_reported_3175_; lean_object* v_unreported_3176_; lean_object* v_loggedKinds_3177_; lean_object* v___x_3179_; uint8_t v_isShared_3180_; uint8_t v_isSharedCheck_3187_; 
v_reported_3172_ = lean_ctor_get(v_l_u2081_3170_, 0);
lean_inc_ref(v_reported_3172_);
v_unreported_3173_ = lean_ctor_get(v_l_u2081_3170_, 1);
lean_inc_ref(v_unreported_3173_);
v_loggedKinds_3174_ = lean_ctor_get(v_l_u2081_3170_, 2);
lean_inc(v_loggedKinds_3174_);
lean_dec_ref(v_l_u2081_3170_);
v_reported_3175_ = lean_ctor_get(v_l_u2082_3171_, 0);
v_unreported_3176_ = lean_ctor_get(v_l_u2082_3171_, 1);
v_loggedKinds_3177_ = lean_ctor_get(v_l_u2082_3171_, 2);
v_isSharedCheck_3187_ = !lean_is_exclusive(v_l_u2082_3171_);
if (v_isSharedCheck_3187_ == 0)
{
v___x_3179_ = v_l_u2082_3171_;
v_isShared_3180_ = v_isSharedCheck_3187_;
goto v_resetjp_3178_;
}
else
{
lean_inc(v_loggedKinds_3177_);
lean_inc(v_unreported_3176_);
lean_inc(v_reported_3175_);
lean_dec(v_l_u2082_3171_);
v___x_3179_ = lean_box(0);
v_isShared_3180_ = v_isSharedCheck_3187_;
goto v_resetjp_3178_;
}
v_resetjp_3178_:
{
lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3185_; 
v___x_3181_ = l_Lean_PersistentArray_append___redArg(v_reported_3172_, v_reported_3175_);
lean_dec_ref(v_reported_3175_);
v___x_3182_ = l_Lean_PersistentArray_append___redArg(v_unreported_3173_, v_unreported_3176_);
lean_dec_ref(v_unreported_3176_);
v___x_3183_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_MessageLog_append_spec__1_spec__1(v_loggedKinds_3174_, v_loggedKinds_3177_);
if (v_isShared_3180_ == 0)
{
lean_ctor_set(v___x_3179_, 2, v___x_3183_);
lean_ctor_set(v___x_3179_, 1, v___x_3182_);
lean_ctor_set(v___x_3179_, 0, v___x_3181_);
v___x_3185_ = v___x_3179_;
goto v_reusejp_3184_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v___x_3181_);
lean_ctor_set(v_reuseFailAlloc_3186_, 1, v___x_3182_);
lean_ctor_set(v_reuseFailAlloc_3186_, 2, v___x_3183_);
v___x_3185_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3184_;
}
v_reusejp_3184_:
{
return v___x_3185_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0(lean_object* v_b_u2082_3188_, lean_object* v_k_3189_, lean_object* v_t_3190_, lean_object* v_hl_3191_){
_start:
{
lean_object* v___x_3192_; 
v___x_3192_ = l_Std_DTreeMap_Internal_Impl_Const_alter___at___00Lean_MessageLog_append_spec__0___redArg(v_b_u2082_3188_, v_k_3189_, v_t_3190_);
return v___x_3192_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_MessageLog_append_spec__1(lean_object* v_init_3193_, lean_object* v_t_3194_){
_start:
{
lean_object* v___x_3195_; 
v___x_3195_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_MessageLog_append_spec__1_spec__1(v_init_3193_, v_t_3194_);
return v___x_3195_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__1(lean_object* v_as_3198_, size_t v_i_3199_, size_t v_stop_3200_){
_start:
{
uint8_t v___x_3201_; 
v___x_3201_ = lean_usize_dec_eq(v_i_3199_, v_stop_3200_);
if (v___x_3201_ == 0)
{
lean_object* v___x_3202_; uint8_t v_severity_3203_; 
v___x_3202_ = lean_array_uget_borrowed(v_as_3198_, v_i_3199_);
v_severity_3203_ = lean_ctor_get_uint8(v___x_3202_, sizeof(void*)*5 + 1);
if (v_severity_3203_ == 2)
{
uint8_t v___x_3204_; 
v___x_3204_ = 1;
return v___x_3204_;
}
else
{
size_t v___x_3205_; size_t v___x_3206_; 
v___x_3205_ = ((size_t)1ULL);
v___x_3206_ = lean_usize_add(v_i_3199_, v___x_3205_);
v_i_3199_ = v___x_3206_;
goto _start;
}
}
else
{
uint8_t v___x_3208_; 
v___x_3208_ = 0;
return v___x_3208_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__1___boxed(lean_object* v_as_3209_, lean_object* v_i_3210_, lean_object* v_stop_3211_){
_start:
{
size_t v_i_boxed_3212_; size_t v_stop_boxed_3213_; uint8_t v_res_3214_; lean_object* v_r_3215_; 
v_i_boxed_3212_ = lean_unbox_usize(v_i_3210_);
lean_dec(v_i_3210_);
v_stop_boxed_3213_ = lean_unbox_usize(v_stop_3211_);
lean_dec(v_stop_3211_);
v_res_3214_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__1(v_as_3209_, v_i_boxed_3212_, v_stop_boxed_3213_);
lean_dec_ref(v_as_3209_);
v_r_3215_ = lean_box(v_res_3214_);
return v_r_3215_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0(lean_object* v_x_3216_){
_start:
{
if (lean_ptr_tag(v_x_3216_) == 0)
{
lean_object* v_cs_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; uint8_t v___x_3220_; 
v_cs_3217_ = lean_ctor_get(v_x_3216_, 0);
v___x_3218_ = lean_unsigned_to_nat(0u);
v___x_3219_ = lean_array_get_size(v_cs_3217_);
v___x_3220_ = lean_nat_dec_lt(v___x_3218_, v___x_3219_);
if (v___x_3220_ == 0)
{
return v___x_3220_;
}
else
{
size_t v___x_3221_; size_t v___x_3222_; uint8_t v___x_3223_; 
v___x_3221_ = ((size_t)0ULL);
v___x_3222_ = lean_usize_of_nat(v___x_3219_);
v___x_3223_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0_spec__1(v_cs_3217_, v___x_3221_, v___x_3222_);
return v___x_3223_;
}
}
else
{
lean_object* v_vs_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; uint8_t v___x_3227_; 
v_vs_3224_ = lean_ctor_get(v_x_3216_, 0);
v___x_3225_ = lean_unsigned_to_nat(0u);
v___x_3226_ = lean_array_get_size(v_vs_3224_);
v___x_3227_ = lean_nat_dec_lt(v___x_3225_, v___x_3226_);
if (v___x_3227_ == 0)
{
return v___x_3227_;
}
else
{
size_t v___x_3228_; size_t v___x_3229_; uint8_t v___x_3230_; 
v___x_3228_ = ((size_t)0ULL);
v___x_3229_ = lean_usize_of_nat(v___x_3226_);
v___x_3230_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__1(v_vs_3224_, v___x_3228_, v___x_3229_);
return v___x_3230_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0_spec__1(lean_object* v_as_3231_, size_t v_i_3232_, size_t v_stop_3233_){
_start:
{
uint8_t v___x_3234_; 
v___x_3234_ = lean_usize_dec_eq(v_i_3232_, v_stop_3233_);
if (v___x_3234_ == 0)
{
lean_object* v___x_3235_; uint8_t v___x_3236_; 
v___x_3235_ = lean_array_uget_borrowed(v_as_3231_, v_i_3232_);
v___x_3236_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0(v___x_3235_);
if (v___x_3236_ == 0)
{
size_t v___x_3237_; size_t v___x_3238_; 
v___x_3237_ = ((size_t)1ULL);
v___x_3238_ = lean_usize_add(v_i_3232_, v___x_3237_);
v_i_3232_ = v___x_3238_;
goto _start;
}
else
{
return v___x_3236_;
}
}
else
{
uint8_t v___x_3240_; 
v___x_3240_ = 0;
return v___x_3240_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0_spec__1___boxed(lean_object* v_as_3241_, lean_object* v_i_3242_, lean_object* v_stop_3243_){
_start:
{
size_t v_i_boxed_3244_; size_t v_stop_boxed_3245_; uint8_t v_res_3246_; lean_object* v_r_3247_; 
v_i_boxed_3244_ = lean_unbox_usize(v_i_3242_);
lean_dec(v_i_3242_);
v_stop_boxed_3245_ = lean_unbox_usize(v_stop_3243_);
lean_dec(v_stop_3243_);
v_res_3246_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0_spec__1(v_as_3241_, v_i_boxed_3244_, v_stop_boxed_3245_);
lean_dec_ref(v_as_3241_);
v_r_3247_ = lean_box(v_res_3246_);
return v_r_3247_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0___boxed(lean_object* v_x_3248_){
_start:
{
uint8_t v_res_3249_; lean_object* v_r_3250_; 
v_res_3249_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0(v_x_3248_);
lean_dec_ref(v_x_3248_);
v_r_3250_ = lean_box(v_res_3249_);
return v_r_3250_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0(lean_object* v_t_3251_){
_start:
{
lean_object* v_root_3252_; lean_object* v_tail_3253_; uint8_t v___x_3254_; 
v_root_3252_ = lean_ctor_get(v_t_3251_, 0);
v_tail_3253_ = lean_ctor_get(v_t_3251_, 1);
v___x_3254_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__0(v_root_3252_);
if (v___x_3254_ == 0)
{
lean_object* v___x_3255_; lean_object* v___x_3256_; uint8_t v___x_3257_; 
v___x_3255_ = lean_unsigned_to_nat(0u);
v___x_3256_ = lean_array_get_size(v_tail_3253_);
v___x_3257_ = lean_nat_dec_lt(v___x_3255_, v___x_3256_);
if (v___x_3257_ == 0)
{
return v___x_3257_;
}
else
{
size_t v___x_3258_; size_t v___x_3259_; uint8_t v___x_3260_; 
v___x_3258_ = ((size_t)0ULL);
v___x_3259_ = lean_usize_of_nat(v___x_3256_);
v___x_3260_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0_spec__1(v_tail_3253_, v___x_3258_, v___x_3259_);
return v___x_3260_;
}
}
else
{
return v___x_3254_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0___boxed(lean_object* v_t_3261_){
_start:
{
uint8_t v_res_3262_; lean_object* v_r_3263_; 
v_res_3262_ = l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0(v_t_3261_);
lean_dec_ref(v_t_3261_);
v_r_3263_ = lean_box(v_res_3262_);
return v_r_3263_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__4(uint8_t v___x_3264_, lean_object* v_as_3265_, size_t v_i_3266_, size_t v_stop_3267_){
_start:
{
uint8_t v___x_3268_; 
v___x_3268_ = lean_usize_dec_eq(v_i_3266_, v_stop_3267_);
if (v___x_3268_ == 0)
{
lean_object* v___x_3269_; uint8_t v_severity_3270_; uint8_t v___x_3271_; 
v___x_3269_ = lean_array_uget_borrowed(v_as_3265_, v_i_3266_);
v_severity_3270_ = lean_ctor_get_uint8(v___x_3269_, sizeof(void*)*5 + 1);
v___x_3271_ = 1;
if (v_severity_3270_ == 2)
{
return v___x_3271_;
}
else
{
if (v___x_3264_ == 0)
{
size_t v___x_3272_; size_t v___x_3273_; 
v___x_3272_ = ((size_t)1ULL);
v___x_3273_ = lean_usize_add(v_i_3266_, v___x_3272_);
v_i_3266_ = v___x_3273_;
goto _start;
}
else
{
return v___x_3271_;
}
}
}
else
{
uint8_t v___x_3275_; 
v___x_3275_ = 0;
return v___x_3275_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__4___boxed(lean_object* v___x_3276_, lean_object* v_as_3277_, lean_object* v_i_3278_, lean_object* v_stop_3279_){
_start:
{
uint8_t v___x_919__boxed_3280_; size_t v_i_boxed_3281_; size_t v_stop_boxed_3282_; uint8_t v_res_3283_; lean_object* v_r_3284_; 
v___x_919__boxed_3280_ = lean_unbox(v___x_3276_);
v_i_boxed_3281_ = lean_unbox_usize(v_i_3278_);
lean_dec(v_i_3278_);
v_stop_boxed_3282_ = lean_unbox_usize(v_stop_3279_);
lean_dec(v_stop_3279_);
v_res_3283_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__4(v___x_919__boxed_3280_, v_as_3277_, v_i_boxed_3281_, v_stop_boxed_3282_);
lean_dec_ref(v_as_3277_);
v_r_3284_ = lean_box(v_res_3283_);
return v_r_3284_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3(uint8_t v___x_3285_, lean_object* v_x_3286_){
_start:
{
if (lean_ptr_tag(v_x_3286_) == 0)
{
lean_object* v_cs_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; uint8_t v___x_3290_; 
v_cs_3287_ = lean_ctor_get(v_x_3286_, 0);
v___x_3288_ = lean_unsigned_to_nat(0u);
v___x_3289_ = lean_array_get_size(v_cs_3287_);
v___x_3290_ = lean_nat_dec_lt(v___x_3288_, v___x_3289_);
if (v___x_3290_ == 0)
{
return v___x_3290_;
}
else
{
size_t v___x_3291_; size_t v___x_3292_; uint8_t v___x_3293_; 
v___x_3291_ = ((size_t)0ULL);
v___x_3292_ = lean_usize_of_nat(v___x_3289_);
v___x_3293_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3_spec__5(v___x_3285_, v_cs_3287_, v___x_3291_, v___x_3292_);
return v___x_3293_;
}
}
else
{
lean_object* v_vs_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; uint8_t v___x_3297_; 
v_vs_3294_ = lean_ctor_get(v_x_3286_, 0);
v___x_3295_ = lean_unsigned_to_nat(0u);
v___x_3296_ = lean_array_get_size(v_vs_3294_);
v___x_3297_ = lean_nat_dec_lt(v___x_3295_, v___x_3296_);
if (v___x_3297_ == 0)
{
return v___x_3297_;
}
else
{
size_t v___x_3298_; size_t v___x_3299_; uint8_t v___x_3300_; 
v___x_3298_ = ((size_t)0ULL);
v___x_3299_ = lean_usize_of_nat(v___x_3296_);
v___x_3300_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__4(v___x_3285_, v_vs_3294_, v___x_3298_, v___x_3299_);
return v___x_3300_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3_spec__5(uint8_t v___x_3301_, lean_object* v_as_3302_, size_t v_i_3303_, size_t v_stop_3304_){
_start:
{
uint8_t v___x_3305_; 
v___x_3305_ = lean_usize_dec_eq(v_i_3303_, v_stop_3304_);
if (v___x_3305_ == 0)
{
lean_object* v___x_3306_; uint8_t v___x_3307_; 
v___x_3306_ = lean_array_uget_borrowed(v_as_3302_, v_i_3303_);
v___x_3307_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3(v___x_3301_, v___x_3306_);
if (v___x_3307_ == 0)
{
size_t v___x_3308_; size_t v___x_3309_; 
v___x_3308_ = ((size_t)1ULL);
v___x_3309_ = lean_usize_add(v_i_3303_, v___x_3308_);
v_i_3303_ = v___x_3309_;
goto _start;
}
else
{
return v___x_3307_;
}
}
else
{
uint8_t v___x_3311_; 
v___x_3311_ = 0;
return v___x_3311_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3_spec__5___boxed(lean_object* v___x_3312_, lean_object* v_as_3313_, lean_object* v_i_3314_, lean_object* v_stop_3315_){
_start:
{
uint8_t v___x_936__boxed_3316_; size_t v_i_boxed_3317_; size_t v_stop_boxed_3318_; uint8_t v_res_3319_; lean_object* v_r_3320_; 
v___x_936__boxed_3316_ = lean_unbox(v___x_3312_);
v_i_boxed_3317_ = lean_unbox_usize(v_i_3314_);
lean_dec(v_i_3314_);
v_stop_boxed_3318_ = lean_unbox_usize(v_stop_3315_);
lean_dec(v_stop_3315_);
v_res_3319_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3_spec__5(v___x_936__boxed_3316_, v_as_3313_, v_i_boxed_3317_, v_stop_boxed_3318_);
lean_dec_ref(v_as_3313_);
v_r_3320_ = lean_box(v_res_3319_);
return v_r_3320_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3___boxed(lean_object* v___x_3321_, lean_object* v_x_3322_){
_start:
{
uint8_t v___x_944__boxed_3323_; uint8_t v_res_3324_; lean_object* v_r_3325_; 
v___x_944__boxed_3323_ = lean_unbox(v___x_3321_);
v_res_3324_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3(v___x_944__boxed_3323_, v_x_3322_);
lean_dec_ref(v_x_3322_);
v_r_3325_ = lean_box(v_res_3324_);
return v_r_3325_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1(uint8_t v___x_3326_, lean_object* v_t_3327_){
_start:
{
lean_object* v_root_3328_; lean_object* v_tail_3329_; uint8_t v___x_3330_; 
v_root_3328_ = lean_ctor_get(v_t_3327_, 0);
v_tail_3329_ = lean_ctor_get(v_t_3327_, 1);
v___x_3330_ = l_Lean_PersistentArray_anyMAux___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__3(v___x_3326_, v_root_3328_);
if (v___x_3330_ == 0)
{
lean_object* v___x_3331_; lean_object* v___x_3332_; uint8_t v___x_3333_; 
v___x_3331_ = lean_unsigned_to_nat(0u);
v___x_3332_ = lean_array_get_size(v_tail_3329_);
v___x_3333_ = lean_nat_dec_lt(v___x_3331_, v___x_3332_);
if (v___x_3333_ == 0)
{
return v___x_3333_;
}
else
{
size_t v___x_3334_; size_t v___x_3335_; uint8_t v___x_3336_; 
v___x_3334_ = ((size_t)0ULL);
v___x_3335_ = lean_usize_of_nat(v___x_3332_);
v___x_3336_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1_spec__4(v___x_3326_, v_tail_3329_, v___x_3334_, v___x_3335_);
return v___x_3336_;
}
}
else
{
return v___x_3330_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1___boxed(lean_object* v___x_3337_, lean_object* v_t_3338_){
_start:
{
uint8_t v___x_987__boxed_3339_; uint8_t v_res_3340_; lean_object* v_r_3341_; 
v___x_987__boxed_3339_ = lean_unbox(v___x_3337_);
v_res_3340_ = l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1(v___x_987__boxed_3339_, v_t_3338_);
lean_dec_ref(v_t_3338_);
v_r_3341_ = lean_box(v_res_3340_);
return v_r_3341_;
}
}
LEAN_EXPORT uint8_t l_Lean_MessageLog_hasErrors(lean_object* v_log_3342_){
_start:
{
lean_object* v_reported_3343_; lean_object* v_unreported_3344_; uint8_t v___x_3345_; 
v_reported_3343_ = lean_ctor_get(v_log_3342_, 0);
v_unreported_3344_ = lean_ctor_get(v_log_3342_, 1);
v___x_3345_ = l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__0(v_reported_3343_);
if (v___x_3345_ == 0)
{
uint8_t v___x_3346_; 
v___x_3346_ = l_Lean_PersistentArray_anyM___at___00Lean_MessageLog_hasErrors_spec__1(v___x_3345_, v_unreported_3344_);
return v___x_3346_;
}
else
{
return v___x_3345_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_hasErrors___boxed(lean_object* v_log_3347_){
_start:
{
uint8_t v_res_3348_; lean_object* v_r_3349_; 
v_res_3348_ = l_Lean_MessageLog_hasErrors(v_log_3347_);
lean_dec_ref(v_log_3347_);
v_r_3349_ = lean_box(v_res_3348_);
return v_r_3349_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_markAllReported(lean_object* v_log_3350_){
_start:
{
lean_object* v_reported_3351_; lean_object* v_unreported_3352_; lean_object* v_loggedKinds_3353_; lean_object* v___x_3355_; uint8_t v_isShared_3356_; uint8_t v_isSharedCheck_3364_; 
v_reported_3351_ = lean_ctor_get(v_log_3350_, 0);
v_unreported_3352_ = lean_ctor_get(v_log_3350_, 1);
v_loggedKinds_3353_ = lean_ctor_get(v_log_3350_, 2);
v_isSharedCheck_3364_ = !lean_is_exclusive(v_log_3350_);
if (v_isSharedCheck_3364_ == 0)
{
v___x_3355_ = v_log_3350_;
v_isShared_3356_ = v_isSharedCheck_3364_;
goto v_resetjp_3354_;
}
else
{
lean_inc(v_loggedKinds_3353_);
lean_inc(v_unreported_3352_);
lean_inc(v_reported_3351_);
lean_dec(v_log_3350_);
v___x_3355_ = lean_box(0);
v_isShared_3356_ = v_isSharedCheck_3364_;
goto v_resetjp_3354_;
}
v_resetjp_3354_:
{
lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3362_; 
v___x_3357_ = l_Lean_PersistentArray_append___redArg(v_reported_3351_, v_unreported_3352_);
lean_dec_ref(v_unreported_3352_);
v___x_3358_ = lean_unsigned_to_nat(32u);
v___x_3359_ = lean_mk_empty_array_with_capacity(v___x_3358_);
lean_dec_ref(v___x_3359_);
v___x_3360_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__1, &l_Lean_instInhabitedMessageLog_default___closed__1_once, _init_l_Lean_instInhabitedMessageLog_default___closed__1);
if (v_isShared_3356_ == 0)
{
lean_ctor_set(v___x_3355_, 1, v___x_3360_);
lean_ctor_set(v___x_3355_, 0, v___x_3357_);
v___x_3362_ = v___x_3355_;
goto v_reusejp_3361_;
}
else
{
lean_object* v_reuseFailAlloc_3363_; 
v_reuseFailAlloc_3363_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3363_, 0, v___x_3357_);
lean_ctor_set(v_reuseFailAlloc_3363_, 1, v___x_3360_);
lean_ctor_set(v_reuseFailAlloc_3363_, 2, v_loggedKinds_3353_);
v___x_3362_ = v_reuseFailAlloc_3363_;
goto v_reusejp_3361_;
}
v_reusejp_3361_:
{
return v___x_3362_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0(size_t v_sz_3365_, size_t v_i_3366_, lean_object* v_bs_3367_){
_start:
{
uint8_t v___x_3368_; 
v___x_3368_ = lean_usize_dec_lt(v_i_3366_, v_sz_3365_);
if (v___x_3368_ == 0)
{
return v_bs_3367_;
}
else
{
lean_object* v_v_3369_; lean_object* v_fileName_3370_; lean_object* v_pos_3371_; lean_object* v_endPos_3372_; uint8_t v_keepFullRange_3373_; uint8_t v_severity_3374_; uint8_t v_isSilent_3375_; lean_object* v_caption_3376_; lean_object* v_data_3377_; lean_object* v___x_3378_; lean_object* v_bs_x27_3379_; lean_object* v___y_3381_; 
v_v_3369_ = lean_array_uget(v_bs_3367_, v_i_3366_);
v_fileName_3370_ = lean_ctor_get(v_v_3369_, 0);
v_pos_3371_ = lean_ctor_get(v_v_3369_, 1);
v_endPos_3372_ = lean_ctor_get(v_v_3369_, 2);
v_keepFullRange_3373_ = lean_ctor_get_uint8(v_v_3369_, sizeof(void*)*5);
v_severity_3374_ = lean_ctor_get_uint8(v_v_3369_, sizeof(void*)*5 + 1);
v_isSilent_3375_ = lean_ctor_get_uint8(v_v_3369_, sizeof(void*)*5 + 2);
v_caption_3376_ = lean_ctor_get(v_v_3369_, 3);
v_data_3377_ = lean_ctor_get(v_v_3369_, 4);
v___x_3378_ = lean_unsigned_to_nat(0u);
v_bs_x27_3379_ = lean_array_uset(v_bs_3367_, v_i_3366_, v___x_3378_);
if (v_severity_3374_ == 2)
{
lean_object* v___x_3387_; uint8_t v_isShared_3388_; uint8_t v_isSharedCheck_3393_; 
lean_inc(v_data_3377_);
lean_inc_ref(v_caption_3376_);
lean_inc(v_endPos_3372_);
lean_inc_ref(v_pos_3371_);
lean_inc_ref(v_fileName_3370_);
v_isSharedCheck_3393_ = !lean_is_exclusive(v_v_3369_);
if (v_isSharedCheck_3393_ == 0)
{
lean_object* v_unused_3394_; lean_object* v_unused_3395_; lean_object* v_unused_3396_; lean_object* v_unused_3397_; lean_object* v_unused_3398_; 
v_unused_3394_ = lean_ctor_get(v_v_3369_, 4);
lean_dec(v_unused_3394_);
v_unused_3395_ = lean_ctor_get(v_v_3369_, 3);
lean_dec(v_unused_3395_);
v_unused_3396_ = lean_ctor_get(v_v_3369_, 2);
lean_dec(v_unused_3396_);
v_unused_3397_ = lean_ctor_get(v_v_3369_, 1);
lean_dec(v_unused_3397_);
v_unused_3398_ = lean_ctor_get(v_v_3369_, 0);
lean_dec(v_unused_3398_);
v___x_3387_ = v_v_3369_;
v_isShared_3388_ = v_isSharedCheck_3393_;
goto v_resetjp_3386_;
}
else
{
lean_dec(v_v_3369_);
v___x_3387_ = lean_box(0);
v_isShared_3388_ = v_isSharedCheck_3393_;
goto v_resetjp_3386_;
}
v_resetjp_3386_:
{
uint8_t v___x_3389_; lean_object* v___x_3391_; 
v___x_3389_ = 1;
if (v_isShared_3388_ == 0)
{
v___x_3391_ = v___x_3387_;
goto v_reusejp_3390_;
}
else
{
lean_object* v_reuseFailAlloc_3392_; 
v_reuseFailAlloc_3392_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_3392_, 0, v_fileName_3370_);
lean_ctor_set(v_reuseFailAlloc_3392_, 1, v_pos_3371_);
lean_ctor_set(v_reuseFailAlloc_3392_, 2, v_endPos_3372_);
lean_ctor_set(v_reuseFailAlloc_3392_, 3, v_caption_3376_);
lean_ctor_set(v_reuseFailAlloc_3392_, 4, v_data_3377_);
lean_ctor_set_uint8(v_reuseFailAlloc_3392_, sizeof(void*)*5, v_keepFullRange_3373_);
lean_ctor_set_uint8(v_reuseFailAlloc_3392_, sizeof(void*)*5 + 2, v_isSilent_3375_);
v___x_3391_ = v_reuseFailAlloc_3392_;
goto v_reusejp_3390_;
}
v_reusejp_3390_:
{
lean_ctor_set_uint8(v___x_3391_, sizeof(void*)*5 + 1, v___x_3389_);
v___y_3381_ = v___x_3391_;
goto v___jp_3380_;
}
}
}
else
{
v___y_3381_ = v_v_3369_;
goto v___jp_3380_;
}
v___jp_3380_:
{
size_t v___x_3382_; size_t v___x_3383_; lean_object* v___x_3384_; 
v___x_3382_ = ((size_t)1ULL);
v___x_3383_ = lean_usize_add(v_i_3366_, v___x_3382_);
v___x_3384_ = lean_array_uset(v_bs_x27_3379_, v_i_3366_, v___y_3381_);
v_i_3366_ = v___x_3383_;
v_bs_3367_ = v___x_3384_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0___boxed(lean_object* v_sz_3399_, lean_object* v_i_3400_, lean_object* v_bs_3401_){
_start:
{
size_t v_sz_boxed_3402_; size_t v_i_boxed_3403_; lean_object* v_res_3404_; 
v_sz_boxed_3402_ = lean_unbox_usize(v_sz_3399_);
lean_dec(v_sz_3399_);
v_i_boxed_3403_ = lean_unbox_usize(v_i_3400_);
lean_dec(v_i_3400_);
v_res_3404_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0(v_sz_boxed_3402_, v_i_boxed_3403_, v_bs_3401_);
return v_res_3404_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__3(size_t v_sz_3405_, size_t v_i_3406_, lean_object* v_bs_3407_){
_start:
{
uint8_t v___x_3408_; 
v___x_3408_ = lean_usize_dec_lt(v_i_3406_, v_sz_3405_);
if (v___x_3408_ == 0)
{
return v_bs_3407_;
}
else
{
lean_object* v_v_3409_; lean_object* v___x_3410_; lean_object* v_bs_x27_3411_; lean_object* v___x_3412_; size_t v___x_3413_; size_t v___x_3414_; lean_object* v___x_3415_; 
v_v_3409_ = lean_array_uget(v_bs_3407_, v_i_3406_);
v___x_3410_ = lean_unsigned_to_nat(0u);
v_bs_x27_3411_ = lean_array_uset(v_bs_3407_, v_i_3406_, v___x_3410_);
v___x_3412_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__2(v_v_3409_);
v___x_3413_ = ((size_t)1ULL);
v___x_3414_ = lean_usize_add(v_i_3406_, v___x_3413_);
v___x_3415_ = lean_array_uset(v_bs_x27_3411_, v_i_3406_, v___x_3412_);
v_i_3406_ = v___x_3414_;
v_bs_3407_ = v___x_3415_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__2(lean_object* v_x_3417_){
_start:
{
if (lean_ptr_tag(v_x_3417_) == 0)
{
lean_object* v_cs_3418_; lean_object* v___x_3420_; uint8_t v_isShared_3421_; uint8_t v_isSharedCheck_3428_; 
v_cs_3418_ = lean_ctor_get(v_x_3417_, 0);
v_isSharedCheck_3428_ = !lean_is_exclusive(v_x_3417_);
if (v_isSharedCheck_3428_ == 0)
{
v___x_3420_ = v_x_3417_;
v_isShared_3421_ = v_isSharedCheck_3428_;
goto v_resetjp_3419_;
}
else
{
lean_inc(v_cs_3418_);
lean_dec(v_x_3417_);
v___x_3420_ = lean_box(0);
v_isShared_3421_ = v_isSharedCheck_3428_;
goto v_resetjp_3419_;
}
v_resetjp_3419_:
{
size_t v_sz_3422_; size_t v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3426_; 
v_sz_3422_ = lean_array_size(v_cs_3418_);
v___x_3423_ = ((size_t)0ULL);
v___x_3424_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__3(v_sz_3422_, v___x_3423_, v_cs_3418_);
if (v_isShared_3421_ == 0)
{
lean_ctor_set(v___x_3420_, 0, v___x_3424_);
v___x_3426_ = v___x_3420_;
goto v_reusejp_3425_;
}
else
{
lean_object* v_reuseFailAlloc_3427_; 
v_reuseFailAlloc_3427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3427_, 0, v___x_3424_);
v___x_3426_ = v_reuseFailAlloc_3427_;
goto v_reusejp_3425_;
}
v_reusejp_3425_:
{
return v___x_3426_;
}
}
}
else
{
lean_object* v_vs_3429_; lean_object* v___x_3431_; uint8_t v_isShared_3432_; uint8_t v_isSharedCheck_3439_; 
v_vs_3429_ = lean_ctor_get(v_x_3417_, 0);
v_isSharedCheck_3439_ = !lean_is_exclusive(v_x_3417_);
if (v_isSharedCheck_3439_ == 0)
{
v___x_3431_ = v_x_3417_;
v_isShared_3432_ = v_isSharedCheck_3439_;
goto v_resetjp_3430_;
}
else
{
lean_inc(v_vs_3429_);
lean_dec(v_x_3417_);
v___x_3431_ = lean_box(0);
v_isShared_3432_ = v_isSharedCheck_3439_;
goto v_resetjp_3430_;
}
v_resetjp_3430_:
{
size_t v_sz_3433_; size_t v___x_3434_; lean_object* v___x_3435_; lean_object* v___x_3437_; 
v_sz_3433_ = lean_array_size(v_vs_3429_);
v___x_3434_ = ((size_t)0ULL);
v___x_3435_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0(v_sz_3433_, v___x_3434_, v_vs_3429_);
if (v_isShared_3432_ == 0)
{
lean_ctor_set(v___x_3431_, 0, v___x_3435_);
v___x_3437_ = v___x_3431_;
goto v_reusejp_3436_;
}
else
{
lean_object* v_reuseFailAlloc_3438_; 
v_reuseFailAlloc_3438_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3438_, 0, v___x_3435_);
v___x_3437_ = v_reuseFailAlloc_3438_;
goto v_reusejp_3436_;
}
v_reusejp_3436_:
{
return v___x_3437_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__3___boxed(lean_object* v_sz_3440_, lean_object* v_i_3441_, lean_object* v_bs_3442_){
_start:
{
size_t v_sz_boxed_3443_; size_t v_i_boxed_3444_; lean_object* v_res_3445_; 
v_sz_boxed_3443_ = lean_unbox_usize(v_sz_3440_);
lean_dec(v_sz_3440_);
v_i_boxed_3444_ = lean_unbox_usize(v_i_3441_);
lean_dec(v_i_3441_);
v_res_3445_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__3(v_sz_boxed_3443_, v_i_boxed_3444_, v_bs_3442_);
return v_res_3445_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1(lean_object* v_x_3446_){
_start:
{
if (lean_ptr_tag(v_x_3446_) == 0)
{
lean_object* v_cs_3447_; lean_object* v___x_3449_; uint8_t v_isShared_3450_; uint8_t v_isSharedCheck_3457_; 
v_cs_3447_ = lean_ctor_get(v_x_3446_, 0);
v_isSharedCheck_3457_ = !lean_is_exclusive(v_x_3446_);
if (v_isSharedCheck_3457_ == 0)
{
v___x_3449_ = v_x_3446_;
v_isShared_3450_ = v_isSharedCheck_3457_;
goto v_resetjp_3448_;
}
else
{
lean_inc(v_cs_3447_);
lean_dec(v_x_3446_);
v___x_3449_ = lean_box(0);
v_isShared_3450_ = v_isSharedCheck_3457_;
goto v_resetjp_3448_;
}
v_resetjp_3448_:
{
size_t v_sz_3451_; size_t v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3455_; 
v_sz_3451_ = lean_array_size(v_cs_3447_);
v___x_3452_ = ((size_t)0ULL);
v___x_3453_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1_spec__3(v_sz_3451_, v___x_3452_, v_cs_3447_);
if (v_isShared_3450_ == 0)
{
lean_ctor_set(v___x_3449_, 0, v___x_3453_);
v___x_3455_ = v___x_3449_;
goto v_reusejp_3454_;
}
else
{
lean_object* v_reuseFailAlloc_3456_; 
v_reuseFailAlloc_3456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3456_, 0, v___x_3453_);
v___x_3455_ = v_reuseFailAlloc_3456_;
goto v_reusejp_3454_;
}
v_reusejp_3454_:
{
return v___x_3455_;
}
}
}
else
{
lean_object* v_vs_3458_; lean_object* v___x_3460_; uint8_t v_isShared_3461_; uint8_t v_isSharedCheck_3468_; 
v_vs_3458_ = lean_ctor_get(v_x_3446_, 0);
v_isSharedCheck_3468_ = !lean_is_exclusive(v_x_3446_);
if (v_isSharedCheck_3468_ == 0)
{
v___x_3460_ = v_x_3446_;
v_isShared_3461_ = v_isSharedCheck_3468_;
goto v_resetjp_3459_;
}
else
{
lean_inc(v_vs_3458_);
lean_dec(v_x_3446_);
v___x_3460_ = lean_box(0);
v_isShared_3461_ = v_isSharedCheck_3468_;
goto v_resetjp_3459_;
}
v_resetjp_3459_:
{
size_t v_sz_3462_; size_t v___x_3463_; lean_object* v___x_3464_; lean_object* v___x_3466_; 
v_sz_3462_ = lean_array_size(v_vs_3458_);
v___x_3463_ = ((size_t)0ULL);
v___x_3464_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0(v_sz_3462_, v___x_3463_, v_vs_3458_);
if (v_isShared_3461_ == 0)
{
lean_ctor_set(v___x_3460_, 0, v___x_3464_);
v___x_3466_ = v___x_3460_;
goto v_reusejp_3465_;
}
else
{
lean_object* v_reuseFailAlloc_3467_; 
v_reuseFailAlloc_3467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3467_, 0, v___x_3464_);
v___x_3466_ = v_reuseFailAlloc_3467_;
goto v_reusejp_3465_;
}
v_reusejp_3465_:
{
return v___x_3466_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0(size_t v_sz_3469_, size_t v_i_3470_, lean_object* v_bs_3471_){
_start:
{
uint8_t v___x_3472_; 
v___x_3472_ = lean_usize_dec_lt(v_i_3470_, v_sz_3469_);
if (v___x_3472_ == 0)
{
return v_bs_3471_;
}
else
{
lean_object* v_v_3473_; lean_object* v_fileName_3474_; lean_object* v_pos_3475_; lean_object* v_endPos_3476_; uint8_t v_keepFullRange_3477_; uint8_t v_severity_3478_; uint8_t v_isSilent_3479_; lean_object* v_caption_3480_; lean_object* v_data_3481_; lean_object* v___x_3482_; lean_object* v_bs_x27_3483_; lean_object* v___y_3485_; 
v_v_3473_ = lean_array_uget(v_bs_3471_, v_i_3470_);
v_fileName_3474_ = lean_ctor_get(v_v_3473_, 0);
v_pos_3475_ = lean_ctor_get(v_v_3473_, 1);
v_endPos_3476_ = lean_ctor_get(v_v_3473_, 2);
v_keepFullRange_3477_ = lean_ctor_get_uint8(v_v_3473_, sizeof(void*)*5);
v_severity_3478_ = lean_ctor_get_uint8(v_v_3473_, sizeof(void*)*5 + 1);
v_isSilent_3479_ = lean_ctor_get_uint8(v_v_3473_, sizeof(void*)*5 + 2);
v_caption_3480_ = lean_ctor_get(v_v_3473_, 3);
v_data_3481_ = lean_ctor_get(v_v_3473_, 4);
v___x_3482_ = lean_unsigned_to_nat(0u);
v_bs_x27_3483_ = lean_array_uset(v_bs_3471_, v_i_3470_, v___x_3482_);
if (v_severity_3478_ == 2)
{
lean_object* v___x_3491_; uint8_t v_isShared_3492_; uint8_t v_isSharedCheck_3497_; 
lean_inc(v_data_3481_);
lean_inc_ref(v_caption_3480_);
lean_inc(v_endPos_3476_);
lean_inc_ref(v_pos_3475_);
lean_inc_ref(v_fileName_3474_);
v_isSharedCheck_3497_ = !lean_is_exclusive(v_v_3473_);
if (v_isSharedCheck_3497_ == 0)
{
lean_object* v_unused_3498_; lean_object* v_unused_3499_; lean_object* v_unused_3500_; lean_object* v_unused_3501_; lean_object* v_unused_3502_; 
v_unused_3498_ = lean_ctor_get(v_v_3473_, 4);
lean_dec(v_unused_3498_);
v_unused_3499_ = lean_ctor_get(v_v_3473_, 3);
lean_dec(v_unused_3499_);
v_unused_3500_ = lean_ctor_get(v_v_3473_, 2);
lean_dec(v_unused_3500_);
v_unused_3501_ = lean_ctor_get(v_v_3473_, 1);
lean_dec(v_unused_3501_);
v_unused_3502_ = lean_ctor_get(v_v_3473_, 0);
lean_dec(v_unused_3502_);
v___x_3491_ = v_v_3473_;
v_isShared_3492_ = v_isSharedCheck_3497_;
goto v_resetjp_3490_;
}
else
{
lean_dec(v_v_3473_);
v___x_3491_ = lean_box(0);
v_isShared_3492_ = v_isSharedCheck_3497_;
goto v_resetjp_3490_;
}
v_resetjp_3490_:
{
uint8_t v___x_3493_; lean_object* v___x_3495_; 
v___x_3493_ = 1;
if (v_isShared_3492_ == 0)
{
v___x_3495_ = v___x_3491_;
goto v_reusejp_3494_;
}
else
{
lean_object* v_reuseFailAlloc_3496_; 
v_reuseFailAlloc_3496_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_3496_, 0, v_fileName_3474_);
lean_ctor_set(v_reuseFailAlloc_3496_, 1, v_pos_3475_);
lean_ctor_set(v_reuseFailAlloc_3496_, 2, v_endPos_3476_);
lean_ctor_set(v_reuseFailAlloc_3496_, 3, v_caption_3480_);
lean_ctor_set(v_reuseFailAlloc_3496_, 4, v_data_3481_);
lean_ctor_set_uint8(v_reuseFailAlloc_3496_, sizeof(void*)*5, v_keepFullRange_3477_);
lean_ctor_set_uint8(v_reuseFailAlloc_3496_, sizeof(void*)*5 + 2, v_isSilent_3479_);
v___x_3495_ = v_reuseFailAlloc_3496_;
goto v_reusejp_3494_;
}
v_reusejp_3494_:
{
lean_ctor_set_uint8(v___x_3495_, sizeof(void*)*5 + 1, v___x_3493_);
v___y_3485_ = v___x_3495_;
goto v___jp_3484_;
}
}
}
else
{
v___y_3485_ = v_v_3473_;
goto v___jp_3484_;
}
v___jp_3484_:
{
size_t v___x_3486_; size_t v___x_3487_; lean_object* v___x_3488_; lean_object* v___x_3489_; 
v___x_3486_ = ((size_t)1ULL);
v___x_3487_ = lean_usize_add(v_i_3470_, v___x_3486_);
v___x_3488_ = lean_array_uset(v_bs_x27_3483_, v_i_3470_, v___y_3485_);
v___x_3489_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0_spec__0(v_sz_3469_, v___x_3487_, v___x_3488_);
return v___x_3489_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0___boxed(lean_object* v_sz_3503_, lean_object* v_i_3504_, lean_object* v_bs_3505_){
_start:
{
size_t v_sz_boxed_3506_; size_t v_i_boxed_3507_; lean_object* v_res_3508_; 
v_sz_boxed_3506_ = lean_unbox_usize(v_sz_3503_);
lean_dec(v_sz_3503_);
v_i_boxed_3507_ = lean_unbox_usize(v_i_3504_);
lean_dec(v_i_3504_);
v_res_3508_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0(v_sz_boxed_3506_, v_i_boxed_3507_, v_bs_3505_);
return v_res_3508_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_errorsToWarnings(lean_object* v_log_3513_){
_start:
{
lean_object* v___x_3514_; lean_object* v_unreported_3515_; lean_object* v___x_3517_; uint8_t v_isShared_3518_; uint8_t v_isSharedCheck_3544_; 
v___x_3514_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__1, &l_Lean_instInhabitedMessageLog_default___closed__1_once, _init_l_Lean_instInhabitedMessageLog_default___closed__1);
v_unreported_3515_ = lean_ctor_get(v_log_3513_, 1);
v_isSharedCheck_3544_ = !lean_is_exclusive(v_log_3513_);
if (v_isSharedCheck_3544_ == 0)
{
lean_object* v_unused_3545_; lean_object* v_unused_3546_; 
v_unused_3545_ = lean_ctor_get(v_log_3513_, 2);
lean_dec(v_unused_3545_);
v_unused_3546_ = lean_ctor_get(v_log_3513_, 0);
lean_dec(v_unused_3546_);
v___x_3517_ = v_log_3513_;
v_isShared_3518_ = v_isSharedCheck_3544_;
goto v_resetjp_3516_;
}
else
{
lean_inc(v_unreported_3515_);
lean_dec(v_log_3513_);
v___x_3517_ = lean_box(0);
v_isShared_3518_ = v_isSharedCheck_3544_;
goto v_resetjp_3516_;
}
v_resetjp_3516_:
{
lean_object* v___y_3520_; uint8_t v___x_3540_; 
v___x_3540_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_unreported_3515_);
if (v___x_3540_ == 0)
{
lean_object* v_root_3541_; lean_object* v___x_3542_; 
v_root_3541_ = lean_ctor_get(v_unreported_3515_, 0);
lean_inc_ref(v_root_3541_);
v___x_3542_ = l_Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToWarnings_spec__1(v_root_3541_);
v___y_3520_ = v___x_3542_;
goto v___jp_3519_;
}
else
{
lean_object* v___x_3543_; 
v___x_3543_ = ((lean_object*)(l_Lean_MessageLog_errorsToWarnings___closed__1));
v___y_3520_ = v___x_3543_;
goto v___jp_3519_;
}
v___jp_3519_:
{
lean_object* v_tail_3521_; lean_object* v_size_3522_; size_t v_shift_3523_; lean_object* v_tailOff_3524_; lean_object* v___x_3526_; uint8_t v_isShared_3527_; uint8_t v_isSharedCheck_3538_; 
v_tail_3521_ = lean_ctor_get(v_unreported_3515_, 1);
v_size_3522_ = lean_ctor_get(v_unreported_3515_, 2);
v_shift_3523_ = lean_ctor_get_usize(v_unreported_3515_, 4);
v_tailOff_3524_ = lean_ctor_get(v_unreported_3515_, 3);
v_isSharedCheck_3538_ = !lean_is_exclusive(v_unreported_3515_);
if (v_isSharedCheck_3538_ == 0)
{
lean_object* v_unused_3539_; 
v_unused_3539_ = lean_ctor_get(v_unreported_3515_, 0);
lean_dec(v_unused_3539_);
v___x_3526_ = v_unreported_3515_;
v_isShared_3527_ = v_isSharedCheck_3538_;
goto v_resetjp_3525_;
}
else
{
lean_inc(v_tailOff_3524_);
lean_inc(v_size_3522_);
lean_inc(v_tail_3521_);
lean_dec(v_unreported_3515_);
v___x_3526_ = lean_box(0);
v_isShared_3527_ = v_isSharedCheck_3538_;
goto v_resetjp_3525_;
}
v_resetjp_3525_:
{
size_t v_sz_3528_; size_t v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3532_; 
v_sz_3528_ = lean_array_size(v_tail_3521_);
v___x_3529_ = ((size_t)0ULL);
v___x_3530_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToWarnings_spec__0(v_sz_3528_, v___x_3529_, v_tail_3521_);
if (v_isShared_3527_ == 0)
{
lean_ctor_set(v___x_3526_, 1, v___x_3530_);
lean_ctor_set(v___x_3526_, 0, v___y_3520_);
v___x_3532_ = v___x_3526_;
goto v_reusejp_3531_;
}
else
{
lean_object* v_reuseFailAlloc_3537_; 
v_reuseFailAlloc_3537_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_3537_, 0, v___y_3520_);
lean_ctor_set(v_reuseFailAlloc_3537_, 1, v___x_3530_);
lean_ctor_set(v_reuseFailAlloc_3537_, 2, v_size_3522_);
lean_ctor_set(v_reuseFailAlloc_3537_, 3, v_tailOff_3524_);
lean_ctor_set_usize(v_reuseFailAlloc_3537_, 4, v_shift_3523_);
v___x_3532_ = v_reuseFailAlloc_3537_;
goto v_reusejp_3531_;
}
v_reusejp_3531_:
{
lean_object* v___x_3533_; lean_object* v___x_3535_; 
v___x_3533_ = l_Lean_NameSet_empty;
if (v_isShared_3518_ == 0)
{
lean_ctor_set(v___x_3517_, 2, v___x_3533_);
lean_ctor_set(v___x_3517_, 1, v___x_3532_);
lean_ctor_set(v___x_3517_, 0, v___x_3514_);
v___x_3535_ = v___x_3517_;
goto v_reusejp_3534_;
}
else
{
lean_object* v_reuseFailAlloc_3536_; 
v_reuseFailAlloc_3536_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3536_, 0, v___x_3514_);
lean_ctor_set(v_reuseFailAlloc_3536_, 1, v___x_3532_);
lean_ctor_set(v_reuseFailAlloc_3536_, 2, v___x_3533_);
v___x_3535_ = v_reuseFailAlloc_3536_;
goto v_reusejp_3534_;
}
v_reusejp_3534_:
{
return v___x_3535_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0(size_t v_sz_3547_, size_t v_i_3548_, lean_object* v_bs_3549_){
_start:
{
uint8_t v___x_3550_; 
v___x_3550_ = lean_usize_dec_lt(v_i_3548_, v_sz_3547_);
if (v___x_3550_ == 0)
{
return v_bs_3549_;
}
else
{
lean_object* v_v_3551_; lean_object* v_fileName_3552_; lean_object* v_pos_3553_; lean_object* v_endPos_3554_; uint8_t v_keepFullRange_3555_; uint8_t v_severity_3556_; uint8_t v_isSilent_3557_; lean_object* v_caption_3558_; lean_object* v_data_3559_; lean_object* v___x_3560_; lean_object* v_bs_x27_3561_; lean_object* v___y_3563_; 
v_v_3551_ = lean_array_uget(v_bs_3549_, v_i_3548_);
v_fileName_3552_ = lean_ctor_get(v_v_3551_, 0);
v_pos_3553_ = lean_ctor_get(v_v_3551_, 1);
v_endPos_3554_ = lean_ctor_get(v_v_3551_, 2);
v_keepFullRange_3555_ = lean_ctor_get_uint8(v_v_3551_, sizeof(void*)*5);
v_severity_3556_ = lean_ctor_get_uint8(v_v_3551_, sizeof(void*)*5 + 1);
v_isSilent_3557_ = lean_ctor_get_uint8(v_v_3551_, sizeof(void*)*5 + 2);
v_caption_3558_ = lean_ctor_get(v_v_3551_, 3);
v_data_3559_ = lean_ctor_get(v_v_3551_, 4);
v___x_3560_ = lean_unsigned_to_nat(0u);
v_bs_x27_3561_ = lean_array_uset(v_bs_3549_, v_i_3548_, v___x_3560_);
if (v_severity_3556_ == 2)
{
lean_object* v___x_3569_; uint8_t v_isShared_3570_; uint8_t v_isSharedCheck_3575_; 
lean_inc(v_data_3559_);
lean_inc_ref(v_caption_3558_);
lean_inc(v_endPos_3554_);
lean_inc_ref(v_pos_3553_);
lean_inc_ref(v_fileName_3552_);
v_isSharedCheck_3575_ = !lean_is_exclusive(v_v_3551_);
if (v_isSharedCheck_3575_ == 0)
{
lean_object* v_unused_3576_; lean_object* v_unused_3577_; lean_object* v_unused_3578_; lean_object* v_unused_3579_; lean_object* v_unused_3580_; 
v_unused_3576_ = lean_ctor_get(v_v_3551_, 4);
lean_dec(v_unused_3576_);
v_unused_3577_ = lean_ctor_get(v_v_3551_, 3);
lean_dec(v_unused_3577_);
v_unused_3578_ = lean_ctor_get(v_v_3551_, 2);
lean_dec(v_unused_3578_);
v_unused_3579_ = lean_ctor_get(v_v_3551_, 1);
lean_dec(v_unused_3579_);
v_unused_3580_ = lean_ctor_get(v_v_3551_, 0);
lean_dec(v_unused_3580_);
v___x_3569_ = v_v_3551_;
v_isShared_3570_ = v_isSharedCheck_3575_;
goto v_resetjp_3568_;
}
else
{
lean_dec(v_v_3551_);
v___x_3569_ = lean_box(0);
v_isShared_3570_ = v_isSharedCheck_3575_;
goto v_resetjp_3568_;
}
v_resetjp_3568_:
{
uint8_t v___x_3571_; lean_object* v___x_3573_; 
v___x_3571_ = 0;
if (v_isShared_3570_ == 0)
{
v___x_3573_ = v___x_3569_;
goto v_reusejp_3572_;
}
else
{
lean_object* v_reuseFailAlloc_3574_; 
v_reuseFailAlloc_3574_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_3574_, 0, v_fileName_3552_);
lean_ctor_set(v_reuseFailAlloc_3574_, 1, v_pos_3553_);
lean_ctor_set(v_reuseFailAlloc_3574_, 2, v_endPos_3554_);
lean_ctor_set(v_reuseFailAlloc_3574_, 3, v_caption_3558_);
lean_ctor_set(v_reuseFailAlloc_3574_, 4, v_data_3559_);
lean_ctor_set_uint8(v_reuseFailAlloc_3574_, sizeof(void*)*5, v_keepFullRange_3555_);
lean_ctor_set_uint8(v_reuseFailAlloc_3574_, sizeof(void*)*5 + 2, v_isSilent_3557_);
v___x_3573_ = v_reuseFailAlloc_3574_;
goto v_reusejp_3572_;
}
v_reusejp_3572_:
{
lean_ctor_set_uint8(v___x_3573_, sizeof(void*)*5 + 1, v___x_3571_);
v___y_3563_ = v___x_3573_;
goto v___jp_3562_;
}
}
}
else
{
v___y_3563_ = v_v_3551_;
goto v___jp_3562_;
}
v___jp_3562_:
{
size_t v___x_3564_; size_t v___x_3565_; lean_object* v___x_3566_; 
v___x_3564_ = ((size_t)1ULL);
v___x_3565_ = lean_usize_add(v_i_3548_, v___x_3564_);
v___x_3566_ = lean_array_uset(v_bs_x27_3561_, v_i_3548_, v___y_3563_);
v_i_3548_ = v___x_3565_;
v_bs_3549_ = v___x_3566_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0___boxed(lean_object* v_sz_3581_, lean_object* v_i_3582_, lean_object* v_bs_3583_){
_start:
{
size_t v_sz_boxed_3584_; size_t v_i_boxed_3585_; lean_object* v_res_3586_; 
v_sz_boxed_3584_ = lean_unbox_usize(v_sz_3581_);
lean_dec(v_sz_3581_);
v_i_boxed_3585_ = lean_unbox_usize(v_i_3582_);
lean_dec(v_i_3582_);
v_res_3586_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0(v_sz_boxed_3584_, v_i_boxed_3585_, v_bs_3583_);
return v_res_3586_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__3(size_t v_sz_3587_, size_t v_i_3588_, lean_object* v_bs_3589_){
_start:
{
uint8_t v___x_3590_; 
v___x_3590_ = lean_usize_dec_lt(v_i_3588_, v_sz_3587_);
if (v___x_3590_ == 0)
{
return v_bs_3589_;
}
else
{
lean_object* v_v_3591_; lean_object* v___x_3592_; lean_object* v_bs_x27_3593_; lean_object* v___x_3594_; size_t v___x_3595_; size_t v___x_3596_; lean_object* v___x_3597_; 
v_v_3591_ = lean_array_uget(v_bs_3589_, v_i_3588_);
v___x_3592_ = lean_unsigned_to_nat(0u);
v_bs_x27_3593_ = lean_array_uset(v_bs_3589_, v_i_3588_, v___x_3592_);
v___x_3594_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__2(v_v_3591_);
v___x_3595_ = ((size_t)1ULL);
v___x_3596_ = lean_usize_add(v_i_3588_, v___x_3595_);
v___x_3597_ = lean_array_uset(v_bs_x27_3593_, v_i_3588_, v___x_3594_);
v_i_3588_ = v___x_3596_;
v_bs_3589_ = v___x_3597_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__2(lean_object* v_x_3599_){
_start:
{
if (lean_ptr_tag(v_x_3599_) == 0)
{
lean_object* v_cs_3600_; lean_object* v___x_3602_; uint8_t v_isShared_3603_; uint8_t v_isSharedCheck_3610_; 
v_cs_3600_ = lean_ctor_get(v_x_3599_, 0);
v_isSharedCheck_3610_ = !lean_is_exclusive(v_x_3599_);
if (v_isSharedCheck_3610_ == 0)
{
v___x_3602_ = v_x_3599_;
v_isShared_3603_ = v_isSharedCheck_3610_;
goto v_resetjp_3601_;
}
else
{
lean_inc(v_cs_3600_);
lean_dec(v_x_3599_);
v___x_3602_ = lean_box(0);
v_isShared_3603_ = v_isSharedCheck_3610_;
goto v_resetjp_3601_;
}
v_resetjp_3601_:
{
size_t v_sz_3604_; size_t v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3608_; 
v_sz_3604_ = lean_array_size(v_cs_3600_);
v___x_3605_ = ((size_t)0ULL);
v___x_3606_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__3(v_sz_3604_, v___x_3605_, v_cs_3600_);
if (v_isShared_3603_ == 0)
{
lean_ctor_set(v___x_3602_, 0, v___x_3606_);
v___x_3608_ = v___x_3602_;
goto v_reusejp_3607_;
}
else
{
lean_object* v_reuseFailAlloc_3609_; 
v_reuseFailAlloc_3609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3609_, 0, v___x_3606_);
v___x_3608_ = v_reuseFailAlloc_3609_;
goto v_reusejp_3607_;
}
v_reusejp_3607_:
{
return v___x_3608_;
}
}
}
else
{
lean_object* v_vs_3611_; lean_object* v___x_3613_; uint8_t v_isShared_3614_; uint8_t v_isSharedCheck_3621_; 
v_vs_3611_ = lean_ctor_get(v_x_3599_, 0);
v_isSharedCheck_3621_ = !lean_is_exclusive(v_x_3599_);
if (v_isSharedCheck_3621_ == 0)
{
v___x_3613_ = v_x_3599_;
v_isShared_3614_ = v_isSharedCheck_3621_;
goto v_resetjp_3612_;
}
else
{
lean_inc(v_vs_3611_);
lean_dec(v_x_3599_);
v___x_3613_ = lean_box(0);
v_isShared_3614_ = v_isSharedCheck_3621_;
goto v_resetjp_3612_;
}
v_resetjp_3612_:
{
size_t v_sz_3615_; size_t v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3619_; 
v_sz_3615_ = lean_array_size(v_vs_3611_);
v___x_3616_ = ((size_t)0ULL);
v___x_3617_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0(v_sz_3615_, v___x_3616_, v_vs_3611_);
if (v_isShared_3614_ == 0)
{
lean_ctor_set(v___x_3613_, 0, v___x_3617_);
v___x_3619_ = v___x_3613_;
goto v_reusejp_3618_;
}
else
{
lean_object* v_reuseFailAlloc_3620_; 
v_reuseFailAlloc_3620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3620_, 0, v___x_3617_);
v___x_3619_ = v_reuseFailAlloc_3620_;
goto v_reusejp_3618_;
}
v_reusejp_3618_:
{
return v___x_3619_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__3___boxed(lean_object* v_sz_3622_, lean_object* v_i_3623_, lean_object* v_bs_3624_){
_start:
{
size_t v_sz_boxed_3625_; size_t v_i_boxed_3626_; lean_object* v_res_3627_; 
v_sz_boxed_3625_ = lean_unbox_usize(v_sz_3622_);
lean_dec(v_sz_3622_);
v_i_boxed_3626_ = lean_unbox_usize(v_i_3623_);
lean_dec(v_i_3623_);
v_res_3627_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__3(v_sz_boxed_3625_, v_i_boxed_3626_, v_bs_3624_);
return v_res_3627_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1(lean_object* v_x_3628_){
_start:
{
if (lean_ptr_tag(v_x_3628_) == 0)
{
lean_object* v_cs_3629_; lean_object* v___x_3631_; uint8_t v_isShared_3632_; uint8_t v_isSharedCheck_3639_; 
v_cs_3629_ = lean_ctor_get(v_x_3628_, 0);
v_isSharedCheck_3639_ = !lean_is_exclusive(v_x_3628_);
if (v_isSharedCheck_3639_ == 0)
{
v___x_3631_ = v_x_3628_;
v_isShared_3632_ = v_isSharedCheck_3639_;
goto v_resetjp_3630_;
}
else
{
lean_inc(v_cs_3629_);
lean_dec(v_x_3628_);
v___x_3631_ = lean_box(0);
v_isShared_3632_ = v_isSharedCheck_3639_;
goto v_resetjp_3630_;
}
v_resetjp_3630_:
{
size_t v_sz_3633_; size_t v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3637_; 
v_sz_3633_ = lean_array_size(v_cs_3629_);
v___x_3634_ = ((size_t)0ULL);
v___x_3635_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1_spec__3(v_sz_3633_, v___x_3634_, v_cs_3629_);
if (v_isShared_3632_ == 0)
{
lean_ctor_set(v___x_3631_, 0, v___x_3635_);
v___x_3637_ = v___x_3631_;
goto v_reusejp_3636_;
}
else
{
lean_object* v_reuseFailAlloc_3638_; 
v_reuseFailAlloc_3638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3638_, 0, v___x_3635_);
v___x_3637_ = v_reuseFailAlloc_3638_;
goto v_reusejp_3636_;
}
v_reusejp_3636_:
{
return v___x_3637_;
}
}
}
else
{
lean_object* v_vs_3640_; lean_object* v___x_3642_; uint8_t v_isShared_3643_; uint8_t v_isSharedCheck_3650_; 
v_vs_3640_ = lean_ctor_get(v_x_3628_, 0);
v_isSharedCheck_3650_ = !lean_is_exclusive(v_x_3628_);
if (v_isSharedCheck_3650_ == 0)
{
v___x_3642_ = v_x_3628_;
v_isShared_3643_ = v_isSharedCheck_3650_;
goto v_resetjp_3641_;
}
else
{
lean_inc(v_vs_3640_);
lean_dec(v_x_3628_);
v___x_3642_ = lean_box(0);
v_isShared_3643_ = v_isSharedCheck_3650_;
goto v_resetjp_3641_;
}
v_resetjp_3641_:
{
size_t v_sz_3644_; size_t v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3648_; 
v_sz_3644_ = lean_array_size(v_vs_3640_);
v___x_3645_ = ((size_t)0ULL);
v___x_3646_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0(v_sz_3644_, v___x_3645_, v_vs_3640_);
if (v_isShared_3643_ == 0)
{
lean_ctor_set(v___x_3642_, 0, v___x_3646_);
v___x_3648_ = v___x_3642_;
goto v_reusejp_3647_;
}
else
{
lean_object* v_reuseFailAlloc_3649_; 
v_reuseFailAlloc_3649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3649_, 0, v___x_3646_);
v___x_3648_ = v_reuseFailAlloc_3649_;
goto v_reusejp_3647_;
}
v_reusejp_3647_:
{
return v___x_3648_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0(size_t v_sz_3651_, size_t v_i_3652_, lean_object* v_bs_3653_){
_start:
{
uint8_t v___x_3654_; 
v___x_3654_ = lean_usize_dec_lt(v_i_3652_, v_sz_3651_);
if (v___x_3654_ == 0)
{
return v_bs_3653_;
}
else
{
lean_object* v_v_3655_; lean_object* v_fileName_3656_; lean_object* v_pos_3657_; lean_object* v_endPos_3658_; uint8_t v_keepFullRange_3659_; uint8_t v_severity_3660_; uint8_t v_isSilent_3661_; lean_object* v_caption_3662_; lean_object* v_data_3663_; lean_object* v___x_3664_; lean_object* v_bs_x27_3665_; lean_object* v___y_3667_; 
v_v_3655_ = lean_array_uget(v_bs_3653_, v_i_3652_);
v_fileName_3656_ = lean_ctor_get(v_v_3655_, 0);
v_pos_3657_ = lean_ctor_get(v_v_3655_, 1);
v_endPos_3658_ = lean_ctor_get(v_v_3655_, 2);
v_keepFullRange_3659_ = lean_ctor_get_uint8(v_v_3655_, sizeof(void*)*5);
v_severity_3660_ = lean_ctor_get_uint8(v_v_3655_, sizeof(void*)*5 + 1);
v_isSilent_3661_ = lean_ctor_get_uint8(v_v_3655_, sizeof(void*)*5 + 2);
v_caption_3662_ = lean_ctor_get(v_v_3655_, 3);
v_data_3663_ = lean_ctor_get(v_v_3655_, 4);
v___x_3664_ = lean_unsigned_to_nat(0u);
v_bs_x27_3665_ = lean_array_uset(v_bs_3653_, v_i_3652_, v___x_3664_);
if (v_severity_3660_ == 2)
{
lean_object* v___x_3673_; uint8_t v_isShared_3674_; uint8_t v_isSharedCheck_3679_; 
lean_inc(v_data_3663_);
lean_inc_ref(v_caption_3662_);
lean_inc(v_endPos_3658_);
lean_inc_ref(v_pos_3657_);
lean_inc_ref(v_fileName_3656_);
v_isSharedCheck_3679_ = !lean_is_exclusive(v_v_3655_);
if (v_isSharedCheck_3679_ == 0)
{
lean_object* v_unused_3680_; lean_object* v_unused_3681_; lean_object* v_unused_3682_; lean_object* v_unused_3683_; lean_object* v_unused_3684_; 
v_unused_3680_ = lean_ctor_get(v_v_3655_, 4);
lean_dec(v_unused_3680_);
v_unused_3681_ = lean_ctor_get(v_v_3655_, 3);
lean_dec(v_unused_3681_);
v_unused_3682_ = lean_ctor_get(v_v_3655_, 2);
lean_dec(v_unused_3682_);
v_unused_3683_ = lean_ctor_get(v_v_3655_, 1);
lean_dec(v_unused_3683_);
v_unused_3684_ = lean_ctor_get(v_v_3655_, 0);
lean_dec(v_unused_3684_);
v___x_3673_ = v_v_3655_;
v_isShared_3674_ = v_isSharedCheck_3679_;
goto v_resetjp_3672_;
}
else
{
lean_dec(v_v_3655_);
v___x_3673_ = lean_box(0);
v_isShared_3674_ = v_isSharedCheck_3679_;
goto v_resetjp_3672_;
}
v_resetjp_3672_:
{
uint8_t v___x_3675_; lean_object* v___x_3677_; 
v___x_3675_ = 0;
if (v_isShared_3674_ == 0)
{
v___x_3677_ = v___x_3673_;
goto v_reusejp_3676_;
}
else
{
lean_object* v_reuseFailAlloc_3678_; 
v_reuseFailAlloc_3678_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_3678_, 0, v_fileName_3656_);
lean_ctor_set(v_reuseFailAlloc_3678_, 1, v_pos_3657_);
lean_ctor_set(v_reuseFailAlloc_3678_, 2, v_endPos_3658_);
lean_ctor_set(v_reuseFailAlloc_3678_, 3, v_caption_3662_);
lean_ctor_set(v_reuseFailAlloc_3678_, 4, v_data_3663_);
lean_ctor_set_uint8(v_reuseFailAlloc_3678_, sizeof(void*)*5, v_keepFullRange_3659_);
lean_ctor_set_uint8(v_reuseFailAlloc_3678_, sizeof(void*)*5 + 2, v_isSilent_3661_);
v___x_3677_ = v_reuseFailAlloc_3678_;
goto v_reusejp_3676_;
}
v_reusejp_3676_:
{
lean_ctor_set_uint8(v___x_3677_, sizeof(void*)*5 + 1, v___x_3675_);
v___y_3667_ = v___x_3677_;
goto v___jp_3666_;
}
}
}
else
{
v___y_3667_ = v_v_3655_;
goto v___jp_3666_;
}
v___jp_3666_:
{
size_t v___x_3668_; size_t v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; 
v___x_3668_ = ((size_t)1ULL);
v___x_3669_ = lean_usize_add(v_i_3652_, v___x_3668_);
v___x_3670_ = lean_array_uset(v_bs_x27_3665_, v_i_3652_, v___y_3667_);
v___x_3671_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0_spec__0(v_sz_3651_, v___x_3669_, v___x_3670_);
return v___x_3671_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0___boxed(lean_object* v_sz_3685_, lean_object* v_i_3686_, lean_object* v_bs_3687_){
_start:
{
size_t v_sz_boxed_3688_; size_t v_i_boxed_3689_; lean_object* v_res_3690_; 
v_sz_boxed_3688_ = lean_unbox_usize(v_sz_3685_);
lean_dec(v_sz_3685_);
v_i_boxed_3689_ = lean_unbox_usize(v_i_3686_);
lean_dec(v_i_3686_);
v_res_3690_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0(v_sz_boxed_3688_, v_i_boxed_3689_, v_bs_3687_);
return v_res_3690_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_errorsToInfos(lean_object* v_log_3691_){
_start:
{
lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v_unreported_3695_; lean_object* v___x_3697_; uint8_t v_isShared_3698_; uint8_t v_isSharedCheck_3724_; 
v___x_3692_ = lean_unsigned_to_nat(32u);
v___x_3693_ = lean_mk_empty_array_with_capacity(v___x_3692_);
lean_dec_ref(v___x_3693_);
v___x_3694_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__1, &l_Lean_instInhabitedMessageLog_default___closed__1_once, _init_l_Lean_instInhabitedMessageLog_default___closed__1);
v_unreported_3695_ = lean_ctor_get(v_log_3691_, 1);
v_isSharedCheck_3724_ = !lean_is_exclusive(v_log_3691_);
if (v_isSharedCheck_3724_ == 0)
{
lean_object* v_unused_3725_; lean_object* v_unused_3726_; 
v_unused_3725_ = lean_ctor_get(v_log_3691_, 2);
lean_dec(v_unused_3725_);
v_unused_3726_ = lean_ctor_get(v_log_3691_, 0);
lean_dec(v_unused_3726_);
v___x_3697_ = v_log_3691_;
v_isShared_3698_ = v_isSharedCheck_3724_;
goto v_resetjp_3696_;
}
else
{
lean_inc(v_unreported_3695_);
lean_dec(v_log_3691_);
v___x_3697_ = lean_box(0);
v_isShared_3698_ = v_isSharedCheck_3724_;
goto v_resetjp_3696_;
}
v_resetjp_3696_:
{
lean_object* v___y_3700_; uint8_t v___x_3720_; 
v___x_3720_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_unreported_3695_);
if (v___x_3720_ == 0)
{
lean_object* v_root_3721_; lean_object* v___x_3722_; 
v_root_3721_ = lean_ctor_get(v_unreported_3695_, 0);
lean_inc_ref(v_root_3721_);
v___x_3722_ = l_Lean_PersistentArray_mapMAux___at___00Lean_MessageLog_errorsToInfos_spec__1(v_root_3721_);
v___y_3700_ = v___x_3722_;
goto v___jp_3699_;
}
else
{
lean_object* v___x_3723_; 
v___x_3723_ = ((lean_object*)(l_Lean_MessageLog_errorsToWarnings___closed__1));
v___y_3700_ = v___x_3723_;
goto v___jp_3699_;
}
v___jp_3699_:
{
lean_object* v_tail_3701_; lean_object* v_size_3702_; size_t v_shift_3703_; lean_object* v_tailOff_3704_; lean_object* v___x_3706_; uint8_t v_isShared_3707_; uint8_t v_isSharedCheck_3718_; 
v_tail_3701_ = lean_ctor_get(v_unreported_3695_, 1);
v_size_3702_ = lean_ctor_get(v_unreported_3695_, 2);
v_shift_3703_ = lean_ctor_get_usize(v_unreported_3695_, 4);
v_tailOff_3704_ = lean_ctor_get(v_unreported_3695_, 3);
v_isSharedCheck_3718_ = !lean_is_exclusive(v_unreported_3695_);
if (v_isSharedCheck_3718_ == 0)
{
lean_object* v_unused_3719_; 
v_unused_3719_ = lean_ctor_get(v_unreported_3695_, 0);
lean_dec(v_unused_3719_);
v___x_3706_ = v_unreported_3695_;
v_isShared_3707_ = v_isSharedCheck_3718_;
goto v_resetjp_3705_;
}
else
{
lean_inc(v_tailOff_3704_);
lean_inc(v_size_3702_);
lean_inc(v_tail_3701_);
lean_dec(v_unreported_3695_);
v___x_3706_ = lean_box(0);
v_isShared_3707_ = v_isSharedCheck_3718_;
goto v_resetjp_3705_;
}
v_resetjp_3705_:
{
size_t v_sz_3708_; size_t v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3712_; 
v_sz_3708_ = lean_array_size(v_tail_3701_);
v___x_3709_ = ((size_t)0ULL);
v___x_3710_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MessageLog_errorsToInfos_spec__0(v_sz_3708_, v___x_3709_, v_tail_3701_);
if (v_isShared_3707_ == 0)
{
lean_ctor_set(v___x_3706_, 1, v___x_3710_);
lean_ctor_set(v___x_3706_, 0, v___y_3700_);
v___x_3712_ = v___x_3706_;
goto v_reusejp_3711_;
}
else
{
lean_object* v_reuseFailAlloc_3717_; 
v_reuseFailAlloc_3717_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_3717_, 0, v___y_3700_);
lean_ctor_set(v_reuseFailAlloc_3717_, 1, v___x_3710_);
lean_ctor_set(v_reuseFailAlloc_3717_, 2, v_size_3702_);
lean_ctor_set(v_reuseFailAlloc_3717_, 3, v_tailOff_3704_);
lean_ctor_set_usize(v_reuseFailAlloc_3717_, 4, v_shift_3703_);
v___x_3712_ = v_reuseFailAlloc_3717_;
goto v_reusejp_3711_;
}
v_reusejp_3711_:
{
lean_object* v___x_3713_; lean_object* v___x_3715_; 
v___x_3713_ = l_Lean_NameSet_empty;
if (v_isShared_3698_ == 0)
{
lean_ctor_set(v___x_3697_, 2, v___x_3713_);
lean_ctor_set(v___x_3697_, 1, v___x_3712_);
lean_ctor_set(v___x_3697_, 0, v___x_3694_);
v___x_3715_ = v___x_3697_;
goto v_reusejp_3714_;
}
else
{
lean_object* v_reuseFailAlloc_3716_; 
v_reuseFailAlloc_3716_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3716_, 0, v___x_3694_);
lean_ctor_set(v_reuseFailAlloc_3716_, 1, v___x_3712_);
lean_ctor_set(v_reuseFailAlloc_3716_, 2, v___x_3713_);
v___x_3715_ = v_reuseFailAlloc_3716_;
goto v_reusejp_3714_;
}
v_reusejp_3714_:
{
return v___x_3715_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(lean_object* v_as_3727_, size_t v_i_3728_, size_t v_stop_3729_, lean_object* v_b_3730_){
_start:
{
lean_object* v___y_3732_; uint8_t v___x_3736_; 
v___x_3736_ = lean_usize_dec_eq(v_i_3728_, v_stop_3729_);
if (v___x_3736_ == 0)
{
lean_object* v___x_3737_; uint8_t v_severity_3738_; 
v___x_3737_ = lean_array_uget_borrowed(v_as_3727_, v_i_3728_);
v_severity_3738_ = lean_ctor_get_uint8(v___x_3737_, sizeof(void*)*5 + 1);
if (v_severity_3738_ == 0)
{
lean_object* v___x_3739_; 
lean_inc(v___x_3737_);
v___x_3739_ = l_Lean_PersistentArray_push___redArg(v_b_3730_, v___x_3737_);
v___y_3732_ = v___x_3739_;
goto v___jp_3731_;
}
else
{
v___y_3732_ = v_b_3730_;
goto v___jp_3731_;
}
}
else
{
return v_b_3730_;
}
v___jp_3731_:
{
size_t v___x_3733_; size_t v___x_3734_; 
v___x_3733_ = ((size_t)1ULL);
v___x_3734_ = lean_usize_add(v_i_3728_, v___x_3733_);
v_i_3728_ = v___x_3734_;
v_b_3730_ = v___y_3732_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1___boxed(lean_object* v_as_3740_, lean_object* v_i_3741_, lean_object* v_stop_3742_, lean_object* v_b_3743_){
_start:
{
size_t v_i_boxed_3744_; size_t v_stop_boxed_3745_; lean_object* v_res_3746_; 
v_i_boxed_3744_ = lean_unbox_usize(v_i_3741_);
lean_dec(v_i_3741_);
v_stop_boxed_3745_ = lean_unbox_usize(v_stop_3742_);
lean_dec(v_stop_3742_);
v_res_3746_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(v_as_3740_, v_i_boxed_3744_, v_stop_boxed_3745_, v_b_3743_);
lean_dec_ref(v_as_3740_);
return v_res_3746_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__2(lean_object* v_x_3747_, lean_object* v_x_3748_){
_start:
{
if (lean_ptr_tag(v_x_3747_) == 0)
{
lean_object* v_cs_3749_; lean_object* v___x_3750_; lean_object* v___x_3751_; uint8_t v___x_3752_; 
v_cs_3749_ = lean_ctor_get(v_x_3747_, 0);
v___x_3750_ = lean_unsigned_to_nat(0u);
v___x_3751_ = lean_array_get_size(v_cs_3749_);
v___x_3752_ = lean_nat_dec_lt(v___x_3750_, v___x_3751_);
if (v___x_3752_ == 0)
{
return v_x_3748_;
}
else
{
size_t v___x_3753_; size_t v___x_3754_; lean_object* v___x_3755_; 
v___x_3753_ = ((size_t)0ULL);
v___x_3754_ = lean_usize_of_nat(v___x_3751_);
v___x_3755_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0_spec__1(v_cs_3749_, v___x_3753_, v___x_3754_, v_x_3748_);
return v___x_3755_;
}
}
else
{
lean_object* v_vs_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; uint8_t v___x_3759_; 
v_vs_3756_ = lean_ctor_get(v_x_3747_, 0);
v___x_3757_ = lean_unsigned_to_nat(0u);
v___x_3758_ = lean_array_get_size(v_vs_3756_);
v___x_3759_ = lean_nat_dec_lt(v___x_3757_, v___x_3758_);
if (v___x_3759_ == 0)
{
return v_x_3748_;
}
else
{
size_t v___x_3760_; size_t v___x_3761_; lean_object* v___x_3762_; 
v___x_3760_ = ((size_t)0ULL);
v___x_3761_ = lean_usize_of_nat(v___x_3758_);
v___x_3762_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(v_vs_3756_, v___x_3760_, v___x_3761_, v_x_3748_);
return v___x_3762_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0_spec__1(lean_object* v_as_3763_, size_t v_i_3764_, size_t v_stop_3765_, lean_object* v_b_3766_){
_start:
{
uint8_t v___x_3767_; 
v___x_3767_ = lean_usize_dec_eq(v_i_3764_, v_stop_3765_);
if (v___x_3767_ == 0)
{
lean_object* v___x_3768_; lean_object* v___x_3769_; size_t v___x_3770_; size_t v___x_3771_; 
v___x_3768_ = lean_array_uget_borrowed(v_as_3763_, v_i_3764_);
v___x_3769_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__2(v___x_3768_, v_b_3766_);
v___x_3770_ = ((size_t)1ULL);
v___x_3771_ = lean_usize_add(v_i_3764_, v___x_3770_);
v_i_3764_ = v___x_3771_;
v_b_3766_ = v___x_3769_;
goto _start;
}
else
{
return v_b_3766_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0_spec__1___boxed(lean_object* v_as_3773_, lean_object* v_i_3774_, lean_object* v_stop_3775_, lean_object* v_b_3776_){
_start:
{
size_t v_i_boxed_3777_; size_t v_stop_boxed_3778_; lean_object* v_res_3779_; 
v_i_boxed_3777_ = lean_unbox_usize(v_i_3774_);
lean_dec(v_i_3774_);
v_stop_boxed_3778_ = lean_unbox_usize(v_stop_3775_);
lean_dec(v_stop_3775_);
v_res_3779_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0_spec__1(v_as_3773_, v_i_boxed_3777_, v_stop_boxed_3778_, v_b_3776_);
lean_dec_ref(v_as_3773_);
return v_res_3779_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__2___boxed(lean_object* v_x_3780_, lean_object* v_x_3781_){
_start:
{
lean_object* v_res_3782_; 
v_res_3782_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__2(v_x_3780_, v_x_3781_);
lean_dec_ref(v_x_3780_);
return v_res_3782_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3783_; 
v___x_3783_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_3783_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0(lean_object* v_x_3784_, size_t v_x_3785_, size_t v_x_3786_, lean_object* v_x_3787_){
_start:
{
if (lean_ptr_tag(v_x_3784_) == 0)
{
lean_object* v_cs_3788_; lean_object* v___x_3789_; size_t v___x_3790_; lean_object* v_j_3791_; lean_object* v___x_3792_; size_t v___x_3793_; size_t v___x_3794_; size_t v___x_3795_; size_t v___x_3796_; size_t v___x_3797_; size_t v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; uint8_t v___x_3803_; 
v_cs_3788_ = lean_ctor_get(v_x_3784_, 0);
v___x_3789_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0);
v___x_3790_ = lean_usize_shift_right(v_x_3785_, v_x_3786_);
v_j_3791_ = lean_usize_to_nat(v___x_3790_);
v___x_3792_ = lean_array_get_borrowed(v___x_3789_, v_cs_3788_, v_j_3791_);
v___x_3793_ = ((size_t)1ULL);
v___x_3794_ = lean_usize_shift_left(v___x_3793_, v_x_3786_);
v___x_3795_ = lean_usize_sub(v___x_3794_, v___x_3793_);
v___x_3796_ = lean_usize_land(v_x_3785_, v___x_3795_);
v___x_3797_ = ((size_t)5ULL);
v___x_3798_ = lean_usize_sub(v_x_3786_, v___x_3797_);
v___x_3799_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0(v___x_3792_, v___x_3796_, v___x_3798_, v_x_3787_);
v___x_3800_ = lean_unsigned_to_nat(1u);
v___x_3801_ = lean_nat_add(v_j_3791_, v___x_3800_);
lean_dec(v_j_3791_);
v___x_3802_ = lean_array_get_size(v_cs_3788_);
v___x_3803_ = lean_nat_dec_lt(v___x_3801_, v___x_3802_);
if (v___x_3803_ == 0)
{
lean_dec(v___x_3801_);
return v___x_3799_;
}
else
{
size_t v___x_3804_; size_t v___x_3805_; lean_object* v___x_3806_; 
v___x_3804_ = lean_usize_of_nat(v___x_3801_);
lean_dec(v___x_3801_);
v___x_3805_ = lean_usize_of_nat(v___x_3802_);
v___x_3806_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0_spec__1(v_cs_3788_, v___x_3804_, v___x_3805_, v___x_3799_);
return v___x_3806_;
}
}
else
{
lean_object* v_vs_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; uint8_t v___x_3810_; 
v_vs_3807_ = lean_ctor_get(v_x_3784_, 0);
v___x_3808_ = lean_usize_to_nat(v_x_3785_);
v___x_3809_ = lean_array_get_size(v_vs_3807_);
v___x_3810_ = lean_nat_dec_lt(v___x_3808_, v___x_3809_);
if (v___x_3810_ == 0)
{
lean_dec(v___x_3808_);
return v_x_3787_;
}
else
{
size_t v___x_3811_; size_t v___x_3812_; lean_object* v___x_3813_; 
v___x_3811_ = lean_usize_of_nat(v___x_3808_);
lean_dec(v___x_3808_);
v___x_3812_ = lean_usize_of_nat(v___x_3809_);
v___x_3813_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(v_vs_3807_, v___x_3811_, v___x_3812_, v_x_3787_);
return v___x_3813_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___boxed(lean_object* v_x_3814_, lean_object* v_x_3815_, lean_object* v_x_3816_, lean_object* v_x_3817_){
_start:
{
size_t v_x_710__boxed_3818_; size_t v_x_711__boxed_3819_; lean_object* v_res_3820_; 
v_x_710__boxed_3818_ = lean_unbox_usize(v_x_3815_);
lean_dec(v_x_3815_);
v_x_711__boxed_3819_ = lean_unbox_usize(v_x_3816_);
lean_dec(v_x_3816_);
v_res_3820_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0(v_x_3814_, v_x_710__boxed_3818_, v_x_711__boxed_3819_, v_x_3817_);
lean_dec_ref(v_x_3814_);
return v_res_3820_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0(lean_object* v_t_3821_, lean_object* v_init_3822_, lean_object* v_start_3823_){
_start:
{
lean_object* v___x_3824_; uint8_t v___x_3825_; 
v___x_3824_ = lean_unsigned_to_nat(0u);
v___x_3825_ = lean_nat_dec_eq(v_start_3823_, v___x_3824_);
if (v___x_3825_ == 0)
{
lean_object* v_root_3826_; lean_object* v_tail_3827_; size_t v_shift_3828_; lean_object* v_tailOff_3829_; uint8_t v___x_3830_; 
v_root_3826_ = lean_ctor_get(v_t_3821_, 0);
v_tail_3827_ = lean_ctor_get(v_t_3821_, 1);
v_shift_3828_ = lean_ctor_get_usize(v_t_3821_, 4);
v_tailOff_3829_ = lean_ctor_get(v_t_3821_, 3);
v___x_3830_ = lean_nat_dec_le(v_tailOff_3829_, v_start_3823_);
if (v___x_3830_ == 0)
{
size_t v___x_3831_; lean_object* v___x_3832_; lean_object* v___x_3833_; uint8_t v___x_3834_; 
v___x_3831_ = lean_usize_of_nat(v_start_3823_);
v___x_3832_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0(v_root_3826_, v___x_3831_, v_shift_3828_, v_init_3822_);
v___x_3833_ = lean_array_get_size(v_tail_3827_);
v___x_3834_ = lean_nat_dec_lt(v___x_3824_, v___x_3833_);
if (v___x_3834_ == 0)
{
return v___x_3832_;
}
else
{
size_t v___x_3835_; size_t v___x_3836_; lean_object* v___x_3837_; 
v___x_3835_ = ((size_t)0ULL);
v___x_3836_ = lean_usize_of_nat(v___x_3833_);
v___x_3837_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(v_tail_3827_, v___x_3835_, v___x_3836_, v___x_3832_);
return v___x_3837_;
}
}
else
{
lean_object* v___x_3838_; lean_object* v___x_3839_; uint8_t v___x_3840_; 
v___x_3838_ = lean_nat_sub(v_start_3823_, v_tailOff_3829_);
v___x_3839_ = lean_array_get_size(v_tail_3827_);
v___x_3840_ = lean_nat_dec_lt(v___x_3838_, v___x_3839_);
if (v___x_3840_ == 0)
{
lean_dec(v___x_3838_);
return v_init_3822_;
}
else
{
size_t v___x_3841_; size_t v___x_3842_; lean_object* v___x_3843_; 
v___x_3841_ = lean_usize_of_nat(v___x_3838_);
lean_dec(v___x_3838_);
v___x_3842_ = lean_usize_of_nat(v___x_3839_);
v___x_3843_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(v_tail_3827_, v___x_3841_, v___x_3842_, v_init_3822_);
return v___x_3843_;
}
}
}
else
{
lean_object* v_root_3844_; lean_object* v_tail_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; uint8_t v___x_3848_; 
v_root_3844_ = lean_ctor_get(v_t_3821_, 0);
v_tail_3845_ = lean_ctor_get(v_t_3821_, 1);
v___x_3846_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__2(v_root_3844_, v_init_3822_);
v___x_3847_ = lean_array_get_size(v_tail_3845_);
v___x_3848_ = lean_nat_dec_lt(v___x_3824_, v___x_3847_);
if (v___x_3848_ == 0)
{
return v___x_3846_;
}
else
{
size_t v___x_3849_; size_t v___x_3850_; lean_object* v___x_3851_; 
v___x_3849_ = ((size_t)0ULL);
v___x_3850_ = lean_usize_of_nat(v___x_3847_);
v___x_3851_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__1(v_tail_3845_, v___x_3849_, v___x_3850_, v___x_3846_);
return v___x_3851_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0___boxed(lean_object* v_t_3852_, lean_object* v_init_3853_, lean_object* v_start_3854_){
_start:
{
lean_object* v_res_3855_; 
v_res_3855_ = l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0(v_t_3852_, v_init_3853_, v_start_3854_);
lean_dec(v_start_3854_);
lean_dec_ref(v_t_3852_);
return v_res_3855_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_getInfoMessages(lean_object* v_log_3856_){
_start:
{
lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; lean_object* v_unreported_3861_; lean_object* v___x_3863_; uint8_t v_isShared_3864_; uint8_t v_isSharedCheck_3870_; 
v___x_3857_ = lean_unsigned_to_nat(32u);
v___x_3858_ = lean_mk_empty_array_with_capacity(v___x_3857_);
lean_dec_ref(v___x_3858_);
v___x_3859_ = lean_unsigned_to_nat(0u);
v___x_3860_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__1, &l_Lean_instInhabitedMessageLog_default___closed__1_once, _init_l_Lean_instInhabitedMessageLog_default___closed__1);
v_unreported_3861_ = lean_ctor_get(v_log_3856_, 1);
v_isSharedCheck_3870_ = !lean_is_exclusive(v_log_3856_);
if (v_isSharedCheck_3870_ == 0)
{
lean_object* v_unused_3871_; lean_object* v_unused_3872_; 
v_unused_3871_ = lean_ctor_get(v_log_3856_, 2);
lean_dec(v_unused_3871_);
v_unused_3872_ = lean_ctor_get(v_log_3856_, 0);
lean_dec(v_unused_3872_);
v___x_3863_ = v_log_3856_;
v_isShared_3864_ = v_isSharedCheck_3870_;
goto v_resetjp_3862_;
}
else
{
lean_inc(v_unreported_3861_);
lean_dec(v_log_3856_);
v___x_3863_ = lean_box(0);
v_isShared_3864_ = v_isSharedCheck_3870_;
goto v_resetjp_3862_;
}
v_resetjp_3862_:
{
lean_object* v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3868_; 
v___x_3865_ = l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0(v_unreported_3861_, v___x_3860_, v___x_3859_);
lean_dec_ref(v_unreported_3861_);
v___x_3866_ = l_Lean_NameSet_empty;
if (v_isShared_3864_ == 0)
{
lean_ctor_set(v___x_3863_, 2, v___x_3866_);
lean_ctor_set(v___x_3863_, 1, v___x_3865_);
lean_ctor_set(v___x_3863_, 0, v___x_3860_);
v___x_3868_ = v___x_3863_;
goto v_reusejp_3867_;
}
else
{
lean_object* v_reuseFailAlloc_3869_; 
v_reuseFailAlloc_3869_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3869_, 0, v___x_3860_);
lean_ctor_set(v_reuseFailAlloc_3869_, 1, v___x_3865_);
lean_ctor_set(v_reuseFailAlloc_3869_, 2, v___x_3866_);
v___x_3868_ = v_reuseFailAlloc_3869_;
goto v_reusejp_3867_;
}
v_reusejp_3867_:
{
return v___x_3868_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(lean_object* v_as_3873_, size_t v_i_3874_, size_t v_stop_3875_, lean_object* v_b_3876_){
_start:
{
lean_object* v___y_3878_; uint8_t v___x_3882_; 
v___x_3882_ = lean_usize_dec_eq(v_i_3874_, v_stop_3875_);
if (v___x_3882_ == 0)
{
lean_object* v___x_3883_; uint8_t v_severity_3884_; 
v___x_3883_ = lean_array_uget_borrowed(v_as_3873_, v_i_3874_);
v_severity_3884_ = lean_ctor_get_uint8(v___x_3883_, sizeof(void*)*5 + 1);
if (v_severity_3884_ == 1)
{
lean_object* v___x_3885_; 
lean_inc(v___x_3883_);
v___x_3885_ = l_Lean_PersistentArray_push___redArg(v_b_3876_, v___x_3883_);
v___y_3878_ = v___x_3885_;
goto v___jp_3877_;
}
else
{
v___y_3878_ = v_b_3876_;
goto v___jp_3877_;
}
}
else
{
return v_b_3876_;
}
v___jp_3877_:
{
size_t v___x_3879_; size_t v___x_3880_; 
v___x_3879_ = ((size_t)1ULL);
v___x_3880_ = lean_usize_add(v_i_3874_, v___x_3879_);
v_i_3874_ = v___x_3880_;
v_b_3876_ = v___y_3878_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1___boxed(lean_object* v_as_3886_, lean_object* v_i_3887_, lean_object* v_stop_3888_, lean_object* v_b_3889_){
_start:
{
size_t v_i_boxed_3890_; size_t v_stop_boxed_3891_; lean_object* v_res_3892_; 
v_i_boxed_3890_ = lean_unbox_usize(v_i_3887_);
lean_dec(v_i_3887_);
v_stop_boxed_3891_ = lean_unbox_usize(v_stop_3888_);
lean_dec(v_stop_3888_);
v_res_3892_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(v_as_3886_, v_i_boxed_3890_, v_stop_boxed_3891_, v_b_3889_);
lean_dec_ref(v_as_3886_);
return v_res_3892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__2(lean_object* v_x_3893_, lean_object* v_x_3894_){
_start:
{
if (lean_ptr_tag(v_x_3893_) == 0)
{
lean_object* v_cs_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; uint8_t v___x_3898_; 
v_cs_3895_ = lean_ctor_get(v_x_3893_, 0);
v___x_3896_ = lean_unsigned_to_nat(0u);
v___x_3897_ = lean_array_get_size(v_cs_3895_);
v___x_3898_ = lean_nat_dec_lt(v___x_3896_, v___x_3897_);
if (v___x_3898_ == 0)
{
return v_x_3894_;
}
else
{
size_t v___x_3899_; size_t v___x_3900_; lean_object* v___x_3901_; 
v___x_3899_ = ((size_t)0ULL);
v___x_3900_ = lean_usize_of_nat(v___x_3897_);
v___x_3901_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0_spec__1(v_cs_3895_, v___x_3899_, v___x_3900_, v_x_3894_);
return v___x_3901_;
}
}
else
{
lean_object* v_vs_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; uint8_t v___x_3905_; 
v_vs_3902_ = lean_ctor_get(v_x_3893_, 0);
v___x_3903_ = lean_unsigned_to_nat(0u);
v___x_3904_ = lean_array_get_size(v_vs_3902_);
v___x_3905_ = lean_nat_dec_lt(v___x_3903_, v___x_3904_);
if (v___x_3905_ == 0)
{
return v_x_3894_;
}
else
{
size_t v___x_3906_; size_t v___x_3907_; lean_object* v___x_3908_; 
v___x_3906_ = ((size_t)0ULL);
v___x_3907_ = lean_usize_of_nat(v___x_3904_);
v___x_3908_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(v_vs_3902_, v___x_3906_, v___x_3907_, v_x_3894_);
return v___x_3908_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0_spec__1(lean_object* v_as_3909_, size_t v_i_3910_, size_t v_stop_3911_, lean_object* v_b_3912_){
_start:
{
uint8_t v___x_3913_; 
v___x_3913_ = lean_usize_dec_eq(v_i_3910_, v_stop_3911_);
if (v___x_3913_ == 0)
{
lean_object* v___x_3914_; lean_object* v___x_3915_; size_t v___x_3916_; size_t v___x_3917_; 
v___x_3914_ = lean_array_uget_borrowed(v_as_3909_, v_i_3910_);
v___x_3915_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__2(v___x_3914_, v_b_3912_);
v___x_3916_ = ((size_t)1ULL);
v___x_3917_ = lean_usize_add(v_i_3910_, v___x_3916_);
v_i_3910_ = v___x_3917_;
v_b_3912_ = v___x_3915_;
goto _start;
}
else
{
return v_b_3912_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0_spec__1___boxed(lean_object* v_as_3919_, lean_object* v_i_3920_, lean_object* v_stop_3921_, lean_object* v_b_3922_){
_start:
{
size_t v_i_boxed_3923_; size_t v_stop_boxed_3924_; lean_object* v_res_3925_; 
v_i_boxed_3923_ = lean_unbox_usize(v_i_3920_);
lean_dec(v_i_3920_);
v_stop_boxed_3924_ = lean_unbox_usize(v_stop_3921_);
lean_dec(v_stop_3921_);
v_res_3925_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0_spec__1(v_as_3919_, v_i_boxed_3923_, v_stop_boxed_3924_, v_b_3922_);
lean_dec_ref(v_as_3919_);
return v_res_3925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__2___boxed(lean_object* v_x_3926_, lean_object* v_x_3927_){
_start:
{
lean_object* v_res_3928_; 
v_res_3928_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__2(v_x_3926_, v_x_3927_);
lean_dec_ref(v_x_3926_);
return v_res_3928_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0(lean_object* v_x_3929_, size_t v_x_3930_, size_t v_x_3931_, lean_object* v_x_3932_){
_start:
{
if (lean_ptr_tag(v_x_3929_) == 0)
{
lean_object* v_cs_3933_; lean_object* v___x_3934_; size_t v___x_3935_; lean_object* v_j_3936_; lean_object* v___x_3937_; size_t v___x_3938_; size_t v___x_3939_; size_t v___x_3940_; size_t v___x_3941_; size_t v___x_3942_; size_t v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; uint8_t v___x_3948_; 
v_cs_3933_ = lean_ctor_get(v_x_3929_, 0);
v___x_3934_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getInfoMessages_spec__0_spec__0___closed__0);
v___x_3935_ = lean_usize_shift_right(v_x_3930_, v_x_3931_);
v_j_3936_ = lean_usize_to_nat(v___x_3935_);
v___x_3937_ = lean_array_get_borrowed(v___x_3934_, v_cs_3933_, v_j_3936_);
v___x_3938_ = ((size_t)1ULL);
v___x_3939_ = lean_usize_shift_left(v___x_3938_, v_x_3931_);
v___x_3940_ = lean_usize_sub(v___x_3939_, v___x_3938_);
v___x_3941_ = lean_usize_land(v_x_3930_, v___x_3940_);
v___x_3942_ = ((size_t)5ULL);
v___x_3943_ = lean_usize_sub(v_x_3931_, v___x_3942_);
v___x_3944_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0(v___x_3937_, v___x_3941_, v___x_3943_, v_x_3932_);
v___x_3945_ = lean_unsigned_to_nat(1u);
v___x_3946_ = lean_nat_add(v_j_3936_, v___x_3945_);
lean_dec(v_j_3936_);
v___x_3947_ = lean_array_get_size(v_cs_3933_);
v___x_3948_ = lean_nat_dec_lt(v___x_3946_, v___x_3947_);
if (v___x_3948_ == 0)
{
lean_dec(v___x_3946_);
return v___x_3944_;
}
else
{
size_t v___x_3949_; size_t v___x_3950_; lean_object* v___x_3951_; 
v___x_3949_ = lean_usize_of_nat(v___x_3946_);
lean_dec(v___x_3946_);
v___x_3950_ = lean_usize_of_nat(v___x_3947_);
v___x_3951_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0_spec__1(v_cs_3933_, v___x_3949_, v___x_3950_, v___x_3944_);
return v___x_3951_;
}
}
else
{
lean_object* v_vs_3952_; lean_object* v___x_3953_; lean_object* v___x_3954_; uint8_t v___x_3955_; 
v_vs_3952_ = lean_ctor_get(v_x_3929_, 0);
v___x_3953_ = lean_usize_to_nat(v_x_3930_);
v___x_3954_ = lean_array_get_size(v_vs_3952_);
v___x_3955_ = lean_nat_dec_lt(v___x_3953_, v___x_3954_);
if (v___x_3955_ == 0)
{
lean_dec(v___x_3953_);
return v_x_3932_;
}
else
{
size_t v___x_3956_; size_t v___x_3957_; lean_object* v___x_3958_; 
v___x_3956_ = lean_usize_of_nat(v___x_3953_);
lean_dec(v___x_3953_);
v___x_3957_ = lean_usize_of_nat(v___x_3954_);
v___x_3958_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(v_vs_3952_, v___x_3956_, v___x_3957_, v_x_3932_);
return v___x_3958_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0___boxed(lean_object* v_x_3959_, lean_object* v_x_3960_, lean_object* v_x_3961_, lean_object* v_x_3962_){
_start:
{
size_t v_x_709__boxed_3963_; size_t v_x_710__boxed_3964_; lean_object* v_res_3965_; 
v_x_709__boxed_3963_ = lean_unbox_usize(v_x_3960_);
lean_dec(v_x_3960_);
v_x_710__boxed_3964_ = lean_unbox_usize(v_x_3961_);
lean_dec(v_x_3961_);
v_res_3965_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0(v_x_3959_, v_x_709__boxed_3963_, v_x_710__boxed_3964_, v_x_3962_);
lean_dec_ref(v_x_3959_);
return v_res_3965_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0(lean_object* v_t_3966_, lean_object* v_init_3967_, lean_object* v_start_3968_){
_start:
{
lean_object* v___x_3969_; uint8_t v___x_3970_; 
v___x_3969_ = lean_unsigned_to_nat(0u);
v___x_3970_ = lean_nat_dec_eq(v_start_3968_, v___x_3969_);
if (v___x_3970_ == 0)
{
lean_object* v_root_3971_; lean_object* v_tail_3972_; size_t v_shift_3973_; lean_object* v_tailOff_3974_; uint8_t v___x_3975_; 
v_root_3971_ = lean_ctor_get(v_t_3966_, 0);
v_tail_3972_ = lean_ctor_get(v_t_3966_, 1);
v_shift_3973_ = lean_ctor_get_usize(v_t_3966_, 4);
v_tailOff_3974_ = lean_ctor_get(v_t_3966_, 3);
v___x_3975_ = lean_nat_dec_le(v_tailOff_3974_, v_start_3968_);
if (v___x_3975_ == 0)
{
size_t v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; uint8_t v___x_3979_; 
v___x_3976_ = lean_usize_of_nat(v_start_3968_);
v___x_3977_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__0(v_root_3971_, v___x_3976_, v_shift_3973_, v_init_3967_);
v___x_3978_ = lean_array_get_size(v_tail_3972_);
v___x_3979_ = lean_nat_dec_lt(v___x_3969_, v___x_3978_);
if (v___x_3979_ == 0)
{
return v___x_3977_;
}
else
{
size_t v___x_3980_; size_t v___x_3981_; lean_object* v___x_3982_; 
v___x_3980_ = ((size_t)0ULL);
v___x_3981_ = lean_usize_of_nat(v___x_3978_);
v___x_3982_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(v_tail_3972_, v___x_3980_, v___x_3981_, v___x_3977_);
return v___x_3982_;
}
}
else
{
lean_object* v___x_3983_; lean_object* v___x_3984_; uint8_t v___x_3985_; 
v___x_3983_ = lean_nat_sub(v_start_3968_, v_tailOff_3974_);
v___x_3984_ = lean_array_get_size(v_tail_3972_);
v___x_3985_ = lean_nat_dec_lt(v___x_3983_, v___x_3984_);
if (v___x_3985_ == 0)
{
lean_dec(v___x_3983_);
return v_init_3967_;
}
else
{
size_t v___x_3986_; size_t v___x_3987_; lean_object* v___x_3988_; 
v___x_3986_ = lean_usize_of_nat(v___x_3983_);
lean_dec(v___x_3983_);
v___x_3987_ = lean_usize_of_nat(v___x_3984_);
v___x_3988_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(v_tail_3972_, v___x_3986_, v___x_3987_, v_init_3967_);
return v___x_3988_;
}
}
}
else
{
lean_object* v_root_3989_; lean_object* v_tail_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; uint8_t v___x_3993_; 
v_root_3989_ = lean_ctor_get(v_t_3966_, 0);
v_tail_3990_ = lean_ctor_get(v_t_3966_, 1);
v___x_3991_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__2(v_root_3989_, v_init_3967_);
v___x_3992_ = lean_array_get_size(v_tail_3990_);
v___x_3993_ = lean_nat_dec_lt(v___x_3969_, v___x_3992_);
if (v___x_3993_ == 0)
{
return v___x_3991_;
}
else
{
size_t v___x_3994_; size_t v___x_3995_; lean_object* v___x_3996_; 
v___x_3994_ = ((size_t)0ULL);
v___x_3995_ = lean_usize_of_nat(v___x_3992_);
v___x_3996_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0_spec__1(v_tail_3990_, v___x_3994_, v___x_3995_, v___x_3991_);
return v___x_3996_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0___boxed(lean_object* v_t_3997_, lean_object* v_init_3998_, lean_object* v_start_3999_){
_start:
{
lean_object* v_res_4000_; 
v_res_4000_ = l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0(v_t_3997_, v_init_3998_, v_start_3999_);
lean_dec(v_start_3999_);
lean_dec_ref(v_t_3997_);
return v_res_4000_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_getWarningMessages(lean_object* v_log_4001_){
_start:
{
lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v_unreported_4006_; lean_object* v___x_4008_; uint8_t v_isShared_4009_; uint8_t v_isSharedCheck_4015_; 
v___x_4002_ = lean_unsigned_to_nat(32u);
v___x_4003_ = lean_mk_empty_array_with_capacity(v___x_4002_);
lean_dec_ref(v___x_4003_);
v___x_4004_ = lean_unsigned_to_nat(0u);
v___x_4005_ = lean_obj_once(&l_Lean_instInhabitedMessageLog_default___closed__1, &l_Lean_instInhabitedMessageLog_default___closed__1_once, _init_l_Lean_instInhabitedMessageLog_default___closed__1);
v_unreported_4006_ = lean_ctor_get(v_log_4001_, 1);
v_isSharedCheck_4015_ = !lean_is_exclusive(v_log_4001_);
if (v_isSharedCheck_4015_ == 0)
{
lean_object* v_unused_4016_; lean_object* v_unused_4017_; 
v_unused_4016_ = lean_ctor_get(v_log_4001_, 2);
lean_dec(v_unused_4016_);
v_unused_4017_ = lean_ctor_get(v_log_4001_, 0);
lean_dec(v_unused_4017_);
v___x_4008_ = v_log_4001_;
v_isShared_4009_ = v_isSharedCheck_4015_;
goto v_resetjp_4007_;
}
else
{
lean_inc(v_unreported_4006_);
lean_dec(v_log_4001_);
v___x_4008_ = lean_box(0);
v_isShared_4009_ = v_isSharedCheck_4015_;
goto v_resetjp_4007_;
}
v_resetjp_4007_:
{
lean_object* v___x_4010_; lean_object* v___x_4011_; lean_object* v___x_4013_; 
v___x_4010_ = l_Lean_PersistentArray_foldlM___at___00Lean_MessageLog_getWarningMessages_spec__0(v_unreported_4006_, v___x_4005_, v___x_4004_);
lean_dec_ref(v_unreported_4006_);
v___x_4011_ = l_Lean_NameSet_empty;
if (v_isShared_4009_ == 0)
{
lean_ctor_set(v___x_4008_, 2, v___x_4011_);
lean_ctor_set(v___x_4008_, 1, v___x_4010_);
lean_ctor_set(v___x_4008_, 0, v___x_4005_);
v___x_4013_ = v___x_4008_;
goto v_reusejp_4012_;
}
else
{
lean_object* v_reuseFailAlloc_4014_; 
v_reuseFailAlloc_4014_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4014_, 0, v___x_4005_);
lean_ctor_set(v_reuseFailAlloc_4014_, 1, v___x_4010_);
lean_ctor_set(v_reuseFailAlloc_4014_, 2, v___x_4011_);
v___x_4013_ = v_reuseFailAlloc_4014_;
goto v_reusejp_4012_;
}
v_reusejp_4012_:
{
return v___x_4013_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM___redArg(lean_object* v_inst_4018_, lean_object* v_log_4019_, lean_object* v_f_4020_){
_start:
{
lean_object* v_unreported_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; 
v_unreported_4021_ = lean_ctor_get(v_log_4019_, 1);
lean_inc_ref(v_unreported_4021_);
lean_dec_ref(v_log_4019_);
v___x_4022_ = lean_unsigned_to_nat(0u);
v___x_4023_ = l_Lean_PersistentArray_forM___redArg(v_inst_4018_, v_unreported_4021_, v_f_4020_, v___x_4022_);
return v___x_4023_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_forM(lean_object* v_m_4024_, lean_object* v_inst_4025_, lean_object* v_log_4026_, lean_object* v_f_4027_){
_start:
{
lean_object* v___x_4028_; 
v___x_4028_ = l_Lean_MessageLog_forM___redArg(v_inst_4025_, v_log_4026_, v_f_4027_);
return v___x_4028_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_toList(lean_object* v_log_4029_){
_start:
{
lean_object* v_unreported_4030_; lean_object* v___x_4031_; 
v_unreported_4030_ = lean_ctor_get(v_log_4029_, 1);
v___x_4031_ = l_Lean_PersistentArray_toList___redArg(v_unreported_4030_);
return v___x_4031_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_toList___boxed(lean_object* v_log_4032_){
_start:
{
lean_object* v_res_4033_; 
v_res_4033_ = l_Lean_MessageLog_toList(v_log_4032_);
lean_dec_ref(v_log_4032_);
return v_res_4033_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_toArray(lean_object* v_log_4034_){
_start:
{
lean_object* v_unreported_4035_; lean_object* v___x_4036_; 
v_unreported_4035_ = lean_ctor_get(v_log_4034_, 1);
v___x_4036_ = l_Lean_PersistentArray_toArray___redArg(v_unreported_4035_);
return v___x_4036_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageLog_toArray___boxed(lean_object* v_log_4037_){
_start:
{
lean_object* v_res_4038_; 
v_res_4038_ = l_Lean_MessageLog_toArray(v_log_4037_);
lean_dec_ref(v_log_4037_);
return v_res_4038_;
}
}
LEAN_EXPORT lean_object* l_Lean_MessageData_nestD(lean_object* v_msg_4039_){
_start:
{
lean_object* v___x_4040_; lean_object* v___x_4041_; 
v___x_4040_ = lean_unsigned_to_nat(2u);
v___x_4041_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_4041_, 0, v___x_4040_);
lean_ctor_set(v___x_4041_, 1, v_msg_4039_);
return v___x_4041_;
}
}
LEAN_EXPORT lean_object* l_Lean_indentD(lean_object* v_msg_4042_){
_start:
{
lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; 
v___x_4043_ = ((lean_object*)(l_Lean_MessageData_ofList___closed__6));
v___x_4044_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4044_, 0, v___x_4043_);
lean_ctor_set(v___x_4044_, 1, v_msg_4042_);
v___x_4045_ = l_Lean_MessageData_nestD(v___x_4044_);
return v___x_4045_;
}
}
LEAN_EXPORT lean_object* l_Lean_indentExpr(lean_object* v_e_4046_){
_start:
{
lean_object* v___x_4047_; lean_object* v___x_4048_; 
v___x_4047_ = l_Lean_MessageData_ofExpr(v_e_4046_);
v___x_4048_ = l_Lean_indentD(v___x_4047_);
return v___x_4048_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_formatExpensively(lean_object* v_ctx_4049_, lean_object* v_msg_4050_){
_start:
{
lean_object* v_env_4052_; lean_object* v_mctx_4053_; lean_object* v_lctx_4054_; lean_object* v_opts_4055_; lean_object* v_currNamespace_4056_; lean_object* v_openDecls_4057_; lean_object* v___x_4058_; lean_object* v_msg_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; 
v_env_4052_ = lean_ctor_get(v_ctx_4049_, 0);
v_mctx_4053_ = lean_ctor_get(v_ctx_4049_, 1);
v_lctx_4054_ = lean_ctor_get(v_ctx_4049_, 2);
v_opts_4055_ = lean_ctor_get(v_ctx_4049_, 3);
v_currNamespace_4056_ = lean_ctor_get(v_ctx_4049_, 4);
v_openDecls_4057_ = lean_ctor_get(v_ctx_4049_, 5);
lean_inc(v_openDecls_4057_);
lean_inc(v_currNamespace_4056_);
v___x_4058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4058_, 0, v_currNamespace_4056_);
lean_ctor_set(v___x_4058_, 1, v_openDecls_4057_);
v_msg_4059_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_msg_4059_, 0, v___x_4058_);
lean_ctor_set(v_msg_4059_, 1, v_msg_4050_);
lean_inc_ref(v_opts_4055_);
lean_inc_ref(v_lctx_4054_);
lean_inc_ref(v_mctx_4053_);
lean_inc_ref(v_env_4052_);
v___x_4060_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4060_, 0, v_env_4052_);
lean_ctor_set(v___x_4060_, 1, v_mctx_4053_);
lean_ctor_set(v___x_4060_, 2, v_lctx_4054_);
lean_ctor_set(v___x_4060_, 3, v_opts_4055_);
v___x_4061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4061_, 0, v___x_4060_);
v___x_4062_ = l_Lean_MessageData_format(v_msg_4059_, v___x_4061_);
v___x_4063_ = l_Std_Format_defWidth;
v___x_4064_ = lean_unsigned_to_nat(0u);
v___x_4065_ = l_Std_Format_pretty(v___x_4062_, v___x_4063_, v___x_4064_, v___x_4064_);
return v___x_4065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_MessageData_formatExpensively___boxed(lean_object* v_ctx_4066_, lean_object* v_msg_4067_, lean_object* v_a_4068_){
_start:
{
lean_object* v_res_4069_; 
v_res_4069_ = l___private_Lean_Message_0__Lean_MessageData_formatExpensively(v_ctx_4066_, v_msg_4067_);
lean_dec_ref(v_ctx_4066_);
return v_res_4069_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___redArg(lean_object* v_s_4070_, lean_object* v_a_4071_, uint8_t v_b_4072_){
_start:
{
lean_object* v_str_4073_; lean_object* v_startInclusive_4074_; lean_object* v_endExclusive_4075_; lean_object* v___x_4076_; uint8_t v_decide_4077_; 
v_str_4073_ = lean_ctor_get(v_s_4070_, 0);
v_startInclusive_4074_ = lean_ctor_get(v_s_4070_, 1);
v_endExclusive_4075_ = lean_ctor_get(v_s_4070_, 2);
v___x_4076_ = lean_nat_sub(v_endExclusive_4075_, v_startInclusive_4074_);
v_decide_4077_ = lean_nat_dec_eq(v_a_4071_, v___x_4076_);
lean_dec(v___x_4076_);
if (v_decide_4077_ == 0)
{
lean_object* v___x_4078_; uint32_t v___x_4079_; uint32_t v___x_4080_; uint8_t v___x_4081_; 
v___x_4078_ = lean_nat_add(v_startInclusive_4074_, v_a_4071_);
lean_dec(v_a_4071_);
v___x_4079_ = lean_string_utf8_get_fast(v_str_4073_, v___x_4078_);
v___x_4080_ = 10;
v___x_4081_ = lean_uint32_dec_eq(v___x_4079_, v___x_4080_);
if (v___x_4081_ == 0)
{
lean_object* v___x_4082_; lean_object* v___x_4083_; 
v___x_4082_ = lean_string_utf8_next_fast(v_str_4073_, v___x_4078_);
lean_dec(v___x_4078_);
v___x_4083_ = lean_nat_sub(v___x_4082_, v_startInclusive_4074_);
v_a_4071_ = v___x_4083_;
v_b_4072_ = v___x_4081_;
goto _start;
}
else
{
lean_dec(v___x_4078_);
return v___x_4081_;
}
}
else
{
lean_dec(v_a_4071_);
return v_b_4072_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___redArg___boxed(lean_object* v_s_4085_, lean_object* v_a_4086_, lean_object* v_b_4087_){
_start:
{
uint8_t v_b_boxed_4088_; uint8_t v_res_4089_; lean_object* v_r_4090_; 
v_b_boxed_4088_ = lean_unbox(v_b_4087_);
v_res_4089_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___redArg(v_s_4085_, v_a_4086_, v_b_boxed_4088_);
lean_dec_ref(v_s_4085_);
v_r_4090_ = lean_box(v_res_4089_);
return v_r_4090_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_inlineExpr_spec__1(lean_object* v_s_4091_){
_start:
{
lean_object* v_searcher_4092_; uint8_t v___x_4093_; uint8_t v___x_4094_; 
v_searcher_4092_ = lean_unsigned_to_nat(0u);
v___x_4093_ = 0;
v___x_4094_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___redArg(v_s_4091_, v_searcher_4092_, v___x_4093_);
return v___x_4094_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_inlineExpr_spec__1___boxed(lean_object* v_s_4095_){
_start:
{
uint8_t v_res_4096_; lean_object* v_r_4097_; 
v_res_4096_ = l_String_Slice_contains___at___00Lean_inlineExpr_spec__1(v_s_4095_);
lean_dec_ref(v_s_4095_);
v_r_4097_ = lean_box(v_res_4096_);
return v_r_4097_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg(lean_object* v___x_4098_, lean_object* v_val_4099_, lean_object* v_a_4100_, lean_object* v_b_4101_){
_start:
{
uint8_t v_decide_4102_; 
v_decide_4102_ = lean_nat_dec_eq(v_a_4100_, v___x_4098_);
if (v_decide_4102_ == 0)
{
lean_object* v___x_4103_; lean_object* v___x_4104_; lean_object* v___x_4105_; 
v___x_4103_ = lean_string_utf8_next_fast(v_val_4099_, v_a_4100_);
lean_dec(v_a_4100_);
v___x_4104_ = lean_unsigned_to_nat(1u);
v___x_4105_ = lean_nat_add(v_b_4101_, v___x_4104_);
lean_dec(v_b_4101_);
v_a_4100_ = v___x_4103_;
v_b_4101_ = v___x_4105_;
goto _start;
}
else
{
lean_dec(v_a_4100_);
return v_b_4101_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg___boxed(lean_object* v___x_4107_, lean_object* v_val_4108_, lean_object* v_a_4109_, lean_object* v_b_4110_){
_start:
{
lean_object* v_res_4111_; 
v_res_4111_ = l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg(v___x_4107_, v_val_4108_, v_a_4109_, v_b_4110_);
lean_dec_ref(v_val_4108_);
lean_dec(v___x_4107_);
return v_res_4111_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExpr___lam__0(lean_object* v_e_4124_, lean_object* v_maxInlineLength_4125_, lean_object* v_ctx_4126_){
_start:
{
lean_object* v_msg_4128_; lean_object* v___x_4129_; lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4137_; uint8_t v___x_4138_; 
v_msg_4128_ = l_Lean_MessageData_ofExpr(v_e_4124_);
lean_inc_ref(v_msg_4128_);
v___x_4129_ = l___private_Lean_Message_0__Lean_MessageData_formatExpensively(v_ctx_4126_, v_msg_4128_);
v___x_4134_ = lean_unsigned_to_nat(0u);
v___x_4135_ = lean_string_utf8_byte_size(v___x_4129_);
lean_inc_ref(v___x_4129_);
v___x_4136_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4136_, 0, v___x_4129_);
lean_ctor_set(v___x_4136_, 1, v___x_4134_);
lean_ctor_set(v___x_4136_, 2, v___x_4135_);
v___x_4137_ = l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg(v___x_4135_, v___x_4129_, v___x_4134_, v___x_4134_);
lean_dec_ref(v___x_4129_);
v___x_4138_ = lean_nat_dec_lt(v_maxInlineLength_4125_, v___x_4137_);
lean_dec(v___x_4137_);
if (v___x_4138_ == 0)
{
uint8_t v___x_4139_; 
v___x_4139_ = l_String_Slice_contains___at___00Lean_inlineExpr_spec__1(v___x_4136_);
lean_dec_ref_known(v___x_4136_, 3);
if (v___x_4139_ == 0)
{
lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; lean_object* v___x_4143_; 
v___x_4140_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__3));
v___x_4141_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4141_, 0, v___x_4140_);
lean_ctor_set(v___x_4141_, 1, v_msg_4128_);
v___x_4142_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__6));
v___x_4143_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4143_, 0, v___x_4141_);
lean_ctor_set(v___x_4143_, 1, v___x_4142_);
return v___x_4143_;
}
else
{
goto v___jp_4130_;
}
}
else
{
lean_dec_ref_known(v___x_4136_, 3);
goto v___jp_4130_;
}
v___jp_4130_:
{
lean_object* v___x_4131_; lean_object* v___x_4132_; lean_object* v___x_4133_; 
v___x_4131_ = l_Lean_indentD(v_msg_4128_);
v___x_4132_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__0));
v___x_4133_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4133_, 0, v___x_4131_);
lean_ctor_set(v___x_4133_, 1, v___x_4132_);
return v___x_4133_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExpr___lam__0___boxed(lean_object* v_e_4144_, lean_object* v_maxInlineLength_4145_, lean_object* v_ctx_4146_, lean_object* v___y_4147_){
_start:
{
lean_object* v_res_4148_; 
v_res_4148_ = l_Lean_inlineExpr___lam__0(v_e_4144_, v_maxInlineLength_4145_, v_ctx_4146_);
lean_dec_ref(v_ctx_4146_);
lean_dec(v_maxInlineLength_4145_);
return v_res_4148_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExpr___lam__2(lean_object* v_e_4149_, lean_object* v_x_4150_){
_start:
{
lean_object* v___x_4152_; lean_object* v___x_4153_; lean_object* v___x_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; 
v___x_4152_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__3));
v___x_4153_ = l_Lean_MessageData_ofExpr(v_e_4149_);
v___x_4154_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4154_, 0, v___x_4152_);
lean_ctor_set(v___x_4154_, 1, v___x_4153_);
v___x_4155_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__6));
v___x_4156_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4156_, 0, v___x_4154_);
lean_ctor_set(v___x_4156_, 1, v___x_4155_);
return v___x_4156_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExpr___lam__2___boxed(lean_object* v_e_4157_, lean_object* v_x_4158_, lean_object* v___y_4159_){
_start:
{
lean_object* v_res_4160_; 
v_res_4160_ = l_Lean_inlineExpr___lam__2(v_e_4157_, v_x_4158_);
return v_res_4160_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExpr(lean_object* v_e_4161_, lean_object* v_maxInlineLength_4162_){
_start:
{
lean_object* v___f_4163_; lean_object* v___f_4164_; lean_object* v___f_4165_; lean_object* v___x_4166_; 
lean_inc_ref_n(v_e_4161_, 2);
v___f_4163_ = lean_alloc_closure((void*)(l_Lean_inlineExpr___lam__0___boxed), 4, 2);
lean_closure_set(v___f_4163_, 0, v_e_4161_);
lean_closure_set(v___f_4163_, 1, v_maxInlineLength_4162_);
v___f_4164_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofExpr___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4164_, 0, v_e_4161_);
v___f_4165_ = lean_alloc_closure((void*)(l_Lean_inlineExpr___lam__2___boxed), 3, 1);
lean_closure_set(v___f_4165_, 0, v_e_4161_);
v___x_4166_ = l_Lean_MessageData_lazy(v___f_4163_, v___f_4164_, v___f_4165_);
return v___x_4166_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0(lean_object* v___x_4167_, lean_object* v___x_4168_, lean_object* v_val_4169_, lean_object* v_inst_4170_, lean_object* v_R_4171_, lean_object* v_a_4172_, lean_object* v_b_4173_, lean_object* v_c_4174_){
_start:
{
lean_object* v___x_4175_; 
v___x_4175_ = l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg(v___x_4167_, v_val_4169_, v_a_4172_, v_b_4173_);
return v___x_4175_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___boxed(lean_object* v___x_4176_, lean_object* v___x_4177_, lean_object* v_val_4178_, lean_object* v_inst_4179_, lean_object* v_R_4180_, lean_object* v_a_4181_, lean_object* v_b_4182_, lean_object* v_c_4183_){
_start:
{
lean_object* v_res_4184_; 
v_res_4184_ = l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0(v___x_4176_, v___x_4177_, v_val_4178_, v_inst_4179_, v_R_4180_, v_a_4181_, v_b_4182_, v_c_4183_);
lean_dec_ref(v_val_4178_);
lean_dec_ref(v___x_4177_);
lean_dec(v___x_4176_);
return v_res_4184_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1(lean_object* v_s_4185_, lean_object* v_inst_4186_, lean_object* v_R_4187_, lean_object* v_a_4188_, uint8_t v_b_4189_, lean_object* v_c_4190_){
_start:
{
uint8_t v___x_4191_; 
v___x_4191_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___redArg(v_s_4185_, v_a_4188_, v_b_4189_);
return v___x_4191_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1___boxed(lean_object* v_s_4192_, lean_object* v_inst_4193_, lean_object* v_R_4194_, lean_object* v_a_4195_, lean_object* v_b_4196_, lean_object* v_c_4197_){
_start:
{
uint8_t v_b_boxed_4198_; uint8_t v_res_4199_; lean_object* v_r_4200_; 
v_b_boxed_4198_ = lean_unbox(v_b_4196_);
v_res_4199_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_inlineExpr_spec__1_spec__1(v_s_4192_, v_inst_4193_, v_R_4194_, v_a_4195_, v_b_boxed_4198_, v_c_4197_);
lean_dec_ref(v_s_4192_);
v_r_4200_ = lean_box(v_res_4199_);
return v_r_4200_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing___lam__0(lean_object* v_e_4206_, lean_object* v_maxInlineLength_4207_, lean_object* v_ctx_4208_){
_start:
{
lean_object* v_msg_4210_; lean_object* v___x_4211_; lean_object* v___x_4214_; lean_object* v___x_4215_; lean_object* v___x_4216_; lean_object* v___x_4217_; uint8_t v___x_4218_; 
v_msg_4210_ = l_Lean_MessageData_ofExpr(v_e_4206_);
lean_inc_ref(v_msg_4210_);
v___x_4211_ = l___private_Lean_Message_0__Lean_MessageData_formatExpensively(v_ctx_4208_, v_msg_4210_);
v___x_4214_ = lean_unsigned_to_nat(0u);
v___x_4215_ = lean_string_utf8_byte_size(v___x_4211_);
lean_inc_ref(v___x_4211_);
v___x_4216_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4216_, 0, v___x_4211_);
lean_ctor_set(v___x_4216_, 1, v___x_4214_);
lean_ctor_set(v___x_4216_, 2, v___x_4215_);
v___x_4217_ = l_WellFounded_opaqueFix_u2083___at___00Lean_inlineExpr_spec__0___redArg(v___x_4215_, v___x_4211_, v___x_4214_, v___x_4214_);
lean_dec_ref(v___x_4211_);
v___x_4218_ = lean_nat_dec_lt(v_maxInlineLength_4207_, v___x_4217_);
lean_dec(v___x_4217_);
if (v___x_4218_ == 0)
{
uint8_t v___x_4219_; 
v___x_4219_ = l_String_Slice_contains___at___00Lean_inlineExpr_spec__1(v___x_4216_);
lean_dec_ref_known(v___x_4216_, 3);
if (v___x_4219_ == 0)
{
lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; 
v___x_4220_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__3));
v___x_4221_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4221_, 0, v___x_4220_);
lean_ctor_set(v___x_4221_, 1, v_msg_4210_);
v___x_4222_ = ((lean_object*)(l_Lean_inlineExprTrailing___lam__0___closed__2));
v___x_4223_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4223_, 0, v___x_4221_);
lean_ctor_set(v___x_4223_, 1, v___x_4222_);
return v___x_4223_;
}
else
{
goto v___jp_4212_;
}
}
else
{
lean_dec_ref_known(v___x_4216_, 3);
goto v___jp_4212_;
}
v___jp_4212_:
{
lean_object* v___x_4213_; 
v___x_4213_ = l_Lean_indentD(v_msg_4210_);
return v___x_4213_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing___lam__0___boxed(lean_object* v_e_4224_, lean_object* v_maxInlineLength_4225_, lean_object* v_ctx_4226_, lean_object* v___y_4227_){
_start:
{
lean_object* v_res_4228_; 
v_res_4228_ = l_Lean_inlineExprTrailing___lam__0(v_e_4224_, v_maxInlineLength_4225_, v_ctx_4226_);
lean_dec_ref(v_ctx_4226_);
lean_dec(v_maxInlineLength_4225_);
return v_res_4228_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing___lam__2(lean_object* v_e_4229_, lean_object* v_x_4230_){
_start:
{
lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; 
v___x_4232_ = ((lean_object*)(l_Lean_inlineExpr___lam__0___closed__3));
v___x_4233_ = l_Lean_MessageData_ofExpr(v_e_4229_);
v___x_4234_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4234_, 0, v___x_4232_);
lean_ctor_set(v___x_4234_, 1, v___x_4233_);
v___x_4235_ = ((lean_object*)(l_Lean_inlineExprTrailing___lam__0___closed__2));
v___x_4236_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4236_, 0, v___x_4234_);
lean_ctor_set(v___x_4236_, 1, v___x_4235_);
return v___x_4236_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing___lam__2___boxed(lean_object* v_e_4237_, lean_object* v_x_4238_, lean_object* v___y_4239_){
_start:
{
lean_object* v_res_4240_; 
v_res_4240_ = l_Lean_inlineExprTrailing___lam__2(v_e_4237_, v_x_4238_);
return v_res_4240_;
}
}
LEAN_EXPORT lean_object* l_Lean_inlineExprTrailing(lean_object* v_e_4241_, lean_object* v_maxInlineLength_4242_){
_start:
{
lean_object* v___f_4243_; lean_object* v___f_4244_; lean_object* v___f_4245_; lean_object* v___x_4246_; 
lean_inc_ref_n(v_e_4241_, 2);
v___f_4243_ = lean_alloc_closure((void*)(l_Lean_inlineExprTrailing___lam__0___boxed), 4, 2);
lean_closure_set(v___f_4243_, 0, v_e_4241_);
lean_closure_set(v___f_4243_, 1, v_maxInlineLength_4242_);
v___f_4244_ = lean_alloc_closure((void*)(l_Lean_MessageData_ofExpr___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4244_, 0, v_e_4241_);
v___f_4245_ = lean_alloc_closure((void*)(l_Lean_inlineExprTrailing___lam__2___boxed), 3, 1);
lean_closure_set(v___f_4245_, 0, v_e_4241_);
v___x_4246_ = l_Lean_MessageData_lazy(v___f_4243_, v___f_4244_, v___f_4245_);
return v___x_4246_;
}
}
LEAN_EXPORT lean_object* l_Lean_aquote(lean_object* v_msg_4257_){
_start:
{
lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; lean_object* v___x_4261_; 
v___x_4258_ = ((lean_object*)(l_Lean_aquote___closed__2));
v___x_4259_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4259_, 0, v___x_4258_);
lean_ctor_set(v___x_4259_, 1, v_msg_4257_);
v___x_4260_ = ((lean_object*)(l_Lean_aquote___closed__5));
v___x_4261_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4261_, 0, v___x_4259_);
lean_ctor_set(v___x_4261_, 1, v___x_4260_);
return v___x_4261_;
}
}
LEAN_EXPORT lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0(lean_object* v_inst_4262_, lean_object* v_inst_4263_, lean_object* v_msg_4264_){
_start:
{
lean_object* v___x_4265_; lean_object* v___x_4266_; 
v___x_4265_ = lean_apply_1(v_inst_4262_, v_msg_4264_);
v___x_4266_ = lean_apply_2(v_inst_4263_, lean_box(0), v___x_4265_);
return v___x_4266_;
}
}
LEAN_EXPORT lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg(lean_object* v_inst_4267_, lean_object* v_inst_4268_){
_start:
{
lean_object* v___f_4269_; 
v___f_4269_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4269_, 0, v_inst_4268_);
lean_closure_set(v___f_4269_, 1, v_inst_4267_);
return v___f_4269_;
}
}
LEAN_EXPORT lean_object* l_Lean_instAddMessageContextOfMonadLift(lean_object* v_m_4270_, lean_object* v_n_4271_, lean_object* v_inst_4272_, lean_object* v_inst_4273_){
_start:
{
lean_object* v___f_4274_; 
v___f_4274_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4274_, 0, v_inst_4273_);
lean_closure_set(v___f_4274_, 1, v_inst_4272_);
return v___f_4274_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_4275_; lean_object* v___x_4276_; lean_object* v___x_4277_; 
v___x_4275_ = lean_unsigned_to_nat(32u);
v___x_4276_ = lean_mk_empty_array_with_capacity(v___x_4275_);
v___x_4277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4277_, 0, v___x_4276_);
return v___x_4277_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__1(void){
_start:
{
size_t v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; lean_object* v___x_4282_; lean_object* v___x_4283_; 
v___x_4278_ = ((size_t)5ULL);
v___x_4279_ = lean_unsigned_to_nat(0u);
v___x_4280_ = lean_unsigned_to_nat(32u);
v___x_4281_ = lean_mk_empty_array_with_capacity(v___x_4280_);
v___x_4282_ = lean_obj_once(&l_Lean_addMessageContextPartial___redArg___lam__0___closed__0, &l_Lean_addMessageContextPartial___redArg___lam__0___closed__0_once, _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__0);
v___x_4283_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4283_, 0, v___x_4282_);
lean_ctor_set(v___x_4283_, 1, v___x_4281_);
lean_ctor_set(v___x_4283_, 2, v___x_4279_);
lean_ctor_set(v___x_4283_, 3, v___x_4279_);
lean_ctor_set_usize(v___x_4283_, 4, v___x_4278_);
return v___x_4283_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4284_; lean_object* v___x_4285_; lean_object* v___x_4286_; lean_object* v___x_4287_; 
v___x_4284_ = lean_box(1);
v___x_4285_ = lean_obj_once(&l_Lean_addMessageContextPartial___redArg___lam__0___closed__1, &l_Lean_addMessageContextPartial___redArg___lam__0___closed__1_once, _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__1);
v___x_4286_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__1);
v___x_4287_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4287_, 0, v___x_4286_);
lean_ctor_set(v___x_4287_, 1, v___x_4285_);
lean_ctor_set(v___x_4287_, 2, v___x_4284_);
return v___x_4287_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___redArg___lam__0(lean_object* v_env_4288_, lean_object* v_msgData_4289_, lean_object* v_toPure_4290_, lean_object* v_opts_4291_){
_start:
{
lean_object* v___x_4292_; lean_object* v___x_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; 
v___x_4292_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2);
v___x_4293_ = lean_obj_once(&l_Lean_addMessageContextPartial___redArg___lam__0___closed__2, &l_Lean_addMessageContextPartial___redArg___lam__0___closed__2_once, _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__2);
v___x_4294_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4294_, 0, v_env_4288_);
lean_ctor_set(v___x_4294_, 1, v___x_4292_);
lean_ctor_set(v___x_4294_, 2, v___x_4293_);
lean_ctor_set(v___x_4294_, 3, v_opts_4291_);
v___x_4295_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4295_, 0, v___x_4294_);
lean_ctor_set(v___x_4295_, 1, v_msgData_4289_);
v___x_4296_ = lean_apply_2(v_toPure_4290_, lean_box(0), v___x_4295_);
return v___x_4296_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___redArg___lam__1(lean_object* v_inst_4297_, lean_object* v_msgData_4298_, lean_object* v_toPure_4299_, lean_object* v_toBind_4300_, lean_object* v_____do__lift_4301_){
_start:
{
lean_object* v_getOptionsUnrestricted_4302_; uint8_t v___x_4303_; lean_object* v_env_4304_; lean_object* v___f_4305_; lean_object* v___x_4306_; 
v_getOptionsUnrestricted_4302_ = lean_ctor_get(v_inst_4297_, 1);
lean_inc(v_getOptionsUnrestricted_4302_);
lean_dec_ref(v_inst_4297_);
v___x_4303_ = 0;
v_env_4304_ = l_Lean_Environment_setRecordingDeps(v_____do__lift_4301_, v___x_4303_);
v___f_4305_ = lean_alloc_closure((void*)(l_Lean_addMessageContextPartial___redArg___lam__0), 4, 3);
lean_closure_set(v___f_4305_, 0, v_env_4304_);
lean_closure_set(v___f_4305_, 1, v_msgData_4298_);
lean_closure_set(v___f_4305_, 2, v_toPure_4299_);
v___x_4306_ = lean_apply_4(v_toBind_4300_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_4302_, v___f_4305_);
return v___x_4306_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___redArg(lean_object* v_inst_4307_, lean_object* v_inst_4308_, lean_object* v_inst_4309_, lean_object* v_msgData_4310_){
_start:
{
lean_object* v_toApplicative_4311_; lean_object* v_toBind_4312_; lean_object* v_getEnv_4313_; lean_object* v_toPure_4314_; lean_object* v___f_4315_; lean_object* v___x_4316_; 
v_toApplicative_4311_ = lean_ctor_get(v_inst_4307_, 0);
lean_inc_ref(v_toApplicative_4311_);
v_toBind_4312_ = lean_ctor_get(v_inst_4307_, 1);
lean_inc_n(v_toBind_4312_, 2);
lean_dec_ref(v_inst_4307_);
v_getEnv_4313_ = lean_ctor_get(v_inst_4308_, 0);
lean_inc(v_getEnv_4313_);
lean_dec_ref(v_inst_4308_);
v_toPure_4314_ = lean_ctor_get(v_toApplicative_4311_, 1);
lean_inc(v_toPure_4314_);
lean_dec_ref(v_toApplicative_4311_);
v___f_4315_ = lean_alloc_closure((void*)(l_Lean_addMessageContextPartial___redArg___lam__1), 5, 4);
lean_closure_set(v___f_4315_, 0, v_inst_4309_);
lean_closure_set(v___f_4315_, 1, v_msgData_4310_);
lean_closure_set(v___f_4315_, 2, v_toPure_4314_);
lean_closure_set(v___f_4315_, 3, v_toBind_4312_);
v___x_4316_ = lean_apply_4(v_toBind_4312_, lean_box(0), lean_box(0), v_getEnv_4313_, v___f_4315_);
return v___x_4316_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial(lean_object* v_m_4317_, lean_object* v_inst_4318_, lean_object* v_inst_4319_, lean_object* v_inst_4320_, lean_object* v_msgData_4321_){
_start:
{
lean_object* v___x_4322_; 
v___x_4322_ = l_Lean_addMessageContextPartial___redArg(v_inst_4318_, v_inst_4319_, v_inst_4320_, v_msgData_4321_);
return v___x_4322_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg___lam__0(lean_object* v_env_4323_, lean_object* v_mctx_4324_, lean_object* v_lctx_4325_, lean_object* v_msgData_4326_, lean_object* v_toPure_4327_, lean_object* v_opts_4328_){
_start:
{
lean_object* v___x_4329_; lean_object* v___x_4330_; lean_object* v___x_4331_; 
v___x_4329_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4329_, 0, v_env_4323_);
lean_ctor_set(v___x_4329_, 1, v_mctx_4324_);
lean_ctor_set(v___x_4329_, 2, v_lctx_4325_);
lean_ctor_set(v___x_4329_, 3, v_opts_4328_);
v___x_4330_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4330_, 0, v___x_4329_);
lean_ctor_set(v___x_4330_, 1, v_msgData_4326_);
v___x_4331_ = lean_apply_2(v_toPure_4327_, lean_box(0), v___x_4330_);
return v___x_4331_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg___lam__1(lean_object* v_inst_4332_, lean_object* v_env_4333_, lean_object* v_mctx_4334_, lean_object* v_msgData_4335_, lean_object* v_toPure_4336_, lean_object* v_toBind_4337_, lean_object* v_lctx_4338_){
_start:
{
lean_object* v_getOptionsUnrestricted_4339_; lean_object* v___f_4340_; lean_object* v___x_4341_; 
v_getOptionsUnrestricted_4339_ = lean_ctor_get(v_inst_4332_, 1);
lean_inc(v_getOptionsUnrestricted_4339_);
lean_dec_ref(v_inst_4332_);
v___f_4340_ = lean_alloc_closure((void*)(l_Lean_addMessageContextFull___redArg___lam__0), 6, 5);
lean_closure_set(v___f_4340_, 0, v_env_4333_);
lean_closure_set(v___f_4340_, 1, v_mctx_4334_);
lean_closure_set(v___f_4340_, 2, v_lctx_4338_);
lean_closure_set(v___f_4340_, 3, v_msgData_4335_);
lean_closure_set(v___f_4340_, 4, v_toPure_4336_);
v___x_4341_ = lean_apply_4(v_toBind_4337_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_4339_, v___f_4340_);
return v___x_4341_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg___lam__2(lean_object* v_inst_4342_, lean_object* v_env_4343_, lean_object* v_msgData_4344_, lean_object* v_toPure_4345_, lean_object* v_toBind_4346_, lean_object* v_inst_4347_, lean_object* v_mctx_4348_){
_start:
{
lean_object* v___f_4349_; lean_object* v___x_4350_; 
lean_inc(v_toBind_4346_);
v___f_4349_ = lean_alloc_closure((void*)(l_Lean_addMessageContextFull___redArg___lam__1), 7, 6);
lean_closure_set(v___f_4349_, 0, v_inst_4342_);
lean_closure_set(v___f_4349_, 1, v_env_4343_);
lean_closure_set(v___f_4349_, 2, v_mctx_4348_);
lean_closure_set(v___f_4349_, 3, v_msgData_4344_);
lean_closure_set(v___f_4349_, 4, v_toPure_4345_);
lean_closure_set(v___f_4349_, 5, v_toBind_4346_);
v___x_4350_ = lean_apply_4(v_toBind_4346_, lean_box(0), lean_box(0), v_inst_4347_, v___f_4349_);
return v___x_4350_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg___lam__3(lean_object* v_inst_4351_, lean_object* v_inst_4352_, lean_object* v_msgData_4353_, lean_object* v_toPure_4354_, lean_object* v_toBind_4355_, lean_object* v_inst_4356_, lean_object* v_____do__lift_4357_){
_start:
{
lean_object* v_getMCtx_4358_; uint8_t v___x_4359_; lean_object* v_env_4360_; lean_object* v___f_4361_; lean_object* v___x_4362_; 
v_getMCtx_4358_ = lean_ctor_get(v_inst_4351_, 0);
lean_inc(v_getMCtx_4358_);
lean_dec_ref(v_inst_4351_);
v___x_4359_ = 0;
v_env_4360_ = l_Lean_Environment_setRecordingDeps(v_____do__lift_4357_, v___x_4359_);
lean_inc(v_toBind_4355_);
v___f_4361_ = lean_alloc_closure((void*)(l_Lean_addMessageContextFull___redArg___lam__2), 7, 6);
lean_closure_set(v___f_4361_, 0, v_inst_4352_);
lean_closure_set(v___f_4361_, 1, v_env_4360_);
lean_closure_set(v___f_4361_, 2, v_msgData_4353_);
lean_closure_set(v___f_4361_, 3, v_toPure_4354_);
lean_closure_set(v___f_4361_, 4, v_toBind_4355_);
lean_closure_set(v___f_4361_, 5, v_inst_4356_);
v___x_4362_ = lean_apply_4(v_toBind_4355_, lean_box(0), lean_box(0), v_getMCtx_4358_, v___f_4361_);
return v___x_4362_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___redArg(lean_object* v_inst_4363_, lean_object* v_inst_4364_, lean_object* v_inst_4365_, lean_object* v_inst_4366_, lean_object* v_inst_4367_, lean_object* v_msgData_4368_){
_start:
{
lean_object* v_toApplicative_4369_; lean_object* v_toBind_4370_; lean_object* v_getEnv_4371_; lean_object* v_toPure_4372_; lean_object* v___f_4373_; lean_object* v___x_4374_; 
v_toApplicative_4369_ = lean_ctor_get(v_inst_4363_, 0);
lean_inc_ref(v_toApplicative_4369_);
v_toBind_4370_ = lean_ctor_get(v_inst_4363_, 1);
lean_inc_n(v_toBind_4370_, 2);
lean_dec_ref(v_inst_4363_);
v_getEnv_4371_ = lean_ctor_get(v_inst_4364_, 0);
lean_inc(v_getEnv_4371_);
lean_dec_ref(v_inst_4364_);
v_toPure_4372_ = lean_ctor_get(v_toApplicative_4369_, 1);
lean_inc(v_toPure_4372_);
lean_dec_ref(v_toApplicative_4369_);
v___f_4373_ = lean_alloc_closure((void*)(l_Lean_addMessageContextFull___redArg___lam__3), 7, 6);
lean_closure_set(v___f_4373_, 0, v_inst_4365_);
lean_closure_set(v___f_4373_, 1, v_inst_4367_);
lean_closure_set(v___f_4373_, 2, v_msgData_4368_);
lean_closure_set(v___f_4373_, 3, v_toPure_4372_);
lean_closure_set(v___f_4373_, 4, v_toBind_4370_);
lean_closure_set(v___f_4373_, 5, v_inst_4366_);
v___x_4374_ = lean_apply_4(v_toBind_4370_, lean_box(0), lean_box(0), v_getEnv_4371_, v___f_4373_);
return v___x_4374_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull(lean_object* v_m_4375_, lean_object* v_inst_4376_, lean_object* v_inst_4377_, lean_object* v_inst_4378_, lean_object* v_inst_4379_, lean_object* v_inst_4380_, lean_object* v_msgData_4381_){
_start:
{
lean_object* v___x_4382_; 
v___x_4382_ = l_Lean_addMessageContextFull___redArg(v_inst_4376_, v_inst_4377_, v_inst_4378_, v_inst_4379_, v_inst_4380_, v_msgData_4381_);
return v___x_4382_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg(){
_start:
{
lean_object* v___x_4386_; 
v___x_4386_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg___closed__0));
return v___x_4386_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg___boxed(lean_object* v___dummy_4387_){
_start:
{
lean_object* v_res_4388_; 
v_res_4388_ = l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg();
return v_res_4388_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0(void){
_start:
{
lean_object* v___x_4389_; 
v___x_4389_ = l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___redArg();
return v___x_4389_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0(lean_object* v_s_4390_){
_start:
{
lean_object* v___x_4391_; 
v___x_4391_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0);
return v___x_4391_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___boxed(lean_object* v_s_4392_){
_start:
{
lean_object* v_res_4393_; 
v_res_4393_ = l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0(v_s_4392_);
lean_dec_ref(v_s_4392_);
return v_res_4393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___redArg(lean_object* v_str_4394_, lean_object* v___x_4395_, lean_object* v___x_4396_, lean_object* v_a_4397_, lean_object* v_b_4398_){
_start:
{
lean_object* v_it_4400_; lean_object* v_startInclusive_4401_; lean_object* v_endExclusive_4402_; 
if (!lean_is_scalar(v_a_4397_))
{
lean_object* v_currPos_4408_; lean_object* v_searcher_4409_; lean_object* v___x_4411_; uint8_t v_isShared_4412_; uint8_t v_isSharedCheck_4432_; 
v_currPos_4408_ = lean_ctor_get(v_a_4397_, 0);
v_searcher_4409_ = lean_ctor_get(v_a_4397_, 1);
v_isSharedCheck_4432_ = !lean_is_exclusive(v_a_4397_);
if (v_isSharedCheck_4432_ == 0)
{
v___x_4411_ = v_a_4397_;
v_isShared_4412_ = v_isSharedCheck_4432_;
goto v_resetjp_4410_;
}
else
{
lean_inc(v_searcher_4409_);
lean_inc(v_currPos_4408_);
lean_dec(v_a_4397_);
v___x_4411_ = lean_box(0);
v_isShared_4412_ = v_isSharedCheck_4432_;
goto v_resetjp_4410_;
}
v_resetjp_4410_:
{
uint8_t v_decide_4413_; 
v_decide_4413_ = lean_nat_dec_eq(v_searcher_4409_, v___x_4396_);
if (v_decide_4413_ == 0)
{
uint32_t v___x_4414_; uint32_t v___x_4415_; uint8_t v___x_4416_; 
v___x_4414_ = 10;
v___x_4415_ = lean_string_utf8_get_fast(v_str_4394_, v_searcher_4409_);
v___x_4416_ = lean_uint32_dec_eq(v___x_4415_, v___x_4414_);
if (v___x_4416_ == 0)
{
lean_object* v___x_4417_; lean_object* v___x_4419_; 
v___x_4417_ = lean_string_utf8_next_fast(v_str_4394_, v_searcher_4409_);
lean_dec(v_searcher_4409_);
if (v_isShared_4412_ == 0)
{
lean_ctor_set(v___x_4411_, 1, v___x_4417_);
v___x_4419_ = v___x_4411_;
goto v_reusejp_4418_;
}
else
{
lean_object* v_reuseFailAlloc_4421_; 
v_reuseFailAlloc_4421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4421_, 0, v_currPos_4408_);
lean_ctor_set(v_reuseFailAlloc_4421_, 1, v___x_4417_);
v___x_4419_ = v_reuseFailAlloc_4421_;
goto v_reusejp_4418_;
}
v_reusejp_4418_:
{
v_a_4397_ = v___x_4419_;
goto _start;
}
}
else
{
lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v_slice_4425_; lean_object* v_nextIt_4427_; 
v___x_4422_ = lean_string_utf8_next_fast(v_str_4394_, v_searcher_4409_);
v___x_4423_ = lean_nat_sub(v___x_4422_, v_searcher_4409_);
v___x_4424_ = lean_nat_add(v_searcher_4409_, v___x_4423_);
lean_dec(v___x_4423_);
v_slice_4425_ = l_String_Slice_subslice_x21(v___x_4395_, v_currPos_4408_, v_searcher_4409_);
lean_inc(v___x_4424_);
if (v_isShared_4412_ == 0)
{
lean_ctor_set(v___x_4411_, 1, v___x_4424_);
lean_ctor_set(v___x_4411_, 0, v___x_4424_);
v_nextIt_4427_ = v___x_4411_;
goto v_reusejp_4426_;
}
else
{
lean_object* v_reuseFailAlloc_4430_; 
v_reuseFailAlloc_4430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4430_, 0, v___x_4424_);
lean_ctor_set(v_reuseFailAlloc_4430_, 1, v___x_4424_);
v_nextIt_4427_ = v_reuseFailAlloc_4430_;
goto v_reusejp_4426_;
}
v_reusejp_4426_:
{
lean_object* v_startInclusive_4428_; lean_object* v_endExclusive_4429_; 
v_startInclusive_4428_ = lean_ctor_get(v_slice_4425_, 0);
lean_inc(v_startInclusive_4428_);
v_endExclusive_4429_ = lean_ctor_get(v_slice_4425_, 1);
lean_inc(v_endExclusive_4429_);
lean_dec_ref(v_slice_4425_);
v_it_4400_ = v_nextIt_4427_;
v_startInclusive_4401_ = v_startInclusive_4428_;
v_endExclusive_4402_ = v_endExclusive_4429_;
goto v___jp_4399_;
}
}
}
else
{
lean_object* v___x_4431_; 
lean_del_object(v___x_4411_);
lean_dec(v_searcher_4409_);
v___x_4431_ = lean_box(1);
lean_inc(v___x_4396_);
v_it_4400_ = v___x_4431_;
v_startInclusive_4401_ = v_currPos_4408_;
v_endExclusive_4402_ = v___x_4396_;
goto v___jp_4399_;
}
}
}
else
{
lean_dec(v___x_4396_);
return v_b_4398_;
}
v___jp_4399_:
{
lean_object* v___x_4403_; lean_object* v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; 
v___x_4403_ = lean_string_utf8_extract_fast(v_str_4394_, v_startInclusive_4401_, v_endExclusive_4402_);
lean_dec(v_endExclusive_4402_);
lean_dec(v_startInclusive_4401_);
v___x_4404_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4404_, 0, v___x_4403_);
v___x_4405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4405_, 0, v___x_4404_);
v___x_4406_ = lean_array_push(v_b_4398_, v___x_4405_);
v_a_4397_ = v_it_4400_;
v_b_4398_ = v___x_4406_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___redArg___boxed(lean_object* v_str_4433_, lean_object* v___x_4434_, lean_object* v___x_4435_, lean_object* v_a_4436_, lean_object* v_b_4437_){
_start:
{
lean_object* v_res_4438_; 
v_res_4438_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___redArg(v_str_4433_, v___x_4434_, v___x_4435_, v_a_4436_, v_b_4437_);
lean_dec_ref(v___x_4434_);
lean_dec_ref(v_str_4433_);
return v_res_4438_;
}
}
LEAN_EXPORT lean_object* l_Lean_stringToMessageData(lean_object* v_str_4441_){
_start:
{
lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v_lines_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___x_4448_; lean_object* v___x_4449_; lean_object* v___x_4450_; 
v___x_4442_ = lean_unsigned_to_nat(0u);
v___x_4443_ = lean_string_utf8_byte_size(v_str_4441_);
lean_inc_ref(v_str_4441_);
v___x_4444_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4444_, 0, v_str_4441_);
lean_ctor_set(v___x_4444_, 1, v___x_4442_);
lean_ctor_set(v___x_4444_, 2, v___x_4443_);
v_lines_4445_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_stringToMessageData_spec__0___closed__0);
v___x_4446_ = ((lean_object*)(l_Lean_stringToMessageData___closed__0));
v___x_4447_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___redArg(v_str_4441_, v___x_4444_, v___x_4443_, v_lines_4445_, v___x_4446_);
lean_dec_ref_known(v___x_4444_, 3);
lean_dec_ref(v_str_4441_);
v___x_4448_ = lean_array_to_list(v___x_4447_);
v___x_4449_ = ((lean_object*)(l_Lean_MessageData_ofList___closed__6));
v___x_4450_ = l_Lean_MessageData_joinSep(v___x_4448_, v___x_4449_);
return v___x_4450_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1(lean_object* v_str_4451_, lean_object* v___x_4452_, lean_object* v___x_4453_, lean_object* v_inst_4454_, lean_object* v_R_4455_, lean_object* v_a_4456_, lean_object* v_b_4457_){
_start:
{
lean_object* v___x_4458_; 
v___x_4458_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___redArg(v_str_4451_, v___x_4452_, v___x_4453_, v_a_4456_, v_b_4457_);
return v___x_4458_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1___boxed(lean_object* v_str_4459_, lean_object* v___x_4460_, lean_object* v___x_4461_, lean_object* v_inst_4462_, lean_object* v_R_4463_, lean_object* v_a_4464_, lean_object* v_b_4465_){
_start:
{
lean_object* v_res_4466_; 
v_res_4466_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_stringToMessageData_spec__1(v_str_4459_, v___x_4460_, v___x_4461_, v_inst_4462_, v_R_4463_, v_a_4464_, v_b_4465_);
lean_dec_ref(v___x_4460_);
lean_dec_ref(v_str_4459_);
return v_res_4466_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOfToFormat___redArg(lean_object* v_inst_4467_){
_start:
{
lean_object* v___f_4468_; lean_object* v___x_4469_; 
v___f_4468_ = ((lean_object*)(l_Lean_MessageData_instCoeString___closed__0));
v___x_4469_ = lean_alloc_closure((void*)(l_Function_comp), 6, 5);
lean_closure_set(v___x_4469_, 0, lean_box(0));
lean_closure_set(v___x_4469_, 1, lean_box(0));
lean_closure_set(v___x_4469_, 2, lean_box(0));
lean_closure_set(v___x_4469_, 3, v___f_4468_);
lean_closure_set(v___x_4469_, 4, v_inst_4467_);
return v___x_4469_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOfToFormat(lean_object* v_00_u03b1_4470_, lean_object* v_inst_4471_){
_start:
{
lean_object* v___x_4472_; 
v___x_4472_ = l_Lean_instToMessageDataOfToFormat___redArg(v_inst_4471_);
return v___x_4472_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataTSyntax___redArg(){
_start:
{
lean_object* v___f_4480_; 
v___f_4480_ = ((lean_object*)(l_Lean_MessageData_instCoeSyntax___closed__0));
return v___f_4480_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataTSyntax___redArg___boxed(lean_object* v___dummy_4481_){
_start:
{
lean_object* v_res_4482_; 
v_res_4482_ = l_Lean_instToMessageDataTSyntax___redArg();
return v_res_4482_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataTSyntax(lean_object* v_k_4483_){
_start:
{
lean_object* v___f_4484_; 
v___f_4484_ = ((lean_object*)(l_Lean_MessageData_instCoeSyntax___closed__0));
return v___f_4484_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataTSyntax___boxed(lean_object* v_k_4485_){
_start:
{
lean_object* v_res_4486_; 
v_res_4486_ = l_Lean_instToMessageDataTSyntax(v_k_4485_);
lean_dec(v_k_4485_);
return v_res_4486_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataList___redArg___lam__0(lean_object* v_inst_4491_, lean_object* v_as_4492_){
_start:
{
lean_object* v___x_4493_; lean_object* v___x_4494_; lean_object* v___x_4495_; 
v___x_4493_ = lean_box(0);
v___x_4494_ = l_List_mapTR_loop___redArg(v_inst_4491_, v_as_4492_, v___x_4493_);
v___x_4495_ = l_Lean_MessageData_ofList(v___x_4494_);
return v___x_4495_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataList___redArg(lean_object* v_inst_4496_){
_start:
{
lean_object* v___f_4497_; 
v___f_4497_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataList___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4497_, 0, v_inst_4496_);
return v___f_4497_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataList(lean_object* v_00_u03b1_4498_, lean_object* v_inst_4499_){
_start:
{
lean_object* v___f_4500_; 
v___f_4500_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataList___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4500_, 0, v_inst_4499_);
return v___f_4500_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataArray___redArg___lam__0(lean_object* v_inst_4501_, lean_object* v_as_4502_){
_start:
{
lean_object* v___x_4503_; lean_object* v___x_4504_; lean_object* v___x_4505_; lean_object* v___x_4506_; 
v___x_4503_ = lean_array_to_list(v_as_4502_);
v___x_4504_ = lean_box(0);
v___x_4505_ = l_List_mapTR_loop___redArg(v_inst_4501_, v___x_4503_, v___x_4504_);
v___x_4506_ = l_Lean_MessageData_ofList(v___x_4505_);
return v___x_4506_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataArray___redArg(lean_object* v_inst_4507_){
_start:
{
lean_object* v___f_4508_; 
v___f_4508_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataArray___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4508_, 0, v_inst_4507_);
return v___f_4508_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataArray(lean_object* v_00_u03b1_4509_, lean_object* v_inst_4510_){
_start:
{
lean_object* v___f_4511_; 
v___f_4511_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataArray___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4511_, 0, v_inst_4510_);
return v___f_4511_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataSubarray___redArg___lam__0(lean_object* v_it_4512_, lean_object* v_acc_4513_, lean_object* v_recur_4514_){
_start:
{
lean_object* v_array_4515_; lean_object* v_start_4516_; lean_object* v_stop_4517_; lean_object* v___x_4519_; uint8_t v_isShared_4520_; uint8_t v_isSharedCheck_4530_; 
v_array_4515_ = lean_ctor_get(v_it_4512_, 0);
v_start_4516_ = lean_ctor_get(v_it_4512_, 1);
v_stop_4517_ = lean_ctor_get(v_it_4512_, 2);
v_isSharedCheck_4530_ = !lean_is_exclusive(v_it_4512_);
if (v_isSharedCheck_4530_ == 0)
{
v___x_4519_ = v_it_4512_;
v_isShared_4520_ = v_isSharedCheck_4530_;
goto v_resetjp_4518_;
}
else
{
lean_inc(v_stop_4517_);
lean_inc(v_start_4516_);
lean_inc(v_array_4515_);
lean_dec(v_it_4512_);
v___x_4519_ = lean_box(0);
v_isShared_4520_ = v_isSharedCheck_4530_;
goto v_resetjp_4518_;
}
v_resetjp_4518_:
{
uint8_t v___x_4521_; 
v___x_4521_ = lean_nat_dec_lt(v_start_4516_, v_stop_4517_);
if (v___x_4521_ == 0)
{
lean_del_object(v___x_4519_);
lean_dec(v_stop_4517_);
lean_dec(v_start_4516_);
lean_dec_ref(v_array_4515_);
lean_dec_ref(v_recur_4514_);
return v_acc_4513_;
}
else
{
lean_object* v___x_4522_; lean_object* v___x_4523_; lean_object* v___x_4525_; 
v___x_4522_ = lean_unsigned_to_nat(1u);
v___x_4523_ = lean_nat_add(v_start_4516_, v___x_4522_);
lean_inc_ref(v_array_4515_);
if (v_isShared_4520_ == 0)
{
lean_ctor_set(v___x_4519_, 1, v___x_4523_);
v___x_4525_ = v___x_4519_;
goto v_reusejp_4524_;
}
else
{
lean_object* v_reuseFailAlloc_4529_; 
v_reuseFailAlloc_4529_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4529_, 0, v_array_4515_);
lean_ctor_set(v_reuseFailAlloc_4529_, 1, v___x_4523_);
lean_ctor_set(v_reuseFailAlloc_4529_, 2, v_stop_4517_);
v___x_4525_ = v_reuseFailAlloc_4529_;
goto v_reusejp_4524_;
}
v_reusejp_4524_:
{
lean_object* v___x_4526_; lean_object* v___x_4527_; lean_object* v___x_4528_; 
v___x_4526_ = lean_array_fget(v_array_4515_, v_start_4516_);
lean_dec(v_start_4516_);
lean_dec_ref(v_array_4515_);
v___x_4527_ = lean_array_push(v_acc_4513_, v___x_4526_);
v___x_4528_ = lean_apply_3(v_recur_4514_, v___x_4525_, v___x_4527_, lean_box(0));
return v___x_4528_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataSubarray___redArg___lam__1(lean_object* v___f_4533_, lean_object* v_inst_4534_, lean_object* v_as_4535_){
_start:
{
lean_object* v___x_4536_; lean_object* v___x_4537_; lean_object* v___x_4538_; lean_object* v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; 
v___x_4536_ = ((lean_object*)(l_Lean_instToMessageDataSubarray___redArg___lam__1___closed__0));
v___x_4537_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___redArg(v___f_4533_, v_as_4535_, v___x_4536_);
v___x_4538_ = lean_array_to_list(v___x_4537_);
v___x_4539_ = lean_box(0);
v___x_4540_ = l_List_mapTR_loop___redArg(v_inst_4534_, v___x_4538_, v___x_4539_);
v___x_4541_ = l_Lean_MessageData_ofList(v___x_4540_);
return v___x_4541_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataSubarray___redArg(lean_object* v_inst_4543_){
_start:
{
lean_object* v___f_4544_; lean_object* v___f_4545_; 
v___f_4544_ = ((lean_object*)(l_Lean_instToMessageDataSubarray___redArg___closed__0));
v___f_4545_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataSubarray___redArg___lam__1), 3, 2);
lean_closure_set(v___f_4545_, 0, v___f_4544_);
lean_closure_set(v___f_4545_, 1, v_inst_4543_);
return v___f_4545_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataSubarray(lean_object* v_00_u03b1_4546_, lean_object* v_inst_4547_){
_start:
{
lean_object* v___x_4548_; 
v___x_4548_ = l_Lean_instToMessageDataSubarray___redArg(v_inst_4547_);
return v___x_4548_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOption___redArg___lam__0(lean_object* v_inst_4558_, lean_object* v_x_4559_){
_start:
{
if (!lean_is_scalar(v_x_4559_))
{
lean_object* v_val_4561_; lean_object* v___x_4562_; lean_object* v___x_4563_; lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; 
v_val_4561_ = lean_ctor_get(v_x_4559_, 0);
lean_inc(v_val_4561_);
lean_dec_ref_known(v_x_4559_, 1);
v___x_4562_ = ((lean_object*)(l_Lean_instToMessageDataOption___redArg___lam__0___closed__2));
v___x_4563_ = lean_apply_1(v_inst_4558_, v_val_4561_);
v___x_4564_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4564_, 0, v___x_4562_);
lean_ctor_set(v___x_4564_, 1, v___x_4563_);
v___x_4565_ = ((lean_object*)(l_Lean_instToMessageDataOption___redArg___lam__0___closed__4));
v___x_4566_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4566_, 0, v___x_4564_);
lean_ctor_set(v___x_4566_, 1, v___x_4565_);
return v___x_4566_;
}
else
{
lean_object* v___x_4560_; 
lean_dec_ref(v_inst_4558_);
v___x_4560_ = ((lean_object*)(l_Lean_MessageData_instCoeOptionExpr___lam__0___closed__2));
return v___x_4560_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOption___redArg(lean_object* v_inst_4567_){
_start:
{
lean_object* v___f_4568_; 
v___f_4568_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataOption___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4568_, 0, v_inst_4567_);
return v___f_4568_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOption(lean_object* v_00_u03b1_4569_, lean_object* v_inst_4570_){
_start:
{
lean_object* v___f_4571_; 
v___f_4571_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataOption___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4571_, 0, v_inst_4570_);
return v___f_4571_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataProd___redArg___lam__0(lean_object* v_inst_4572_, lean_object* v_inst_4573_, lean_object* v_x_4574_){
_start:
{
lean_object* v_fst_4575_; lean_object* v_snd_4576_; lean_object* v___x_4578_; uint8_t v_isShared_4579_; uint8_t v_isSharedCheck_4590_; 
v_fst_4575_ = lean_ctor_get(v_x_4574_, 0);
v_snd_4576_ = lean_ctor_get(v_x_4574_, 1);
v_isSharedCheck_4590_ = !lean_is_exclusive(v_x_4574_);
if (v_isSharedCheck_4590_ == 0)
{
v___x_4578_ = v_x_4574_;
v_isShared_4579_ = v_isSharedCheck_4590_;
goto v_resetjp_4577_;
}
else
{
lean_inc(v_snd_4576_);
lean_inc(v_fst_4575_);
lean_dec(v_x_4574_);
v___x_4578_ = lean_box(0);
v_isShared_4579_ = v_isSharedCheck_4590_;
goto v_resetjp_4577_;
}
v_resetjp_4577_:
{
lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4583_; 
v___x_4580_ = lean_apply_1(v_inst_4572_, v_fst_4575_);
v___x_4581_ = ((lean_object*)(l_Lean_MessageData_ofList___closed__5));
if (v_isShared_4579_ == 0)
{
lean_ctor_set_tag(v___x_4578_, 8);
lean_ctor_set(v___x_4578_, 1, v___x_4581_);
lean_ctor_set(v___x_4578_, 0, v___x_4580_);
v___x_4583_ = v___x_4578_;
goto v_reusejp_4582_;
}
else
{
lean_object* v_reuseFailAlloc_4589_; 
v_reuseFailAlloc_4589_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4589_, 0, v___x_4580_);
lean_ctor_set(v_reuseFailAlloc_4589_, 1, v___x_4581_);
v___x_4583_ = v_reuseFailAlloc_4589_;
goto v_reusejp_4582_;
}
v_reusejp_4582_:
{
lean_object* v___x_4584_; lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; 
v___x_4584_ = ((lean_object*)(l_Lean_MessageData_ofList___closed__6));
v___x_4585_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4585_, 0, v___x_4583_);
lean_ctor_set(v___x_4585_, 1, v___x_4584_);
v___x_4586_ = lean_apply_1(v_inst_4573_, v_snd_4576_);
v___x_4587_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4587_, 0, v___x_4585_);
lean_ctor_set(v___x_4587_, 1, v___x_4586_);
v___x_4588_ = l_Lean_MessageData_paren(v___x_4587_);
return v___x_4588_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataProd___redArg(lean_object* v_inst_4591_, lean_object* v_inst_4592_){
_start:
{
lean_object* v___f_4593_; 
v___f_4593_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataProd___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4593_, 0, v_inst_4591_);
lean_closure_set(v___f_4593_, 1, v_inst_4592_);
return v___f_4593_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataProd(lean_object* v_00_u03b1_4594_, lean_object* v_00_u03b2_4595_, lean_object* v_inst_4596_, lean_object* v_inst_4597_){
_start:
{
lean_object* v___f_4598_; 
v___f_4598_ = lean_alloc_closure((void*)(l_Lean_instToMessageDataProd___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4598_, 0, v_inst_4596_);
lean_closure_set(v___f_4598_, 1, v_inst_4597_);
return v___f_4598_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToMessageDataOptionExpr___lam__0(lean_object* v_x_4604_){
_start:
{
if (!lean_is_scalar(v_x_4604_))
{
lean_object* v_val_4606_; lean_object* v___x_4607_; 
v_val_4606_ = lean_ctor_get(v_x_4604_, 0);
lean_inc(v_val_4606_);
lean_dec_ref_known(v_x_4604_, 1);
v___x_4607_ = l_Lean_MessageData_ofExpr(v_val_4606_);
return v___x_4607_;
}
else
{
lean_object* v___x_4605_; 
v___x_4605_ = ((lean_object*)(l_Lean_instToMessageDataOptionExpr___lam__0___closed__2));
return v___x_4605_;
}
}
}
static lean_object* _init_l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__0(void){
_start:
{
lean_object* v___x_4641_; lean_object* v___x_4642_; 
v___x_4641_ = ((lean_object*)(l_Lean_instImpl___closed__1_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_));
v___x_4642_ = l_String_toRawSubstring_x27(v___x_4641_);
return v___x_4642_;
}
}
static lean_object* _init_l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__7(void){
_start:
{
lean_object* v___x_4657_; lean_object* v___x_4658_; 
v___x_4657_ = ((lean_object*)(l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__6));
v___x_4658_ = l_String_toRawSubstring_x27(v___x_4657_);
return v___x_4658_;
}
}
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1(lean_object* v_x_4672_, lean_object* v_a_4673_, lean_object* v_a_4674_){
_start:
{
lean_object* v___x_4675_; uint8_t v___x_4676_; 
v___x_4675_ = ((lean_object*)(l_Lean_termM_x21___00__closed__1));
lean_inc(v_x_4672_);
v___x_4676_ = l_Lean_Syntax_isOfKind(v_x_4672_, v___x_4675_);
if (v___x_4676_ == 0)
{
lean_object* v___x_4677_; lean_object* v___x_4678_; 
lean_dec(v_x_4672_);
v___x_4677_ = lean_box(1);
v___x_4678_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4678_, 0, v___x_4677_);
lean_ctor_set(v___x_4678_, 1, v_a_4674_);
return v___x_4678_;
}
else
{
lean_object* v_quotContext_4679_; lean_object* v_currMacroScope_4680_; lean_object* v_ref_4681_; lean_object* v___x_4682_; lean_object* v_interpStr_4683_; uint8_t v___x_4684_; lean_object* v___x_4685_; lean_object* v___x_4686_; lean_object* v___x_4687_; lean_object* v___x_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; lean_object* v___x_4691_; lean_object* v___x_4692_; lean_object* v___x_4693_; lean_object* v___x_4694_; lean_object* v___x_4695_; lean_object* v___x_4696_; 
v_quotContext_4679_ = lean_ctor_get(v_a_4673_, 1);
v_currMacroScope_4680_ = lean_ctor_get(v_a_4673_, 2);
v_ref_4681_ = lean_ctor_get(v_a_4673_, 5);
v___x_4682_ = lean_unsigned_to_nat(1u);
v_interpStr_4683_ = l_Lean_Syntax_getArg(v_x_4672_, v___x_4682_);
lean_dec(v_x_4672_);
v___x_4684_ = 0;
v___x_4685_ = l_Lean_SourceInfo_fromRef(v_ref_4681_, v___x_4684_);
v___x_4686_ = lean_obj_once(&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__0, &l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__0_once, _init_l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__0);
v___x_4687_ = ((lean_object*)(l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__1));
lean_inc_n(v_currMacroScope_4680_, 2);
lean_inc_n(v_quotContext_4679_, 2);
v___x_4688_ = l_Lean_addMacroScope(v_quotContext_4679_, v___x_4687_, v_currMacroScope_4680_);
v___x_4689_ = ((lean_object*)(l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__5));
lean_inc(v___x_4685_);
v___x_4690_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4690_, 0, v___x_4685_);
lean_ctor_set(v___x_4690_, 1, v___x_4686_);
lean_ctor_set(v___x_4690_, 2, v___x_4688_);
lean_ctor_set(v___x_4690_, 3, v___x_4689_);
v___x_4691_ = lean_obj_once(&l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__7, &l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__7_once, _init_l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__7);
v___x_4692_ = ((lean_object*)(l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__8));
v___x_4693_ = l_Lean_addMacroScope(v_quotContext_4679_, v___x_4692_, v_currMacroScope_4680_);
v___x_4694_ = ((lean_object*)(l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___closed__12));
v___x_4695_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_4695_, 0, v___x_4685_);
lean_ctor_set(v___x_4695_, 1, v___x_4691_);
lean_ctor_set(v___x_4695_, 2, v___x_4693_);
lean_ctor_set(v___x_4695_, 3, v___x_4694_);
lean_inc_ref(v___x_4695_);
v___x_4696_ = l_Lean_TSyntax_expandInterpolatedStr(v_interpStr_4683_, v___x_4690_, v___x_4695_, v___x_4695_, v_a_4673_, v_a_4674_);
lean_dec(v_interpStr_4683_);
if (lean_ptr_tag(v___x_4696_) == 0)
{
lean_object* v_a_4697_; lean_object* v_a_4698_; lean_object* v___x_4700_; uint8_t v_isShared_4701_; uint8_t v_isSharedCheck_4705_; 
v_a_4697_ = lean_ctor_get(v___x_4696_, 0);
v_a_4698_ = lean_ctor_get(v___x_4696_, 1);
v_isSharedCheck_4705_ = !lean_is_exclusive(v___x_4696_);
if (v_isSharedCheck_4705_ == 0)
{
v___x_4700_ = v___x_4696_;
v_isShared_4701_ = v_isSharedCheck_4705_;
goto v_resetjp_4699_;
}
else
{
lean_inc(v_a_4698_);
lean_inc(v_a_4697_);
lean_dec(v___x_4696_);
v___x_4700_ = lean_box(0);
v_isShared_4701_ = v_isSharedCheck_4705_;
goto v_resetjp_4699_;
}
v_resetjp_4699_:
{
lean_object* v___x_4703_; 
if (v_isShared_4701_ == 0)
{
v___x_4703_ = v___x_4700_;
goto v_reusejp_4702_;
}
else
{
lean_object* v_reuseFailAlloc_4704_; 
v_reuseFailAlloc_4704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4704_, 0, v_a_4697_);
lean_ctor_set(v_reuseFailAlloc_4704_, 1, v_a_4698_);
v___x_4703_ = v_reuseFailAlloc_4704_;
goto v_reusejp_4702_;
}
v_reusejp_4702_:
{
return v___x_4703_;
}
}
}
else
{
lean_object* v_a_4706_; lean_object* v_a_4707_; lean_object* v___x_4709_; uint8_t v_isShared_4710_; uint8_t v_isSharedCheck_4714_; 
v_a_4706_ = lean_ctor_get(v___x_4696_, 0);
v_a_4707_ = lean_ctor_get(v___x_4696_, 1);
v_isSharedCheck_4714_ = !lean_is_exclusive(v___x_4696_);
if (v_isSharedCheck_4714_ == 0)
{
v___x_4709_ = v___x_4696_;
v_isShared_4710_ = v_isSharedCheck_4714_;
goto v_resetjp_4708_;
}
else
{
lean_inc(v_a_4707_);
lean_inc(v_a_4706_);
lean_dec(v___x_4696_);
v___x_4709_ = lean_box(0);
v_isShared_4710_ = v_isSharedCheck_4714_;
goto v_resetjp_4708_;
}
v_resetjp_4708_:
{
lean_object* v___x_4712_; 
if (v_isShared_4710_ == 0)
{
v___x_4712_ = v___x_4709_;
goto v_reusejp_4711_;
}
else
{
lean_object* v_reuseFailAlloc_4713_; 
v_reuseFailAlloc_4713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4713_, 0, v_a_4706_);
lean_ctor_set(v_reuseFailAlloc_4713_, 1, v_a_4707_);
v___x_4712_ = v_reuseFailAlloc_4713_;
goto v_reusejp_4711_;
}
v_reusejp_4711_:
{
return v___x_4712_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1___boxed(lean_object* v_x_4715_, lean_object* v_a_4716_, lean_object* v_a_4717_){
_start:
{
lean_object* v_res_4718_; 
v_res_4718_ = l_Lean___aux__Lean__Message______macroRules__Lean__termM_x21____1(v_x_4715_, v_a_4716_, v_a_4717_);
lean_dec_ref(v_a_4716_);
return v_res_4718_;
}
}
static lean_object* _init_l_Lean_toMessageList___closed__1(void){
_start:
{
lean_object* v___x_4720_; lean_object* v___x_4721_; 
v___x_4720_ = ((lean_object*)(l_Lean_toMessageList___closed__0));
v___x_4721_ = l_Lean_stringToMessageData(v___x_4720_);
return v___x_4721_;
}
}
LEAN_EXPORT lean_object* l_Lean_toMessageList(lean_object* v_msgs_4722_){
_start:
{
lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; 
v___x_4723_ = lean_array_to_list(v_msgs_4722_);
v___x_4724_ = lean_obj_once(&l_Lean_toMessageList___closed__1, &l_Lean_toMessageList___closed__1_once, _init_l_Lean_toMessageList___closed__1);
v___x_4725_ = l_Lean_MessageData_joinSep(v___x_4723_, v___x_4724_);
v___x_4726_ = l_Lean_indentD(v___x_4725_);
return v___x_4726_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(lean_object* v_env_4727_, lean_object* v_lctx_4728_, lean_object* v_opts_4729_, lean_object* v_msg_4730_){
_start:
{
lean_object* v___x_4731_; lean_object* v___x_4732_; lean_object* v___x_4733_; lean_object* v___x_4734_; 
v___x_4731_ = l_Lean_Environment_ofKernelEnv(v_env_4727_);
v___x_4732_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__2);
v___x_4733_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4733_, 0, v___x_4731_);
lean_ctor_set(v___x_4733_, 1, v___x_4732_);
lean_ctor_set(v___x_4733_, 2, v_lctx_4728_);
lean_ctor_set(v___x_4733_, 3, v_opts_4729_);
v___x_4734_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_4734_, 0, v___x_4733_);
lean_ctor_set(v___x_4734_, 1, v_msg_4730_);
return v___x_4734_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4736_; lean_object* v___x_4737_; 
v___x_4736_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___lam__0___closed__0));
v___x_4737_ = l_Lean_stringToMessageData(v___x_4736_);
return v___x_4737_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4739_; lean_object* v___x_4740_; 
v___x_4739_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___lam__0___closed__2));
v___x_4740_ = l_Lean_stringToMessageData(v___x_4739_);
return v___x_4740_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___lam__0___closed__5(void){
_start:
{
lean_object* v___x_4742_; lean_object* v___x_4743_; 
v___x_4742_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___lam__0___closed__4));
v___x_4743_ = l_Lean_stringToMessageData(v___x_4742_);
return v___x_4743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Kernel_Exception_toMessageData___lam__0(lean_object* v_givenType_4744_, lean_object* v_n_4745_, lean_object* v_expectedType_4746_){
_start:
{
lean_object* v___x_4747_; lean_object* v___x_4748_; lean_object* v___x_4749_; lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4755_; lean_object* v___x_4756_; lean_object* v___x_4757_; 
v___x_4747_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___lam__0___closed__1, &l_Lean_Kernel_Exception_toMessageData___lam__0___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___lam__0___closed__1);
v___x_4748_ = l_Lean_MessageData_ofName(v_n_4745_);
v___x_4749_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4749_, 0, v___x_4747_);
lean_ctor_set(v___x_4749_, 1, v___x_4748_);
v___x_4750_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___lam__0___closed__3, &l_Lean_Kernel_Exception_toMessageData___lam__0___closed__3_once, _init_l_Lean_Kernel_Exception_toMessageData___lam__0___closed__3);
v___x_4751_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4751_, 0, v___x_4749_);
lean_ctor_set(v___x_4751_, 1, v___x_4750_);
v___x_4752_ = l_Lean_indentExpr(v_givenType_4744_);
v___x_4753_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4753_, 0, v___x_4751_);
lean_ctor_set(v___x_4753_, 1, v___x_4752_);
v___x_4754_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___lam__0___closed__5, &l_Lean_Kernel_Exception_toMessageData___lam__0___closed__5_once, _init_l_Lean_Kernel_Exception_toMessageData___lam__0___closed__5);
v___x_4755_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4755_, 0, v___x_4753_);
lean_ctor_set(v___x_4755_, 1, v___x_4754_);
v___x_4756_ = l_Lean_indentExpr(v_expectedType_4746_);
v___x_4757_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4757_, 0, v___x_4755_);
lean_ctor_set(v___x_4757_, 1, v___x_4756_);
return v___x_4757_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__0(void){
_start:
{
lean_object* v___x_4758_; lean_object* v___x_4759_; 
v___x_4758_ = lean_obj_once(&l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0, &l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0_once, _init_l___private_Lean_Message_0__Lean_MessageData_hasSyntheticSorry_visit___closed__0);
v___x_4759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4759_, 0, v___x_4758_);
return v___x_4759_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__1(void){
_start:
{
lean_object* v___x_4760_; lean_object* v___x_4761_; lean_object* v___x_4762_; lean_object* v___x_4763_; 
v___x_4760_ = lean_box(1);
v___x_4761_ = lean_obj_once(&l_Lean_addMessageContextPartial___redArg___lam__0___closed__1, &l_Lean_addMessageContextPartial___redArg___lam__0___closed__1_once, _init_l_Lean_addMessageContextPartial___redArg___lam__0___closed__1);
v___x_4762_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__0, &l_Lean_Kernel_Exception_toMessageData___closed__0_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__0);
v___x_4763_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4763_, 0, v___x_4762_);
lean_ctor_set(v___x_4763_, 1, v___x_4761_);
lean_ctor_set(v___x_4763_, 2, v___x_4760_);
return v___x_4763_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__3(void){
_start:
{
lean_object* v___x_4765_; lean_object* v___x_4766_; 
v___x_4765_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__2));
v___x_4766_ = l_Lean_stringToMessageData(v___x_4765_);
return v___x_4766_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__5(void){
_start:
{
lean_object* v___x_4768_; lean_object* v___x_4769_; 
v___x_4768_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__4));
v___x_4769_ = l_Lean_stringToMessageData(v___x_4768_);
return v___x_4769_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__7(void){
_start:
{
lean_object* v___x_4771_; lean_object* v___x_4772_; 
v___x_4771_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__6));
v___x_4772_ = l_Lean_stringToMessageData(v___x_4771_);
return v___x_4772_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__12(void){
_start:
{
lean_object* v___x_4779_; lean_object* v___x_4780_; 
v___x_4779_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__11));
v___x_4780_ = l_Lean_stringToMessageData(v___x_4779_);
return v___x_4780_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__14(void){
_start:
{
lean_object* v___x_4782_; lean_object* v___x_4783_; 
v___x_4782_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__13));
v___x_4783_ = l_Lean_stringToMessageData(v___x_4782_);
return v___x_4783_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__16(void){
_start:
{
lean_object* v___x_4785_; lean_object* v___x_4786_; 
v___x_4785_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__15));
v___x_4786_ = l_Lean_stringToMessageData(v___x_4785_);
return v___x_4786_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__18(void){
_start:
{
lean_object* v___x_4788_; lean_object* v___x_4789_; 
v___x_4788_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__17));
v___x_4789_ = l_Lean_stringToMessageData(v___x_4788_);
return v___x_4789_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__20(void){
_start:
{
lean_object* v___x_4791_; lean_object* v___x_4792_; 
v___x_4791_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__19));
v___x_4792_ = l_Lean_stringToMessageData(v___x_4791_);
return v___x_4792_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__22(void){
_start:
{
lean_object* v___x_4794_; lean_object* v___x_4795_; 
v___x_4794_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__21));
v___x_4795_ = l_Lean_stringToMessageData(v___x_4794_);
return v___x_4795_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__24(void){
_start:
{
lean_object* v___x_4797_; lean_object* v___x_4798_; 
v___x_4797_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__23));
v___x_4798_ = l_Lean_stringToMessageData(v___x_4797_);
return v___x_4798_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__26(void){
_start:
{
lean_object* v___x_4800_; lean_object* v___x_4801_; 
v___x_4800_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__25));
v___x_4801_ = l_Lean_stringToMessageData(v___x_4800_);
return v___x_4801_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__28(void){
_start:
{
lean_object* v___x_4803_; lean_object* v___x_4804_; 
v___x_4803_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__27));
v___x_4804_ = l_Lean_stringToMessageData(v___x_4803_);
return v___x_4804_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__30(void){
_start:
{
lean_object* v___x_4806_; lean_object* v___x_4807_; 
v___x_4806_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__29));
v___x_4807_ = l_Lean_stringToMessageData(v___x_4806_);
return v___x_4807_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__32(void){
_start:
{
lean_object* v___x_4809_; lean_object* v___x_4810_; 
v___x_4809_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__31));
v___x_4810_ = l_Lean_stringToMessageData(v___x_4809_);
return v___x_4810_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__34(void){
_start:
{
lean_object* v___x_4812_; lean_object* v___x_4813_; 
v___x_4812_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__33));
v___x_4813_ = l_Lean_stringToMessageData(v___x_4812_);
return v___x_4813_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__36(void){
_start:
{
lean_object* v___x_4815_; lean_object* v___x_4816_; 
v___x_4815_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__35));
v___x_4816_ = l_Lean_stringToMessageData(v___x_4815_);
return v___x_4816_;
}
}
static lean_object* _init_l_Lean_Kernel_Exception_toMessageData___closed__38(void){
_start:
{
lean_object* v___x_4818_; lean_object* v___x_4819_; 
v___x_4818_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__37));
v___x_4819_ = l_Lean_stringToMessageData(v___x_4818_);
return v___x_4819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Kernel_Exception_toMessageData(lean_object* v_e_4840_, lean_object* v_opts_4841_){
_start:
{
switch(lean_obj_tag(v_e_4840_))
{
case 0:
{
lean_object* v_env_4842_; lean_object* v_name_4843_; lean_object* v___x_4845_; uint8_t v_isShared_4846_; uint8_t v_isSharedCheck_4856_; 
v_env_4842_ = lean_ctor_get(v_e_4840_, 0);
v_name_4843_ = lean_ctor_get(v_e_4840_, 1);
v_isSharedCheck_4856_ = !lean_is_exclusive(v_e_4840_);
if (v_isSharedCheck_4856_ == 0)
{
v___x_4845_ = v_e_4840_;
v_isShared_4846_ = v_isSharedCheck_4856_;
goto v_resetjp_4844_;
}
else
{
lean_inc(v_name_4843_);
lean_inc(v_env_4842_);
lean_dec(v_e_4840_);
v___x_4845_ = lean_box(0);
v_isShared_4846_ = v_isSharedCheck_4856_;
goto v_resetjp_4844_;
}
v_resetjp_4844_:
{
lean_object* v___x_4847_; lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4851_; 
v___x_4847_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__1, &l_Lean_Kernel_Exception_toMessageData___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__1);
v___x_4848_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__3, &l_Lean_Kernel_Exception_toMessageData___closed__3_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__3);
v___x_4849_ = l_Lean_MessageData_ofName(v_name_4843_);
if (v_isShared_4846_ == 0)
{
lean_ctor_set_tag(v___x_4845_, 8);
lean_ctor_set(v___x_4845_, 1, v___x_4849_);
lean_ctor_set(v___x_4845_, 0, v___x_4848_);
v___x_4851_ = v___x_4845_;
goto v_reusejp_4850_;
}
else
{
lean_object* v_reuseFailAlloc_4855_; 
v_reuseFailAlloc_4855_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4855_, 0, v___x_4848_);
lean_ctor_set(v_reuseFailAlloc_4855_, 1, v___x_4849_);
v___x_4851_ = v_reuseFailAlloc_4855_;
goto v_reusejp_4850_;
}
v_reusejp_4850_:
{
lean_object* v___x_4852_; lean_object* v___x_4853_; lean_object* v___x_4854_; 
v___x_4852_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__5, &l_Lean_Kernel_Exception_toMessageData___closed__5_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__5);
v___x_4853_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4853_, 0, v___x_4851_);
lean_ctor_set(v___x_4853_, 1, v___x_4852_);
v___x_4854_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4842_, v___x_4847_, v_opts_4841_, v___x_4853_);
return v___x_4854_;
}
}
}
case 1:
{
lean_object* v_env_4857_; lean_object* v_name_4858_; lean_object* v___x_4860_; uint8_t v_isShared_4861_; uint8_t v_isSharedCheck_4872_; 
v_env_4857_ = lean_ctor_get(v_e_4840_, 0);
v_name_4858_ = lean_ctor_get(v_e_4840_, 1);
v_isSharedCheck_4872_ = !lean_is_exclusive(v_e_4840_);
if (v_isSharedCheck_4872_ == 0)
{
v___x_4860_ = v_e_4840_;
v_isShared_4861_ = v_isSharedCheck_4872_;
goto v_resetjp_4859_;
}
else
{
lean_inc(v_name_4858_);
lean_inc(v_env_4857_);
lean_dec(v_e_4840_);
v___x_4860_ = lean_box(0);
v_isShared_4861_ = v_isSharedCheck_4872_;
goto v_resetjp_4859_;
}
v_resetjp_4859_:
{
lean_object* v___x_4862_; lean_object* v___x_4863_; uint8_t v___x_4864_; lean_object* v___x_4865_; lean_object* v___x_4867_; 
v___x_4862_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__1, &l_Lean_Kernel_Exception_toMessageData___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__1);
v___x_4863_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__7, &l_Lean_Kernel_Exception_toMessageData___closed__7_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__7);
v___x_4864_ = 1;
v___x_4865_ = l_Lean_MessageData_ofConstName(v_name_4858_, v___x_4864_);
if (v_isShared_4861_ == 0)
{
lean_ctor_set_tag(v___x_4860_, 8);
lean_ctor_set(v___x_4860_, 1, v___x_4865_);
lean_ctor_set(v___x_4860_, 0, v___x_4863_);
v___x_4867_ = v___x_4860_;
goto v_reusejp_4866_;
}
else
{
lean_object* v_reuseFailAlloc_4871_; 
v_reuseFailAlloc_4871_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4871_, 0, v___x_4863_);
lean_ctor_set(v_reuseFailAlloc_4871_, 1, v___x_4865_);
v___x_4867_ = v_reuseFailAlloc_4871_;
goto v_reusejp_4866_;
}
v_reusejp_4866_:
{
lean_object* v___x_4868_; lean_object* v___x_4869_; lean_object* v___x_4870_; 
v___x_4868_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__5, &l_Lean_Kernel_Exception_toMessageData___closed__5_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__5);
v___x_4869_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4869_, 0, v___x_4867_);
lean_ctor_set(v___x_4869_, 1, v___x_4868_);
v___x_4870_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4857_, v___x_4862_, v_opts_4841_, v___x_4869_);
return v___x_4870_;
}
}
}
case 2:
{
lean_object* v_env_4873_; lean_object* v_decl_4874_; lean_object* v_givenType_4875_; lean_object* v___x_4876_; 
v_env_4873_ = lean_ctor_get(v_e_4840_, 0);
lean_inc_ref(v_env_4873_);
v_decl_4874_ = lean_ctor_get(v_e_4840_, 1);
lean_inc(v_decl_4874_);
v_givenType_4875_ = lean_ctor_get(v_e_4840_, 2);
lean_inc_ref(v_givenType_4875_);
lean_dec_ref_known(v_e_4840_, 3);
v___x_4876_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__1, &l_Lean_Kernel_Exception_toMessageData___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__1);
switch(lean_obj_tag(v_decl_4874_))
{
case 1:
{
lean_object* v_val_4877_; lean_object* v_toConstantVal_4878_; lean_object* v_name_4879_; lean_object* v_type_4880_; lean_object* v___x_4881_; lean_object* v___x_4882_; 
v_val_4877_ = lean_ctor_get(v_decl_4874_, 0);
lean_inc_ref(v_val_4877_);
lean_dec_ref_known(v_decl_4874_, 1);
v_toConstantVal_4878_ = lean_ctor_get(v_val_4877_, 0);
lean_inc_ref(v_toConstantVal_4878_);
lean_dec_ref(v_val_4877_);
v_name_4879_ = lean_ctor_get(v_toConstantVal_4878_, 0);
lean_inc(v_name_4879_);
v_type_4880_ = lean_ctor_get(v_toConstantVal_4878_, 2);
lean_inc_ref(v_type_4880_);
lean_dec_ref(v_toConstantVal_4878_);
v___x_4881_ = l_Lean_Kernel_Exception_toMessageData___lam__0(v_givenType_4875_, v_name_4879_, v_type_4880_);
v___x_4882_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4873_, v___x_4876_, v_opts_4841_, v___x_4881_);
return v___x_4882_;
}
case 2:
{
lean_object* v_val_4883_; lean_object* v_toConstantVal_4884_; lean_object* v_name_4885_; lean_object* v_type_4886_; lean_object* v___x_4887_; lean_object* v___x_4888_; 
v_val_4883_ = lean_ctor_get(v_decl_4874_, 0);
lean_inc_ref(v_val_4883_);
lean_dec_ref_known(v_decl_4874_, 1);
v_toConstantVal_4884_ = lean_ctor_get(v_val_4883_, 0);
lean_inc_ref(v_toConstantVal_4884_);
lean_dec_ref(v_val_4883_);
v_name_4885_ = lean_ctor_get(v_toConstantVal_4884_, 0);
lean_inc(v_name_4885_);
v_type_4886_ = lean_ctor_get(v_toConstantVal_4884_, 2);
lean_inc_ref(v_type_4886_);
lean_dec_ref(v_toConstantVal_4884_);
v___x_4887_ = l_Lean_Kernel_Exception_toMessageData___lam__0(v_givenType_4875_, v_name_4885_, v_type_4886_);
v___x_4888_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4873_, v___x_4876_, v_opts_4841_, v___x_4887_);
return v___x_4888_;
}
default: 
{
lean_object* v___x_4889_; lean_object* v___x_4890_; 
lean_dec_ref(v_givenType_4875_);
lean_dec(v_decl_4874_);
v___x_4889_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__10));
v___x_4890_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4873_, v___x_4876_, v_opts_4841_, v___x_4889_);
return v___x_4890_;
}
}
}
case 3:
{
lean_object* v_env_4891_; lean_object* v_name_4892_; lean_object* v___x_4893_; lean_object* v___x_4894_; uint8_t v___x_4895_; lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; lean_object* v___x_4899_; lean_object* v___x_4900_; 
v_env_4891_ = lean_ctor_get(v_e_4840_, 0);
lean_inc_ref(v_env_4891_);
v_name_4892_ = lean_ctor_get(v_e_4840_, 1);
lean_inc(v_name_4892_);
lean_dec_ref_known(v_e_4840_, 3);
v___x_4893_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__1, &l_Lean_Kernel_Exception_toMessageData___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__1);
v___x_4894_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__12, &l_Lean_Kernel_Exception_toMessageData___closed__12_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__12);
v___x_4895_ = 1;
v___x_4896_ = l_Lean_MessageData_ofConstName(v_name_4892_, v___x_4895_);
v___x_4897_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4897_, 0, v___x_4894_);
lean_ctor_set(v___x_4897_, 1, v___x_4896_);
v___x_4898_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__5, &l_Lean_Kernel_Exception_toMessageData___closed__5_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__5);
v___x_4899_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4899_, 0, v___x_4897_);
lean_ctor_set(v___x_4899_, 1, v___x_4898_);
v___x_4900_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4891_, v___x_4893_, v_opts_4841_, v___x_4899_);
return v___x_4900_;
}
case 4:
{
lean_object* v_env_4901_; lean_object* v_name_4902_; lean_object* v_expr_4903_; lean_object* v___x_4904_; lean_object* v___x_4905_; uint8_t v___x_4906_; lean_object* v___x_4907_; lean_object* v___x_4908_; lean_object* v___x_4909_; lean_object* v___x_4910_; lean_object* v___x_4911_; lean_object* v___x_4912_; lean_object* v___x_4913_; 
v_env_4901_ = lean_ctor_get(v_e_4840_, 0);
lean_inc_ref(v_env_4901_);
v_name_4902_ = lean_ctor_get(v_e_4840_, 1);
lean_inc(v_name_4902_);
v_expr_4903_ = lean_ctor_get(v_e_4840_, 2);
lean_inc_ref(v_expr_4903_);
lean_dec_ref_known(v_e_4840_, 3);
v___x_4904_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__1, &l_Lean_Kernel_Exception_toMessageData___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__1);
v___x_4905_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__14, &l_Lean_Kernel_Exception_toMessageData___closed__14_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__14);
v___x_4906_ = 1;
v___x_4907_ = l_Lean_MessageData_ofConstName(v_name_4902_, v___x_4906_);
v___x_4908_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4908_, 0, v___x_4905_);
lean_ctor_set(v___x_4908_, 1, v___x_4907_);
v___x_4909_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__16, &l_Lean_Kernel_Exception_toMessageData___closed__16_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__16);
v___x_4910_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4910_, 0, v___x_4908_);
lean_ctor_set(v___x_4910_, 1, v___x_4909_);
v___x_4911_ = l_Lean_indentExpr(v_expr_4903_);
v___x_4912_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4912_, 0, v___x_4910_);
lean_ctor_set(v___x_4912_, 1, v___x_4911_);
v___x_4913_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4901_, v___x_4904_, v_opts_4841_, v___x_4912_);
return v___x_4913_;
}
case 5:
{
lean_object* v_env_4914_; lean_object* v_lctx_4915_; lean_object* v_expr_4916_; lean_object* v___x_4917_; lean_object* v___x_4918_; lean_object* v___x_4919_; lean_object* v___x_4920_; 
v_env_4914_ = lean_ctor_get(v_e_4840_, 0);
lean_inc_ref(v_env_4914_);
v_lctx_4915_ = lean_ctor_get(v_e_4840_, 1);
lean_inc_ref(v_lctx_4915_);
v_expr_4916_ = lean_ctor_get(v_e_4840_, 2);
lean_inc_ref(v_expr_4916_);
lean_dec_ref_known(v_e_4840_, 3);
v___x_4917_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__18, &l_Lean_Kernel_Exception_toMessageData___closed__18_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__18);
v___x_4918_ = l_Lean_indentExpr(v_expr_4916_);
v___x_4919_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4919_, 0, v___x_4917_);
lean_ctor_set(v___x_4919_, 1, v___x_4918_);
v___x_4920_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4914_, v_lctx_4915_, v_opts_4841_, v___x_4919_);
return v___x_4920_;
}
case 6:
{
lean_object* v_env_4921_; lean_object* v_lctx_4922_; lean_object* v_expr_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; 
v_env_4921_ = lean_ctor_get(v_e_4840_, 0);
lean_inc_ref(v_env_4921_);
v_lctx_4922_ = lean_ctor_get(v_e_4840_, 1);
lean_inc_ref(v_lctx_4922_);
v_expr_4923_ = lean_ctor_get(v_e_4840_, 2);
lean_inc_ref(v_expr_4923_);
lean_dec_ref_known(v_e_4840_, 3);
v___x_4924_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__20, &l_Lean_Kernel_Exception_toMessageData___closed__20_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__20);
v___x_4925_ = l_Lean_indentExpr(v_expr_4923_);
v___x_4926_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4926_, 0, v___x_4924_);
lean_ctor_set(v___x_4926_, 1, v___x_4925_);
v___x_4927_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4921_, v_lctx_4922_, v_opts_4841_, v___x_4926_);
return v___x_4927_;
}
case 7:
{
lean_object* v_env_4928_; lean_object* v_lctx_4929_; lean_object* v_name_4930_; lean_object* v___x_4931_; lean_object* v___x_4932_; lean_object* v___x_4933_; lean_object* v___x_4934_; lean_object* v___x_4935_; lean_object* v___x_4936_; 
v_env_4928_ = lean_ctor_get(v_e_4840_, 0);
lean_inc_ref(v_env_4928_);
v_lctx_4929_ = lean_ctor_get(v_e_4840_, 1);
lean_inc_ref(v_lctx_4929_);
v_name_4930_ = lean_ctor_get(v_e_4840_, 2);
lean_inc(v_name_4930_);
lean_dec_ref_known(v_e_4840_, 5);
v___x_4931_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__22, &l_Lean_Kernel_Exception_toMessageData___closed__22_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__22);
v___x_4932_ = l_Lean_MessageData_ofName(v_name_4930_);
v___x_4933_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4933_, 0, v___x_4931_);
lean_ctor_set(v___x_4933_, 1, v___x_4932_);
v___x_4934_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__5, &l_Lean_Kernel_Exception_toMessageData___closed__5_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__5);
v___x_4935_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4935_, 0, v___x_4933_);
lean_ctor_set(v___x_4935_, 1, v___x_4934_);
v___x_4936_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4928_, v_lctx_4929_, v_opts_4841_, v___x_4935_);
return v___x_4936_;
}
case 8:
{
lean_object* v_env_4937_; lean_object* v_lctx_4938_; lean_object* v_expr_4939_; lean_object* v___x_4940_; lean_object* v___x_4941_; lean_object* v___x_4942_; lean_object* v___x_4943_; 
v_env_4937_ = lean_ctor_get(v_e_4840_, 0);
lean_inc_ref(v_env_4937_);
v_lctx_4938_ = lean_ctor_get(v_e_4840_, 1);
lean_inc_ref(v_lctx_4938_);
v_expr_4939_ = lean_ctor_get(v_e_4840_, 2);
lean_inc_ref(v_expr_4939_);
lean_dec_ref_known(v_e_4840_, 4);
v___x_4940_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__24, &l_Lean_Kernel_Exception_toMessageData___closed__24_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__24);
v___x_4941_ = l_Lean_indentExpr(v_expr_4939_);
v___x_4942_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4942_, 0, v___x_4940_);
lean_ctor_set(v___x_4942_, 1, v___x_4941_);
v___x_4943_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4937_, v_lctx_4938_, v_opts_4841_, v___x_4942_);
return v___x_4943_;
}
case 9:
{
lean_object* v_env_4944_; lean_object* v_lctx_4945_; lean_object* v_app_4946_; lean_object* v_funType_4947_; lean_object* v_argType_4948_; lean_object* v___x_4949_; lean_object* v___x_4950_; lean_object* v___x_4951_; lean_object* v___x_4952_; lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v___x_4955_; lean_object* v___x_4956_; lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___x_4959_; lean_object* v___x_4960_; 
v_env_4944_ = lean_ctor_get(v_e_4840_, 0);
lean_inc_ref(v_env_4944_);
v_lctx_4945_ = lean_ctor_get(v_e_4840_, 1);
lean_inc_ref(v_lctx_4945_);
v_app_4946_ = lean_ctor_get(v_e_4840_, 2);
lean_inc_ref(v_app_4946_);
v_funType_4947_ = lean_ctor_get(v_e_4840_, 3);
lean_inc_ref(v_funType_4947_);
v_argType_4948_ = lean_ctor_get(v_e_4840_, 4);
lean_inc_ref(v_argType_4948_);
lean_dec_ref_known(v_e_4840_, 5);
v___x_4949_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__26, &l_Lean_Kernel_Exception_toMessageData___closed__26_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__26);
v___x_4950_ = l_Lean_indentExpr(v_app_4946_);
v___x_4951_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4951_, 0, v___x_4949_);
lean_ctor_set(v___x_4951_, 1, v___x_4950_);
v___x_4952_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__28, &l_Lean_Kernel_Exception_toMessageData___closed__28_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__28);
v___x_4953_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4953_, 0, v___x_4951_);
lean_ctor_set(v___x_4953_, 1, v___x_4952_);
v___x_4954_ = l_Lean_indentExpr(v_argType_4948_);
v___x_4955_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4955_, 0, v___x_4953_);
lean_ctor_set(v___x_4955_, 1, v___x_4954_);
v___x_4956_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__30, &l_Lean_Kernel_Exception_toMessageData___closed__30_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__30);
v___x_4957_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4957_, 0, v___x_4955_);
lean_ctor_set(v___x_4957_, 1, v___x_4956_);
v___x_4958_ = l_Lean_indentExpr(v_funType_4947_);
v___x_4959_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4959_, 0, v___x_4957_);
lean_ctor_set(v___x_4959_, 1, v___x_4958_);
v___x_4960_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4944_, v_lctx_4945_, v_opts_4841_, v___x_4959_);
return v___x_4960_;
}
case 10:
{
lean_object* v_env_4961_; lean_object* v_lctx_4962_; lean_object* v_proj_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; lean_object* v___x_4966_; lean_object* v___x_4967_; 
v_env_4961_ = lean_ctor_get(v_e_4840_, 0);
lean_inc_ref(v_env_4961_);
v_lctx_4962_ = lean_ctor_get(v_e_4840_, 1);
lean_inc_ref(v_lctx_4962_);
v_proj_4963_ = lean_ctor_get(v_e_4840_, 2);
lean_inc_ref(v_proj_4963_);
lean_dec_ref_known(v_e_4840_, 3);
v___x_4964_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__32, &l_Lean_Kernel_Exception_toMessageData___closed__32_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__32);
v___x_4965_ = l_Lean_indentExpr(v_proj_4963_);
v___x_4966_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4966_, 0, v___x_4964_);
lean_ctor_set(v___x_4966_, 1, v___x_4965_);
v___x_4967_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4961_, v_lctx_4962_, v_opts_4841_, v___x_4966_);
return v___x_4967_;
}
case 11:
{
lean_object* v_env_4968_; lean_object* v_name_4969_; lean_object* v_type_4970_; lean_object* v___x_4971_; lean_object* v___x_4972_; uint8_t v___x_4973_; lean_object* v___x_4974_; lean_object* v___x_4975_; lean_object* v___x_4976_; lean_object* v___x_4977_; lean_object* v___x_4978_; lean_object* v___x_4979_; lean_object* v___x_4980_; 
v_env_4968_ = lean_ctor_get(v_e_4840_, 0);
lean_inc_ref(v_env_4968_);
v_name_4969_ = lean_ctor_get(v_e_4840_, 1);
lean_inc(v_name_4969_);
v_type_4970_ = lean_ctor_get(v_e_4840_, 2);
lean_inc_ref(v_type_4970_);
lean_dec_ref_known(v_e_4840_, 3);
v___x_4971_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__1, &l_Lean_Kernel_Exception_toMessageData___closed__1_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__1);
v___x_4972_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__34, &l_Lean_Kernel_Exception_toMessageData___closed__34_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__34);
v___x_4973_ = 1;
v___x_4974_ = l_Lean_MessageData_ofConstName(v_name_4969_, v___x_4973_);
v___x_4975_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4975_, 0, v___x_4972_);
lean_ctor_set(v___x_4975_, 1, v___x_4974_);
v___x_4976_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__36, &l_Lean_Kernel_Exception_toMessageData___closed__36_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__36);
v___x_4977_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4977_, 0, v___x_4975_);
lean_ctor_set(v___x_4977_, 1, v___x_4976_);
v___x_4978_ = l_Lean_indentExpr(v_type_4970_);
v___x_4979_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4979_, 0, v___x_4977_);
lean_ctor_set(v___x_4979_, 1, v___x_4978_);
v___x_4980_ = l___private_Lean_Message_0__Lean_Kernel_Exception_mkCtx(v_env_4968_, v___x_4971_, v_opts_4841_, v___x_4979_);
return v___x_4980_;
}
case 12:
{
lean_object* v_msg_4981_; lean_object* v___x_4982_; lean_object* v___x_4983_; lean_object* v___x_4984_; 
lean_dec_ref(v_opts_4841_);
v_msg_4981_ = lean_ctor_get(v_e_4840_, 0);
lean_inc_ref(v_msg_4981_);
lean_dec_ref_known(v_e_4840_, 1);
v___x_4982_ = lean_obj_once(&l_Lean_Kernel_Exception_toMessageData___closed__38, &l_Lean_Kernel_Exception_toMessageData___closed__38_once, _init_l_Lean_Kernel_Exception_toMessageData___closed__38);
v___x_4983_ = l_Lean_stringToMessageData(v_msg_4981_);
v___x_4984_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4984_, 0, v___x_4982_);
lean_ctor_set(v___x_4984_, 1, v___x_4983_);
return v___x_4984_;
}
case 13:
{
lean_object* v___x_4985_; 
lean_dec_ref(v_opts_4841_);
v___x_4985_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__41));
return v___x_4985_;
}
case 14:
{
lean_object* v___x_4986_; 
lean_dec_ref(v_opts_4841_);
v___x_4986_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__44));
return v___x_4986_;
}
case 15:
{
lean_object* v___x_4987_; 
lean_dec_ref(v_opts_4841_);
v___x_4987_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__47));
return v___x_4987_;
}
case 16:
{
lean_object* v___x_4988_; 
lean_dec_ref(v_opts_4841_);
v___x_4988_ = ((lean_object*)(l_Lean_Kernel_Exception_toMessageData___closed__50));
return v___x_4988_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_toTraceElem___redArg(lean_object* v_inst_4989_, lean_object* v_e_4990_, lean_object* v_cls_4991_){
_start:
{
lean_object* v___x_4992_; double v___x_4993_; uint8_t v___x_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; lean_object* v___x_4997_; lean_object* v___x_4998_; lean_object* v___x_4999_; 
v___x_4992_ = lean_box(0);
v___x_4993_ = lean_float_of_bits(0ULL);
v___x_4994_ = 1;
v___x_4995_ = ((lean_object*)(l_Lean_mkErrorStringWithPos___closed__2));
v___x_4996_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4996_, 0, v_cls_4991_);
lean_ctor_set(v___x_4996_, 1, v___x_4992_);
lean_ctor_set(v___x_4996_, 2, v___x_4995_);
lean_ctor_set_float(v___x_4996_, sizeof(void*)*3, v___x_4993_);
lean_ctor_set_float(v___x_4996_, sizeof(void*)*3 + 8, v___x_4993_);
lean_ctor_set_uint8(v___x_4996_, sizeof(void*)*3 + 16, v___x_4994_);
v___x_4997_ = lean_apply_1(v_inst_4989_, v_e_4990_);
v___x_4998_ = ((lean_object*)(l_Lean_stringToMessageData___closed__0));
v___x_4999_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4999_, 0, v___x_4996_);
lean_ctor_set(v___x_4999_, 1, v___x_4997_);
lean_ctor_set(v___x_4999_, 2, v___x_4998_);
return v___x_4999_;
}
}
LEAN_EXPORT lean_object* l_Lean_toTraceElem(lean_object* v_00_u03b1_5000_, lean_object* v_inst_5001_, lean_object* v_e_5002_, lean_object* v_cls_5003_){
_start:
{
lean_object* v___x_5004_; 
v___x_5004_ = l_Lean_toTraceElem___redArg(v_inst_5001_, v_e_5002_, v_cls_5003_);
return v___x_5004_;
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
res = l___private_Lean_Message_0__Lean_MessageData_initFn_00___x40_Lean_Message_1828196597____hygCtx___hyg_4_();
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
