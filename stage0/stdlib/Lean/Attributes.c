// Lean compiler output
// Module: Lean.Attributes
// Imports: public import Lean.CoreM public import Lean.Compiler.MetaAttr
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
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerPersistentEnvExtensionUnsafe___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_initializing();
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_instInhabitedEnvExtension_default___redArg();
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_instInhabitedMessageData_default;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_isIdent(lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Array_binSearchAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_findByName_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Array_reverse___redArg(lean_object*);
uint8_t l_Lean_EnvExtension_asyncMayModify___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_asyncPrefix_x3f(lean_object*);
lean_object* l_addParenHeuristic(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_quickLt___boxed(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Environment_logDeclChange(lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
extern lean_object* l_Lean_ResolveName_backward_privateInPublic_warn;
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Syntax_isNatLit_x3f(lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_containsSortedName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterTypeChecking_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterTypeChecking_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterTypeChecking_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterTypeChecking_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterCompilation_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterCompilation_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterCompilation_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterCompilation_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_beforeElaboration_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_beforeElaboration_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_beforeElaboration_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_beforeElaboration_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instInhabitedAttributeApplicationTime_default;
LEAN_EXPORT uint8_t l_Lean_instInhabitedAttributeApplicationTime;
LEAN_EXPORT uint8_t l_Lean_instBEqAttributeApplicationTime_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_instBEqAttributeApplicationTime_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqAttributeApplicationTime___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqAttributeApplicationTime_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqAttributeApplicationTime___closed__0 = (const lean_object*)&l_Lean_instBEqAttributeApplicationTime___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqAttributeApplicationTime = (const lean_object*)&l_Lean_instBEqAttributeApplicationTime___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instMonadLiftImportMAttrM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadLiftImportMAttrM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_instMonadLiftImportMAttrM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instMonadLiftImportMAttrM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instMonadLiftImportMAttrM___closed__0 = (const lean_object*)&l_Lean_instMonadLiftImportMAttrM___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instMonadLiftImportMAttrM = (const lean_object*)&l_Lean_instMonadLiftImportMAttrM___closed__0_value;
static const lean_string_object l_Lean_AttributeImplCore_ref___autoParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__0 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value;
static const lean_string_object l_Lean_AttributeImplCore_ref___autoParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__1 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__1_value;
static const lean_string_object l_Lean_AttributeImplCore_ref___autoParam___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__2 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__2_value;
static const lean_string_object l_Lean_AttributeImplCore_ref___autoParam___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__3 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__3_value;
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__4_value_aux_0),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__4_value_aux_1),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__4_value_aux_2),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__4 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__4_value;
static const lean_array_object l_Lean_AttributeImplCore_ref___autoParam___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__5 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__5_value;
static const lean_string_object l_Lean_AttributeImplCore_ref___autoParam___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__6 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__6_value;
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__7_value_aux_0),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__7_value_aux_1),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__7_value_aux_2),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__7 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__7_value;
static const lean_string_object l_Lean_AttributeImplCore_ref___autoParam___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__8 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__8_value;
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__9 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__9_value;
static const lean_string_object l_Lean_AttributeImplCore_ref___autoParam___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__10 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__10_value;
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__11_value_aux_0),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__11_value_aux_1),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__11_value_aux_2),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__10_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__11 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__11_value;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__12;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__13;
static const lean_string_object l_Lean_AttributeImplCore_ref___autoParam___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__14 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__14_value;
static const lean_string_object l_Lean_AttributeImplCore_ref___autoParam___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "declName"};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__15 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__15_value;
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__16_value_aux_0),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__16_value_aux_1),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_AttributeImplCore_ref___autoParam___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__16_value_aux_2),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__15_value),LEAN_SCALAR_PTR_LITERAL(113, 211, 58, 33, 138, 196, 138, 106)}};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__16 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__16_value;
static const lean_string_object l_Lean_AttributeImplCore_ref___autoParam___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "decl_name%"};
static const lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__17 = (const lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__17_value;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__18;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__19;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__20;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__21;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__22;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__23;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__24;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__25;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__26;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__27;
static lean_once_cell_t l_Lean_AttributeImplCore_ref___autoParam___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_AttributeImplCore_ref___autoParam___closed__28;
LEAN_EXPORT lean_object* l_Lean_AttributeImplCore_ref___autoParam;
static const lean_string_object l_Lean_instInhabitedAttributeImplCore_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "instInhabitedAttributeImplCore"};
static const lean_object* l_Lean_instInhabitedAttributeImplCore_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__0_value;
static const lean_string_object l_Lean_instInhabitedAttributeImplCore_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "default"};
static const lean_object* l_Lean_instInhabitedAttributeImplCore_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__1_value;
static const lean_ctor_object l_Lean_instInhabitedAttributeImplCore_default___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_instInhabitedAttributeImplCore_default___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__2_value_aux_0),((lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(188, 168, 67, 30, 9, 195, 195, 250)}};
static const lean_ctor_object l_Lean_instInhabitedAttributeImplCore_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__2_value_aux_1),((lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__1_value),LEAN_SCALAR_PTR_LITERAL(6, 28, 76, 169, 127, 73, 161, 93)}};
static const lean_object* l_Lean_instInhabitedAttributeImplCore_default___closed__2 = (const lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__2_value;
static const lean_string_object l_Lean_instInhabitedAttributeImplCore_default___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_instInhabitedAttributeImplCore_default___closed__3 = (const lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__3_value;
static const lean_ctor_object l_Lean_instInhabitedAttributeImplCore_default___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__3_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_instInhabitedAttributeImplCore_default___closed__4 = (const lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__4_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedAttributeImplCore_default = (const lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__4_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedAttributeImplCore = (const lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_global_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_global_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_global_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_global_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_local_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_local_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_local_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_local_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_scoped_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_scoped_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_scoped_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeKind_scoped_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instBEqAttributeKind_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_instBEqAttributeKind_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqAttributeKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqAttributeKind_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqAttributeKind___closed__0 = (const lean_object*)&l_Lean_instBEqAttributeKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqAttributeKind = (const lean_object*)&l_Lean_instBEqAttributeKind___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_instInhabitedAttributeKind_default;
LEAN_EXPORT uint8_t l_Lean_instInhabitedAttributeKind;
static const lean_string_object l_Lean_instToStringAttributeKind___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "global"};
static const lean_object* l_Lean_instToStringAttributeKind___lam__0___closed__0 = (const lean_object*)&l_Lean_instToStringAttributeKind___lam__0___closed__0_value;
static const lean_string_object l_Lean_instToStringAttributeKind___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "local"};
static const lean_object* l_Lean_instToStringAttributeKind___lam__0___closed__1 = (const lean_object*)&l_Lean_instToStringAttributeKind___lam__0___closed__1_value;
static const lean_string_object l_Lean_instToStringAttributeKind___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "scoped"};
static const lean_object* l_Lean_instToStringAttributeKind___lam__0___closed__2 = (const lean_object*)&l_Lean_instToStringAttributeKind___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_instToStringAttributeKind___lam__0(uint8_t);
LEAN_EXPORT lean_object* l_Lean_instToStringAttributeKind___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instToStringAttributeKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToStringAttributeKind___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToStringAttributeKind___closed__0 = (const lean_object*)&l_Lean_instToStringAttributeKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToStringAttributeKind = (const lean_object*)&l_Lean_instToStringAttributeKind___closed__0_value;
static lean_once_cell_t l_Lean_instInhabitedAttributeImpl_default___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedAttributeImpl_default___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__0 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1___boxed(lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Attribute `["};
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__0 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1;
static const lean_string_object l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` cannot be erased"};
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__2 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedAttributeImpl_default___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_instInhabitedAttributeImpl_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedAttributeImpl_default___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__0_value;
static const lean_closure_object l_Lean_instInhabitedAttributeImpl_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedAttributeImpl_default___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__1_value;
static const lean_closure_object l_Lean_instInhabitedAttributeImpl_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedAttributeImpl_default___lam__2___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__4_value)} };
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___closed__2 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__2_value;
static const lean_ctor_object l_Lean_instInhabitedAttributeImpl_default___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__4_value),((lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__0_value),((lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__2_value),((lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__1_value)}};
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___closed__3 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedAttributeImpl_default = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT const lean_object* l_Lean_instInhabitedAttributeImpl = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__3_value;
static lean_once_cell_t l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_attributeMapRef;
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_registerBuiltinAttribute___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 86, .m_capacity = 86, .m_length = 85, .m_data = "Failed to register attribute: Attributes can only be registered during initialization"};
static const lean_object* l_Lean_registerBuiltinAttribute___closed__0 = (const lean_object*)&l_Lean_registerBuiltinAttribute___closed__0_value;
static lean_once_cell_t l_Lean_registerBuiltinAttribute___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerBuiltinAttribute___closed__1;
static const lean_string_object l_Lean_registerBuiltinAttribute___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Invalid builtin attribute declaration: `"};
static const lean_object* l_Lean_registerBuiltinAttribute___closed__2 = (const lean_object*)&l_Lean_registerBuiltinAttribute___closed__2_value;
static const lean_string_object l_Lean_registerBuiltinAttribute___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "` has already been used"};
static const lean_object* l_Lean_registerBuiltinAttribute___closed__3 = (const lean_object*)&l_Lean_registerBuiltinAttribute___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_registerBuiltinAttribute(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerBuiltinAttribute___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_automationAttrsRef;
LEAN_EXPORT struct lean_results_1 l_Lean_registerAutomationAttr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerAutomationAttr___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isAutomationAttr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isAutomationAttr___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isAutomationAttrGuardedBy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isAutomationAttrGuardedBy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__0 = (const lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__0_value;
static const lean_string_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "class"};
static const lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__1 = (const lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__1_value;
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value_aux_0),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value_aux_1),((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value_aux_2),((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__1_value),LEAN_SCALAR_PTR_LITERAL(149, 14, 146, 125, 144, 1, 65, 64)}};
static const lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__2 = (const lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value;
static const lean_string_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "Unexpected attribute argument: This attribute takes no arguments"};
static const lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__3 = (const lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__3_value;
static lean_once_cell_t l_Lean_Attribute_Builtin_ensureNoArgs___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__4;
static const lean_string_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simple"};
static const lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__5 = (const lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__5_value;
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value_aux_0),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value_aux_1),((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value_aux_2),((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__5_value),LEAN_SCALAR_PTR_LITERAL(107, 67, 254, 234, 65, 174, 209, 53)}};
static const lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__6 = (const lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_Builtin_ensureNoArgs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "macro"};
static const lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___closed__0 = (const lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value_aux_1),((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value_aux_2),((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(17, 202, 70, 6, 8, 133, 137, 74)}};
static const lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___closed__1 = (const lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value;
static const lean_string_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "export"};
static const lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___closed__2 = (const lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__2_value;
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value_aux_0),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value_aux_1),((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__0_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value_aux_2),((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(43, 70, 85, 26, 88, 142, 178, 115)}};
static const lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___closed__3 = (const lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value;
static const lean_string_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Unexpected attribute argument"};
static const lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___closed__4 = (const lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__4_value;
static lean_once_cell_t l_Lean_Attribute_Builtin_getIdent_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_Builtin_getIdent_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Attribute_Builtin_getIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "Unexpected attribute argument: Expected identifier, but found"};
static const lean_object* l_Lean_Attribute_Builtin_getIdent___closed__0 = (const lean_object*)&l_Lean_Attribute_Builtin_getIdent___closed__0_value;
static lean_once_cell_t l_Lean_Attribute_Builtin_getIdent___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Attribute_Builtin_getIdent___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_Builtin_getIdent(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_Builtin_getId_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_Builtin_getId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getAttrParamOptPrio___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "Unexpected attribute argument: Expected a priority, but found"};
static const lean_object* l_Lean_getAttrParamOptPrio___closed__0 = (const lean_object*)&l_Lean_getAttrParamOptPrio___closed__0_value;
static lean_once_cell_t l_Lean_getAttrParamOptPrio___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getAttrParamOptPrio___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_getAttrParamOptPrio(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAttrParamOptPrio___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Attribute_Builtin_getPrio___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "Unexpected attribute argument: Expected an optional priority, but found"};
static const lean_object* l_Lean_Attribute_Builtin_getPrio___closed__0 = (const lean_object*)&l_Lean_Attribute_Builtin_getPrio___closed__0_value;
static lean_once_cell_t l_Lean_Attribute_Builtin_getPrio___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Attribute_Builtin_getPrio___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_Builtin_getPrio(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getPrio___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrMustBeGlobal___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Invalid attribute scope: Attribute `["};
static const lean_object* l_Lean_throwAttrMustBeGlobal___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrMustBeGlobal___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrMustBeGlobal___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "]` must be global, not `"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrMustBeGlobal___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrMustBeGlobal___redArg___closed__3;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___redArg___closed__4 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___redArg___closed__4_value;
static lean_once_cell_t l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrMustBeGlobal___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Cannot add attribute `["};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` to declaration `"};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___redArg___closed__3;
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "` because it is in an imported module"};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___redArg___closed__4 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___redArg___closed__4_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "` because it is not from the present async context"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " `"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "]`: Declaration `"};
static const lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "` has type"};
static const lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3;
static const lean_string_object l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "\nbut `["};
static const lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__4 = (const lean_object*)&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__4_value;
static lean_once_cell_t l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5;
static const lean_string_object l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "]` can only be added to declarations of type"};
static const lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__6 = (const lean_object*)&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__6_value;
static lean_once_cell_t l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7;
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclNotOfExpectedType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Private declaration `"};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__0 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1;
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 167, .m_capacity = 167, .m_length = 166, .m_data = "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning."};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__2 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ensureAttrDeclIsPublic___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "` must be public"};
static const lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0___closed__0 = (const lean_object*)&l_Lean_ensureAttrDeclIsPublic___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_ensureAttrDeclIsPublic___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ensureAttrDeclIsPublic(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ensureAttrDeclIsMeta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` must be marked as `meta`"};
static const lean_object* l_Lean_ensureAttrDeclIsMeta___closed__0 = (const lean_object*)&l_Lean_ensureAttrDeclIsMeta___closed__0_value;
static lean_once_cell_t l_Lean_ensureAttrDeclIsMeta___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureAttrDeclIsMeta___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_ensureAttrDeclIsMeta(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsMeta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instInhabitedTagAttribute_default___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "(`Inhabited.default` for `IO.Error`)"};
static const lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0___closed__0 = (const lean_object*)&l_Lean_instInhabitedTagAttribute_default___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Lean_instInhabitedTagAttribute_default___lam__0___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1 = (const lean_object*)&l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedTagAttribute_default___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__1___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0 = (const lean_object*)&l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedTagAttribute_default___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0_value),((lean_object*)&l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0_value),((lean_object*)&l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2___closed__1 = (const lean_object*)&l_Lean_instInhabitedTagAttribute_default___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__3___boxed(lean_object*);
static const lean_closure_object l_Lean_instInhabitedTagAttribute_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedTagAttribute_default___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedTagAttribute_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedTagAttribute_default___closed__0_value;
static const lean_closure_object l_Lean_instInhabitedTagAttribute_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedTagAttribute_default___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedTagAttribute_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedTagAttribute_default___closed__1_value;
static const lean_closure_object l_Lean_instInhabitedTagAttribute_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedTagAttribute_default___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedTagAttribute_default___closed__2 = (const lean_object*)&l_Lean_instInhabitedTagAttribute_default___closed__2_value;
static const lean_closure_object l_Lean_instInhabitedTagAttribute_default___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedTagAttribute_default___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedTagAttribute_default___closed__3 = (const lean_object*)&l_Lean_instInhabitedTagAttribute_default___closed__3_value;
static lean_once_cell_t l_Lean_instInhabitedTagAttribute_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedTagAttribute_default___closed__4;
static lean_once_cell_t l_Lean_instInhabitedTagAttribute_default___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedTagAttribute_default___closed__5;
static lean_once_cell_t l_Lean_instInhabitedTagAttribute_default___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedTagAttribute_default___closed__6;
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute;
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___auto__1;
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_registerTagAttribute___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "tag attribute"};
static const lean_object* l_Lean_registerTagAttribute___lam__2___closed__0 = (const lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_registerTagAttribute___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__0_value)}};
static const lean_object* l_Lean_registerTagAttribute___lam__2___closed__1 = (const lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__1_value;
static const lean_ctor_object l_Lean_registerTagAttribute___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_registerTagAttribute___lam__2___closed__2 = (const lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__2_value;
static const lean_string_object l_Lean_registerTagAttribute___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "number of local entries: "};
static const lean_object* l_Lean_registerTagAttribute___lam__2___closed__3 = (const lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__3_value;
static const lean_ctor_object l_Lean_registerTagAttribute___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__3_value)}};
static const lean_object* l_Lean_registerTagAttribute___lam__2___closed__4 = (const lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__4_value;
static const lean_ctor_object l_Lean_registerTagAttribute___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__2_value),((lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__4_value)}};
static const lean_object* l_Lean_registerTagAttribute___lam__2___closed__5 = (const lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_registerTagAttribute___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_quickLt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerTagAttribute___lam__3___closed__0 = (const lean_object*)&l_Lean_registerTagAttribute___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__3(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerTagAttribute___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerTagAttribute___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerTagAttribute___lam__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerTagAttribute___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_registerTagAttribute___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerTagAttribute___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerTagAttribute___closed__0 = (const lean_object*)&l_Lean_registerTagAttribute___closed__0_value;
static const lean_closure_object l_Lean_registerTagAttribute___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerTagAttribute___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerTagAttribute___closed__1 = (const lean_object*)&l_Lean_registerTagAttribute___closed__1_value;
static const lean_closure_object l_Lean_registerTagAttribute___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerTagAttribute___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerTagAttribute___closed__2 = (const lean_object*)&l_Lean_registerTagAttribute___closed__2_value;
static const lean_closure_object l_Lean_registerTagAttribute___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerTagAttribute___lam__3, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerTagAttribute___closed__3 = (const lean_object*)&l_Lean_registerTagAttribute___closed__3_value;
static const lean_closure_object l_Lean_registerTagAttribute___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameSet_insert, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerTagAttribute___closed__4 = (const lean_object*)&l_Lean_registerTagAttribute___closed__4_value;
static lean_once_cell_t l_Lean_registerTagAttribute___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTagAttribute___closed__5;
static lean_once_cell_t l_Lean_registerTagAttribute___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerTagAttribute___closed__6;
static const lean_ctor_object l_Lean_registerTagAttribute___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_registerTagAttribute___closed__1_value)}};
static const lean_object* l_Lean_registerTagAttribute___closed__7 = (const lean_object*)&l_Lean_registerTagAttribute___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_registerTagAttribute(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_TagAttribute_hasTag___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_TagAttribute_hasTag___closed__0;
LEAN_EXPORT uint8_t l_Lean_TagAttribute_hasTag(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_hasTag___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0_value),((lean_object*)&l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0_value),((lean_object*)&l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3___boxed(lean_object*);
static const lean_closure_object l_Lean_instInhabitedParametricAttribute_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___closed__0 = (const lean_object*)&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__0_value;
static const lean_closure_object l_Lean_instInhabitedParametricAttribute_default___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___closed__1 = (const lean_object*)&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__1_value;
static const lean_closure_object l_Lean_instInhabitedParametricAttribute_default___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___closed__2 = (const lean_object*)&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__2_value;
static const lean_closure_object l_Lean_instInhabitedParametricAttribute_default___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___closed__3 = (const lean_object*)&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__3_value;
static lean_once_cell_t l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4;
static lean_once_cell_t l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedParametricAttribute_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedParametricAttribute_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_registerParametricAttributeExt___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "parametric attribute"};
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__0_value)}};
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__1_value;
static const lean_ctor_object l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__2 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__2_value;
static const lean_ctor_object l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__2_value),((lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__4_value)}};
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__3 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeExt___redArg___lam__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeExt___redArg___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_registerParametricAttributeExt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerParametricAttributeExt___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__0 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__0_value;
static const lean_closure_object l_Lean_registerParametricAttributeExt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__1 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__1_value;
static const lean_closure_object l_Lean_registerParametricAttributeExt___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerParametricAttributeExt___redArg___lam__3, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__2 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__2_value;
static const lean_closure_object l_Lean_registerParametricAttributeExt___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerParametricAttributeExt___redArg___lam__4___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__3 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__3_value;
static const lean_ctor_object l_Lean_registerParametricAttributeExt___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__4 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__4_value;
static const lean_closure_object l_Lean_registerParametricAttributeExt___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerParametricAttributeExt___redArg___lam__5___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__4_value)} };
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__5 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__5_value;
static const lean_closure_object l_Lean_registerParametricAttributeExt___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerParametricAttributeExt___redArg___lam__6___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__4_value)} };
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__6 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeExt___redArg(lean_object*, uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeExt(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeForExt___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeForExt___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeForExt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeForExt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttribute___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttribute(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0_value;
static lean_once_cell_t l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1;
static const lean_closure_object l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Failed to add parametric attribute `["};
static const lean_object* l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0 = (const lean_object*)&l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0_value;
static const lean_string_object l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "]` to `"};
static const lean_object* l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1 = (const lean_object*)&l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1_value;
static const lean_string_object l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "`: Attribute has already been set"};
static const lean_object* l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__2 = (const lean_object*)&l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__2_value;
static const lean_string_object l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "`: Declaration is in an imported module"};
static const lean_object* l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__3 = (const lean_object*)&l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_ParametricAttribute_setParamFromExt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParametricAttribute_setParamFromExt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParametricAttribute_setParam___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ParametricAttribute_setParam(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instInhabitedEnumAttributes_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___closed__0 = (const lean_object*)&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__0_value;
static const lean_closure_object l_Lean_instInhabitedEnumAttributes_default___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___closed__1 = (const lean_object*)&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__1_value;
static const lean_closure_object l_Lean_instInhabitedEnumAttributes_default___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___closed__2 = (const lean_object*)&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__2_value;
static lean_once_cell_t l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3;
static lean_once_cell_t l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4;
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedEnumAttributes_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedEnumAttributes_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___auto__1;
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_registerEnumAttributes___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "enumeration attribute extension"};
static const lean_object* l_Lean_registerEnumAttributes___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_registerEnumAttributes___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_registerEnumAttributes___redArg___lam__2___closed__0_value)}};
static const lean_object* l_Lean_registerEnumAttributes___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___lam__2___closed__1_value;
static const lean_ctor_object l_Lean_registerEnumAttributes___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_registerEnumAttributes___redArg___lam__2___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_registerEnumAttributes___redArg___lam__2___closed__2 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___lam__2___closed__2_value;
static const lean_ctor_object l_Lean_registerEnumAttributes___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_registerEnumAttributes___redArg___lam__2___closed__2_value),((lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__4_value)}};
static const lean_object* l_Lean_registerEnumAttributes___redArg___lam__2___closed__3 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___lam__2___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerEnumAttributes___redArg___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_registerEnumAttributes_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_registerEnumAttributes___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerEnumAttributes___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerEnumAttributes___redArg___closed__0 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___closed__0_value;
static const lean_closure_object l_Lean_registerEnumAttributes___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerEnumAttributes___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerEnumAttributes___redArg___closed__1 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___closed__1_value;
static const lean_closure_object l_Lean_registerEnumAttributes___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerEnumAttributes___redArg___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerEnumAttributes___redArg___closed__2 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___closed__2_value;
static const lean_closure_object l_Lean_registerEnumAttributes___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerEnumAttributes___redArg___lam__4___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__1_value)} };
static const lean_object* l_Lean_registerEnumAttributes___redArg___closed__3 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___closed__3_value;
static const lean_closure_object l_Lean_registerEnumAttributes___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerEnumAttributes___redArg___lam__3, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerEnumAttributes___redArg___closed__4 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___closed__4_value;
static const lean_closure_object l_Lean_registerEnumAttributes___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerTagAttribute___lam__6___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_registerEnumAttributes___redArg___closed__5 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___closed__5_value;
static const lean_closure_object l_Lean_registerEnumAttributes___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerEnumAttributes___redArg___lam__6___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_registerEnumAttributes___redArg___closed__6 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___closed__6_value;
static const lean_ctor_object l_Lean_registerEnumAttributes___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 3}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_registerEnumAttributes___redArg___closed__7 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___closed__7_value;
static const lean_ctor_object l_Lean_registerEnumAttributes___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_registerEnumAttributes___redArg___closed__1_value)}};
static const lean_object* l_Lean_registerEnumAttributes___redArg___closed__8 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_registerEnumAttributes___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerEnumAttributes(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_EnumAttributes_setValue___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Internal error calling `"};
static const lean_object* l_Lean_EnumAttributes_setValue___redArg___closed__0 = (const lean_object*)&l_Lean_EnumAttributes_setValue___redArg___closed__0_value;
static const lean_string_object l_Lean_EnumAttributes_setValue___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = ".setValue` for `"};
static const lean_object* l_Lean_EnumAttributes_setValue___redArg___closed__1 = (const lean_object*)&l_Lean_EnumAttributes_setValue___redArg___closed__1_value;
static const lean_string_object l_Lean_EnumAttributes_setValue___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = ": Declaration is not from this async context `"};
static const lean_object* l_Lean_EnumAttributes_setValue___redArg___closed__2 = (const lean_object*)&l_Lean_EnumAttributes_setValue___redArg___closed__2_value;
static const lean_string_object l_Lean_EnumAttributes_setValue___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Lean_EnumAttributes_setValue___redArg___closed__3 = (const lean_object*)&l_Lean_EnumAttributes_setValue___redArg___closed__3_value;
static const lean_string_object l_Lean_EnumAttributes_setValue___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "(some "};
static const lean_object* l_Lean_EnumAttributes_setValue___redArg___closed__4 = (const lean_object*)&l_Lean_EnumAttributes_setValue___redArg___closed__4_value;
static const lean_string_object l_Lean_EnumAttributes_setValue___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_EnumAttributes_setValue___redArg___closed__5 = (const lean_object*)&l_Lean_EnumAttributes_setValue___redArg___closed__5_value;
static const lean_string_object l_Lean_EnumAttributes_setValue___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = ": Attribute has already been set"};
static const lean_object* l_Lean_EnumAttributes_setValue___redArg___closed__6 = (const lean_object*)&l_Lean_EnumAttributes_setValue___redArg___closed__6_value;
static const lean_string_object l_Lean_EnumAttributes_setValue___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = ": Declaration is in an imported module"};
static const lean_object* l_Lean_EnumAttributes_setValue___redArg___closed__7 = (const lean_object*)&l_Lean_EnumAttributes_setValue___redArg___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_EnumAttributes_setValue___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_EnumAttributes_setValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_attributeImplBuilderTableRef;
static const lean_string_object l_Lean_registerAttributeImplBuilder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Attribute implementation builder `"};
static const lean_object* l_Lean_registerAttributeImplBuilder___closed__0 = (const lean_object*)&l_Lean_registerAttributeImplBuilder___closed__0_value;
static const lean_string_object l_Lean_registerAttributeImplBuilder___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "` has already been declared"};
static const lean_object* l_Lean_registerAttributeImplBuilder___closed__1 = (const lean_object*)&l_Lean_registerAttributeImplBuilder___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_registerAttributeImplBuilder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkAttributeImplOfEntry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Unknown attribute implementation builder `"};
static const lean_object* l_Lean_mkAttributeImplOfEntry___closed__0 = (const lean_object*)&l_Lean_mkAttributeImplOfEntry___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_mkAttributeImplOfEntry(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instInhabitedAttributeExtensionState_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedAttributeExtensionState_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeExtensionState_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeExtensionState;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial();
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed(lean_object*);
static const lean_string_object l_Lean_mkAttributeImplOfConstantUnsafe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 104, .m_capacity = 104, .m_length = 103, .m_data = "Unexpected attribute implementation type: `{.ofConstName declName}` is not of type `Lean.AttributeImpl`"};
static const lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___closed__0 = (const lean_object*)&l_Lean_mkAttributeImplOfConstantUnsafe___closed__0_value;
static const lean_ctor_object l_Lean_mkAttributeImplOfConstantUnsafe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_mkAttributeImplOfConstantUnsafe___closed__0_value)}};
static const lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___closed__1 = (const lean_object*)&l_Lean_mkAttributeImplOfConstantUnsafe___closed__1_value;
static const lean_string_object l_Lean_mkAttributeImplOfConstantUnsafe___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___closed__2 = (const lean_object*)&l_Lean_mkAttributeImplOfConstantUnsafe___closed__2_value;
static const lean_string_object l_Lean_mkAttributeImplOfConstantUnsafe___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "AttributeImpl"};
static const lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___closed__3 = (const lean_object*)&l_Lean_mkAttributeImplOfConstantUnsafe___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_mkAttributeImplOfConstantUnsafe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_addAttrEntry(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object*);
static const lean_closure_object l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Attributes_0__Lean_initFn___lam__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Attributes_0__Lean_initFn___closed__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Attributes_0__Lean_initFn___lam__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Attributes_0__Lean_initFn___closed__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Attributes_0__Lean_initFn___closed__3_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "attributeExtension"};
static const lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__3_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Attributes_0__Lean_initFn___closed__3_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Attributes_0__Lean_initFn___closed__4_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Attributes_0__Lean_initFn___closed__4_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Attributes_0__Lean_initFn___closed__4_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Attributes_0__Lean_initFn___closed__3_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(219, 25, 250, 145, 208, 184, 170, 105)}};
static const lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__4_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Attributes_0__Lean_initFn___closed__4_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Attributes_0__Lean_initFn___closed__5_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__5_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Attributes_0__Lean_initFn___closed__5_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Attributes_0__Lean_initFn___closed__6_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Attributes_0__Lean_addAttrEntry, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__6_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Attributes_0__Lean_initFn___closed__6_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_attributeExtension;
LEAN_EXPORT struct lean_results_1 l_Lean_isBuiltinAttribute(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getBuiltinAttributeNames();
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames___boxed(lean_object*);
static const lean_string_object l_Lean_getBuiltinAttributeImpl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Unknown attribute `"};
static const lean_object* l_Lean_getBuiltinAttributeImpl___closed__0 = (const lean_object*)&l_Lean_getBuiltinAttributeImpl___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_getBuiltinAttributeImpl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_isAttribute___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isAttribute___closed__0;
LEAN_EXPORT uint8_t l_Lean_isAttribute(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isAttribute___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAttributeNames(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAttributeNames___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getAttributeImpl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_registerAttributeOfBuilder(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_add(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_add___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_erase(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_erase___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_update_env_attributes(lean_object*);
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_get_num_attributes();
LEAN_EXPORT lean_object* l_Lean_getNumBuiltinAttributesImpl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Lean_AttributeApplicationTime_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lean_AttributeApplicationTime_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Lean_AttributeApplicationTime_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterTypeChecking_elim___redArg(lean_object* v_afterTypeChecking_22_){
_start:
{
lean_inc(v_afterTypeChecking_22_);
return v_afterTypeChecking_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterTypeChecking_elim___redArg___boxed(lean_object* v_afterTypeChecking_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_AttributeApplicationTime_afterTypeChecking_elim___redArg(v_afterTypeChecking_23_);
lean_dec(v_afterTypeChecking_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterTypeChecking_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_afterTypeChecking_28_){
_start:
{
lean_inc(v_afterTypeChecking_28_);
return v_afterTypeChecking_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterTypeChecking_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_afterTypeChecking_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Lean_AttributeApplicationTime_afterTypeChecking_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_afterTypeChecking_32_);
lean_dec(v_afterTypeChecking_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterCompilation_elim___redArg(lean_object* v_afterCompilation_35_){
_start:
{
lean_inc(v_afterCompilation_35_);
return v_afterCompilation_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterCompilation_elim___redArg___boxed(lean_object* v_afterCompilation_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_AttributeApplicationTime_afterCompilation_elim___redArg(v_afterCompilation_36_);
lean_dec(v_afterCompilation_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterCompilation_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_afterCompilation_41_){
_start:
{
lean_inc(v_afterCompilation_41_);
return v_afterCompilation_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_afterCompilation_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_afterCompilation_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Lean_AttributeApplicationTime_afterCompilation_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_afterCompilation_45_);
lean_dec(v_afterCompilation_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_beforeElaboration_elim___redArg(lean_object* v_beforeElaboration_48_){
_start:
{
lean_inc(v_beforeElaboration_48_);
return v_beforeElaboration_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_beforeElaboration_elim___redArg___boxed(lean_object* v_beforeElaboration_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lean_AttributeApplicationTime_beforeElaboration_elim___redArg(v_beforeElaboration_49_);
lean_dec(v_beforeElaboration_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_beforeElaboration_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_beforeElaboration_54_){
_start:
{
lean_inc(v_beforeElaboration_54_);
return v_beforeElaboration_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeApplicationTime_beforeElaboration_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_beforeElaboration_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Lean_AttributeApplicationTime_beforeElaboration_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_beforeElaboration_58_);
lean_dec(v_beforeElaboration_58_);
return v_res_60_;
}
}
static uint8_t _init_l_Lean_instInhabitedAttributeApplicationTime_default(void){
_start:
{
uint8_t v___x_61_; 
v___x_61_ = 0;
return v___x_61_;
}
}
static uint8_t _init_l_Lean_instInhabitedAttributeApplicationTime(void){
_start:
{
uint8_t v___x_62_; 
v___x_62_ = 0;
return v___x_62_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqAttributeApplicationTime_beq(uint8_t v_x_63_, uint8_t v_y_64_){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; uint8_t v___x_69_; 
v___x_65_ = lean_box(v_x_63_);
v___x_66_ = lean_obj_tag_nat(v___x_65_);
lean_dec(v___x_65_);
v___x_67_ = lean_box(v_y_64_);
v___x_68_ = lean_obj_tag_nat(v___x_67_);
lean_dec(v___x_67_);
v___x_69_ = lean_nat_dec_eq(v___x_66_, v___x_68_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqAttributeApplicationTime_beq___boxed(lean_object* v_x_70_, lean_object* v_y_71_){
_start:
{
uint8_t v_x_24__boxed_72_; uint8_t v_y_25__boxed_73_; uint8_t v_res_74_; lean_object* v_r_75_; 
v_x_24__boxed_72_ = lean_unbox(v_x_70_);
v_y_25__boxed_73_ = lean_unbox(v_y_71_);
v_res_74_ = l_Lean_instBEqAttributeApplicationTime_beq(v_x_24__boxed_72_, v_y_25__boxed_73_);
v_r_75_ = lean_box(v_res_74_);
return v_r_75_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instMonadLiftImportMAttrM___lam__0(lean_object* v_00_u03b1_78_, lean_object* v_x_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
lean_object* v___x_83_; lean_object* v_env_84_; lean_object* v_ref_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_83_ = lean_st_ref_get(v___y_81_);
v_env_84_ = lean_ctor_get(v___x_83_, 0);
lean_inc_ref(v_env_84_);
lean_dec(v___x_83_);
v_ref_85_ = lean_ctor_get(v___y_80_, 2);
v___x_86_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_80_);
v___x_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_87_, 0, v_env_84_);
lean_ctor_set(v___x_87_, 1, v___x_86_);
v___x_88_ = lean_apply_2(v_x_79_, v___x_87_, lean_box(0));
if (lean_ptr_tag(v___x_88_) == 0)
{
lean_object* v_a_89_; uint8_t v_tag_90_; 
v_a_89_ = lean_ctor_get(v___x_88_, 0);
lean_inc(v_a_89_);
lean_dec_ref_known(v___x_88_, 1);
v_tag_90_ = 0;
struct lean_results_1 _res = {v_a_89_, v_tag_90_};
return _res;
}
else
{
lean_object* v_a_91_; lean_object* v___x_93_; uint8_t v_isShared_94_; uint8_t v_isSharedCheck_102_; 
v_a_91_ = lean_ctor_get(v___x_88_, 0);
v_isSharedCheck_102_ = !lean_is_exclusive(v___x_88_);
if (v_isSharedCheck_102_ == 0)
{
v___x_93_ = v___x_88_;
v_isShared_94_ = v_isSharedCheck_102_;
goto v_resetjp_92_;
}
else
{
lean_inc(v_a_91_);
lean_dec(v___x_88_);
v___x_93_ = lean_box(0);
v_isShared_94_ = v_isSharedCheck_102_;
goto v_resetjp_92_;
}
v_resetjp_92_:
{
lean_object* v___x_95_; lean_object* v___x_97_; 
v___x_95_ = lean_io_error_to_string(v_a_91_);
if (v_isShared_94_ == 0)
{
lean_ctor_set_tag(v___x_93_, 3);
lean_ctor_set(v___x_93_, 0, v___x_95_);
v___x_97_ = v___x_93_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v___x_95_);
v___x_97_ = v_reuseFailAlloc_101_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
lean_object* v___x_98_; lean_object* v___x_99_; uint8_t v_tag_100_; 
v___x_98_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
lean_inc(v_ref_85_);
v___x_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_99_, 0, v_ref_85_);
lean_ctor_set(v___x_99_, 1, v___x_98_);
v_tag_100_ = 1;
struct lean_results_1 _res = {v___x_99_, v_tag_100_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadLiftImportMAttrM___lam__0___boxed(lean_object* v_00_u03b1_103_, lean_object* v_x_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_){
_start:
{
lean_object* v_res_108_; 
{
struct lean_results_1 _res = l_Lean_instMonadLiftImportMAttrM___lam__0(v_00_u03b1_103_, v_x_104_, v___y_105_, v___y_106_);
v_res_108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_108_, 0, _res.v0);
}
lean_dec(v___y_106_);
lean_dec_ref(v___y_105_);
return v_res_108_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__12(void){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__10));
v___x_138_ = l_Lean_mkAtom(v___x_137_);
return v___x_138_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__13(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_139_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__12, &l_Lean_AttributeImplCore_ref___autoParam___closed__12_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__12);
v___x_140_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__5));
v___x_141_ = lean_array_push(v___x_140_, v___x_139_);
return v___x_141_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__18(void){
_start:
{
lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_150_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__17));
v___x_151_ = l_Lean_mkAtom(v___x_150_);
return v___x_151_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__19(void){
_start:
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_152_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__18, &l_Lean_AttributeImplCore_ref___autoParam___closed__18_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__18);
v___x_153_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__5));
v___x_154_ = lean_array_push(v___x_153_, v___x_152_);
return v___x_154_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__20(void){
_start:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_155_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__19, &l_Lean_AttributeImplCore_ref___autoParam___closed__19_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__19);
v___x_156_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__16));
v___x_157_ = lean_box(2);
v___x_158_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_158_, 0, v___x_157_);
lean_ctor_set(v___x_158_, 1, v___x_156_);
lean_ctor_set(v___x_158_, 2, v___x_155_);
return v___x_158_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__21(void){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_159_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__20, &l_Lean_AttributeImplCore_ref___autoParam___closed__20_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__20);
v___x_160_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__13, &l_Lean_AttributeImplCore_ref___autoParam___closed__13_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__13);
v___x_161_ = lean_array_push(v___x_160_, v___x_159_);
return v___x_161_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__22(void){
_start:
{
lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_162_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__21, &l_Lean_AttributeImplCore_ref___autoParam___closed__21_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__21);
v___x_163_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__11));
v___x_164_ = lean_box(2);
v___x_165_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_165_, 0, v___x_164_);
lean_ctor_set(v___x_165_, 1, v___x_163_);
lean_ctor_set(v___x_165_, 2, v___x_162_);
return v___x_165_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__23(void){
_start:
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_166_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__22, &l_Lean_AttributeImplCore_ref___autoParam___closed__22_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__22);
v___x_167_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__5));
v___x_168_ = lean_array_push(v___x_167_, v___x_166_);
return v___x_168_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__24(void){
_start:
{
lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_169_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__23, &l_Lean_AttributeImplCore_ref___autoParam___closed__23_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__23);
v___x_170_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__9));
v___x_171_ = lean_box(2);
v___x_172_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_172_, 0, v___x_171_);
lean_ctor_set(v___x_172_, 1, v___x_170_);
lean_ctor_set(v___x_172_, 2, v___x_169_);
return v___x_172_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__25(void){
_start:
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_173_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__24, &l_Lean_AttributeImplCore_ref___autoParam___closed__24_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__24);
v___x_174_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__5));
v___x_175_ = lean_array_push(v___x_174_, v___x_173_);
return v___x_175_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__26(void){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_176_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__25, &l_Lean_AttributeImplCore_ref___autoParam___closed__25_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__25);
v___x_177_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__7));
v___x_178_ = lean_box(2);
v___x_179_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_179_, 0, v___x_178_);
lean_ctor_set(v___x_179_, 1, v___x_177_);
lean_ctor_set(v___x_179_, 2, v___x_176_);
return v___x_179_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__27(void){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_180_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__26, &l_Lean_AttributeImplCore_ref___autoParam___closed__26_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__26);
v___x_181_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__5));
v___x_182_ = lean_array_push(v___x_181_, v___x_180_);
return v___x_182_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28(void){
_start:
{
lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_183_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__27, &l_Lean_AttributeImplCore_ref___autoParam___closed__27_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__27);
v___x_184_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__4));
v___x_185_ = lean_box(2);
v___x_186_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_186_, 0, v___x_185_);
lean_ctor_set(v___x_186_, 1, v___x_184_);
lean_ctor_set(v___x_186_, 2, v___x_183_);
return v___x_186_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam(void){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorIdx___impl(uint8_t v_x_202_){
_start:
{
lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_203_ = lean_box(v_x_202_);
v___x_204_ = lean_obj_tag_nat(v___x_203_);
lean_dec(v___x_203_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorIdx___impl___boxed(lean_object* v_x_205_){
_start:
{
uint8_t v_x_4__boxed_206_; lean_object* v_res_207_; 
v_x_4__boxed_206_ = lean_unbox(v_x_205_);
v_res_207_ = l_Lean_AttributeKind_ctorIdx___impl(v_x_4__boxed_206_);
return v_res_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorElim___redArg(lean_object* v_k_208_){
_start:
{
lean_inc(v_k_208_);
return v_k_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorElim___redArg___boxed(lean_object* v_k_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l_Lean_AttributeKind_ctorElim___redArg(v_k_209_);
lean_dec(v_k_209_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorElim(lean_object* v_motive_211_, lean_object* v_ctorIdx_212_, uint8_t v_t_213_, lean_object* v_h_214_, lean_object* v_k_215_){
_start:
{
lean_inc(v_k_215_);
return v_k_215_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorElim___boxed(lean_object* v_motive_216_, lean_object* v_ctorIdx_217_, lean_object* v_t_218_, lean_object* v_h_219_, lean_object* v_k_220_){
_start:
{
uint8_t v_t_boxed_221_; lean_object* v_res_222_; 
v_t_boxed_221_ = lean_unbox(v_t_218_);
v_res_222_ = l_Lean_AttributeKind_ctorElim(v_motive_216_, v_ctorIdx_217_, v_t_boxed_221_, v_h_219_, v_k_220_);
lean_dec(v_k_220_);
lean_dec(v_ctorIdx_217_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_global_elim___redArg(lean_object* v_global_223_){
_start:
{
lean_inc(v_global_223_);
return v_global_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_global_elim___redArg___boxed(lean_object* v_global_224_){
_start:
{
lean_object* v_res_225_; 
v_res_225_ = l_Lean_AttributeKind_global_elim___redArg(v_global_224_);
lean_dec(v_global_224_);
return v_res_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_global_elim(lean_object* v_motive_226_, uint8_t v_t_227_, lean_object* v_h_228_, lean_object* v_global_229_){
_start:
{
lean_inc(v_global_229_);
return v_global_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_global_elim___boxed(lean_object* v_motive_230_, lean_object* v_t_231_, lean_object* v_h_232_, lean_object* v_global_233_){
_start:
{
uint8_t v_t_boxed_234_; lean_object* v_res_235_; 
v_t_boxed_234_ = lean_unbox(v_t_231_);
v_res_235_ = l_Lean_AttributeKind_global_elim(v_motive_230_, v_t_boxed_234_, v_h_232_, v_global_233_);
lean_dec(v_global_233_);
return v_res_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_local_elim___redArg(lean_object* v_local_236_){
_start:
{
lean_inc(v_local_236_);
return v_local_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_local_elim___redArg___boxed(lean_object* v_local_237_){
_start:
{
lean_object* v_res_238_; 
v_res_238_ = l_Lean_AttributeKind_local_elim___redArg(v_local_237_);
lean_dec(v_local_237_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_local_elim(lean_object* v_motive_239_, uint8_t v_t_240_, lean_object* v_h_241_, lean_object* v_local_242_){
_start:
{
lean_inc(v_local_242_);
return v_local_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_local_elim___boxed(lean_object* v_motive_243_, lean_object* v_t_244_, lean_object* v_h_245_, lean_object* v_local_246_){
_start:
{
uint8_t v_t_boxed_247_; lean_object* v_res_248_; 
v_t_boxed_247_ = lean_unbox(v_t_244_);
v_res_248_ = l_Lean_AttributeKind_local_elim(v_motive_243_, v_t_boxed_247_, v_h_245_, v_local_246_);
lean_dec(v_local_246_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_scoped_elim___redArg(lean_object* v_scoped_249_){
_start:
{
lean_inc(v_scoped_249_);
return v_scoped_249_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_scoped_elim___redArg___boxed(lean_object* v_scoped_250_){
_start:
{
lean_object* v_res_251_; 
v_res_251_ = l_Lean_AttributeKind_scoped_elim___redArg(v_scoped_250_);
lean_dec(v_scoped_250_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_scoped_elim(lean_object* v_motive_252_, uint8_t v_t_253_, lean_object* v_h_254_, lean_object* v_scoped_255_){
_start:
{
lean_inc(v_scoped_255_);
return v_scoped_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_scoped_elim___boxed(lean_object* v_motive_256_, lean_object* v_t_257_, lean_object* v_h_258_, lean_object* v_scoped_259_){
_start:
{
uint8_t v_t_boxed_260_; lean_object* v_res_261_; 
v_t_boxed_260_ = lean_unbox(v_t_257_);
v_res_261_ = l_Lean_AttributeKind_scoped_elim(v_motive_256_, v_t_boxed_260_, v_h_258_, v_scoped_259_);
lean_dec(v_scoped_259_);
return v_res_261_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqAttributeKind_beq(uint8_t v_x_262_, uint8_t v_y_263_){
_start:
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_264_ = lean_box(v_x_262_);
v___x_265_ = lean_obj_tag_nat(v___x_264_);
lean_dec(v___x_264_);
v___x_266_ = lean_box(v_y_263_);
v___x_267_ = lean_obj_tag_nat(v___x_266_);
lean_dec(v___x_266_);
v___x_268_ = lean_nat_dec_eq(v___x_265_, v___x_267_);
return v___x_268_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqAttributeKind_beq___boxed(lean_object* v_x_269_, lean_object* v_y_270_){
_start:
{
uint8_t v_x_24__boxed_271_; uint8_t v_y_25__boxed_272_; uint8_t v_res_273_; lean_object* v_r_274_; 
v_x_24__boxed_271_ = lean_unbox(v_x_269_);
v_y_25__boxed_272_ = lean_unbox(v_y_270_);
v_res_273_ = l_Lean_instBEqAttributeKind_beq(v_x_24__boxed_271_, v_y_25__boxed_272_);
v_r_274_ = lean_box(v_res_273_);
return v_r_274_;
}
}
static uint8_t _init_l_Lean_instInhabitedAttributeKind_default(void){
_start:
{
uint8_t v___x_277_; 
v___x_277_ = 0;
return v___x_277_;
}
}
static uint8_t _init_l_Lean_instInhabitedAttributeKind(void){
_start:
{
uint8_t v___x_278_; 
v___x_278_ = 0;
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToStringAttributeKind___lam__0(uint8_t v_x_282_){
_start:
{
switch(v_x_282_)
{
case 0:
{
lean_object* v___x_283_; 
v___x_283_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__0));
return v___x_283_;
}
case 1:
{
lean_object* v___x_284_; 
v___x_284_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__1));
return v___x_284_;
}
case 2:
{
lean_object* v___x_285_; 
v___x_285_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
return v___x_285_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToStringAttributeKind___lam__0___boxed(lean_object* v_x_286_){
_start:
{
uint8_t v_x_36__boxed_287_; lean_object* v_res_288_; 
v_x_36__boxed_287_ = lean_unbox(v_x_286_);
v_res_288_ = l_Lean_instToStringAttributeKind___lam__0(v_x_36__boxed_287_);
return v_res_288_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeImpl_default___lam__0___closed__0(void){
_start:
{
lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; 
v___x_291_ = l_Lean_instInhabitedMessageData_default;
v___x_292_ = lean_box(0);
v___x_293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_293_, 0, v___x_292_);
lean_ctor_set(v___x_293_, 1, v___x_291_);
return v___x_293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedAttributeImpl_default___lam__0(lean_object* v_x_294_, lean_object* v___y_295_, uint8_t v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_){
_start:
{
lean_object* v___x_300_; uint8_t v_tag_301_; 
v___x_300_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__0___closed__0, &l_Lean_instInhabitedAttributeImpl_default___lam__0___closed__0_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__0___closed__0);
v_tag_301_ = 1;
struct lean_results_1 _res = {v___x_300_, v_tag_301_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__0___boxed(lean_object* v_x_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
uint8_t v___y_894__boxed_308_; lean_object* v_res_309_; 
v___y_894__boxed_308_ = lean_unbox(v___y_304_);
{
struct lean_results_1 _res = l_Lean_instInhabitedAttributeImpl_default___lam__0(v_x_302_, v___y_303_, v___y_894__boxed_308_, v___y_305_, v___y_306_);
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec(v___y_303_);
lean_dec(v_x_302_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1(lean_object* v_stx_312_){
_start:
{
lean_object* v___x_313_; 
v___x_313_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__0));
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1___boxed(lean_object* v_stx_314_){
_start:
{
lean_object* v_res_315_; 
v_res_315_ = l_Lean_instInhabitedAttributeImpl_default___lam__1(v_stx_314_);
lean_dec(v_stx_314_);
return v_res_315_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_316_; 
v___x_316_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_316_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0);
v___x_318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_318_, 0, v___x_317_);
return v___x_318_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_319_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1);
v___x_320_ = lean_unsigned_to_nat(0u);
v___x_321_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
lean_ctor_set(v___x_321_, 1, v___x_320_);
lean_ctor_set(v___x_321_, 2, v___x_320_);
lean_ctor_set(v___x_321_, 3, v___x_320_);
lean_ctor_set(v___x_321_, 4, v___x_319_);
lean_ctor_set(v___x_321_, 5, v___x_319_);
lean_ctor_set(v___x_321_, 6, v___x_319_);
lean_ctor_set(v___x_321_, 7, v___x_319_);
lean_ctor_set(v___x_321_, 8, v___x_319_);
lean_ctor_set(v___x_321_, 9, v___x_319_);
lean_ctor_set(v___x_321_, 10, v___x_319_);
return v___x_321_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_322_ = lean_unsigned_to_nat(32u);
v___x_323_ = lean_mk_empty_array_with_capacity(v___x_322_);
v___x_324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_324_, 0, v___x_323_);
return v___x_324_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__4(void){
_start:
{
size_t v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_325_ = ((size_t)5ULL);
v___x_326_ = lean_unsigned_to_nat(0u);
v___x_327_ = lean_unsigned_to_nat(32u);
v___x_328_ = lean_mk_empty_array_with_capacity(v___x_327_);
v___x_329_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__3);
v___x_330_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_330_, 0, v___x_329_);
lean_ctor_set(v___x_330_, 1, v___x_328_);
lean_ctor_set(v___x_330_, 2, v___x_326_);
lean_ctor_set(v___x_330_, 3, v___x_326_);
lean_ctor_set_usize(v___x_330_, 4, v___x_325_);
return v___x_330_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_331_ = lean_box(1);
v___x_332_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__4);
v___x_333_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1);
v___x_334_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
lean_ctor_set(v___x_334_, 1, v___x_332_);
lean_ctor_set(v___x_334_, 2, v___x_331_);
return v___x_334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(lean_object* v_msgData_335_, lean_object* v___y_336_, lean_object* v___y_337_){
_start:
{
lean_object* v___x_339_; lean_object* v_toCold_340_; lean_object* v_env_341_; lean_object* v_options_342_; uint8_t v___x_343_; lean_object* v_env_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; uint8_t v_tag_349_; 
v___x_339_ = lean_st_ref_get(v___y_337_);
v_toCold_340_ = lean_ctor_get(v___y_336_, 0);
v_env_341_ = lean_ctor_get(v___x_339_, 0);
lean_inc_ref(v_env_341_);
lean_dec(v___x_339_);
v_options_342_ = lean_ctor_get(v_toCold_340_, 2);
v___x_343_ = 0;
v_env_344_ = l_Lean_Environment_setRecordingDeps(v_env_341_, v___x_343_);
v___x_345_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__2);
v___x_346_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__5);
lean_inc_ref(v_options_342_);
v___x_347_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_347_, 0, v_env_344_);
lean_ctor_set(v___x_347_, 1, v___x_345_);
lean_ctor_set(v___x_347_, 2, v___x_346_);
lean_ctor_set(v___x_347_, 3, v_options_342_);
v___x_348_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_348_, 0, v___x_347_);
lean_ctor_set(v___x_348_, 1, v_msgData_335_);
v_tag_349_ = 0;
struct lean_results_1 _res = {v___x_348_, v_tag_349_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___boxed(lean_object* v_msgData_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
lean_object* v_res_354_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(v_msgData_350_, v___y_351_, v___y_352_);
v_res_354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_354_, 0, _res.v0);
}
lean_dec(v___y_352_);
lean_dec_ref(v___y_351_);
return v_res_354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(lean_object* v_msg_355_, lean_object* v___y_356_, lean_object* v___y_357_){
_start:
{
lean_object* v_ref_359_; lean_object* v___y_360_; uint8_t v___y_361_; lean_object* v___x_362_; uint8_t v_tag_363_; 
v_ref_359_ = lean_ctor_get(v___y_356_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(v_msg_355_, v___y_356_, v___y_357_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
lean_inc(v_ref_359_);
v___x_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_362_, 0, v_ref_359_);
lean_ctor_set(v___x_362_, 1, v___y_360_);
v_tag_363_ = 1;
struct lean_results_1 _res = {v___x_362_, v_tag_363_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg___boxed(lean_object* v_msg_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_){
_start:
{
lean_object* v_res_368_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v_msg_364_, v___y_365_, v___y_366_);
v_res_368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_368_, 0, _res.v0);
}
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
return v_res_368_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1(void){
_start:
{
lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_370_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__0));
v___x_371_ = l_Lean_stringToMessageData(v___x_370_);
return v___x_371_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3(void){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_373_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__2));
v___x_374_ = l_Lean_stringToMessageData(v___x_373_);
return v___x_374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedAttributeImpl_default___lam__2(lean_object* v___x_375_, lean_object* v_decl_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
lean_object* v_name_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; 
v_name_380_ = lean_ctor_get(v___x_375_, 1);
lean_inc(v_name_380_);
lean_dec_ref(v___x_375_);
v___x_381_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_382_ = l_Lean_MessageData_ofName(v_name_380_);
v___x_383_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_383_, 0, v___x_381_);
lean_ctor_set(v___x_383_, 1, v___x_382_);
v___x_384_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_385_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_385_, 0, v___x_383_);
lean_ctor_set(v___x_385_, 1, v___x_384_);
return l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_385_, v___y_377_, v___y_378_);
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2___boxed(lean_object* v___x_388_, lean_object* v_decl_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v_res_393_; 
{
struct lean_results_1 _res = l_Lean_instInhabitedAttributeImpl_default___lam__2(v___x_388_, v_decl_389_, v___y_390_, v___y_391_);
v_res_393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_393_, 0, _res.v0);
}
lean_dec(v___y_391_);
lean_dec_ref(v___y_390_);
lean_dec(v_decl_389_);
return v_res_393_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0(lean_object* v_00_u03b1_404_, lean_object* v_msg_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
return l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v_msg_405_, v___y_406_, v___y_407_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___boxed(lean_object* v_00_u03b1_411_, lean_object* v_msg_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
lean_object* v_res_416_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0(v_00_u03b1_411_, v_msg_412_, v___y_413_, v___y_414_);
v_res_416_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_416_, 0, _res.v0);
}
lean_dec(v___y_414_);
lean_dec_ref(v___y_413_);
return v_res_416_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_418_ = lean_box(0);
v___x_419_ = lean_unsigned_to_nat(16u);
v___x_420_ = lean_mk_array(v___x_419_, v___x_418_);
return v___x_420_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_421_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_422_ = lean_unsigned_to_nat(0u);
v___x_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
lean_ctor_set(v___x_423_, 1, v___x_421_);
return v___x_423_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; uint8_t v_tag_427_; 
v___x_425_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_426_ = lean_st_mk_ref(v___x_425_);
v_tag_427_ = 0;
struct lean_results_1 _res = {v___x_426_, v_tag_427_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2____boxed(lean_object* v_a_428_){
_start:
{
lean_object* v_res_429_; 
{
struct lean_results_1 _res = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_();
v_res_429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_429_, 0, _res.v0);
}
return v_res_429_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(lean_object* v_a_430_, lean_object* v_x_431_){
_start:
{
if (!lean_is_scalar(v_x_431_))
{
lean_object* v_key_433_; lean_object* v_tail_434_; uint8_t v___x_435_; 
v_key_433_ = lean_ctor_get(v_x_431_, 0);
v_tail_434_ = lean_ctor_get(v_x_431_, 2);
v___x_435_ = lean_name_eq(v_key_433_, v_a_430_);
if (v___x_435_ == 0)
{
v_x_431_ = v_tail_434_;
goto _start;
}
else
{
return v___x_435_;
}
}
else
{
uint8_t v___x_432_; 
v___x_432_ = 0;
return v___x_432_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg___boxed(lean_object* v_a_437_, lean_object* v_x_438_){
_start:
{
uint8_t v_res_439_; lean_object* v_r_440_; 
v_res_439_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_437_, v_x_438_);
lean_dec(v_x_438_);
lean_dec(v_a_437_);
v_r_440_ = lean_box(v_res_439_);
return v_r_440_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(lean_object* v_m_441_, lean_object* v_a_442_){
_start:
{
lean_object* v_buckets_443_; lean_object* v___x_444_; uint64_t v___y_446_; 
v_buckets_443_ = lean_ctor_get(v_m_441_, 1);
v___x_444_ = lean_array_get_size(v_buckets_443_);
if (lean_obj_tag(v_a_442_) == 0)
{
uint64_t v___x_460_; 
v___x_460_ = 1723ULL;
v___y_446_ = v___x_460_;
goto v___jp_445_;
}
else
{
uint64_t v_hash_461_; 
v_hash_461_ = lean_ctor_get_uint64(v_a_442_, sizeof(void*)*2);
v___y_446_ = v_hash_461_;
goto v___jp_445_;
}
v___jp_445_:
{
uint64_t v___x_447_; uint64_t v___x_448_; uint64_t v_fold_449_; uint64_t v___x_450_; uint64_t v___x_451_; uint64_t v___x_452_; size_t v___x_453_; size_t v___x_454_; size_t v___x_455_; size_t v___x_456_; size_t v___x_457_; lean_object* v___x_458_; uint8_t v___x_459_; 
v___x_447_ = 32ULL;
v___x_448_ = lean_uint64_shift_right(v___y_446_, v___x_447_);
v_fold_449_ = lean_uint64_xor(v___y_446_, v___x_448_);
v___x_450_ = 16ULL;
v___x_451_ = lean_uint64_shift_right(v_fold_449_, v___x_450_);
v___x_452_ = lean_uint64_xor(v_fold_449_, v___x_451_);
v___x_453_ = lean_uint64_to_usize(v___x_452_);
v___x_454_ = lean_usize_of_nat(v___x_444_);
v___x_455_ = ((size_t)1ULL);
v___x_456_ = lean_usize_sub(v___x_454_, v___x_455_);
v___x_457_ = lean_usize_land(v___x_453_, v___x_456_);
v___x_458_ = lean_array_uget_borrowed(v_buckets_443_, v___x_457_);
v___x_459_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_442_, v___x_458_);
return v___x_459_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg___boxed(lean_object* v_m_462_, lean_object* v_a_463_){
_start:
{
uint8_t v_res_464_; lean_object* v_r_465_; 
v_res_464_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_m_462_, v_a_463_);
lean_dec(v_a_463_);
lean_dec_ref(v_m_462_);
v_r_465_ = lean_box(v_res_464_);
return v_r_465_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(lean_object* v_a_466_, lean_object* v_b_467_, lean_object* v_x_468_){
_start:
{
if (!lean_is_scalar(v_x_468_))
{
lean_object* v_key_469_; lean_object* v_value_470_; lean_object* v_tail_471_; lean_object* v___x_473_; uint8_t v_isShared_474_; uint8_t v_isSharedCheck_483_; 
v_key_469_ = lean_ctor_get(v_x_468_, 0);
v_value_470_ = lean_ctor_get(v_x_468_, 1);
v_tail_471_ = lean_ctor_get(v_x_468_, 2);
v_isSharedCheck_483_ = !lean_is_exclusive(v_x_468_);
if (v_isSharedCheck_483_ == 0)
{
v___x_473_ = v_x_468_;
v_isShared_474_ = v_isSharedCheck_483_;
goto v_resetjp_472_;
}
else
{
lean_inc(v_tail_471_);
lean_inc(v_value_470_);
lean_inc(v_key_469_);
lean_dec(v_x_468_);
v___x_473_ = lean_box(0);
v_isShared_474_ = v_isSharedCheck_483_;
goto v_resetjp_472_;
}
v_resetjp_472_:
{
uint8_t v___x_475_; 
v___x_475_ = lean_name_eq(v_key_469_, v_a_466_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; lean_object* v___x_478_; 
v___x_476_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(v_a_466_, v_b_467_, v_tail_471_);
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 2, v___x_476_);
v___x_478_ = v___x_473_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v_key_469_);
lean_ctor_set(v_reuseFailAlloc_479_, 1, v_value_470_);
lean_ctor_set(v_reuseFailAlloc_479_, 2, v___x_476_);
v___x_478_ = v_reuseFailAlloc_479_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
return v___x_478_;
}
}
else
{
lean_object* v___x_481_; 
lean_dec(v_value_470_);
lean_dec(v_key_469_);
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 1, v_b_467_);
lean_ctor_set(v___x_473_, 0, v_a_466_);
v___x_481_ = v___x_473_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_482_; 
v_reuseFailAlloc_482_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_482_, 0, v_a_466_);
lean_ctor_set(v_reuseFailAlloc_482_, 1, v_b_467_);
lean_ctor_set(v_reuseFailAlloc_482_, 2, v_tail_471_);
v___x_481_ = v_reuseFailAlloc_482_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
return v___x_481_;
}
}
}
}
else
{
lean_dec(v_b_467_);
lean_dec(v_a_466_);
return v_x_468_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_484_, lean_object* v_x_485_){
_start:
{
if (!lean_is_scalar(v_x_485_))
{
lean_object* v_key_486_; lean_object* v_value_487_; lean_object* v_tail_488_; lean_object* v___x_490_; uint8_t v_isShared_491_; uint8_t v_isSharedCheck_514_; 
v_key_486_ = lean_ctor_get(v_x_485_, 0);
v_value_487_ = lean_ctor_get(v_x_485_, 1);
v_tail_488_ = lean_ctor_get(v_x_485_, 2);
v_isSharedCheck_514_ = !lean_is_exclusive(v_x_485_);
if (v_isSharedCheck_514_ == 0)
{
v___x_490_ = v_x_485_;
v_isShared_491_ = v_isSharedCheck_514_;
goto v_resetjp_489_;
}
else
{
lean_inc(v_tail_488_);
lean_inc(v_value_487_);
lean_inc(v_key_486_);
lean_dec(v_x_485_);
v___x_490_ = lean_box(0);
v_isShared_491_ = v_isSharedCheck_514_;
goto v_resetjp_489_;
}
v_resetjp_489_:
{
lean_object* v___x_492_; uint64_t v___y_494_; 
v___x_492_ = lean_array_get_size(v_x_484_);
if (lean_obj_tag(v_key_486_) == 0)
{
uint64_t v___x_512_; 
v___x_512_ = 1723ULL;
v___y_494_ = v___x_512_;
goto v___jp_493_;
}
else
{
uint64_t v_hash_513_; 
v_hash_513_ = lean_ctor_get_uint64(v_key_486_, sizeof(void*)*2);
v___y_494_ = v_hash_513_;
goto v___jp_493_;
}
v___jp_493_:
{
uint64_t v___x_495_; uint64_t v___x_496_; uint64_t v_fold_497_; uint64_t v___x_498_; uint64_t v___x_499_; uint64_t v___x_500_; size_t v___x_501_; size_t v___x_502_; size_t v___x_503_; size_t v___x_504_; size_t v___x_505_; lean_object* v___x_506_; lean_object* v___x_508_; 
v___x_495_ = 32ULL;
v___x_496_ = lean_uint64_shift_right(v___y_494_, v___x_495_);
v_fold_497_ = lean_uint64_xor(v___y_494_, v___x_496_);
v___x_498_ = 16ULL;
v___x_499_ = lean_uint64_shift_right(v_fold_497_, v___x_498_);
v___x_500_ = lean_uint64_xor(v_fold_497_, v___x_499_);
v___x_501_ = lean_uint64_to_usize(v___x_500_);
v___x_502_ = lean_usize_of_nat(v___x_492_);
v___x_503_ = ((size_t)1ULL);
v___x_504_ = lean_usize_sub(v___x_502_, v___x_503_);
v___x_505_ = lean_usize_land(v___x_501_, v___x_504_);
v___x_506_ = lean_array_uget_borrowed(v_x_484_, v___x_505_);
lean_inc(v___x_506_);
if (v_isShared_491_ == 0)
{
lean_ctor_set(v___x_490_, 2, v___x_506_);
v___x_508_ = v___x_490_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v_key_486_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v_value_487_);
lean_ctor_set(v_reuseFailAlloc_511_, 2, v___x_506_);
v___x_508_ = v_reuseFailAlloc_511_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
lean_object* v___x_509_; 
v___x_509_ = lean_array_uset(v_x_484_, v___x_505_, v___x_508_);
v_x_484_ = v___x_509_;
v_x_485_ = v_tail_488_;
goto _start;
}
}
}
}
else
{
return v_x_484_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3___redArg(lean_object* v_i_515_, lean_object* v_source_516_, lean_object* v_target_517_){
_start:
{
lean_object* v___x_518_; uint8_t v___x_519_; 
v___x_518_ = lean_array_get_size(v_source_516_);
v___x_519_ = lean_nat_dec_lt(v_i_515_, v___x_518_);
if (v___x_519_ == 0)
{
lean_dec_ref(v_source_516_);
lean_dec(v_i_515_);
return v_target_517_;
}
else
{
lean_object* v_xs_520_; lean_object* v_es_521_; lean_object* v___x_522_; lean_object* v_source_523_; lean_object* v_target_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
v_xs_520_ = lean_ensure_exclusive_array(v_source_516_);
v_es_521_ = lean_array_fget_borrowed(v_xs_520_, v_i_515_);
v___x_522_ = lean_box(0);
v_source_523_ = lean_array_fset_exclusive_no_dec(v_xs_520_, v_i_515_, v___x_522_);
v_target_524_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(v_target_517_, v_es_521_);
v___x_525_ = lean_unsigned_to_nat(1u);
v___x_526_ = lean_nat_add(v_i_515_, v___x_525_);
lean_dec(v_i_515_);
v_i_515_ = v___x_526_;
v_source_516_ = v_source_523_;
v_target_517_ = v_target_524_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(lean_object* v_data_528_){
_start:
{
lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v_nbuckets_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_529_ = lean_array_get_size(v_data_528_);
v___x_530_ = lean_unsigned_to_nat(2u);
v_nbuckets_531_ = lean_nat_mul(v___x_529_, v___x_530_);
v___x_532_ = lean_unsigned_to_nat(0u);
v___x_533_ = lean_box(0);
v___x_534_ = lean_mk_array(v_nbuckets_531_, v___x_533_);
v___x_535_ = lean_array_propagate_mark(v_data_528_, v___x_534_);
v___x_536_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3___redArg(v___x_532_, v_data_528_, v___x_535_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(lean_object* v_m_537_, lean_object* v_a_538_, lean_object* v_b_539_){
_start:
{
lean_object* v_size_540_; lean_object* v_buckets_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_587_; 
v_size_540_ = lean_ctor_get(v_m_537_, 0);
v_buckets_541_ = lean_ctor_get(v_m_537_, 1);
v_isSharedCheck_587_ = !lean_is_exclusive(v_m_537_);
if (v_isSharedCheck_587_ == 0)
{
v___x_543_ = v_m_537_;
v_isShared_544_ = v_isSharedCheck_587_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_buckets_541_);
lean_inc(v_size_540_);
lean_dec(v_m_537_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_587_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_545_; uint64_t v___y_547_; 
v___x_545_ = lean_array_get_size(v_buckets_541_);
if (lean_obj_tag(v_a_538_) == 0)
{
uint64_t v___x_585_; 
v___x_585_ = 1723ULL;
v___y_547_ = v___x_585_;
goto v___jp_546_;
}
else
{
uint64_t v_hash_586_; 
v_hash_586_ = lean_ctor_get_uint64(v_a_538_, sizeof(void*)*2);
v___y_547_ = v_hash_586_;
goto v___jp_546_;
}
v___jp_546_:
{
uint64_t v___x_548_; uint64_t v___x_549_; uint64_t v_fold_550_; uint64_t v___x_551_; uint64_t v___x_552_; uint64_t v___x_553_; size_t v___x_554_; size_t v___x_555_; size_t v___x_556_; size_t v___x_557_; size_t v___x_558_; lean_object* v_bkt_559_; uint8_t v___x_560_; 
v___x_548_ = 32ULL;
v___x_549_ = lean_uint64_shift_right(v___y_547_, v___x_548_);
v_fold_550_ = lean_uint64_xor(v___y_547_, v___x_549_);
v___x_551_ = 16ULL;
v___x_552_ = lean_uint64_shift_right(v_fold_550_, v___x_551_);
v___x_553_ = lean_uint64_xor(v_fold_550_, v___x_552_);
v___x_554_ = lean_uint64_to_usize(v___x_553_);
v___x_555_ = lean_usize_of_nat(v___x_545_);
v___x_556_ = ((size_t)1ULL);
v___x_557_ = lean_usize_sub(v___x_555_, v___x_556_);
v___x_558_ = lean_usize_land(v___x_554_, v___x_557_);
v_bkt_559_ = lean_array_uget_borrowed(v_buckets_541_, v___x_558_);
v___x_560_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_538_, v_bkt_559_);
if (v___x_560_ == 0)
{
lean_object* v___x_561_; lean_object* v_size_x27_562_; lean_object* v___x_563_; lean_object* v_buckets_x27_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; uint8_t v___x_570_; 
v___x_561_ = lean_unsigned_to_nat(1u);
v_size_x27_562_ = lean_nat_add(v_size_540_, v___x_561_);
lean_dec(v_size_540_);
lean_inc(v_bkt_559_);
v___x_563_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_563_, 0, v_a_538_);
lean_ctor_set(v___x_563_, 1, v_b_539_);
lean_ctor_set(v___x_563_, 2, v_bkt_559_);
v_buckets_x27_564_ = lean_array_uset(v_buckets_541_, v___x_558_, v___x_563_);
v___x_565_ = lean_unsigned_to_nat(4u);
v___x_566_ = lean_nat_mul(v_size_x27_562_, v___x_565_);
v___x_567_ = lean_unsigned_to_nat(3u);
v___x_568_ = lean_nat_div(v___x_566_, v___x_567_);
lean_dec(v___x_566_);
v___x_569_ = lean_array_get_size(v_buckets_x27_564_);
v___x_570_ = lean_nat_dec_le(v___x_568_, v___x_569_);
lean_dec(v___x_568_);
if (v___x_570_ == 0)
{
lean_object* v_val_571_; lean_object* v___x_573_; 
v_val_571_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(v_buckets_x27_564_);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 1, v_val_571_);
lean_ctor_set(v___x_543_, 0, v_size_x27_562_);
v___x_573_ = v___x_543_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_574_; 
v_reuseFailAlloc_574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_574_, 0, v_size_x27_562_);
lean_ctor_set(v_reuseFailAlloc_574_, 1, v_val_571_);
v___x_573_ = v_reuseFailAlloc_574_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
return v___x_573_;
}
}
else
{
lean_object* v___x_576_; 
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 1, v_buckets_x27_564_);
lean_ctor_set(v___x_543_, 0, v_size_x27_562_);
v___x_576_ = v___x_543_;
goto v_reusejp_575_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v_size_x27_562_);
lean_ctor_set(v_reuseFailAlloc_577_, 1, v_buckets_x27_564_);
v___x_576_ = v_reuseFailAlloc_577_;
goto v_reusejp_575_;
}
v_reusejp_575_:
{
return v___x_576_;
}
}
}
else
{
lean_object* v___x_578_; lean_object* v_buckets_x27_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_583_; 
lean_inc(v_bkt_559_);
v___x_578_ = lean_box(0);
v_buckets_x27_579_ = lean_array_uset(v_buckets_541_, v___x_558_, v___x_578_);
v___x_580_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(v_a_538_, v_b_539_, v_bkt_559_);
v___x_581_ = lean_array_uset(v_buckets_x27_579_, v___x_558_, v___x_580_);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 1, v___x_581_);
v___x_583_ = v___x_543_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v_size_540_);
lean_ctor_set(v_reuseFailAlloc_584_, 1, v___x_581_);
v___x_583_ = v_reuseFailAlloc_584_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
return v___x_583_;
}
}
}
}
}
}
static lean_object* _init_l_Lean_registerBuiltinAttribute___closed__1(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_589_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__0));
v___x_590_ = lean_mk_io_user_error(v___x_589_);
return v___x_590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerBuiltinAttribute(lean_object* v_attr_593_){
_start:
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v_toAttributeImplCore_597_; lean_object* v_name_598_; uint8_t v___x_599_; 
v___x_595_ = l_Lean_attributeMapRef;
v___x_596_ = lean_st_ref_get(v___x_595_);
v_toAttributeImplCore_597_ = lean_ctor_get(v_attr_593_, 0);
v_name_598_ = lean_ctor_get(v_toAttributeImplCore_597_, 1);
lean_inc(v_name_598_);
v___x_599_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_596_, v_name_598_);
lean_dec(v___x_596_);
if (v___x_599_ == 0)
{
uint8_t v___x_600_; 
v___x_600_ = l_Lean_initializing();
if (v___x_600_ == 0)
{
lean_object* v___x_601_; uint8_t v_tag_602_; 
lean_dec(v_name_598_);
lean_dec_ref(v_attr_593_);
v___x_601_ = lean_obj_once(&l_Lean_registerBuiltinAttribute___closed__1, &l_Lean_registerBuiltinAttribute___closed__1_once, _init_l_Lean_registerBuiltinAttribute___closed__1);
v_tag_602_ = 1;
struct lean_results_1 _res = {v___x_601_, v_tag_602_};
return _res;
}
else
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; uint8_t v_tag_606_; 
v___x_603_ = lean_st_ref_take(v___x_595_);
v___x_604_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v___x_603_, v_name_598_, v_attr_593_);
v___x_605_ = lean_st_ref_put(v___x_595_, v___x_604_);
v_tag_606_ = 0;
struct lean_results_1 _res = {v___x_605_, v_tag_606_};
return _res;
}
}
else
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; uint8_t v_tag_613_; 
lean_dec_ref(v_attr_593_);
v___x_607_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__2));
v___x_608_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_598_, v___x_599_);
v___x_609_ = lean_string_append(v___x_607_, v___x_608_);
lean_dec_ref(v___x_608_);
v___x_610_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__3));
v___x_611_ = lean_string_append(v___x_609_, v___x_610_);
v___x_612_ = lean_mk_io_user_error(v___x_611_);
v_tag_613_ = 1;
struct lean_results_1 _res = {v___x_612_, v_tag_613_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerBuiltinAttribute___boxed(lean_object* v_attr_614_, lean_object* v_a_615_){
_start:
{
lean_object* v_res_616_; 
{
struct lean_results_1 _res = l_Lean_registerBuiltinAttribute(v_attr_614_);
v_res_616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_616_, 0, _res.v0);
}
return v_res_616_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0(lean_object* v_00_u03b2_617_, lean_object* v_m_618_, lean_object* v_a_619_){
_start:
{
uint8_t v___x_620_; 
v___x_620_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_m_618_, v_a_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___boxed(lean_object* v_00_u03b2_621_, lean_object* v_m_622_, lean_object* v_a_623_){
_start:
{
uint8_t v_res_624_; lean_object* v_r_625_; 
v_res_624_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0(v_00_u03b2_621_, v_m_622_, v_a_623_);
lean_dec(v_a_623_);
lean_dec_ref(v_m_622_);
v_r_625_ = lean_box(v_res_624_);
return v_r_625_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1(lean_object* v_00_u03b2_626_, lean_object* v_m_627_, lean_object* v_a_628_, lean_object* v_b_629_){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_m_627_, v_a_628_, v_b_629_);
return v___x_630_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0(lean_object* v_00_u03b2_631_, lean_object* v_a_632_, lean_object* v_x_633_){
_start:
{
uint8_t v___x_634_; 
v___x_634_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_632_, v_x_633_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___boxed(lean_object* v_00_u03b2_635_, lean_object* v_a_636_, lean_object* v_x_637_){
_start:
{
uint8_t v_res_638_; lean_object* v_r_639_; 
v_res_638_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0(v_00_u03b2_635_, v_a_636_, v_x_637_);
lean_dec(v_x_637_);
lean_dec(v_a_636_);
v_r_639_ = lean_box(v_res_638_);
return v_r_639_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2(lean_object* v_00_u03b2_640_, lean_object* v_data_641_){
_start:
{
lean_object* v___x_642_; 
v___x_642_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(v_data_641_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3(lean_object* v_00_u03b2_643_, lean_object* v_a_644_, lean_object* v_b_645_, lean_object* v_x_646_){
_start:
{
lean_object* v___x_647_; 
v___x_647_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(v_a_644_, v_b_645_, v_x_646_);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_648_, lean_object* v_i_649_, lean_object* v_source_650_, lean_object* v_target_651_){
_start:
{
lean_object* v___x_652_; 
v___x_652_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3___redArg(v_i_649_, v_source_650_, v_target_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_653_, lean_object* v_x_654_, lean_object* v_x_655_){
_start:
{
lean_object* v___x_656_; 
v___x_656_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(v_x_654_, v_x_655_);
return v___x_656_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_658_; lean_object* v___x_659_; uint8_t v_tag_660_; 
v___x_658_ = lean_box(1);
v___x_659_ = lean_st_mk_ref(v___x_658_);
v_tag_660_ = 0;
struct lean_results_1 _res = {v___x_659_, v_tag_660_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2____boxed(lean_object* v_a_661_){
_start:
{
lean_object* v_res_662_; 
{
struct lean_results_1 _res = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2_();
v_res_662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_662_, 0, _res.v0);
}
return v_res_662_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerAutomationAttr(lean_object* v_attrName_663_, lean_object* v_isGuardedBy_664_){
_start:
{
lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; uint8_t v_tag_670_; 
v___x_666_ = l_Lean_automationAttrsRef;
v___x_667_ = lean_st_ref_take(v___x_666_);
v___x_668_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_attrName_663_, v_isGuardedBy_664_, v___x_667_);
v___x_669_ = lean_st_ref_put(v___x_666_, v___x_668_);
v_tag_670_ = 0;
struct lean_results_1 _res = {v___x_669_, v_tag_670_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAutomationAttr___boxed(lean_object* v_attrName_671_, lean_object* v_isGuardedBy_672_, lean_object* v_a_673_){
_start:
{
lean_object* v_res_674_; 
{
struct lean_results_1 _res = l_Lean_registerAutomationAttr(v_attrName_671_, v_isGuardedBy_672_);
v_res_674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_674_, 0, _res.v0);
}
return v_res_674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isAutomationAttr(lean_object* v_attrName_675_){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; uint8_t v___x_679_; uint8_t v_tag_680_; lean_object* v___x_681_; 
v___x_677_ = l_Lean_automationAttrsRef;
v___x_678_ = lean_st_ref_get(v___x_677_);
v___x_679_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_attrName_675_, v___x_678_);
lean_dec(v___x_678_);
v_tag_680_ = 0;
v___x_681_ = lean_box(v___x_679_);
struct lean_results_1 _res = {v___x_681_, v_tag_680_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttr___boxed(lean_object* v_attrName_682_, lean_object* v_a_683_){
_start:
{
lean_object* v_res_684_; 
{
struct lean_results_1 _res = l_Lean_isAutomationAttr(v_attrName_682_);
v_res_684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_684_, 0, _res.v0);
}
lean_dec(v_attrName_682_);
return v_res_684_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isAutomationAttrGuardedBy(lean_object* v_attrName_685_, lean_object* v_p_686_, lean_object* v_declName_687_, lean_object* v_stx_688_, lean_object* v_a_689_, lean_object* v_a_690_){
_start:
{
lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_692_ = l_Lean_automationAttrsRef;
v___x_693_ = lean_st_ref_get(v___x_692_);
v___x_694_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_693_, v_attrName_685_);
lean_dec(v___x_693_);
if (lean_obj_tag(v___x_694_) == 1)
{
lean_object* v_val_695_; lean_object* v___x_696_; 
v_val_695_ = lean_ctor_get(v___x_694_, 0);
lean_inc(v_val_695_);
lean_dec_ref_known(v___x_694_, 1);
lean_inc(v_a_690_);
lean_inc_ref(v_a_689_);
v___x_696_ = lean_apply_6(v_val_695_, v_p_686_, v_declName_687_, v_stx_688_, v_a_689_, v_a_690_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_696_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_696_);
lean_dec_ref(v___x_696_);
return _res;
}
else
{
uint8_t v___x_697_; uint8_t v_tag_698_; lean_object* v___x_699_; 
lean_dec(v___x_694_);
lean_dec(v_stx_688_);
lean_dec(v_declName_687_);
lean_dec_ref(v_p_686_);
v___x_697_ = 0;
v_tag_698_ = 0;
v___x_699_ = lean_box(v___x_697_);
struct lean_results_1 _res = {v___x_699_, v_tag_698_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttrGuardedBy___boxed(lean_object* v_attrName_700_, lean_object* v_p_701_, lean_object* v_declName_702_, lean_object* v_stx_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_){
_start:
{
lean_object* v_res_707_; 
{
struct lean_results_1 _res = l_Lean_isAutomationAttrGuardedBy(v_attrName_700_, v_p_701_, v_declName_702_, v_stx_703_, v_a_704_, v_a_705_);
v_res_707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_707_, 0, _res.v0);
}
lean_dec(v_a_705_);
lean_dec_ref(v_a_704_);
lean_dec(v_attrName_700_);
return v_res_707_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(lean_object* v_ref_708_, lean_object* v_msg_709_, lean_object* v___y_710_, lean_object* v___y_711_){
_start:
{
lean_object* v_toCold_713_; lean_object* v_currRecDepth_714_; lean_object* v_ref_715_; uint16_t v_optionFlags_716_; uint8_t v_suppressElabErrors_717_; uint8_t v_checkDeprecated_718_; uint8_t v_isRecordingDeps_719_; lean_object* v_ref_720_; lean_object* v___x_721_; lean_object* v___y_722_; uint8_t v___y_723_; 
v_toCold_713_ = lean_ctor_get(v___y_710_, 0);
v_currRecDepth_714_ = lean_ctor_get(v___y_710_, 1);
v_ref_715_ = lean_ctor_get(v___y_710_, 2);
v_optionFlags_716_ = lean_ctor_get_uint16(v___y_710_, sizeof(void*)*3);
v_suppressElabErrors_717_ = lean_ctor_get_uint8(v___y_710_, sizeof(void*)*3 + 2);
v_checkDeprecated_718_ = lean_ctor_get_uint8(v___y_710_, sizeof(void*)*3 + 3);
v_isRecordingDeps_719_ = lean_ctor_get_uint8(v___y_710_, sizeof(void*)*3 + 4);
v_ref_720_ = l_Lean_replaceRef(v_ref_708_, v_ref_715_);
lean_inc(v_currRecDepth_714_);
lean_inc_ref(v_toCold_713_);
v___x_721_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_721_, 0, v_toCold_713_);
lean_ctor_set(v___x_721_, 1, v_currRecDepth_714_);
lean_ctor_set(v___x_721_, 2, v_ref_720_);
lean_ctor_set_uint16(v___x_721_, sizeof(void*)*3, v_optionFlags_716_);
lean_ctor_set_uint8(v___x_721_, sizeof(void*)*3 + 2, v_suppressElabErrors_717_);
lean_ctor_set_uint8(v___x_721_, sizeof(void*)*3 + 3, v_checkDeprecated_718_);
lean_ctor_set_uint8(v___x_721_, sizeof(void*)*3 + 4, v_isRecordingDeps_719_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v_msg_709_, v___x_721_, v___y_711_);
v___y_722_ = _res.v0;
v___y_723_ = _res.v1;
}
lean_dec_ref_known(v___x_721_, 3);
struct lean_results_1 _res = {v___y_722_, v___y_723_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg___boxed(lean_object* v_ref_724_, lean_object* v_msg_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v_res_729_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_ref_724_, v_msg_725_, v___y_726_, v___y_727_);
v_res_729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_729_, 0, _res.v0);
}
lean_dec(v___y_727_);
lean_dec_ref(v___y_726_);
lean_dec(v_ref_724_);
return v_res_729_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_ensureNoArgs___closed__4(void){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_738_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__3));
v___x_739_ = l_Lean_stringToMessageData(v___x_738_);
return v___x_739_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_Builtin_ensureNoArgs(lean_object* v_stx_746_, lean_object* v_a_747_, lean_object* v_a_748_){
_start:
{
lean_object* v___x_750_; lean_object* v___x_761_; uint8_t v___x_762_; 
lean_inc(v_stx_746_);
v___x_750_ = l_Lean_Syntax_getKind(v_stx_746_);
v___x_761_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__6));
v___x_762_ = lean_name_eq(v___x_750_, v___x_761_);
if (v___x_762_ == 0)
{
goto v___jp_751_;
}
else
{
lean_object* v___x_763_; lean_object* v___x_764_; uint8_t v___x_765_; 
v___x_763_ = lean_unsigned_to_nat(1u);
v___x_764_ = l_Lean_Syntax_getArg(v_stx_746_, v___x_763_);
v___x_765_ = l_Lean_Syntax_isNone(v___x_764_);
lean_dec(v___x_764_);
if (v___x_765_ == 0)
{
goto v___jp_751_;
}
else
{
lean_object* v___x_766_; lean_object* v___x_767_; uint8_t v___x_768_; 
v___x_766_ = lean_unsigned_to_nat(2u);
v___x_767_ = l_Lean_Syntax_getArg(v_stx_746_, v___x_766_);
v___x_768_ = l_Lean_Syntax_isNone(v___x_767_);
lean_dec(v___x_767_);
if (v___x_768_ == 0)
{
goto v___jp_751_;
}
else
{
lean_object* v___x_769_; uint8_t v_tag_770_; 
lean_dec(v___x_750_);
lean_dec(v_stx_746_);
v___x_769_ = lean_box(0);
v_tag_770_ = 0;
struct lean_results_1 _res = {v___x_769_, v_tag_770_};
return _res;
}
}
}
v___jp_751_:
{
lean_object* v___x_752_; uint8_t v___x_753_; 
v___x_752_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__2));
v___x_753_ = lean_name_eq(v___x_750_, v___x_752_);
lean_dec(v___x_750_);
if (v___x_753_ == 0)
{
if (lean_obj_tag(v_stx_746_) == 0)
{
lean_object* v___x_754_; uint8_t v_tag_755_; 
v___x_754_ = lean_box(0);
v_tag_755_ = 0;
struct lean_results_1 _res = {v___x_754_, v_tag_755_};
return _res;
}
else
{
lean_object* v___x_756_; lean_object* v___y_757_; uint8_t v___y_758_; 
v___x_756_ = lean_obj_once(&l_Lean_Attribute_Builtin_ensureNoArgs___closed__4, &l_Lean_Attribute_Builtin_ensureNoArgs___closed__4_once, _init_l_Lean_Attribute_Builtin_ensureNoArgs___closed__4);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_746_, v___x_756_, v_a_747_, v_a_748_);
v___y_757_ = _res.v0;
v___y_758_ = _res.v1;
}
lean_dec(v_stx_746_);
struct lean_results_1 _res = {v___y_757_, v___y_758_};
return _res;
}
}
else
{
lean_object* v___x_759_; uint8_t v_tag_760_; 
lean_dec(v_stx_746_);
v___x_759_ = lean_box(0);
v_tag_760_ = 0;
struct lean_results_1 _res = {v___x_759_, v_tag_760_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___boxed(lean_object* v_stx_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_){
_start:
{
lean_object* v_res_775_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_771_, v_a_772_, v_a_773_);
v_res_775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_775_, 0, _res.v0);
}
lean_dec(v_a_773_);
lean_dec_ref(v_a_772_);
return v_res_775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0(lean_object* v_00_u03b1_776_, lean_object* v_ref_777_, lean_object* v_msg_778_, lean_object* v___y_779_, lean_object* v___y_780_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_ref_777_, v_msg_778_, v___y_779_, v___y_780_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___boxed(lean_object* v_00_u03b1_784_, lean_object* v_ref_785_, lean_object* v_msg_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_){
_start:
{
lean_object* v_res_790_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0(v_00_u03b1_784_, v_ref_785_, v_msg_786_, v___y_787_, v___y_788_);
v_res_790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_790_, 0, _res.v0);
}
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
lean_dec(v_ref_785_);
return v_res_790_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_getIdent_x3f___closed__5(void){
_start:
{
lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_804_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent_x3f___closed__4));
v___x_805_ = l_Lean_stringToMessageData(v___x_804_);
return v___x_805_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_Builtin_getIdent_x3f(lean_object* v_stx_806_, lean_object* v_a_807_, lean_object* v_a_808_){
_start:
{
lean_object* v___x_818_; lean_object* v___x_819_; uint8_t v___x_820_; 
lean_inc(v_stx_806_);
v___x_818_ = l_Lean_Syntax_getKind(v_stx_806_);
v___x_819_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__6));
v___x_820_ = lean_name_eq(v___x_818_, v___x_819_);
if (v___x_820_ == 0)
{
lean_object* v___x_821_; uint8_t v___x_822_; 
v___x_821_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent_x3f___closed__1));
v___x_822_ = lean_name_eq(v___x_818_, v___x_821_);
if (v___x_822_ == 0)
{
lean_object* v___x_823_; uint8_t v___x_824_; 
v___x_823_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent_x3f___closed__3));
v___x_824_ = lean_name_eq(v___x_818_, v___x_823_);
lean_dec(v___x_818_);
if (v___x_824_ == 0)
{
lean_object* v___x_825_; lean_object* v___y_826_; uint8_t v___y_827_; 
v___x_825_ = lean_obj_once(&l_Lean_Attribute_Builtin_getIdent_x3f___closed__5, &l_Lean_Attribute_Builtin_getIdent_x3f___closed__5_once, _init_l_Lean_Attribute_Builtin_getIdent_x3f___closed__5);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_806_, v___x_825_, v_a_807_, v_a_808_);
v___y_826_ = _res.v0;
v___y_827_ = _res.v1;
}
lean_dec(v_stx_806_);
struct lean_results_1 _res = {v___y_826_, v___y_827_};
return _res;
}
else
{
goto v___jp_810_;
}
}
else
{
lean_dec(v___x_818_);
goto v___jp_810_;
}
}
else
{
lean_object* v___x_828_; lean_object* v___x_829_; uint8_t v___x_830_; 
lean_dec(v___x_818_);
v___x_828_ = lean_unsigned_to_nat(1u);
v___x_829_ = l_Lean_Syntax_getArg(v_stx_806_, v___x_828_);
lean_dec(v_stx_806_);
v___x_830_ = l_Lean_Syntax_isNone(v___x_829_);
if (v___x_830_ == 0)
{
lean_object* v___x_831_; lean_object* v___x_832_; uint8_t v___x_833_; 
v___x_831_ = lean_unsigned_to_nat(0u);
v___x_832_ = l_Lean_Syntax_getArg(v___x_829_, v___x_831_);
lean_dec(v___x_829_);
v___x_833_ = l_Lean_Syntax_isIdent(v___x_832_);
if (v___x_833_ == 0)
{
lean_dec(v___x_832_);
goto v___jp_815_;
}
else
{
lean_object* v___x_834_; uint8_t v_tag_835_; 
v___x_834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_834_, 0, v___x_832_);
v_tag_835_ = 0;
struct lean_results_1 _res = {v___x_834_, v_tag_835_};
return _res;
}
}
else
{
lean_dec(v___x_829_);
goto v___jp_815_;
}
}
v___jp_810_:
{
lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; uint8_t v_tag_814_; 
v___x_811_ = lean_unsigned_to_nat(1u);
v___x_812_ = l_Lean_Syntax_getArg(v_stx_806_, v___x_811_);
lean_dec(v_stx_806_);
v___x_813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_813_, 0, v___x_812_);
v_tag_814_ = 0;
struct lean_results_1 _res = {v___x_813_, v_tag_814_};
return _res;
}
v___jp_815_:
{
lean_object* v___x_816_; uint8_t v_tag_817_; 
v___x_816_ = lean_box(0);
v_tag_817_ = 0;
struct lean_results_1 _res = {v___x_816_, v_tag_817_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___boxed(lean_object* v_stx_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_){
_start:
{
lean_object* v_res_840_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_getIdent_x3f(v_stx_836_, v_a_837_, v_a_838_);
v_res_840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_840_, 0, _res.v0);
}
lean_dec(v_a_838_);
lean_dec_ref(v_a_837_);
return v_res_840_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_getIdent___closed__1(void){
_start:
{
lean_object* v___x_842_; lean_object* v___x_843_; 
v___x_842_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent___closed__0));
v___x_843_ = l_Lean_stringToMessageData(v___x_842_);
return v___x_843_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_Builtin_getIdent(lean_object* v_stx_844_, lean_object* v_a_845_, lean_object* v_a_846_){
_start:
{
lean_object* v___y_848_; uint8_t v___y_849_; 
lean_inc(v_stx_844_);
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_getIdent_x3f(v_stx_844_, v_a_845_, v_a_846_);
v___y_848_ = _res.v0;
v___y_849_ = _res.v1;
}
if (v___y_849_ == 0)
{
if (!lean_is_scalar(v___y_848_))
{
lean_object* v_val_856_; uint8_t v_tag_857_; 
lean_dec(v_stx_844_);
v_val_856_ = lean_ctor_get(v___y_848_, 0);
lean_inc(v_val_856_);
lean_dec_ref_known(v___y_848_, 1);
v_tag_857_ = 0;
struct lean_results_1 _res = {v_val_856_, v_tag_857_};
return _res;
}
else
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___y_854_; uint8_t v___y_855_; 
v___x_850_ = lean_obj_once(&l_Lean_Attribute_Builtin_getIdent___closed__1, &l_Lean_Attribute_Builtin_getIdent___closed__1_once, _init_l_Lean_Attribute_Builtin_getIdent___closed__1);
lean_inc(v_stx_844_);
v___x_851_ = l_Lean_MessageData_ofSyntax(v_stx_844_);
v___x_852_ = l_Lean_indentD(v___x_851_);
v___x_853_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_853_, 0, v___x_850_);
lean_ctor_set(v___x_853_, 1, v___x_852_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_844_, v___x_853_, v_a_845_, v_a_846_);
v___y_854_ = _res.v0;
v___y_855_ = _res.v1;
}
lean_dec(v_stx_844_);
struct lean_results_1 _res = {v___y_854_, v___y_855_};
return _res;
}
}
else
{
uint8_t v_tag_858_; 
lean_dec(v_stx_844_);
v_tag_858_ = 1;
struct lean_results_1 _res = {v___y_848_, v_tag_858_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent___boxed(lean_object* v_stx_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_){
_start:
{
lean_object* v_res_863_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_getIdent(v_stx_859_, v_a_860_, v_a_861_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec(v_a_861_);
lean_dec_ref(v_a_860_);
return v_res_863_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_Builtin_getId_x3f(lean_object* v_stx_864_, lean_object* v_a_865_, lean_object* v_a_866_){
_start:
{
lean_object* v___y_868_; uint8_t v___y_869_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_getIdent_x3f(v_stx_864_, v_a_865_, v_a_866_);
v___y_868_ = _res.v0;
v___y_869_ = _res.v1;
}
if (v___y_869_ == 0)
{
if (!lean_is_scalar(v___y_868_))
{
lean_object* v_val_872_; lean_object* v___x_874_; uint8_t v_isShared_875_; uint8_t v_isSharedCheck_881_; 
v_val_872_ = lean_ctor_get(v___y_868_, 0);
v_isSharedCheck_881_ = !lean_is_exclusive(v___y_868_);
if (v_isSharedCheck_881_ == 0)
{
v___x_874_ = v___y_868_;
v_isShared_875_ = v_isSharedCheck_881_;
goto v_resetjp_873_;
}
else
{
lean_inc(v_val_872_);
lean_dec(v___y_868_);
v___x_874_ = lean_box(0);
v_isShared_875_ = v_isSharedCheck_881_;
goto v_resetjp_873_;
}
v_resetjp_873_:
{
lean_object* v___x_876_; lean_object* v___x_878_; 
v___x_876_ = l_Lean_Syntax_getId(v_val_872_);
lean_dec(v_val_872_);
if (v_isShared_875_ == 0)
{
lean_ctor_set(v___x_874_, 0, v___x_876_);
v___x_878_ = v___x_874_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v___x_876_);
v___x_878_ = v_reuseFailAlloc_880_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
uint8_t v_tag_879_; 
v_tag_879_ = 0;
struct lean_results_1 _res = {v___x_878_, v_tag_879_};
return _res;
}
}
}
else
{
lean_object* v___x_870_; uint8_t v_tag_871_; 
v___x_870_ = lean_box(0);
v_tag_871_ = 0;
struct lean_results_1 _res = {v___x_870_, v_tag_871_};
return _res;
}
}
else
{
uint8_t v_tag_882_; 
v_tag_882_ = 1;
struct lean_results_1 _res = {v___y_868_, v_tag_882_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId_x3f___boxed(lean_object* v_stx_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_){
_start:
{
lean_object* v_res_887_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_getId_x3f(v_stx_883_, v_a_884_, v_a_885_);
v_res_887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_887_, 0, _res.v0);
}
lean_dec(v_a_885_);
lean_dec_ref(v_a_884_);
return v_res_887_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_Builtin_getId(lean_object* v_stx_888_, lean_object* v_a_889_, lean_object* v_a_890_){
_start:
{
lean_object* v___y_892_; uint8_t v___y_893_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_getIdent(v_stx_888_, v_a_889_, v_a_890_);
v___y_892_ = _res.v0;
v___y_893_ = _res.v1;
}
if (v___y_893_ == 0)
{
lean_object* v___x_894_; uint8_t v_tag_895_; 
v___x_894_ = l_Lean_Syntax_getId(v___y_892_);
lean_dec(v___y_892_);
v_tag_895_ = 0;
struct lean_results_1 _res = {v___x_894_, v_tag_895_};
return _res;
}
else
{
uint8_t v_tag_896_; 
v_tag_896_ = 1;
struct lean_results_1 _res = {v___y_892_, v_tag_896_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId___boxed(lean_object* v_stx_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_){
_start:
{
lean_object* v_res_901_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_getId(v_stx_897_, v_a_898_, v_a_899_);
v_res_901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_901_, 0, _res.v0);
}
lean_dec(v_a_899_);
lean_dec_ref(v_a_898_);
return v_res_901_;
}
}
static lean_object* _init_l_Lean_getAttrParamOptPrio___closed__1(void){
_start:
{
lean_object* v___x_903_; lean_object* v___x_904_; 
v___x_903_ = ((lean_object*)(l_Lean_getAttrParamOptPrio___closed__0));
v___x_904_ = l_Lean_stringToMessageData(v___x_903_);
return v___x_904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getAttrParamOptPrio(lean_object* v_optPrioStx_905_, lean_object* v_a_906_, lean_object* v_a_907_){
_start:
{
uint8_t v___x_909_; 
v___x_909_ = l_Lean_Syntax_isNone(v_optPrioStx_905_);
if (v___x_909_ == 0)
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; 
v___x_910_ = lean_unsigned_to_nat(0u);
v___x_911_ = l_Lean_Syntax_getArg(v_optPrioStx_905_, v___x_910_);
v___x_912_ = l_Lean_Syntax_isNatLit_x3f(v___x_911_);
lean_dec(v___x_911_);
if (!lean_is_scalar(v___x_912_))
{
lean_object* v_val_919_; uint8_t v_tag_920_; 
lean_dec(v_optPrioStx_905_);
v_val_919_ = lean_ctor_get(v___x_912_, 0);
lean_inc(v_val_919_);
lean_dec_ref_known(v___x_912_, 1);
v_tag_920_ = 0;
struct lean_results_1 _res = {v_val_919_, v_tag_920_};
return _res;
}
else
{
lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___y_917_; uint8_t v___y_918_; 
v___x_913_ = lean_obj_once(&l_Lean_getAttrParamOptPrio___closed__1, &l_Lean_getAttrParamOptPrio___closed__1_once, _init_l_Lean_getAttrParamOptPrio___closed__1);
lean_inc(v_optPrioStx_905_);
v___x_914_ = l_Lean_MessageData_ofSyntax(v_optPrioStx_905_);
v___x_915_ = l_Lean_indentD(v___x_914_);
v___x_916_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_916_, 0, v___x_913_);
lean_ctor_set(v___x_916_, 1, v___x_915_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_optPrioStx_905_, v___x_916_, v_a_906_, v_a_907_);
v___y_917_ = _res.v0;
v___y_918_ = _res.v1;
}
lean_dec(v_optPrioStx_905_);
struct lean_results_1 _res = {v___y_917_, v___y_918_};
return _res;
}
}
else
{
lean_object* v___x_921_; uint8_t v_tag_922_; 
lean_dec(v_optPrioStx_905_);
v___x_921_ = lean_unsigned_to_nat(1000u);
v_tag_922_ = 0;
struct lean_results_1 _res = {v___x_921_, v_tag_922_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttrParamOptPrio___boxed(lean_object* v_optPrioStx_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_){
_start:
{
lean_object* v_res_927_; 
{
struct lean_results_1 _res = l_Lean_getAttrParamOptPrio(v_optPrioStx_923_, v_a_924_, v_a_925_);
v_res_927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_927_, 0, _res.v0);
}
lean_dec(v_a_925_);
lean_dec_ref(v_a_924_);
return v_res_927_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_getPrio___closed__1(void){
_start:
{
lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_929_ = ((lean_object*)(l_Lean_Attribute_Builtin_getPrio___closed__0));
v___x_930_ = l_Lean_stringToMessageData(v___x_929_);
return v___x_930_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_Builtin_getPrio(lean_object* v_stx_931_, lean_object* v_a_932_, lean_object* v_a_933_){
_start:
{
lean_object* v___x_935_; lean_object* v___x_936_; uint8_t v___x_937_; 
lean_inc(v_stx_931_);
v___x_935_ = l_Lean_Syntax_getKind(v_stx_931_);
v___x_936_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__6));
v___x_937_ = lean_name_eq(v___x_935_, v___x_936_);
lean_dec(v___x_935_);
if (v___x_937_ == 0)
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___y_942_; uint8_t v___y_943_; 
v___x_938_ = lean_obj_once(&l_Lean_Attribute_Builtin_getPrio___closed__1, &l_Lean_Attribute_Builtin_getPrio___closed__1_once, _init_l_Lean_Attribute_Builtin_getPrio___closed__1);
lean_inc(v_stx_931_);
v___x_939_ = l_Lean_MessageData_ofSyntax(v_stx_931_);
v___x_940_ = l_Lean_indentD(v___x_939_);
v___x_941_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_941_, 0, v___x_938_);
lean_ctor_set(v___x_941_, 1, v___x_940_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_931_, v___x_941_, v_a_932_, v_a_933_);
v___y_942_ = _res.v0;
v___y_943_ = _res.v1;
}
lean_dec(v_stx_931_);
struct lean_results_1 _res = {v___y_942_, v___y_943_};
return _res;
}
else
{
lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_944_ = lean_unsigned_to_nat(1u);
v___x_945_ = l_Lean_Syntax_getArg(v_stx_931_, v___x_944_);
lean_dec(v_stx_931_);
return l_Lean_getAttrParamOptPrio(v___x_945_, v_a_932_, v_a_933_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getPrio___boxed(lean_object* v_stx_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_){
_start:
{
lean_object* v_res_952_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_getPrio(v_stx_948_, v_a_949_, v_a_950_);
v_res_952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_952_, 0, _res.v0);
}
lean_dec(v_a_950_);
lean_dec_ref(v_a_949_);
return v_res_952_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1(void){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_954_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__0));
v___x_955_ = l_Lean_stringToMessageData(v___x_954_);
return v___x_955_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3(void){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__2));
v___x_958_ = l_Lean_stringToMessageData(v___x_957_);
return v___x_958_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5(void){
_start:
{
lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_960_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_961_ = l_Lean_stringToMessageData(v___x_960_);
return v___x_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___redArg(lean_object* v_inst_962_, lean_object* v_inst_963_, lean_object* v_name_964_, uint8_t v_kind_965_){
_start:
{
lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___y_972_; 
v___x_966_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1);
v___x_967_ = l_Lean_MessageData_ofName(v_name_964_);
v___x_968_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_968_, 0, v___x_966_);
lean_ctor_set(v___x_968_, 1, v___x_967_);
v___x_969_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3);
v___x_970_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_970_, 0, v___x_968_);
lean_ctor_set(v___x_970_, 1, v___x_969_);
switch(v_kind_965_)
{
case 0:
{
lean_object* v___x_979_; 
v___x_979_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__0));
v___y_972_ = v___x_979_;
goto v___jp_971_;
}
case 1:
{
lean_object* v___x_980_; 
v___x_980_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__1));
v___y_972_ = v___x_980_;
goto v___jp_971_;
}
case 2:
{
lean_object* v___x_981_; 
v___x_981_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
v___y_972_ = v___x_981_;
goto v___jp_971_;
}
default: LEAN_UNREACHABLE();
}
v___jp_971_:
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; 
lean_inc_ref(v___y_972_);
v___x_973_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_973_, 0, v___y_972_);
v___x_974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_974_, 0, v___x_973_);
v___x_975_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_975_, 0, v___x_970_);
lean_ctor_set(v___x_975_, 1, v___x_974_);
v___x_976_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_977_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_977_, 0, v___x_975_);
lean_ctor_set(v___x_977_, 1, v___x_976_);
v___x_978_ = l_Lean_throwError___redArg(v_inst_962_, v_inst_963_, v___x_977_);
return v___x_978_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___redArg___boxed(lean_object* v_inst_982_, lean_object* v_inst_983_, lean_object* v_name_984_, lean_object* v_kind_985_){
_start:
{
uint8_t v_kind_boxed_986_; lean_object* v_res_987_; 
v_kind_boxed_986_ = lean_unbox(v_kind_985_);
v_res_987_ = l_Lean_throwAttrMustBeGlobal___redArg(v_inst_982_, v_inst_983_, v_name_984_, v_kind_boxed_986_);
return v_res_987_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal(lean_object* v_m_988_, lean_object* v_inst_989_, lean_object* v_inst_990_, lean_object* v_00_u03b1_991_, lean_object* v_name_992_, uint8_t v_kind_993_){
_start:
{
lean_object* v___x_994_; 
v___x_994_ = l_Lean_throwAttrMustBeGlobal___redArg(v_inst_989_, v_inst_990_, v_name_992_, v_kind_993_);
return v___x_994_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___boxed(lean_object* v_m_995_, lean_object* v_inst_996_, lean_object* v_inst_997_, lean_object* v_00_u03b1_998_, lean_object* v_name_999_, lean_object* v_kind_1000_){
_start:
{
uint8_t v_kind_boxed_1001_; lean_object* v_res_1002_; 
v_kind_boxed_1001_ = lean_unbox(v_kind_1000_);
v_res_1002_ = l_Lean_throwAttrMustBeGlobal(v_m_995_, v_inst_996_, v_inst_997_, v_00_u03b1_998_, v_name_999_, v_kind_boxed_1001_);
return v_res_1002_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1(void){
_start:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1004_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___redArg___closed__0));
v___x_1005_ = l_Lean_stringToMessageData(v___x_1004_);
return v___x_1005_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3(void){
_start:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; 
v___x_1007_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___redArg___closed__2));
v___x_1008_ = l_Lean_stringToMessageData(v___x_1007_);
return v___x_1008_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5(void){
_start:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1010_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___redArg___closed__4));
v___x_1011_ = l_Lean_stringToMessageData(v___x_1010_);
return v___x_1011_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___redArg(lean_object* v_inst_1012_, lean_object* v_inst_1013_, lean_object* v_attrName_1014_, lean_object* v_declName_1015_){
_start:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; uint8_t v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1016_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1017_ = l_Lean_MessageData_ofName(v_attrName_1014_);
v___x_1018_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1018_, 0, v___x_1016_);
lean_ctor_set(v___x_1018_, 1, v___x_1017_);
v___x_1019_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1020_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1020_, 0, v___x_1018_);
lean_ctor_set(v___x_1020_, 1, v___x_1019_);
v___x_1021_ = 0;
v___x_1022_ = l_Lean_MessageData_ofConstName(v_declName_1015_, v___x_1021_);
v___x_1023_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1020_);
lean_ctor_set(v___x_1023_, 1, v___x_1022_);
v___x_1024_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5);
v___x_1025_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1023_);
lean_ctor_set(v___x_1025_, 1, v___x_1024_);
v___x_1026_ = l_Lean_throwError___redArg(v_inst_1012_, v_inst_1013_, v___x_1025_);
return v___x_1026_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule(lean_object* v_m_1027_, lean_object* v_inst_1028_, lean_object* v_inst_1029_, lean_object* v_00_u03b1_1030_, lean_object* v_attrName_1031_, lean_object* v_declName_1032_){
_start:
{
lean_object* v___x_1033_; 
v___x_1033_ = l_Lean_throwAttrDeclInImportedModule___redArg(v_inst_1028_, v_inst_1029_, v_attrName_1031_, v_declName_1032_);
return v___x_1033_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1(void){
_start:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; 
v___x_1035_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___redArg___closed__0));
v___x_1036_ = l_Lean_stringToMessageData(v___x_1035_);
return v___x_1036_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3(void){
_start:
{
lean_object* v___x_1038_; lean_object* v___x_1039_; 
v___x_1038_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___redArg___closed__2));
v___x_1039_ = l_Lean_stringToMessageData(v___x_1038_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___redArg(lean_object* v_inst_1040_, lean_object* v_inst_1041_, lean_object* v_attrName_1042_, lean_object* v_declName_1043_, lean_object* v_asyncPrefix_x3f_1044_){
_start:
{
lean_object* v___y_1046_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_1044_))
{
lean_object* v_val_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; 
v_val_1060_ = lean_ctor_get(v_asyncPrefix_x3f_1044_, 0);
lean_inc(v_val_1060_);
lean_dec_ref_known(v_asyncPrefix_x3f_1044_, 1);
v___x_1061_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3);
v___x_1062_ = l_Lean_MessageData_ofName(v_val_1060_);
v___x_1063_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1061_);
lean_ctor_set(v___x_1063_, 1, v___x_1062_);
v___x_1064_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_1065_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1065_, 0, v___x_1063_);
lean_ctor_set(v___x_1065_, 1, v___x_1064_);
v___y_1046_ = v___x_1065_;
goto v___jp_1045_;
}
else
{
lean_object* v___x_1059_; 
v___x_1059_ = l_Lean_MessageData_nil;
v___y_1046_ = v___x_1059_;
goto v___jp_1045_;
}
v___jp_1045_:
{
lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; uint8_t v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1047_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1048_ = l_Lean_MessageData_ofName(v_attrName_1042_);
v___x_1049_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1047_);
lean_ctor_set(v___x_1049_, 1, v___x_1048_);
v___x_1050_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1051_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1051_, 0, v___x_1049_);
lean_ctor_set(v___x_1051_, 1, v___x_1050_);
v___x_1052_ = 0;
v___x_1053_ = l_Lean_MessageData_ofConstName(v_declName_1043_, v___x_1052_);
v___x_1054_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1054_, 0, v___x_1051_);
lean_ctor_set(v___x_1054_, 1, v___x_1053_);
v___x_1055_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1);
v___x_1056_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1056_, 0, v___x_1054_);
lean_ctor_set(v___x_1056_, 1, v___x_1055_);
v___x_1057_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1057_, 0, v___x_1056_);
lean_ctor_set(v___x_1057_, 1, v___y_1046_);
v___x_1058_ = l_Lean_throwError___redArg(v_inst_1040_, v_inst_1041_, v___x_1057_);
return v___x_1058_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx(lean_object* v_m_1066_, lean_object* v_inst_1067_, lean_object* v_inst_1068_, lean_object* v_00_u03b1_1069_, lean_object* v_attrName_1070_, lean_object* v_declName_1071_, lean_object* v_asyncPrefix_x3f_1072_){
_start:
{
lean_object* v___x_1073_; 
v___x_1073_ = l_Lean_throwAttrNotInAsyncCtx___redArg(v_inst_1067_, v_inst_1068_, v_attrName_1070_, v_declName_1071_, v_asyncPrefix_x3f_1072_);
return v___x_1073_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1(void){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; 
v___x_1075_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__0));
v___x_1076_ = l_Lean_stringToMessageData(v___x_1075_);
return v___x_1076_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3(void){
_start:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; 
v___x_1078_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__2));
v___x_1079_ = l_Lean_stringToMessageData(v___x_1078_);
return v___x_1079_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; 
v___x_1081_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__4));
v___x_1082_ = l_Lean_stringToMessageData(v___x_1081_);
return v___x_1082_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7(void){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__6));
v___x_1085_ = l_Lean_stringToMessageData(v___x_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg(lean_object* v_inst_1086_, lean_object* v_inst_1087_, lean_object* v_attrName_1088_, lean_object* v_declName_1089_, lean_object* v_givenType_1090_, lean_object* v_expectedType_1091_){
_start:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; uint8_t v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1092_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1093_ = l_Lean_MessageData_ofName(v_attrName_1088_);
lean_inc_ref(v___x_1093_);
v___x_1094_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1092_);
lean_ctor_set(v___x_1094_, 1, v___x_1093_);
v___x_1095_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1096_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1096_, 0, v___x_1094_);
lean_ctor_set(v___x_1096_, 1, v___x_1095_);
v___x_1097_ = 0;
v___x_1098_ = l_Lean_MessageData_ofConstName(v_declName_1089_, v___x_1097_);
v___x_1099_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1096_);
lean_ctor_set(v___x_1099_, 1, v___x_1098_);
v___x_1100_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3);
v___x_1101_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1101_, 0, v___x_1099_);
lean_ctor_set(v___x_1101_, 1, v___x_1100_);
v___x_1102_ = l_Lean_indentExpr(v_givenType_1090_);
v___x_1103_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1103_, 0, v___x_1101_);
lean_ctor_set(v___x_1103_, 1, v___x_1102_);
v___x_1104_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5);
v___x_1105_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1105_, 0, v___x_1103_);
lean_ctor_set(v___x_1105_, 1, v___x_1104_);
v___x_1106_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1106_, 0, v___x_1105_);
lean_ctor_set(v___x_1106_, 1, v___x_1093_);
v___x_1107_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7);
v___x_1108_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1106_);
lean_ctor_set(v___x_1108_, 1, v___x_1107_);
v___x_1109_ = l_Lean_indentExpr(v_expectedType_1091_);
v___x_1110_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1110_, 0, v___x_1108_);
lean_ctor_set(v___x_1110_, 1, v___x_1109_);
v___x_1111_ = l_Lean_throwError___redArg(v_inst_1086_, v_inst_1087_, v___x_1110_);
return v___x_1111_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclNotOfExpectedType(lean_object* v_m_1112_, lean_object* v_inst_1113_, lean_object* v_inst_1114_, lean_object* v_00_u03b1_1115_, lean_object* v_attrName_1116_, lean_object* v_declName_1117_, lean_object* v_givenType_1118_, lean_object* v_expectedType_1119_){
_start:
{
lean_object* v___x_1120_; 
v___x_1120_ = l_Lean_throwAttrDeclNotOfExpectedType___redArg(v_inst_1113_, v_inst_1114_, v_attrName_1116_, v_declName_1117_, v_givenType_1118_, v_expectedType_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(lean_object* v_constName_1121_, uint8_t v_skipRealize_1122_, lean_object* v___y_1123_){
_start:
{
lean_object* v___x_1125_; lean_object* v_env_1126_; uint8_t v___x_1127_; uint8_t v_tag_1128_; lean_object* v___x_1129_; 
v___x_1125_ = lean_st_ref_get(v___y_1123_);
v_env_1126_ = lean_ctor_get(v___x_1125_, 0);
lean_inc_ref(v_env_1126_);
lean_dec(v___x_1125_);
v___x_1127_ = l_Lean_Environment_contains(v_env_1126_, v_constName_1121_, v_skipRealize_1122_);
lean_dec_ref(v_env_1126_);
v_tag_1128_ = 0;
v___x_1129_ = lean_box(v___x_1127_);
struct lean_results_1 _res = {v___x_1129_, v_tag_1128_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg___boxed(lean_object* v_constName_1130_, lean_object* v_skipRealize_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_){
_start:
{
uint8_t v_skipRealize_boxed_1134_; lean_object* v_res_1135_; 
v_skipRealize_boxed_1134_ = lean_unbox(v_skipRealize_1131_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(v_constName_1130_, v_skipRealize_boxed_1134_, v___y_1132_);
v_res_1135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1135_, 0, _res.v0);
}
lean_dec(v___y_1132_);
lean_dec(v_constName_1130_);
return v_res_1135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1(lean_object* v_constName_1136_, uint8_t v_skipRealize_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_){
_start:
{
return l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(v_constName_1136_, v_skipRealize_1137_, v___y_1139_);
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___boxed(lean_object* v_constName_1143_, lean_object* v_skipRealize_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_){
_start:
{
uint8_t v_skipRealize_boxed_1148_; lean_object* v_res_1149_; 
v_skipRealize_boxed_1148_ = lean_unbox(v_skipRealize_1144_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1(v_constName_1143_, v_skipRealize_boxed_1148_, v___y_1145_, v___y_1146_);
v_res_1149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1149_, 0, _res.v0);
}
lean_dec(v___y_1146_);
lean_dec_ref(v___y_1145_);
lean_dec(v_constName_1143_);
return v_res_1149_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(lean_object* v___y_1150_, uint8_t v_isExporting_1151_, lean_object* v___x_1152_, lean_object* v_a_x3f_1153_){
_start:
{
lean_object* v___x_1155_; lean_object* v_env_1156_; lean_object* v_nextMacroScope_1157_; lean_object* v_ngen_1158_; lean_object* v_auxDeclNGen_1159_; lean_object* v_traceState_1160_; lean_object* v_recordedDeps_1161_; lean_object* v_messages_1162_; lean_object* v_infoState_1163_; lean_object* v_snapshotTasks_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1175_; 
v___x_1155_ = lean_st_ref_take(v___y_1150_);
v_env_1156_ = lean_ctor_get(v___x_1155_, 0);
v_nextMacroScope_1157_ = lean_ctor_get(v___x_1155_, 1);
v_ngen_1158_ = lean_ctor_get(v___x_1155_, 2);
v_auxDeclNGen_1159_ = lean_ctor_get(v___x_1155_, 3);
v_traceState_1160_ = lean_ctor_get(v___x_1155_, 4);
v_recordedDeps_1161_ = lean_ctor_get(v___x_1155_, 6);
v_messages_1162_ = lean_ctor_get(v___x_1155_, 7);
v_infoState_1163_ = lean_ctor_get(v___x_1155_, 8);
v_snapshotTasks_1164_ = lean_ctor_get(v___x_1155_, 9);
v_isSharedCheck_1175_ = !lean_is_exclusive(v___x_1155_);
if (v_isSharedCheck_1175_ == 0)
{
lean_object* v_unused_1176_; 
v_unused_1176_ = lean_ctor_get(v___x_1155_, 5);
lean_dec(v_unused_1176_);
v___x_1166_ = v___x_1155_;
v_isShared_1167_ = v_isSharedCheck_1175_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_snapshotTasks_1164_);
lean_inc(v_infoState_1163_);
lean_inc(v_messages_1162_);
lean_inc(v_recordedDeps_1161_);
lean_inc(v_traceState_1160_);
lean_inc(v_auxDeclNGen_1159_);
lean_inc(v_ngen_1158_);
lean_inc(v_nextMacroScope_1157_);
lean_inc(v_env_1156_);
lean_dec(v___x_1155_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1175_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1171_; 
v___x_1168_ = lean_box(0);
v___x_1169_ = l_Lean_Environment_setExporting(v_env_1156_, v_isExporting_1151_);
if (v_isShared_1167_ == 0)
{
lean_ctor_set(v___x_1166_, 5, v___x_1152_);
lean_ctor_set(v___x_1166_, 0, v___x_1169_);
v___x_1171_ = v___x_1166_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1174_; 
v_reuseFailAlloc_1174_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1174_, 0, v___x_1169_);
lean_ctor_set(v_reuseFailAlloc_1174_, 1, v_nextMacroScope_1157_);
lean_ctor_set(v_reuseFailAlloc_1174_, 2, v_ngen_1158_);
lean_ctor_set(v_reuseFailAlloc_1174_, 3, v_auxDeclNGen_1159_);
lean_ctor_set(v_reuseFailAlloc_1174_, 4, v_traceState_1160_);
lean_ctor_set(v_reuseFailAlloc_1174_, 5, v___x_1152_);
lean_ctor_set(v_reuseFailAlloc_1174_, 6, v_recordedDeps_1161_);
lean_ctor_set(v_reuseFailAlloc_1174_, 7, v_messages_1162_);
lean_ctor_set(v_reuseFailAlloc_1174_, 8, v_infoState_1163_);
lean_ctor_set(v_reuseFailAlloc_1174_, 9, v_snapshotTasks_1164_);
v___x_1171_ = v_reuseFailAlloc_1174_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
lean_object* v___x_1172_; uint8_t v_tag_1173_; 
v___x_1172_ = lean_st_ref_put(v___y_1150_, v___x_1171_);
v_tag_1173_ = 0;
struct lean_results_1 _res = {v___x_1168_, v_tag_1173_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0___boxed(lean_object* v___y_1177_, lean_object* v_isExporting_1178_, lean_object* v___x_1179_, lean_object* v_a_x3f_1180_, lean_object* v___y_1181_){
_start:
{
uint8_t v_isExporting_boxed_1182_; lean_object* v_res_1183_; 
v_isExporting_boxed_1182_ = lean_unbox(v_isExporting_1178_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(v___y_1177_, v_isExporting_boxed_1182_, v___x_1179_, v_a_x3f_1180_);
v_res_1183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1183_, 0, _res.v0);
}
lean_dec(v_a_x3f_1180_);
lean_dec(v___y_1177_);
return v_res_1183_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1184_; lean_object* v___x_1185_; 
v___x_1184_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0);
v___x_1185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1185_, 0, v___x_1184_);
return v___x_1185_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1186_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0);
v___x_1187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1186_);
lean_ctor_set(v___x_1187_, 1, v___x_1186_);
return v___x_1187_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(lean_object* v_x_1188_, uint8_t v_isExporting_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_){
_start:
{
lean_object* v___x_1193_; lean_object* v_env_1194_; lean_object* v___x_1195_; uint8_t v_isModule_1196_; 
v___x_1193_ = lean_st_ref_get(v___y_1191_);
v_env_1194_ = lean_ctor_get(v___x_1193_, 0);
lean_inc_ref(v_env_1194_);
lean_dec(v___x_1193_);
v___x_1195_ = l_Lean_Environment_header(v_env_1194_);
v_isModule_1196_ = lean_ctor_get_uint8(v___x_1195_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1195_);
if (v_isModule_1196_ == 0)
{
lean_object* v___x_1197_; 
lean_dec_ref(v_env_1194_);
lean_inc(v___y_1191_);
lean_inc_ref(v___y_1190_);
v___x_1197_ = lean_apply_3(v_x_1188_, v___y_1190_, v___y_1191_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1197_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1197_);
lean_dec_ref(v___x_1197_);
return _res;
}
else
{
uint8_t v_isExporting_1198_; 
v_isExporting_1198_ = lean_ctor_get_uint8(v_env_1194_, sizeof(void*)*13);
lean_dec_ref(v_env_1194_);
if (v_isExporting_1189_ == 0)
{
if (v_isExporting_1198_ == 0)
{
lean_object* v___x_1238_; 
lean_inc(v___y_1191_);
lean_inc_ref(v___y_1190_);
v___x_1238_ = lean_apply_3(v_x_1188_, v___y_1190_, v___y_1191_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1238_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1238_);
lean_dec_ref(v___x_1238_);
return _res;
}
else
{
goto v___jp_1199_;
}
}
else
{
if (v_isExporting_1198_ == 0)
{
goto v___jp_1199_;
}
else
{
lean_object* v___x_1239_; 
lean_inc(v___y_1191_);
lean_inc_ref(v___y_1190_);
v___x_1239_ = lean_apply_3(v_x_1188_, v___y_1190_, v___y_1191_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1239_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1239_);
lean_dec_ref(v___x_1239_);
return _res;
}
}
v___jp_1199_:
{
lean_object* v___x_1200_; lean_object* v_env_1201_; lean_object* v_nextMacroScope_1202_; lean_object* v_ngen_1203_; lean_object* v_auxDeclNGen_1204_; lean_object* v_traceState_1205_; lean_object* v_recordedDeps_1206_; lean_object* v_messages_1207_; lean_object* v_infoState_1208_; lean_object* v_snapshotTasks_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1236_; 
v___x_1200_ = lean_st_ref_take(v___y_1191_);
v_env_1201_ = lean_ctor_get(v___x_1200_, 0);
v_nextMacroScope_1202_ = lean_ctor_get(v___x_1200_, 1);
v_ngen_1203_ = lean_ctor_get(v___x_1200_, 2);
v_auxDeclNGen_1204_ = lean_ctor_get(v___x_1200_, 3);
v_traceState_1205_ = lean_ctor_get(v___x_1200_, 4);
v_recordedDeps_1206_ = lean_ctor_get(v___x_1200_, 6);
v_messages_1207_ = lean_ctor_get(v___x_1200_, 7);
v_infoState_1208_ = lean_ctor_get(v___x_1200_, 8);
v_snapshotTasks_1209_ = lean_ctor_get(v___x_1200_, 9);
v_isSharedCheck_1236_ = !lean_is_exclusive(v___x_1200_);
if (v_isSharedCheck_1236_ == 0)
{
lean_object* v_unused_1237_; 
v_unused_1237_ = lean_ctor_get(v___x_1200_, 5);
lean_dec(v_unused_1237_);
v___x_1211_ = v___x_1200_;
v_isShared_1212_ = v_isSharedCheck_1236_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_snapshotTasks_1209_);
lean_inc(v_infoState_1208_);
lean_inc(v_messages_1207_);
lean_inc(v_recordedDeps_1206_);
lean_inc(v_traceState_1205_);
lean_inc(v_auxDeclNGen_1204_);
lean_inc(v_ngen_1203_);
lean_inc(v_nextMacroScope_1202_);
lean_inc(v_env_1201_);
lean_dec(v___x_1200_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1236_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1216_; 
v___x_1213_ = l_Lean_Environment_setExporting(v_env_1201_, v_isExporting_1189_);
v___x_1214_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
if (v_isShared_1212_ == 0)
{
lean_ctor_set(v___x_1211_, 5, v___x_1214_);
lean_ctor_set(v___x_1211_, 0, v___x_1213_);
v___x_1216_ = v___x_1211_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v___x_1213_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_nextMacroScope_1202_);
lean_ctor_set(v_reuseFailAlloc_1235_, 2, v_ngen_1203_);
lean_ctor_set(v_reuseFailAlloc_1235_, 3, v_auxDeclNGen_1204_);
lean_ctor_set(v_reuseFailAlloc_1235_, 4, v_traceState_1205_);
lean_ctor_set(v_reuseFailAlloc_1235_, 5, v___x_1214_);
lean_ctor_set(v_reuseFailAlloc_1235_, 6, v_recordedDeps_1206_);
lean_ctor_set(v_reuseFailAlloc_1235_, 7, v_messages_1207_);
lean_ctor_set(v_reuseFailAlloc_1235_, 8, v_infoState_1208_);
lean_ctor_set(v_reuseFailAlloc_1235_, 9, v_snapshotTasks_1209_);
v___x_1216_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
lean_object* v___x_1217_; lean_object* v_r_1218_; 
v___x_1217_ = lean_st_ref_put(v___y_1191_, v___x_1216_);
lean_inc(v___y_1191_);
lean_inc_ref(v___y_1190_);
v_r_1218_ = lean_apply_3(v_x_1188_, v___y_1190_, v___y_1191_, lean_box(0));
if (lean_ptr_tag(v_r_1218_) == 0)
{
lean_object* v_a_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1229_; 
v_a_1219_ = lean_ctor_get(v_r_1218_, 0);
v_isSharedCheck_1229_ = !lean_is_exclusive(v_r_1218_);
if (v_isSharedCheck_1229_ == 0)
{
v___x_1221_ = v_r_1218_;
v_isShared_1222_ = v_isSharedCheck_1229_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_a_1219_);
lean_dec(v_r_1218_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1229_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v___x_1224_; 
lean_inc(v_a_1219_);
if (v_isShared_1222_ == 0)
{
lean_ctor_set_tag(v___x_1221_, 1);
v___x_1224_ = v___x_1221_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v_a_1219_);
v___x_1224_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
lean_object* v___y_1225_; uint8_t v___y_1226_; uint8_t v_tag_1227_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(v___y_1191_, v_isExporting_1198_, v___x_1214_, v___x_1224_);
v___y_1225_ = _res.v0;
v___y_1226_ = _res.v1;
}
lean_dec_ref(v___x_1224_);
lean_dec(v___y_1225_);
v_tag_1227_ = 0;
struct lean_results_1 _res = {v_a_1219_, v_tag_1227_};
return _res;
}
}
}
else
{
lean_object* v_a_1230_; lean_object* v___x_1231_; lean_object* v___y_1232_; uint8_t v___y_1233_; uint8_t v_tag_1234_; 
v_a_1230_ = lean_ctor_get(v_r_1218_, 0);
lean_inc(v_a_1230_);
lean_dec_ref_known(v_r_1218_, 1);
v___x_1231_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(v___y_1191_, v_isExporting_1198_, v___x_1214_, v___x_1231_);
v___y_1232_ = _res.v0;
v___y_1233_ = _res.v1;
}
lean_dec(v___y_1232_);
v_tag_1234_ = 1;
struct lean_results_1 _res = {v_a_1230_, v_tag_1234_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___boxed(lean_object* v_x_1240_, lean_object* v_isExporting_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_){
_start:
{
uint8_t v_isExporting_boxed_1245_; lean_object* v_res_1246_; 
v_isExporting_boxed_1245_ = lean_unbox(v_isExporting_1241_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(v_x_1240_, v_isExporting_boxed_1245_, v___y_1242_, v___y_1243_);
v_res_1246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1246_, 0, _res.v0);
}
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
return v_res_1246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2(lean_object* v_00_u03b1_1247_, lean_object* v_x_1248_, uint8_t v_isExporting_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_){
_start:
{
return l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(v_x_1248_, v_isExporting_1249_, v___y_1250_, v___y_1251_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___boxed(lean_object* v_00_u03b1_1255_, lean_object* v_x_1256_, lean_object* v_isExporting_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_){
_start:
{
uint8_t v_isExporting_boxed_1261_; lean_object* v_res_1262_; 
v_isExporting_boxed_1261_ = lean_unbox(v_isExporting_1257_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2(v_00_u03b1_1255_, v_x_1256_, v_isExporting_boxed_1261_, v___y_1258_, v___y_1259_);
v_res_1262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1262_, 0, _res.v0);
}
lean_dec(v___y_1259_);
lean_dec_ref(v___y_1258_);
return v_res_1262_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(lean_object* v_opts_1263_, lean_object* v_opt_1264_){
_start:
{
lean_object* v_name_1265_; lean_object* v_defValue_1266_; lean_object* v_map_1267_; lean_object* v___x_1268_; 
v_name_1265_ = lean_ctor_get(v_opt_1264_, 0);
v_defValue_1266_ = lean_ctor_get(v_opt_1264_, 1);
v_map_1267_ = lean_ctor_get(v_opts_1263_, 0);
v___x_1268_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1267_, v_name_1265_);
if (!lean_is_scalar(v___x_1268_))
{
lean_object* v_val_1270_; 
v_val_1270_ = lean_ctor_get(v___x_1268_, 0);
lean_inc(v_val_1270_);
lean_dec_ref_known(v___x_1268_, 1);
if (lean_obj_tag(v_val_1270_) == 1)
{
uint8_t v_v_1271_; 
v_v_1271_ = lean_ctor_get_uint8(v_val_1270_, 0);
lean_dec_ref_known(v_val_1270_, 0);
return v_v_1271_;
}
else
{
uint8_t v___x_1272_; 
lean_dec(v_val_1270_);
v___x_1272_ = lean_unbox(v_defValue_1266_);
return v___x_1272_;
}
}
else
{
uint8_t v___x_1269_; 
v___x_1269_ = lean_unbox(v_defValue_1266_);
return v___x_1269_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3___boxed(lean_object* v_opts_1273_, lean_object* v_opt_1274_){
_start:
{
uint8_t v_res_1275_; lean_object* v_r_1276_; 
v_res_1275_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(v_opts_1273_, v_opt_1274_);
lean_dec_ref(v_opt_1274_);
lean_dec_ref(v_opts_1273_);
v_r_1276_ = lean_box(v_res_1275_);
return v_r_1276_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0(uint8_t v_suppressElabErrors_1284_, lean_object* v_x_1285_){
_start:
{
if (lean_obj_tag(v_x_1285_) == 1)
{
lean_object* v_pre_1286_; 
v_pre_1286_ = lean_ctor_get(v_x_1285_, 0);
switch(lean_obj_tag(v_pre_1286_))
{
case 1:
{
lean_object* v_pre_1287_; 
v_pre_1287_ = lean_ctor_get(v_pre_1286_, 0);
switch(lean_obj_tag(v_pre_1287_))
{
case 0:
{
lean_object* v_str_1288_; lean_object* v_str_1289_; lean_object* v___x_1290_; uint8_t v___x_1291_; 
v_str_1288_ = lean_ctor_get(v_x_1285_, 1);
v_str_1289_ = lean_ctor_get(v_pre_1286_, 1);
v___x_1290_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__0));
v___x_1291_ = lean_string_dec_eq(v_str_1289_, v___x_1290_);
if (v___x_1291_ == 0)
{
lean_object* v___x_1292_; uint8_t v___x_1293_; 
v___x_1292_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__2));
v___x_1293_ = lean_string_dec_eq(v_str_1289_, v___x_1292_);
if (v___x_1293_ == 0)
{
return v___x_1293_;
}
else
{
lean_object* v___x_1294_; uint8_t v___x_1295_; 
v___x_1294_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__1));
v___x_1295_ = lean_string_dec_eq(v_str_1288_, v___x_1294_);
if (v___x_1295_ == 0)
{
return v___x_1295_;
}
else
{
return v_suppressElabErrors_1284_;
}
}
}
else
{
lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1296_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__2));
v___x_1297_ = lean_string_dec_eq(v_str_1288_, v___x_1296_);
if (v___x_1297_ == 0)
{
return v___x_1297_;
}
else
{
return v_suppressElabErrors_1284_;
}
}
}
case 1:
{
lean_object* v_pre_1298_; 
v_pre_1298_ = lean_ctor_get(v_pre_1287_, 0);
if (lean_obj_tag(v_pre_1298_) == 0)
{
lean_object* v_str_1299_; lean_object* v_str_1300_; lean_object* v_str_1301_; lean_object* v___x_1302_; uint8_t v___x_1303_; 
v_str_1299_ = lean_ctor_get(v_x_1285_, 1);
v_str_1300_ = lean_ctor_get(v_pre_1286_, 1);
v_str_1301_ = lean_ctor_get(v_pre_1287_, 1);
v___x_1302_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__3));
v___x_1303_ = lean_string_dec_eq(v_str_1301_, v___x_1302_);
if (v___x_1303_ == 0)
{
return v___x_1303_;
}
else
{
lean_object* v___x_1304_; uint8_t v___x_1305_; 
v___x_1304_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__4));
v___x_1305_ = lean_string_dec_eq(v_str_1300_, v___x_1304_);
if (v___x_1305_ == 0)
{
return v___x_1305_;
}
else
{
lean_object* v___x_1306_; uint8_t v___x_1307_; 
v___x_1306_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__5));
v___x_1307_ = lean_string_dec_eq(v_str_1299_, v___x_1306_);
if (v___x_1307_ == 0)
{
return v___x_1307_;
}
else
{
return v_suppressElabErrors_1284_;
}
}
}
}
else
{
uint8_t v___x_1308_; 
v___x_1308_ = 0;
return v___x_1308_;
}
}
default: 
{
uint8_t v___x_1309_; 
v___x_1309_ = 0;
return v___x_1309_;
}
}
}
case 0:
{
lean_object* v_str_1310_; lean_object* v___x_1311_; uint8_t v___x_1312_; 
v_str_1310_ = lean_ctor_get(v_x_1285_, 1);
v___x_1311_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__6));
v___x_1312_ = lean_string_dec_eq(v_str_1310_, v___x_1311_);
if (v___x_1312_ == 0)
{
return v___x_1312_;
}
else
{
return v_suppressElabErrors_1284_;
}
}
default: 
{
uint8_t v___x_1313_; 
v___x_1313_ = 0;
return v___x_1313_;
}
}
}
else
{
uint8_t v___x_1314_; 
v___x_1314_ = 0;
return v___x_1314_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___boxed(lean_object* v_suppressElabErrors_1315_, lean_object* v_x_1316_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1317_; uint8_t v_res_1318_; lean_object* v_r_1319_; 
v_suppressElabErrors_boxed_1317_ = lean_unbox(v_suppressElabErrors_1315_);
v_res_1318_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0(v_suppressElabErrors_boxed_1317_, v_x_1316_);
lean_dec(v_x_1316_);
v_r_1319_ = lean_box(v_res_1318_);
return v_r_1319_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(lean_object* v_ref_1320_, lean_object* v_msgData_1321_, uint8_t v_severity_1322_, uint8_t v_isSilent_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_){
_start:
{
uint8_t v___y_1328_; lean_object* v___y_1329_; lean_object* v___y_1330_; lean_object* v___y_1331_; uint8_t v___y_1332_; lean_object* v___y_1333_; lean_object* v___y_1334_; lean_object* v_toCold_1335_; lean_object* v___y_1336_; lean_object* v___y_1365_; lean_object* v___y_1366_; lean_object* v___y_1367_; lean_object* v___y_1368_; uint8_t v___y_1369_; uint8_t v___y_1370_; uint8_t v___y_1371_; lean_object* v___y_1372_; lean_object* v___y_1386_; uint8_t v___y_1387_; lean_object* v___y_1388_; uint8_t v___y_1389_; lean_object* v___y_1390_; uint8_t v___y_1391_; lean_object* v___y_1392_; uint8_t v___y_1396_; uint8_t v___y_1397_; uint8_t v___x_1407_; uint8_t v___y_1409_; uint8_t v___x_1415_; 
v___x_1407_ = 2;
v___x_1415_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1322_, v___x_1407_);
if (v___x_1415_ == 0)
{
v___y_1409_ = v___x_1415_;
goto v___jp_1408_;
}
else
{
uint8_t v___x_1416_; 
lean_inc_ref(v_msgData_1321_);
v___x_1416_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1321_);
if (v___x_1416_ == 0)
{
v___y_1409_ = v___x_1416_;
goto v___jp_1408_;
}
else
{
lean_object* v___x_1417_; uint8_t v_tag_1418_; 
lean_dec_ref(v_msgData_1321_);
v___x_1417_ = lean_box(0);
v_tag_1418_ = 0;
struct lean_results_1 _res = {v___x_1417_, v_tag_1418_};
return _res;
}
}
v___jp_1327_:
{
lean_object* v_currNamespace_1337_; lean_object* v_openDecls_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v_env_1343_; lean_object* v_nextMacroScope_1344_; lean_object* v_ngen_1345_; lean_object* v_auxDeclNGen_1346_; lean_object* v_traceState_1347_; lean_object* v_cache_1348_; lean_object* v_recordedDeps_1349_; lean_object* v_messages_1350_; lean_object* v_infoState_1351_; lean_object* v_snapshotTasks_1352_; lean_object* v___x_1354_; uint8_t v_isShared_1355_; uint8_t v_isSharedCheck_1363_; 
v_currNamespace_1337_ = lean_ctor_get(v_toCold_1335_, 4);
v_openDecls_1338_ = lean_ctor_get(v_toCold_1335_, 5);
lean_inc(v_openDecls_1338_);
lean_inc(v_currNamespace_1337_);
v___x_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1339_, 0, v_currNamespace_1337_);
lean_ctor_set(v___x_1339_, 1, v_openDecls_1338_);
v___x_1340_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1340_, 0, v___x_1339_);
lean_ctor_set(v___x_1340_, 1, v___y_1329_);
lean_inc_ref(v___y_1331_);
lean_inc_ref(v___y_1333_);
v___x_1341_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1341_, 0, v___y_1333_);
lean_ctor_set(v___x_1341_, 1, v___y_1330_);
lean_ctor_set(v___x_1341_, 2, v___y_1334_);
lean_ctor_set(v___x_1341_, 3, v___y_1331_);
lean_ctor_set(v___x_1341_, 4, v___x_1340_);
lean_ctor_set_uint8(v___x_1341_, sizeof(void*)*5, v___y_1328_);
lean_ctor_set_uint8(v___x_1341_, sizeof(void*)*5 + 1, v___y_1332_);
lean_ctor_set_uint8(v___x_1341_, sizeof(void*)*5 + 2, v_isSilent_1323_);
v___x_1342_ = lean_st_ref_take(v___y_1336_);
v_env_1343_ = lean_ctor_get(v___x_1342_, 0);
v_nextMacroScope_1344_ = lean_ctor_get(v___x_1342_, 1);
v_ngen_1345_ = lean_ctor_get(v___x_1342_, 2);
v_auxDeclNGen_1346_ = lean_ctor_get(v___x_1342_, 3);
v_traceState_1347_ = lean_ctor_get(v___x_1342_, 4);
v_cache_1348_ = lean_ctor_get(v___x_1342_, 5);
v_recordedDeps_1349_ = lean_ctor_get(v___x_1342_, 6);
v_messages_1350_ = lean_ctor_get(v___x_1342_, 7);
v_infoState_1351_ = lean_ctor_get(v___x_1342_, 8);
v_snapshotTasks_1352_ = lean_ctor_get(v___x_1342_, 9);
v_isSharedCheck_1363_ = !lean_is_exclusive(v___x_1342_);
if (v_isSharedCheck_1363_ == 0)
{
v___x_1354_ = v___x_1342_;
v_isShared_1355_ = v_isSharedCheck_1363_;
goto v_resetjp_1353_;
}
else
{
lean_inc(v_snapshotTasks_1352_);
lean_inc(v_infoState_1351_);
lean_inc(v_messages_1350_);
lean_inc(v_recordedDeps_1349_);
lean_inc(v_cache_1348_);
lean_inc(v_traceState_1347_);
lean_inc(v_auxDeclNGen_1346_);
lean_inc(v_ngen_1345_);
lean_inc(v_nextMacroScope_1344_);
lean_inc(v_env_1343_);
lean_dec(v___x_1342_);
v___x_1354_ = lean_box(0);
v_isShared_1355_ = v_isSharedCheck_1363_;
goto v_resetjp_1353_;
}
v_resetjp_1353_:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1359_; 
v___x_1356_ = lean_box(0);
v___x_1357_ = l_Lean_MessageLog_add(v___x_1341_, v_messages_1350_);
if (v_isShared_1355_ == 0)
{
lean_ctor_set(v___x_1354_, 7, v___x_1357_);
v___x_1359_ = v___x_1354_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v_env_1343_);
lean_ctor_set(v_reuseFailAlloc_1362_, 1, v_nextMacroScope_1344_);
lean_ctor_set(v_reuseFailAlloc_1362_, 2, v_ngen_1345_);
lean_ctor_set(v_reuseFailAlloc_1362_, 3, v_auxDeclNGen_1346_);
lean_ctor_set(v_reuseFailAlloc_1362_, 4, v_traceState_1347_);
lean_ctor_set(v_reuseFailAlloc_1362_, 5, v_cache_1348_);
lean_ctor_set(v_reuseFailAlloc_1362_, 6, v_recordedDeps_1349_);
lean_ctor_set(v_reuseFailAlloc_1362_, 7, v___x_1357_);
lean_ctor_set(v_reuseFailAlloc_1362_, 8, v_infoState_1351_);
lean_ctor_set(v_reuseFailAlloc_1362_, 9, v_snapshotTasks_1352_);
v___x_1359_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
lean_object* v___x_1360_; uint8_t v_tag_1361_; 
v___x_1360_ = lean_st_ref_put(v___y_1336_, v___x_1359_);
v_tag_1361_ = 0;
struct lean_results_1 _res = {v___x_1356_, v_tag_1361_};
return _res;
}
}
}
v___jp_1364_:
{
lean_object* v_fileName_1373_; lean_object* v_fileMap_1374_; lean_object* v___x_1375_; lean_object* v___y_1376_; uint8_t v___y_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; 
v_fileName_1373_ = lean_ctor_get(v___y_1368_, 0);
v_fileMap_1374_ = lean_ctor_get(v___y_1368_, 1);
v___x_1375_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1321_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(v___x_1375_, v___y_1324_, v___y_1325_);
v___y_1376_ = _res.v0;
v___y_1377_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_1374_, 2);
v___x_1378_ = l_Lean_FileMap_toPosition(v_fileMap_1374_, v___y_1367_);
lean_dec(v___y_1367_);
v___x_1379_ = l_Lean_FileMap_toPosition(v_fileMap_1374_, v___y_1372_);
lean_dec(v___y_1372_);
v___x_1380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1380_, 0, v___x_1379_);
v___x_1381_ = ((lean_object*)(l_Lean_instInhabitedAttributeImplCore_default___closed__3));
if (v___y_1370_ == 0)
{
lean_dec_ref(v___y_1366_);
v___y_1328_ = v___y_1369_;
v___y_1329_ = v___y_1376_;
v___y_1330_ = v___x_1378_;
v___y_1331_ = v___x_1381_;
v___y_1332_ = v___y_1371_;
v___y_1333_ = v_fileName_1373_;
v___y_1334_ = v___x_1380_;
v_toCold_1335_ = v___y_1365_;
v___y_1336_ = v___y_1325_;
goto v___jp_1327_;
}
else
{
uint8_t v___x_1382_; 
lean_inc(v___y_1376_);
v___x_1382_ = l_Lean_MessageData_hasTag(v___y_1366_, v___y_1376_);
if (v___x_1382_ == 0)
{
lean_object* v___x_1383_; uint8_t v_tag_1384_; 
lean_dec_ref_known(v___x_1380_, 1);
lean_dec_ref(v___x_1378_);
lean_dec(v___y_1376_);
v___x_1383_ = lean_box(0);
v_tag_1384_ = 0;
struct lean_results_1 _res = {v___x_1383_, v_tag_1384_};
return _res;
}
else
{
v___y_1328_ = v___y_1369_;
v___y_1329_ = v___y_1376_;
v___y_1330_ = v___x_1378_;
v___y_1331_ = v___x_1381_;
v___y_1332_ = v___y_1371_;
v___y_1333_ = v_fileName_1373_;
v___y_1334_ = v___x_1380_;
v_toCold_1335_ = v___y_1365_;
v___y_1336_ = v___y_1325_;
goto v___jp_1327_;
}
}
}
v___jp_1385_:
{
lean_object* v___x_1393_; 
v___x_1393_ = l_Lean_Syntax_getTailPos_x3f(v___y_1390_, v___y_1389_);
lean_dec(v___y_1390_);
if (!lean_is_scalar(v___x_1393_))
{
lean_object* v_val_1394_; 
v_val_1394_ = lean_ctor_get(v___x_1393_, 0);
lean_inc(v_val_1394_);
lean_dec_ref_known(v___x_1393_, 1);
v___y_1365_ = v___y_1386_;
v___y_1366_ = v___y_1388_;
v___y_1367_ = v___y_1392_;
v___y_1368_ = v___y_1386_;
v___y_1369_ = v___y_1389_;
v___y_1370_ = v___y_1387_;
v___y_1371_ = v___y_1391_;
v___y_1372_ = v_val_1394_;
goto v___jp_1364_;
}
else
{
lean_inc(v___y_1392_);
v___y_1365_ = v___y_1386_;
v___y_1366_ = v___y_1388_;
v___y_1367_ = v___y_1392_;
v___y_1368_ = v___y_1386_;
v___y_1369_ = v___y_1389_;
v___y_1370_ = v___y_1387_;
v___y_1371_ = v___y_1391_;
v___y_1372_ = v___y_1392_;
goto v___jp_1364_;
}
}
v___jp_1395_:
{
lean_object* v_toCold_1398_; lean_object* v_ref_1399_; uint8_t v_suppressElabErrors_1400_; lean_object* v___x_1401_; lean_object* v___f_1402_; lean_object* v_ref_1403_; lean_object* v___x_1404_; 
v_toCold_1398_ = lean_ctor_get(v___y_1324_, 0);
v_ref_1399_ = lean_ctor_get(v___y_1324_, 2);
v_suppressElabErrors_1400_ = lean_ctor_get_uint8(v___y_1324_, sizeof(void*)*3 + 2);
v___x_1401_ = lean_box(v_suppressElabErrors_1400_);
v___f_1402_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1402_, 0, v___x_1401_);
v_ref_1403_ = l_Lean_replaceRef(v_ref_1320_, v_ref_1399_);
v___x_1404_ = l_Lean_Syntax_getPos_x3f(v_ref_1403_, v___y_1396_);
if (!lean_is_scalar(v___x_1404_))
{
lean_object* v_val_1406_; 
v_val_1406_ = lean_ctor_get(v___x_1404_, 0);
lean_inc(v_val_1406_);
lean_dec_ref_known(v___x_1404_, 1);
v___y_1386_ = v_toCold_1398_;
v___y_1387_ = v_suppressElabErrors_1400_;
v___y_1388_ = v___f_1402_;
v___y_1389_ = v___y_1396_;
v___y_1390_ = v_ref_1403_;
v___y_1391_ = v___y_1397_;
v___y_1392_ = v_val_1406_;
goto v___jp_1385_;
}
else
{
lean_object* v___x_1405_; 
v___x_1405_ = lean_unsigned_to_nat(0u);
v___y_1386_ = v_toCold_1398_;
v___y_1387_ = v_suppressElabErrors_1400_;
v___y_1388_ = v___f_1402_;
v___y_1389_ = v___y_1396_;
v___y_1390_ = v_ref_1403_;
v___y_1391_ = v___y_1397_;
v___y_1392_ = v___x_1405_;
goto v___jp_1385_;
}
}
v___jp_1408_:
{
uint8_t v___x_1410_; uint8_t v___x_1411_; 
v___x_1410_ = 1;
v___x_1411_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1322_, v___x_1410_);
if (v___x_1411_ == 0)
{
v___y_1396_ = v___y_1409_;
v___y_1397_ = v_severity_1322_;
goto v___jp_1395_;
}
else
{
lean_object* v___x_1412_; lean_object* v___x_1413_; uint8_t v___x_1414_; 
v___x_1412_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1324_);
v___x_1413_ = l_Lean_warningAsError;
v___x_1414_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(v___x_1412_, v___x_1413_);
lean_dec_ref(v___x_1412_);
if (v___x_1414_ == 0)
{
v___y_1396_ = v___y_1409_;
v___y_1397_ = v_severity_1322_;
goto v___jp_1395_;
}
else
{
v___y_1396_ = v___y_1409_;
v___y_1397_ = v___x_1407_;
goto v___jp_1395_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___boxed(lean_object* v_ref_1419_, lean_object* v_msgData_1420_, lean_object* v_severity_1421_, lean_object* v_isSilent_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_){
_start:
{
uint8_t v_severity_boxed_1426_; uint8_t v_isSilent_boxed_1427_; lean_object* v_res_1428_; 
v_severity_boxed_1426_ = lean_unbox(v_severity_1421_);
v_isSilent_boxed_1427_ = lean_unbox(v_isSilent_1422_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(v_ref_1419_, v_msgData_1420_, v_severity_boxed_1426_, v_isSilent_boxed_1427_, v___y_1423_, v___y_1424_);
v_res_1428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1428_, 0, _res.v0);
}
lean_dec(v___y_1424_);
lean_dec_ref(v___y_1423_);
lean_dec(v_ref_1419_);
return v_res_1428_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(lean_object* v_msgData_1429_, uint8_t v_severity_1430_, uint8_t v_isSilent_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_){
_start:
{
lean_object* v_ref_1435_; 
v_ref_1435_ = lean_ctor_get(v___y_1432_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(v_ref_1435_, v_msgData_1429_, v_severity_1430_, v_isSilent_1431_, v___y_1432_, v___y_1433_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5___boxed(lean_object* v_msgData_1438_, lean_object* v_severity_1439_, lean_object* v_isSilent_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_){
_start:
{
uint8_t v_severity_boxed_1444_; uint8_t v_isSilent_boxed_1445_; lean_object* v_res_1446_; 
v_severity_boxed_1444_ = lean_unbox(v_severity_1439_);
v_isSilent_boxed_1445_ = lean_unbox(v_isSilent_1440_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(v_msgData_1438_, v_severity_boxed_1444_, v_isSilent_boxed_1445_, v___y_1441_, v___y_1442_);
v_res_1446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1446_, 0, _res.v0);
}
lean_dec(v___y_1442_);
lean_dec_ref(v___y_1441_);
return v_res_1446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(lean_object* v_msgData_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
uint8_t v___x_1451_; uint8_t v___x_1452_; 
v___x_1451_ = 1;
v___x_1452_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(v_msgData_1447_, v___x_1451_, v___x_1452_, v___y_1448_, v___y_1449_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1___boxed(lean_object* v_msgData_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_){
_start:
{
lean_object* v_res_1459_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(v_msgData_1455_, v___y_1456_, v___y_1457_);
v_res_1459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1459_, 0, _res.v0);
}
lean_dec(v___y_1457_);
lean_dec_ref(v___y_1456_);
return v_res_1459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(lean_object* v_opt_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v___x_1463_; uint8_t v___x_1464_; uint8_t v_tag_1465_; lean_object* v___x_1466_; 
v___x_1463_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1461_);
v___x_1464_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(v___x_1463_, v_opt_1460_);
lean_dec_ref(v___x_1463_);
v_tag_1465_ = 0;
v___x_1466_ = lean_box(v___x_1464_);
struct lean_results_1 _res = {v___x_1466_, v_tag_1465_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg___boxed(lean_object* v_opt_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_){
_start:
{
lean_object* v_res_1470_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(v_opt_1467_, v___y_1468_);
v_res_1470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1470_, 0, _res.v0);
}
lean_dec_ref(v___y_1468_);
lean_dec_ref(v_opt_1467_);
return v_res_1470_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; 
v___x_1472_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__0));
v___x_1473_ = l_Lean_stringToMessageData(v___x_1472_);
return v___x_1473_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1475_; lean_object* v___x_1476_; 
v___x_1475_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__2));
v___x_1476_ = l_Lean_stringToMessageData(v___x_1475_);
return v___x_1476_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(lean_object* v_id_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_){
_start:
{
lean_object* v___x_1481_; lean_object* v_env_1482_; lean_object* v___x_1483_; lean_object* v___y_1484_; uint8_t v___y_1485_; uint8_t v_isExporting_1489_; 
v___x_1481_ = lean_st_ref_get(v___y_1479_);
v_env_1482_ = lean_ctor_get(v___x_1481_, 0);
lean_inc_ref(v_env_1482_);
lean_dec(v___x_1481_);
v___x_1483_ = l_Lean_ResolveName_backward_privateInPublic_warn;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(v___x_1483_, v___y_1478_);
v___y_1484_ = _res.v0;
v___y_1485_ = _res.v1;
}
v_isExporting_1489_ = lean_ctor_get_uint8(v_env_1482_, sizeof(void*)*13);
lean_dec_ref(v_env_1482_);
if (v_isExporting_1489_ == 0)
{
lean_dec(v___y_1484_);
lean_dec(v_id_1477_);
goto v___jp_1486_;
}
else
{
uint8_t v___x_1490_; 
v___x_1490_ = l_Lean_isPrivateName(v_id_1477_);
if (v___x_1490_ == 0)
{
lean_dec(v___y_1484_);
lean_dec(v_id_1477_);
goto v___jp_1486_;
}
else
{
uint8_t v___x_1491_; 
v___x_1491_ = lean_unbox(v___y_1484_);
lean_dec(v___y_1484_);
if (v___x_1491_ == 0)
{
lean_dec(v_id_1477_);
goto v___jp_1486_;
}
else
{
lean_object* v___x_1492_; uint8_t v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; 
v___x_1492_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1);
v___x_1493_ = 0;
v___x_1494_ = l_Lean_MessageData_ofConstName(v_id_1477_, v___x_1493_);
v___x_1495_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1495_, 0, v___x_1492_);
lean_ctor_set(v___x_1495_, 1, v___x_1494_);
v___x_1496_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3);
v___x_1497_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1497_, 0, v___x_1495_);
lean_ctor_set(v___x_1497_, 1, v___x_1496_);
return l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(v___x_1497_, v___y_1478_, v___y_1479_);
}
}
}
v___jp_1486_:
{
lean_object* v___x_1487_; uint8_t v_tag_1488_; 
v___x_1487_ = lean_box(0);
v_tag_1488_ = 0;
struct lean_results_1 _res = {v___x_1487_, v_tag_1488_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___boxed(lean_object* v_id_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
lean_object* v_res_1504_; 
{
struct lean_results_1 _res = l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(v_id_1500_, v___y_1501_, v___y_1502_);
v_res_1504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1504_, 0, _res.v0);
}
lean_dec(v___y_1502_);
lean_dec_ref(v___y_1501_);
return v_res_1504_;
}
}
static lean_object* _init_l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1506_; lean_object* v___x_1507_; 
v___x_1506_ = ((lean_object*)(l_Lean_ensureAttrDeclIsPublic___lam__0___closed__0));
v___x_1507_ = l_Lean_stringToMessageData(v___x_1506_);
return v___x_1507_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ensureAttrDeclIsPublic___lam__0(lean_object* v_declName_1508_, uint8_t v_isModule_1509_, lean_object* v_attrName_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_){
_start:
{
lean_object* v___y_1514_; uint8_t v___y_1515_; 
lean_inc(v_declName_1508_);
{
struct lean_results_1 _res = l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(v_declName_1508_, v___y_1511_, v___y_1512_);
v___y_1514_ = _res.v0;
v___y_1515_ = _res.v1;
}
if (v___y_1515_ == 0)
{
lean_object* v___y_1516_; uint8_t v___y_1517_; uint8_t v___x_1518_; 
lean_dec(v___y_1514_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(v_declName_1508_, v_isModule_1509_, v___y_1512_);
v___y_1516_ = _res.v0;
v___y_1517_ = _res.v1;
}
v___x_1518_ = lean_unbox(v___y_1516_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; uint8_t v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1519_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1520_ = l_Lean_MessageData_ofName(v_attrName_1510_);
v___x_1521_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1519_);
lean_ctor_set(v___x_1521_, 1, v___x_1520_);
v___x_1522_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1523_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1523_, 0, v___x_1521_);
lean_ctor_set(v___x_1523_, 1, v___x_1522_);
v___x_1524_ = lean_unbox(v___y_1516_);
lean_dec(v___y_1516_);
v___x_1525_ = l_Lean_MessageData_ofConstName(v_declName_1508_, v___x_1524_);
v___x_1526_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1523_);
lean_ctor_set(v___x_1526_, 1, v___x_1525_);
v___x_1527_ = lean_obj_once(&l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1, &l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1_once, _init_l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1);
v___x_1528_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1526_);
lean_ctor_set(v___x_1528_, 1, v___x_1527_);
return l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1528_, v___y_1511_, v___y_1512_);
}
else
{
lean_object* v___x_1531_; uint8_t v_tag_1532_; 
lean_dec(v___y_1516_);
lean_dec(v_attrName_1510_);
lean_dec(v_declName_1508_);
v___x_1531_ = lean_box(0);
v_tag_1532_ = 0;
struct lean_results_1 _res = {v___x_1531_, v_tag_1532_};
return _res;
}
}
else
{
lean_dec(v_attrName_1510_);
lean_dec(v_declName_1508_);
struct lean_results_1 _res = {v___y_1514_, v___y_1515_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0___boxed(lean_object* v_declName_1533_, lean_object* v_isModule_1534_, lean_object* v_attrName_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_){
_start:
{
uint8_t v_isModule_boxed_1539_; lean_object* v_res_1540_; 
v_isModule_boxed_1539_ = lean_unbox(v_isModule_1534_);
{
struct lean_results_1 _res = l_Lean_ensureAttrDeclIsPublic___lam__0(v_declName_1533_, v_isModule_boxed_1539_, v_attrName_1535_, v___y_1536_, v___y_1537_);
v_res_1540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1540_, 0, _res.v0);
}
lean_dec(v___y_1537_);
lean_dec_ref(v___y_1536_);
return v_res_1540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ensureAttrDeclIsPublic(lean_object* v_attrName_1541_, lean_object* v_declName_1542_, uint8_t v_attrKind_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_){
_start:
{
lean_object* v___x_1547_; lean_object* v_env_1551_; lean_object* v___x_1552_; uint8_t v_isModule_1553_; 
v___x_1547_ = lean_st_ref_get(v_a_1545_);
v_env_1551_ = lean_ctor_get(v___x_1547_, 0);
lean_inc_ref(v_env_1551_);
lean_dec(v___x_1547_);
v___x_1552_ = l_Lean_Environment_header(v_env_1551_);
lean_dec_ref(v_env_1551_);
v_isModule_1553_ = lean_ctor_get_uint8(v___x_1552_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1552_);
if (v_isModule_1553_ == 0)
{
lean_dec(v_declName_1542_);
lean_dec(v_attrName_1541_);
goto v___jp_1548_;
}
else
{
uint8_t v___x_1554_; uint8_t v___x_1555_; 
v___x_1554_ = 1;
v___x_1555_ = l_Lean_instBEqAttributeKind_beq(v_attrKind_1543_, v___x_1554_);
if (v___x_1555_ == 0)
{
lean_object* v___x_1556_; lean_object* v___f_1557_; 
v___x_1556_ = lean_box(v_isModule_1553_);
v___f_1557_ = lean_alloc_closure((void*)(l_Lean_ensureAttrDeclIsPublic___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1557_, 0, v_declName_1542_);
lean_closure_set(v___f_1557_, 1, v___x_1556_);
lean_closure_set(v___f_1557_, 2, v_attrName_1541_);
return l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(v___f_1557_, v_isModule_1553_, v_a_1544_, v_a_1545_);
}
else
{
lean_dec(v_declName_1542_);
lean_dec(v_attrName_1541_);
goto v___jp_1548_;
}
}
v___jp_1548_:
{
lean_object* v___x_1549_; uint8_t v_tag_1550_; 
v___x_1549_ = lean_box(0);
v_tag_1550_ = 0;
struct lean_results_1 _res = {v___x_1549_, v_tag_1550_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___boxed(lean_object* v_attrName_1560_, lean_object* v_declName_1561_, lean_object* v_attrKind_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_){
_start:
{
uint8_t v_attrKind_boxed_1566_; lean_object* v_res_1567_; 
v_attrKind_boxed_1566_ = lean_unbox(v_attrKind_1562_);
{
struct lean_results_1 _res = l_Lean_ensureAttrDeclIsPublic(v_attrName_1560_, v_declName_1561_, v_attrKind_boxed_1566_, v_a_1563_, v_a_1564_);
v_res_1567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1567_, 0, _res.v0);
}
lean_dec(v_a_1564_);
lean_dec_ref(v_a_1563_);
return v_res_1567_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0(lean_object* v_opt_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_){
_start:
{
return l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(v_opt_1568_, v___y_1569_);
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___boxed(lean_object* v_opt_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_){
_start:
{
lean_object* v_res_1578_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0(v_opt_1574_, v___y_1575_, v___y_1576_);
v_res_1578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1578_, 0, _res.v0);
}
lean_dec(v___y_1576_);
lean_dec_ref(v___y_1575_);
lean_dec_ref(v_opt_1574_);
return v_res_1578_;
}
}
static lean_object* _init_l_Lean_ensureAttrDeclIsMeta___closed__1(void){
_start:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1580_ = ((lean_object*)(l_Lean_ensureAttrDeclIsMeta___closed__0));
v___x_1581_ = l_Lean_stringToMessageData(v___x_1580_);
return v___x_1581_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ensureAttrDeclIsMeta(lean_object* v_attrName_1582_, lean_object* v_declName_1583_, uint8_t v_attrKind_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_){
_start:
{
lean_object* v___x_1588_; lean_object* v_env_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; uint8_t v_isModule_1592_; 
v___x_1588_ = lean_st_ref_get(v_a_1586_);
v_env_1589_ = lean_ctor_get(v___x_1588_, 0);
lean_inc_ref(v_env_1589_);
lean_dec(v___x_1588_);
v___x_1590_ = lean_st_ref_get(v_a_1586_);
v___x_1591_ = l_Lean_Environment_header(v_env_1589_);
lean_dec_ref(v_env_1589_);
v_isModule_1592_ = lean_ctor_get_uint8(v___x_1591_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1591_);
if (v_isModule_1592_ == 0)
{
lean_dec(v___x_1590_);
return l_Lean_ensureAttrDeclIsPublic(v_attrName_1582_, v_declName_1583_, v_attrKind_1584_, v_a_1585_, v_a_1586_);
}
else
{
lean_object* v_env_1595_; lean_object* v___x_1596_; uint8_t v___x_1597_; 
v_env_1595_ = lean_ctor_get(v___x_1590_, 0);
lean_inc_ref(v_env_1595_);
lean_dec(v___x_1590_);
v___x_1596_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1595_, v_declName_1583_);
lean_inc(v_declName_1583_);
v___x_1597_ = l_Lean_isMarkedMeta(v_env_1595_, v_declName_1583_, v___x_1596_);
lean_dec(v___x_1596_);
lean_dec_ref(v_env_1595_);
if (v___x_1597_ == 0)
{
lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; 
v___x_1598_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1599_ = l_Lean_MessageData_ofName(v_attrName_1582_);
v___x_1600_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1600_, 0, v___x_1598_);
lean_ctor_set(v___x_1600_, 1, v___x_1599_);
v___x_1601_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1602_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1602_, 0, v___x_1600_);
lean_ctor_set(v___x_1602_, 1, v___x_1601_);
v___x_1603_ = l_Lean_MessageData_ofConstName(v_declName_1583_, v___x_1597_);
v___x_1604_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1604_, 0, v___x_1602_);
lean_ctor_set(v___x_1604_, 1, v___x_1603_);
v___x_1605_ = lean_obj_once(&l_Lean_ensureAttrDeclIsMeta___closed__1, &l_Lean_ensureAttrDeclIsMeta___closed__1_once, _init_l_Lean_ensureAttrDeclIsMeta___closed__1);
v___x_1606_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1604_);
lean_ctor_set(v___x_1606_, 1, v___x_1605_);
return l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1606_, v_a_1585_, v_a_1586_);
}
else
{
return l_Lean_ensureAttrDeclIsPublic(v_attrName_1582_, v_declName_1583_, v_attrKind_1584_, v_a_1585_, v_a_1586_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsMeta___boxed(lean_object* v_attrName_1611_, lean_object* v_declName_1612_, lean_object* v_attrKind_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_){
_start:
{
uint8_t v_attrKind_boxed_1617_; lean_object* v_res_1618_; 
v_attrKind_boxed_1617_ = lean_unbox(v_attrKind_1613_);
{
struct lean_results_1 _res = l_Lean_ensureAttrDeclIsMeta(v_attrName_1611_, v_declName_1612_, v_attrKind_boxed_1617_, v_a_1614_, v_a_1615_);
v_res_1618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1618_, 0, _res.v0);
}
lean_dec(v_a_1615_);
lean_dec_ref(v_a_1614_);
return v_res_1618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedTagAttribute_default___lam__0(lean_object* v_x_1622_, lean_object* v___y_1623_){
_start:
{
lean_object* v___x_1625_; uint8_t v_tag_1626_; 
v___x_1625_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v_tag_1626_ = 1;
struct lean_results_1 _res = {v___x_1625_, v_tag_1626_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0___boxed(lean_object* v_x_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_){
_start:
{
lean_object* v_res_1630_; 
{
struct lean_results_1 _res = l_Lean_instInhabitedTagAttribute_default___lam__0(v_x_1627_, v___y_1628_);
v_res_1630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1630_, 0, _res.v0);
}
lean_dec_ref(v___y_1628_);
lean_dec_ref(v_x_1627_);
return v_res_1630_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__1(lean_object* v_s_1631_, lean_object* v_x_1632_){
_start:
{
lean_inc(v_s_1631_);
return v_s_1631_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__1___boxed(lean_object* v_s_1633_, lean_object* v_x_1634_){
_start:
{
lean_object* v_res_1635_; 
v_res_1635_ = l_Lean_instInhabitedTagAttribute_default___lam__1(v_s_1633_, v_x_1634_);
lean_dec(v_x_1634_);
lean_dec(v_s_1633_);
return v_res_1635_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2(lean_object* v_x_1640_, lean_object* v_x_1641_){
_start:
{
lean_object* v___x_1642_; 
v___x_1642_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__1));
return v___x_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2___boxed(lean_object* v_x_1643_, lean_object* v_x_1644_){
_start:
{
lean_object* v_res_1645_; 
v_res_1645_ = l_Lean_instInhabitedTagAttribute_default___lam__2(v_x_1643_, v_x_1644_);
lean_dec(v_x_1644_);
lean_dec_ref(v_x_1643_);
return v_res_1645_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__3(lean_object* v_x_1646_){
_start:
{
lean_object* v___x_1647_; 
v___x_1647_ = lean_box(0);
return v___x_1647_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__3___boxed(lean_object* v_x_1648_){
_start:
{
lean_object* v_res_1649_; 
v_res_1649_ = l_Lean_instInhabitedTagAttribute_default___lam__3(v_x_1648_);
lean_dec(v_x_1648_);
return v_res_1649_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__4(void){
_start:
{
lean_object* v___x_1654_; 
v___x_1654_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_1654_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__5(void){
_start:
{
lean_object* v___f_1655_; lean_object* v___f_1656_; lean_object* v___f_1657_; lean_object* v___f_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; 
v___f_1655_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__3));
v___f_1656_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__2));
v___f_1657_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__1));
v___f_1658_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__0));
v___x_1659_ = lean_box(0);
v___x_1660_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_1661_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1661_, 0, v___x_1660_);
lean_ctor_set(v___x_1661_, 1, v___x_1659_);
lean_ctor_set(v___x_1661_, 2, v___f_1658_);
lean_ctor_set(v___x_1661_, 3, v___f_1657_);
lean_ctor_set(v___x_1661_, 4, v___f_1656_);
lean_ctor_set(v___x_1661_, 5, v___f_1655_);
return v___x_1661_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__6(void){
_start:
{
lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1662_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__5, &l_Lean_instInhabitedTagAttribute_default___closed__5_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__5);
v___x_1663_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default));
v___x_1664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1663_);
lean_ctor_set(v___x_1664_, 1, v___x_1662_);
return v___x_1664_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default(void){
_start:
{
lean_object* v___x_1665_; 
v___x_1665_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__6, &l_Lean_instInhabitedTagAttribute_default___closed__6_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__6);
return v___x_1665_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute(void){
_start:
{
lean_object* v___x_1666_; 
v___x_1666_ = l_Lean_instInhabitedTagAttribute_default;
return v___x_1666_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___auto__1(void){
_start:
{
lean_object* v___x_1667_; 
v___x_1667_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_1667_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1(lean_object* v_x_1668_){
_start:
{
lean_object* v___x_1669_; 
v___x_1669_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0));
return v___x_1669_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1___boxed(lean_object* v_x_1670_){
_start:
{
lean_object* v_res_1671_; 
v_res_1671_ = l_Lean_registerTagAttribute___lam__1(v_x_1670_);
lean_dec(v_x_1670_);
return v_res_1671_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0(lean_object* v_newState_1672_, lean_object* v_x_1673_, lean_object* v_x_1674_){
_start:
{
if (!lean_is_scalar(v_x_1674_))
{
lean_object* v_head_1675_; lean_object* v_tail_1676_; uint8_t v___x_1677_; 
v_head_1675_ = lean_ctor_get(v_x_1674_, 0);
lean_inc(v_head_1675_);
v_tail_1676_ = lean_ctor_get(v_x_1674_, 1);
lean_inc(v_tail_1676_);
lean_dec_ref_known(v_x_1674_, 2);
v___x_1677_ = l_Lean_NameSet_contains(v_newState_1672_, v_head_1675_);
if (v___x_1677_ == 0)
{
lean_dec(v_head_1675_);
v_x_1674_ = v_tail_1676_;
goto _start;
}
else
{
lean_object* v___x_1679_; 
v___x_1679_ = l_Lean_NameSet_insert(v_x_1673_, v_head_1675_);
v_x_1673_ = v___x_1679_;
v_x_1674_ = v_tail_1676_;
goto _start;
}
}
else
{
return v_x_1673_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0___boxed(lean_object* v_newState_1681_, lean_object* v_x_1682_, lean_object* v_x_1683_){
_start:
{
lean_object* v_res_1684_; 
v_res_1684_ = l_List_foldl___at___00Lean_registerTagAttribute_spec__0(v_newState_1681_, v_x_1682_, v_x_1683_);
lean_dec(v_newState_1681_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0(lean_object* v_x_1685_, lean_object* v_newState_1686_, lean_object* v_newConsts_1687_, lean_object* v_s_1688_){
_start:
{
lean_object* v___x_1689_; 
v___x_1689_ = l_List_foldl___at___00Lean_registerTagAttribute_spec__0(v_newState_1686_, v_s_1688_, v_newConsts_1687_);
return v___x_1689_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0___boxed(lean_object* v_x_1690_, lean_object* v_newState_1691_, lean_object* v_newConsts_1692_, lean_object* v_s_1693_){
_start:
{
lean_object* v_res_1694_; 
v_res_1694_ = l_Lean_registerTagAttribute___lam__0(v_x_1690_, v_newState_1691_, v_newConsts_1692_, v_s_1693_);
lean_dec(v_newState_1691_);
lean_dec(v_x_1690_);
return v_res_1694_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__2(lean_object* v_s_1707_){
_start:
{
lean_object* v___x_1708_; lean_object* v___y_1710_; 
v___x_1708_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__2___closed__5));
if (!lean_is_scalar(v_s_1707_))
{
lean_object* v_size_1714_; 
v_size_1714_ = lean_ctor_get(v_s_1707_, 0);
v___y_1710_ = v_size_1714_;
goto v___jp_1709_;
}
else
{
lean_object* v___x_1715_; 
v___x_1715_ = lean_unsigned_to_nat(0u);
v___y_1710_ = v___x_1715_;
goto v___jp_1709_;
}
v___jp_1709_:
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; 
v___x_1711_ = l_Nat_reprFast(v___y_1710_);
v___x_1712_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1712_, 0, v___x_1711_);
v___x_1713_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1708_);
lean_ctor_set(v___x_1713_, 1, v___x_1712_);
return v___x_1713_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__2___boxed(lean_object* v_s_1716_){
_start:
{
lean_object* v_res_1717_; 
v_res_1717_ = l_Lean_registerTagAttribute___lam__2(v_s_1716_);
lean_dec(v_s_1716_);
return v_res_1717_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg(lean_object* v_as_1718_, size_t v_lo_1719_, size_t v_hi_1720_, size_t v_i_1721_, size_t v_k_1722_){
_start:
{
lean_object* v___y_1724_; uint8_t v___x_1736_; 
v___x_1736_ = lean_usize_dec_lt(v_k_1722_, v_hi_1720_);
if (v___x_1736_ == 0)
{
uint8_t v___x_1737_; 
v___x_1737_ = lean_usize_dec_eq(v_lo_1719_, v_hi_1720_);
if (v___x_1737_ == 0)
{
lean_object* v_as_1738_; uint8_t v___x_1739_; 
v_as_1738_ = lean_array_uswap(v_as_1718_, v_i_1721_, v_hi_1720_);
v___x_1739_ = lean_usize_dec_le(v_hi_1720_, v_i_1721_);
if (v___x_1739_ == 0)
{
lean_object* v___x_1740_; size_t v___x_1741_; size_t v___x_1742_; 
v___x_1740_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_as_1738_, v_lo_1719_, v_i_1721_, v_lo_1719_, v_lo_1719_);
v___x_1741_ = ((size_t)1ULL);
v___x_1742_ = lean_usize_add(v_i_1721_, v___x_1741_);
v_as_1718_ = v___x_1740_;
v_lo_1719_ = v___x_1742_;
v_i_1721_ = v___x_1742_;
v_k_1722_ = v___x_1742_;
goto _start;
}
else
{
return v_as_1738_;
}
}
else
{
return v_as_1718_;
}
}
else
{
uint8_t v___x_1744_; 
v___x_1744_ = lean_usize_dec_eq(v_k_1722_, v_lo_1719_);
if (v___x_1744_ == 0)
{
v___y_1724_ = v_as_1718_;
goto v___jp_1723_;
}
else
{
size_t v___x_1745_; size_t v___x_1746_; size_t v___x_1747_; size_t v_mid_1748_; lean_object* v___y_1750_; lean_object* v___y_1756_; lean_object* v___x_1761_; lean_object* v___x_1762_; uint8_t v___x_1763_; 
v___x_1745_ = lean_usize_sub(v_hi_1720_, v_lo_1719_);
v___x_1746_ = ((size_t)1ULL);
v___x_1747_ = lean_usize_shift_right(v___x_1745_, v___x_1746_);
v_mid_1748_ = lean_usize_add(v_lo_1719_, v___x_1747_);
v___x_1761_ = lean_array_uget_borrowed(v_as_1718_, v_mid_1748_);
v___x_1762_ = lean_array_uget_borrowed(v_as_1718_, v_lo_1719_);
v___x_1763_ = l_Lean_Name_quickLt(v___x_1761_, v___x_1762_);
if (v___x_1763_ == 0)
{
v___y_1756_ = v_as_1718_;
goto v___jp_1755_;
}
else
{
lean_object* v___x_1764_; 
v___x_1764_ = lean_array_uswap(v_as_1718_, v_lo_1719_, v_mid_1748_);
v___y_1756_ = v___x_1764_;
goto v___jp_1755_;
}
v___jp_1749_:
{
lean_object* v___x_1751_; lean_object* v___x_1752_; uint8_t v___x_1753_; 
v___x_1751_ = lean_array_uget_borrowed(v___y_1750_, v_mid_1748_);
v___x_1752_ = lean_array_uget_borrowed(v___y_1750_, v_hi_1720_);
v___x_1753_ = l_Lean_Name_quickLt(v___x_1751_, v___x_1752_);
if (v___x_1753_ == 0)
{
v___y_1724_ = v___y_1750_;
goto v___jp_1723_;
}
else
{
lean_object* v___x_1754_; 
v___x_1754_ = lean_array_uswap(v___y_1750_, v_mid_1748_, v_hi_1720_);
v___y_1724_ = v___x_1754_;
goto v___jp_1723_;
}
}
v___jp_1755_:
{
lean_object* v___x_1757_; lean_object* v___x_1758_; uint8_t v___x_1759_; 
v___x_1757_ = lean_array_uget_borrowed(v___y_1756_, v_hi_1720_);
v___x_1758_ = lean_array_uget_borrowed(v___y_1756_, v_lo_1719_);
v___x_1759_ = l_Lean_Name_quickLt(v___x_1757_, v___x_1758_);
if (v___x_1759_ == 0)
{
v___y_1750_ = v___y_1756_;
goto v___jp_1749_;
}
else
{
lean_object* v___x_1760_; 
v___x_1760_ = lean_array_uswap(v___y_1756_, v_lo_1719_, v_hi_1720_);
v___y_1750_ = v___x_1760_;
goto v___jp_1749_;
}
}
}
}
v___jp_1723_:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; uint8_t v___x_1727_; 
v___x_1725_ = lean_array_uget_borrowed(v___y_1724_, v_k_1722_);
v___x_1726_ = lean_array_uget_borrowed(v___y_1724_, v_hi_1720_);
v___x_1727_ = l_Lean_Name_quickLt(v___x_1725_, v___x_1726_);
if (v___x_1727_ == 0)
{
size_t v___x_1728_; size_t v___x_1729_; 
v___x_1728_ = ((size_t)1ULL);
v___x_1729_ = lean_usize_add(v_k_1722_, v___x_1728_);
v_as_1718_ = v___y_1724_;
v_k_1722_ = v___x_1729_;
goto _start;
}
else
{
lean_object* v___x_1731_; size_t v___x_1732_; size_t v___x_1733_; size_t v___x_1734_; 
v___x_1731_ = lean_array_uswap(v___y_1724_, v_i_1721_, v_k_1722_);
v___x_1732_ = ((size_t)1ULL);
v___x_1733_ = lean_usize_add(v_i_1721_, v___x_1732_);
v___x_1734_ = lean_usize_add(v_k_1722_, v___x_1732_);
v_as_1718_ = v___x_1731_;
v_i_1721_ = v___x_1733_;
v_k_1722_ = v___x_1734_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg___boxed(lean_object* v_as_1765_, lean_object* v_lo_1766_, lean_object* v_hi_1767_, lean_object* v_i_1768_, lean_object* v_k_1769_){
_start:
{
size_t v_lo_boxed_1770_; size_t v_hi_boxed_1771_; size_t v_i_boxed_1772_; size_t v_k_boxed_1773_; lean_object* v_res_1774_; 
v_lo_boxed_1770_ = lean_unbox_usize(v_lo_1766_);
lean_dec(v_lo_1766_);
v_hi_boxed_1771_ = lean_unbox_usize(v_hi_1767_);
lean_dec(v_hi_1767_);
v_i_boxed_1772_ = lean_unbox_usize(v_i_1768_);
lean_dec(v_i_1768_);
v_k_boxed_1773_ = lean_unbox_usize(v_k_1769_);
lean_dec(v_k_1769_);
v_res_1774_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_as_1765_, v_lo_boxed_1770_, v_hi_boxed_1771_, v_i_boxed_1772_, v_k_boxed_1773_);
return v_res_1774_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(lean_object* v_env_1775_, lean_object* v_as_1776_, size_t v_i_1777_, size_t v_stop_1778_, lean_object* v_b_1779_){
_start:
{
lean_object* v___y_1781_; uint8_t v___x_1785_; 
v___x_1785_ = lean_usize_dec_eq(v_i_1777_, v_stop_1778_);
if (v___x_1785_ == 0)
{
lean_object* v___x_1786_; uint8_t v___x_1787_; lean_object* v___x_1788_; uint8_t v___x_1789_; 
v___x_1786_ = lean_array_uget_borrowed(v_as_1776_, v_i_1777_);
v___x_1787_ = 1;
lean_inc_ref(v_env_1775_);
v___x_1788_ = l_Lean_Environment_setExporting(v_env_1775_, v___x_1787_);
v___x_1789_ = l_Lean_Environment_contains(v___x_1788_, v___x_1786_, v___x_1787_);
lean_dec_ref(v___x_1788_);
if (v___x_1789_ == 0)
{
v___y_1781_ = v_b_1779_;
goto v___jp_1780_;
}
else
{
lean_object* v___x_1790_; 
lean_inc(v___x_1786_);
v___x_1790_ = lean_array_push(v_b_1779_, v___x_1786_);
v___y_1781_ = v___x_1790_;
goto v___jp_1780_;
}
}
else
{
lean_dec_ref(v_env_1775_);
return v_b_1779_;
}
v___jp_1780_:
{
size_t v___x_1782_; size_t v___x_1783_; 
v___x_1782_ = ((size_t)1ULL);
v___x_1783_ = lean_usize_add(v_i_1777_, v___x_1782_);
v_i_1777_ = v___x_1783_;
v_b_1779_ = v___y_1781_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2___boxed(lean_object* v_env_1791_, lean_object* v_as_1792_, lean_object* v_i_1793_, lean_object* v_stop_1794_, lean_object* v_b_1795_){
_start:
{
size_t v_i_boxed_1796_; size_t v_stop_boxed_1797_; lean_object* v_res_1798_; 
v_i_boxed_1796_ = lean_unbox_usize(v_i_1793_);
lean_dec(v_i_1793_);
v_stop_boxed_1797_ = lean_unbox_usize(v_stop_1794_);
lean_dec(v_stop_1794_);
v_res_1798_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(v_env_1791_, v_as_1792_, v_i_boxed_1796_, v_stop_boxed_1797_, v_b_1795_);
lean_dec_ref(v_as_1792_);
return v_res_1798_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(lean_object* v_init_1799_, lean_object* v_x_1800_){
_start:
{
if (!lean_is_scalar(v_x_1800_))
{
lean_object* v_k_1801_; lean_object* v_l_1802_; lean_object* v_r_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; 
v_k_1801_ = lean_ctor_get(v_x_1800_, 1);
lean_inc(v_k_1801_);
v_l_1802_ = lean_ctor_get(v_x_1800_, 3);
lean_inc(v_l_1802_);
v_r_1803_ = lean_ctor_get(v_x_1800_, 4);
lean_inc(v_r_1803_);
lean_dec_ref_known(v_x_1800_, 5);
v___x_1804_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v_init_1799_, v_l_1802_);
v___x_1805_ = lean_array_push(v___x_1804_, v_k_1801_);
v_init_1799_ = v___x_1805_;
v_x_1800_ = v_r_1803_;
goto _start;
}
else
{
return v_init_1799_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__3(lean_object* v_env_1808_, lean_object* v_es_1809_){
_start:
{
lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___y_1813_; lean_object* v___x_1821_; lean_object* v___x_1822_; uint8_t v___x_1823_; 
v___x_1810_ = lean_unsigned_to_nat(0u);
v___x_1811_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0));
v___x_1821_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v___x_1811_, v_es_1809_);
v___x_1822_ = lean_array_get_size(v___x_1821_);
v___x_1823_ = lean_nat_dec_eq(v___x_1822_, v___x_1810_);
if (v___x_1823_ == 0)
{
lean_object* v___x_1824_; lean_object* v___y_1826_; lean_object* v___y_1827_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___y_1838_; uint8_t v___x_1840_; 
v___x_1824_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__3___closed__0));
v___x_1835_ = lean_unsigned_to_nat(1u);
v___x_1836_ = lean_nat_sub(v___x_1822_, v___x_1835_);
v___x_1840_ = lean_nat_dec_le(v___x_1810_, v___x_1836_);
if (v___x_1840_ == 0)
{
lean_inc(v___x_1836_);
v___y_1838_ = v___x_1836_;
goto v___jp_1837_;
}
else
{
v___y_1838_ = v___x_1810_;
goto v___jp_1837_;
}
v___jp_1825_:
{
size_t v___x_1828_; lean_object* v___x_1829_; uint8_t v___x_1830_; 
v___x_1828_ = lean_usize_of_nat(v___x_1822_);
v___x_1829_ = lean_usize_to_nat(v___x_1828_);
v___x_1830_ = lean_nat_dec_eq(v___x_1829_, v___x_1822_);
lean_dec(v___x_1829_);
if (v___x_1830_ == 0)
{
lean_object* v___x_1831_; 
v___x_1831_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_1824_, v___x_1822_, v___x_1821_, v___y_1826_, v___y_1827_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1827_);
v___y_1813_ = v___x_1831_;
goto v___jp_1812_;
}
else
{
size_t v_lo_1832_; size_t v_hi_1833_; lean_object* v___x_1834_; 
v_lo_1832_ = lean_usize_of_nat(v___y_1826_);
lean_dec(v___y_1826_);
v_hi_1833_ = lean_usize_of_nat(v___y_1827_);
lean_dec(v___y_1827_);
v___x_1834_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v___x_1821_, v_lo_1832_, v_hi_1833_, v_lo_1832_, v_lo_1832_);
v___y_1813_ = v___x_1834_;
goto v___jp_1812_;
}
}
v___jp_1837_:
{
uint8_t v___x_1839_; 
v___x_1839_ = lean_nat_dec_le(v___y_1838_, v___x_1836_);
if (v___x_1839_ == 0)
{
lean_dec(v___x_1836_);
lean_inc(v___y_1838_);
v___y_1826_ = v___y_1838_;
v___y_1827_ = v___y_1838_;
goto v___jp_1825_;
}
else
{
v___y_1826_ = v___y_1838_;
v___y_1827_ = v___x_1836_;
goto v___jp_1825_;
}
}
}
else
{
v___y_1813_ = v___x_1821_;
goto v___jp_1812_;
}
v___jp_1812_:
{
lean_object* v___x_1814_; uint8_t v___x_1815_; 
v___x_1814_ = lean_array_get_size(v___y_1813_);
v___x_1815_ = lean_nat_dec_lt(v___x_1810_, v___x_1814_);
if (v___x_1815_ == 0)
{
lean_object* v___x_1816_; 
lean_dec_ref(v_env_1808_);
v___x_1816_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1811_);
lean_ctor_set(v___x_1816_, 1, v___x_1811_);
lean_ctor_set(v___x_1816_, 2, v___y_1813_);
return v___x_1816_;
}
else
{
size_t v___x_1817_; size_t v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; 
v___x_1817_ = ((size_t)0ULL);
v___x_1818_ = lean_usize_of_nat(v___x_1814_);
v___x_1819_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(v_env_1808_, v___y_1813_, v___x_1817_, v___x_1818_, v___x_1811_);
lean_inc_ref(v___x_1819_);
v___x_1820_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1820_, 0, v___x_1819_);
lean_ctor_set(v___x_1820_, 1, v___x_1819_);
lean_ctor_set(v___x_1820_, 2, v___y_1813_);
return v___x_1820_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerTagAttribute___lam__4(lean_object* v_name_1841_, lean_object* v_decl_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_){
_start:
{
lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; 
v___x_1846_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_1847_ = l_Lean_MessageData_ofName(v_name_1841_);
v___x_1848_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1848_, 0, v___x_1846_);
lean_ctor_set(v___x_1848_, 1, v___x_1847_);
v___x_1849_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_1850_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1850_, 0, v___x_1848_);
lean_ctor_set(v___x_1850_, 1, v___x_1849_);
return l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1850_, v___y_1843_, v___y_1844_);
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4___boxed(lean_object* v_name_1853_, lean_object* v_decl_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_){
_start:
{
lean_object* v_res_1858_; 
{
struct lean_results_1 _res = l_Lean_registerTagAttribute___lam__4(v_name_1853_, v_decl_1854_, v___y_1855_, v___y_1856_);
v_res_1858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1858_, 0, _res.v0);
}
lean_dec(v___y_1856_);
lean_dec_ref(v___y_1855_);
lean_dec(v_decl_1854_);
return v_res_1858_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerTagAttribute___lam__5(lean_object* v___x_1859_, lean_object* v_x_1860_, lean_object* v_x_1861_){
_start:
{
uint8_t v_tag_1863_; 
v_tag_1863_ = 0;
struct lean_results_1 _res = {v___x_1859_, v_tag_1863_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5___boxed(lean_object* v___x_1864_, lean_object* v_x_1865_, lean_object* v_x_1866_, lean_object* v___y_1867_){
_start:
{
lean_object* v_res_1868_; 
{
struct lean_results_1 _res = l_Lean_registerTagAttribute___lam__5(v___x_1864_, v_x_1865_, v_x_1866_);
v_res_1868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1868_, 0, _res.v0);
}
lean_dec_ref(v_x_1866_);
lean_dec_ref(v_x_1865_);
return v_res_1868_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerTagAttribute___lam__6(lean_object* v___x_1869_){
_start:
{
uint8_t v_tag_1871_; 
v_tag_1871_ = 0;
struct lean_results_1 _res = {v___x_1869_, v_tag_1871_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6___boxed(lean_object* v___x_1872_, lean_object* v___y_1873_){
_start:
{
lean_object* v_res_1874_; 
{
struct lean_results_1 _res = l_Lean_registerTagAttribute___lam__6(v___x_1872_);
v_res_1874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1874_, 0, _res.v0);
}
return v_res_1874_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__7(lean_object* v_a_1875_, lean_object* v_decl_1876_, lean_object* v_s_1877_){
_start:
{
lean_object* v_addEntryFn_1878_; lean_object* v_importedEntries_1879_; lean_object* v_state_1880_; lean_object* v___x_1882_; uint8_t v_isShared_1883_; uint8_t v_isSharedCheck_1888_; 
v_addEntryFn_1878_ = lean_ctor_get(v_a_1875_, 3);
lean_inc(v_addEntryFn_1878_);
lean_dec_ref(v_a_1875_);
v_importedEntries_1879_ = lean_ctor_get(v_s_1877_, 0);
v_state_1880_ = lean_ctor_get(v_s_1877_, 1);
v_isSharedCheck_1888_ = !lean_is_exclusive(v_s_1877_);
if (v_isSharedCheck_1888_ == 0)
{
v___x_1882_ = v_s_1877_;
v_isShared_1883_ = v_isSharedCheck_1888_;
goto v_resetjp_1881_;
}
else
{
lean_inc(v_state_1880_);
lean_inc(v_importedEntries_1879_);
lean_dec(v_s_1877_);
v___x_1882_ = lean_box(0);
v_isShared_1883_ = v_isSharedCheck_1888_;
goto v_resetjp_1881_;
}
v_resetjp_1881_:
{
lean_object* v_state_1884_; lean_object* v___x_1886_; 
v_state_1884_ = lean_apply_2(v_addEntryFn_1878_, v_state_1880_, v_decl_1876_);
if (v_isShared_1883_ == 0)
{
lean_ctor_set(v___x_1882_, 1, v_state_1884_);
v___x_1886_ = v___x_1882_;
goto v_reusejp_1885_;
}
else
{
lean_object* v_reuseFailAlloc_1887_; 
v_reuseFailAlloc_1887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1887_, 0, v_importedEntries_1879_);
lean_ctor_set(v_reuseFailAlloc_1887_, 1, v_state_1884_);
v___x_1886_ = v_reuseFailAlloc_1887_;
goto v_reusejp_1885_;
}
v_reusejp_1885_:
{
return v___x_1886_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(lean_object* v_attrName_1889_, lean_object* v_declName_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_){
_start:
{
lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; uint8_t v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; 
v___x_1894_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1895_ = l_Lean_MessageData_ofName(v_attrName_1889_);
v___x_1896_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1896_, 0, v___x_1894_);
lean_ctor_set(v___x_1896_, 1, v___x_1895_);
v___x_1897_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1898_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1898_, 0, v___x_1896_);
lean_ctor_set(v___x_1898_, 1, v___x_1897_);
v___x_1899_ = 0;
v___x_1900_ = l_Lean_MessageData_ofConstName(v_declName_1890_, v___x_1899_);
v___x_1901_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1898_);
lean_ctor_set(v___x_1901_, 1, v___x_1900_);
v___x_1902_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5);
v___x_1903_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1903_, 0, v___x_1901_);
lean_ctor_set(v___x_1903_, 1, v___x_1902_);
return l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1903_, v___y_1891_, v___y_1892_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg___boxed(lean_object* v_attrName_1906_, lean_object* v_declName_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_){
_start:
{
lean_object* v_res_1911_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_attrName_1906_, v_declName_1907_, v___y_1908_, v___y_1909_);
v_res_1911_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1911_, 0, _res.v0);
}
lean_dec(v___y_1909_);
lean_dec_ref(v___y_1908_);
return v_res_1911_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(lean_object* v_attrName_1912_, lean_object* v_declName_1913_, lean_object* v_asyncPrefix_x3f_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_){
_start:
{
lean_object* v___y_1919_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_1914_))
{
lean_object* v_val_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; 
v_val_1934_ = lean_ctor_get(v_asyncPrefix_x3f_1914_, 0);
lean_inc(v_val_1934_);
lean_dec_ref_known(v_asyncPrefix_x3f_1914_, 1);
v___x_1935_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3);
v___x_1936_ = l_Lean_MessageData_ofName(v_val_1934_);
v___x_1937_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1937_, 0, v___x_1935_);
lean_ctor_set(v___x_1937_, 1, v___x_1936_);
v___x_1938_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_1939_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1939_, 0, v___x_1937_);
lean_ctor_set(v___x_1939_, 1, v___x_1938_);
v___y_1919_ = v___x_1939_;
goto v___jp_1918_;
}
else
{
lean_object* v___x_1933_; 
v___x_1933_ = l_Lean_MessageData_nil;
v___y_1919_ = v___x_1933_;
goto v___jp_1918_;
}
v___jp_1918_:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; uint8_t v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; 
v___x_1920_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1921_ = l_Lean_MessageData_ofName(v_attrName_1912_);
v___x_1922_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1922_, 0, v___x_1920_);
lean_ctor_set(v___x_1922_, 1, v___x_1921_);
v___x_1923_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1924_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1924_, 0, v___x_1922_);
lean_ctor_set(v___x_1924_, 1, v___x_1923_);
v___x_1925_ = 0;
v___x_1926_ = l_Lean_MessageData_ofConstName(v_declName_1913_, v___x_1925_);
v___x_1927_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1924_);
lean_ctor_set(v___x_1927_, 1, v___x_1926_);
v___x_1928_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1);
v___x_1929_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1929_, 0, v___x_1927_);
lean_ctor_set(v___x_1929_, 1, v___x_1928_);
v___x_1930_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1930_, 0, v___x_1929_);
lean_ctor_set(v___x_1930_, 1, v___y_1919_);
return l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1930_, v___y_1915_, v___y_1916_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg___boxed(lean_object* v_attrName_1940_, lean_object* v_declName_1941_, lean_object* v_asyncPrefix_x3f_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_){
_start:
{
lean_object* v_res_1946_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_attrName_1940_, v_declName_1941_, v_asyncPrefix_x3f_1942_, v___y_1943_, v___y_1944_);
v_res_1946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1946_, 0, _res.v0);
}
lean_dec(v___y_1944_);
lean_dec_ref(v___y_1943_);
return v_res_1946_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(lean_object* v_name_1947_, uint8_t v_kind_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_){
_start:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___y_1958_; 
v___x_1952_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1);
v___x_1953_ = l_Lean_MessageData_ofName(v_name_1947_);
v___x_1954_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1954_, 0, v___x_1952_);
lean_ctor_set(v___x_1954_, 1, v___x_1953_);
v___x_1955_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3);
v___x_1956_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1956_, 0, v___x_1954_);
lean_ctor_set(v___x_1956_, 1, v___x_1955_);
switch(v_kind_1948_)
{
case 0:
{
lean_object* v___x_1966_; 
v___x_1966_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__0));
v___y_1958_ = v___x_1966_;
goto v___jp_1957_;
}
case 1:
{
lean_object* v___x_1967_; 
v___x_1967_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__1));
v___y_1958_ = v___x_1967_;
goto v___jp_1957_;
}
case 2:
{
lean_object* v___x_1968_; 
v___x_1968_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
v___y_1958_ = v___x_1968_;
goto v___jp_1957_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1957_:
{
lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; 
lean_inc_ref(v___y_1958_);
v___x_1959_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1959_, 0, v___y_1958_);
v___x_1960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1959_);
v___x_1961_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1956_);
lean_ctor_set(v___x_1961_, 1, v___x_1960_);
v___x_1962_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_1963_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1963_, 0, v___x_1961_);
lean_ctor_set(v___x_1963_, 1, v___x_1962_);
return l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1963_, v___y_1949_, v___y_1950_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg___boxed(lean_object* v_name_1969_, lean_object* v_kind_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_){
_start:
{
uint8_t v_kind_boxed_1974_; lean_object* v_res_1975_; 
v_kind_boxed_1974_ = lean_unbox(v_kind_1970_);
{
struct lean_results_1 _res = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_1969_, v_kind_boxed_1974_, v___y_1971_, v___y_1972_);
v_res_1975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1975_, 0, _res.v0);
}
lean_dec(v___y_1972_);
lean_dec_ref(v___y_1971_);
return v_res_1975_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerTagAttribute___lam__8(lean_object* v_a_1976_, lean_object* v_validate_1977_, lean_object* v_name_1978_, lean_object* v_decl_1979_, lean_object* v_stx_1980_, uint8_t v_kind_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_){
_start:
{
lean_object* v___y_1986_; lean_object* v_nextMacroScope_1987_; lean_object* v_ngen_1988_; lean_object* v_auxDeclNGen_1989_; lean_object* v_traceState_1990_; lean_object* v_recordedDeps_1991_; lean_object* v_messages_1992_; lean_object* v_infoState_1993_; lean_object* v_snapshotTasks_1994_; lean_object* v___y_1995_; lean_object* v___y_1996_; lean_object* v___f_2001_; lean_object* v___y_2003_; lean_object* v___y_2004_; lean_object* v___y_2025_; lean_object* v___y_2026_; lean_object* v___y_2027_; lean_object* v___y_2040_; uint8_t v___y_2041_; 
lean_inc(v_decl_1979_);
lean_inc_ref(v_a_1976_);
v___f_2001_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__7), 3, 2);
lean_closure_set(v___f_2001_, 0, v_a_1976_);
lean_closure_set(v___f_2001_, 1, v_decl_1979_);
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_1980_, v___y_1982_, v___y_1983_);
v___y_2040_ = _res.v0;
v___y_2041_ = _res.v1;
}
if (v___y_2041_ == 0)
{
uint8_t v___x_2042_; uint8_t v___x_2043_; 
lean_dec(v___y_2040_);
v___x_2042_ = 0;
v___x_2043_ = l_Lean_instBEqAttributeKind_beq(v_kind_1981_, v___x_2042_);
if (v___x_2043_ == 0)
{
lean_dec_ref(v___f_2001_);
lean_dec(v_decl_1979_);
lean_dec_ref(v_validate_1977_);
lean_dec_ref(v_a_1976_);
return l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_1978_, v_kind_1981_, v___y_1982_, v___y_1983_);
}
else
{
goto v___jp_2034_;
}
}
else
{
lean_dec_ref(v___f_2001_);
lean_dec(v_decl_1979_);
lean_dec(v_name_1978_);
lean_dec_ref(v_validate_1977_);
lean_dec_ref(v_a_1976_);
struct lean_results_1 _res = {v___y_2040_, v___y_2041_};
return _res;
}
v___jp_1985_:
{
lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; uint8_t v_tag_2000_; 
v___x_1997_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_1998_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1998_, 0, v___y_1996_);
lean_ctor_set(v___x_1998_, 1, v_nextMacroScope_1987_);
lean_ctor_set(v___x_1998_, 2, v_ngen_1988_);
lean_ctor_set(v___x_1998_, 3, v_auxDeclNGen_1989_);
lean_ctor_set(v___x_1998_, 4, v_traceState_1990_);
lean_ctor_set(v___x_1998_, 5, v___x_1997_);
lean_ctor_set(v___x_1998_, 6, v_recordedDeps_1991_);
lean_ctor_set(v___x_1998_, 7, v_messages_1992_);
lean_ctor_set(v___x_1998_, 8, v_infoState_1993_);
lean_ctor_set(v___x_1998_, 9, v_snapshotTasks_1994_);
v___x_1999_ = lean_st_ref_put(v___y_1986_, v___x_1998_);
v_tag_2000_ = 0;
struct lean_results_1 _res = {v___y_1995_, v_tag_2000_};
return _res;
}
v___jp_2002_:
{
lean_object* v___x_2005_; 
lean_inc(v___y_2004_);
lean_inc_ref(v___y_2003_);
lean_inc(v_decl_1979_);
v___x_2005_ = lean_apply_4(v_validate_1977_, v_decl_1979_, v___y_2003_, v___y_2004_, lean_box(0));
if (lean_ptr_tag(v___x_2005_) == 0)
{
lean_object* v___x_2006_; lean_object* v_toEnvExtension_2007_; lean_object* v_env_2008_; lean_object* v_nextMacroScope_2009_; lean_object* v_ngen_2010_; lean_object* v_auxDeclNGen_2011_; lean_object* v_traceState_2012_; lean_object* v_recordedDeps_2013_; lean_object* v_messages_2014_; lean_object* v_infoState_2015_; lean_object* v_snapshotTasks_2016_; lean_object* v_asyncMode_2017_; uint8_t v_logWrites_2018_; lean_object* v___x_2019_; uint8_t v___x_2020_; 
lean_dec_ref_known(v___x_2005_, 1);
v___x_2006_ = lean_st_ref_take(v___y_2004_);
v_toEnvExtension_2007_ = lean_ctor_get(v_a_1976_, 0);
lean_inc_ref(v_toEnvExtension_2007_);
lean_dec_ref(v_a_1976_);
v_env_2008_ = lean_ctor_get(v___x_2006_, 0);
lean_inc_ref(v_env_2008_);
v_nextMacroScope_2009_ = lean_ctor_get(v___x_2006_, 1);
lean_inc(v_nextMacroScope_2009_);
v_ngen_2010_ = lean_ctor_get(v___x_2006_, 2);
lean_inc_ref(v_ngen_2010_);
v_auxDeclNGen_2011_ = lean_ctor_get(v___x_2006_, 3);
lean_inc_ref(v_auxDeclNGen_2011_);
v_traceState_2012_ = lean_ctor_get(v___x_2006_, 4);
lean_inc_ref(v_traceState_2012_);
v_recordedDeps_2013_ = lean_ctor_get(v___x_2006_, 6);
lean_inc_ref(v_recordedDeps_2013_);
v_messages_2014_ = lean_ctor_get(v___x_2006_, 7);
lean_inc_ref(v_messages_2014_);
v_infoState_2015_ = lean_ctor_get(v___x_2006_, 8);
lean_inc_ref(v_infoState_2015_);
v_snapshotTasks_2016_ = lean_ctor_get(v___x_2006_, 9);
lean_inc_ref(v_snapshotTasks_2016_);
lean_dec(v___x_2006_);
v_asyncMode_2017_ = lean_ctor_get(v_toEnvExtension_2007_, 2);
lean_inc(v_asyncMode_2017_);
v_logWrites_2018_ = lean_ctor_get_uint8(v_toEnvExtension_2007_, sizeof(void*)*6);
v___x_2019_ = lean_box(0);
v___x_2020_ = 1;
if (v_logWrites_2018_ == 0)
{
lean_object* v___x_2021_; 
v___x_2021_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2007_, v_env_2008_, v___f_2001_, v_asyncMode_2017_, v_decl_1979_, v___x_2020_);
lean_dec(v_asyncMode_2017_);
v___y_1986_ = v___y_2004_;
v_nextMacroScope_1987_ = v_nextMacroScope_2009_;
v_ngen_1988_ = v_ngen_2010_;
v_auxDeclNGen_1989_ = v_auxDeclNGen_2011_;
v_traceState_1990_ = v_traceState_2012_;
v_recordedDeps_1991_ = v_recordedDeps_2013_;
v_messages_1992_ = v_messages_2014_;
v_infoState_1993_ = v_infoState_2015_;
v_snapshotTasks_1994_ = v_snapshotTasks_2016_;
v___y_1995_ = v___x_2019_;
v___y_1996_ = v___x_2021_;
goto v___jp_1985_;
}
else
{
lean_object* v___x_2022_; lean_object* v___x_2023_; 
lean_inc(v_decl_1979_);
v___x_2022_ = l_Lean_Environment_logDeclChange(v_env_2008_, v_decl_1979_);
v___x_2023_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2007_, v___x_2022_, v___f_2001_, v_asyncMode_2017_, v_decl_1979_, v___x_2020_);
lean_dec(v_asyncMode_2017_);
v___y_1986_ = v___y_2004_;
v_nextMacroScope_1987_ = v_nextMacroScope_2009_;
v_ngen_1988_ = v_ngen_2010_;
v_auxDeclNGen_1989_ = v_auxDeclNGen_2011_;
v_traceState_1990_ = v_traceState_2012_;
v_recordedDeps_1991_ = v_recordedDeps_2013_;
v_messages_1992_ = v_messages_2014_;
v_infoState_1993_ = v_infoState_2015_;
v_snapshotTasks_1994_ = v_snapshotTasks_2016_;
v___y_1995_ = v___x_2019_;
v___y_1996_ = v___x_2023_;
goto v___jp_1985_;
}
}
else
{
lean_dec_ref(v___f_2001_);
lean_dec(v_decl_1979_);
lean_dec_ref(v_a_1976_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2005_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2005_);
lean_dec_ref(v___x_2005_);
return _res;
}
}
v___jp_2024_:
{
lean_object* v_toEnvExtension_2028_; lean_object* v_asyncMode_2029_; uint8_t v___x_2030_; 
v_toEnvExtension_2028_ = lean_ctor_get(v_a_1976_, 0);
v_asyncMode_2029_ = lean_ctor_get(v_toEnvExtension_2028_, 2);
lean_inc(v_decl_1979_);
lean_inc_ref(v___y_2025_);
v___x_2030_ = l_Lean_EnvExtension_asyncMayModify___redArg(v___y_2025_, v_decl_1979_, v_asyncMode_2029_);
if (v___x_2030_ == 0)
{
lean_object* v___x_2031_; 
lean_dec_ref(v___f_2001_);
lean_dec_ref(v_validate_1977_);
lean_dec_ref(v_a_1976_);
v___x_2031_ = l_Lean_Environment_asyncPrefix_x3f(v___y_2025_);
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_name_1978_, v_decl_1979_, v___x_2031_, v___y_2026_, v___y_2027_);
}
else
{
lean_dec_ref(v___y_2025_);
lean_dec(v_name_1978_);
v___y_2003_ = v___y_2026_;
v___y_2004_ = v___y_2027_;
goto v___jp_2002_;
}
}
v___jp_2034_:
{
lean_object* v___x_2035_; lean_object* v_env_2036_; lean_object* v___x_2037_; 
v___x_2035_ = lean_st_ref_get(v___y_1983_);
v_env_2036_ = lean_ctor_get(v___x_2035_, 0);
lean_inc_ref(v_env_2036_);
lean_dec(v___x_2035_);
v___x_2037_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2036_, v_decl_1979_);
if (!lean_is_scalar(v___x_2037_))
{
lean_dec_ref_known(v___x_2037_, 1);
lean_dec_ref(v_env_2036_);
lean_dec_ref(v___f_2001_);
lean_dec_ref(v_validate_1977_);
lean_dec_ref(v_a_1976_);
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_name_1978_, v_decl_1979_, v___y_1982_, v___y_1983_);
}
else
{
v___y_2025_ = v_env_2036_;
v___y_2026_ = v___y_1982_;
v___y_2027_ = v___y_1983_;
goto v___jp_2024_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8___boxed(lean_object* v_a_2046_, lean_object* v_validate_2047_, lean_object* v_name_2048_, lean_object* v_decl_2049_, lean_object* v_stx_2050_, lean_object* v_kind_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_){
_start:
{
uint8_t v_kind_boxed_2055_; lean_object* v_res_2056_; 
v_kind_boxed_2055_ = lean_unbox(v_kind_2051_);
{
struct lean_results_1 _res = l_Lean_registerTagAttribute___lam__8(v_a_2046_, v_validate_2047_, v_name_2048_, v_decl_2049_, v_stx_2050_, v_kind_boxed_2055_, v___y_2052_, v___y_2053_);
v_res_2056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2056_, 0, _res.v0);
}
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
return v_res_2056_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___closed__5(void){
_start:
{
lean_object* v___x_2062_; lean_object* v___f_2063_; 
v___x_2062_ = l_Lean_NameSet_empty;
v___f_2063_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__5___boxed), 4, 1);
lean_closure_set(v___f_2063_, 0, v___x_2062_);
return v___f_2063_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___closed__6(void){
_start:
{
lean_object* v___x_2064_; lean_object* v___f_2065_; 
v___x_2064_ = l_Lean_NameSet_empty;
v___f_2065_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__6___boxed), 2, 1);
lean_closure_set(v___f_2065_, 0, v___x_2064_);
return v___f_2065_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerTagAttribute(lean_object* v_name_2068_, lean_object* v_descr_2069_, lean_object* v_validate_2070_, lean_object* v_ref_2071_, uint8_t v_applicationTime_2072_, lean_object* v_asyncMode_2073_, uint8_t v_logWrites_2074_){
_start:
{
lean_object* v___f_2076_; lean_object* v___f_2077_; lean_object* v___f_2078_; lean_object* v___f_2079_; lean_object* v___f_2080_; lean_object* v___f_2081_; lean_object* v___f_2082_; lean_object* v___f_2083_; lean_object* v___x_2084_; uint8_t v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___y_2088_; uint8_t v___y_2089_; 
v___f_2076_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
v___f_2077_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__0));
v___f_2078_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__2));
v___f_2079_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__3));
v___f_2080_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__4));
lean_inc(v_name_2068_);
v___f_2081_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__4___boxed), 5, 1);
lean_closure_set(v___f_2081_, 0, v_name_2068_);
v___f_2082_ = lean_obj_once(&l_Lean_registerTagAttribute___closed__5, &l_Lean_registerTagAttribute___closed__5_once, _init_l_Lean_registerTagAttribute___closed__5);
v___f_2083_ = lean_obj_once(&l_Lean_registerTagAttribute___closed__6, &l_Lean_registerTagAttribute___closed__6_once, _init_l_Lean_registerTagAttribute___closed__6);
v___x_2084_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__7));
v___x_2085_ = 0;
lean_inc(v_ref_2071_);
v___x_2086_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_2086_, 0, v_ref_2071_);
lean_ctor_set(v___x_2086_, 1, v___f_2083_);
lean_ctor_set(v___x_2086_, 2, v___f_2082_);
lean_ctor_set(v___x_2086_, 3, v___f_2080_);
lean_ctor_set(v___x_2086_, 4, v___f_2079_);
lean_ctor_set(v___x_2086_, 5, v___f_2078_);
lean_ctor_set(v___x_2086_, 6, v_asyncMode_2073_);
lean_ctor_set(v___x_2086_, 7, v___x_2084_);
lean_ctor_set_uint8(v___x_2086_, sizeof(void*)*8, v___x_2085_);
lean_ctor_set_uint8(v___x_2086_, sizeof(void*)*8 + 1, v_logWrites_2074_);
v___x_2087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2086_);
lean_ctor_set(v___x_2087_, 1, v___f_2077_);
{
struct lean_results_1 _res = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2087_);
v___y_2088_ = _res.v0;
v___y_2089_ = _res.v1;
}
if (v___y_2089_ == 0)
{
lean_object* v___f_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___y_2093_; uint8_t v___y_2094_; 
lean_inc(v_name_2068_);
lean_inc(v___y_2088_);
v___f_2090_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__8___boxed), 9, 3);
lean_closure_set(v___f_2090_, 0, v___y_2088_);
lean_closure_set(v___f_2090_, 1, v_validate_2070_);
lean_closure_set(v___f_2090_, 2, v_name_2068_);
v___x_2091_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2091_, 0, v_ref_2071_);
lean_ctor_set(v___x_2091_, 1, v_name_2068_);
lean_ctor_set(v___x_2091_, 2, v_descr_2069_);
lean_ctor_set_uint8(v___x_2091_, sizeof(void*)*3, v_applicationTime_2072_);
v___x_2092_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2091_);
lean_ctor_set(v___x_2092_, 1, v___f_2090_);
lean_ctor_set(v___x_2092_, 2, v___f_2081_);
lean_ctor_set(v___x_2092_, 3, v___f_2076_);
lean_inc_ref(v___x_2092_);
{
struct lean_results_1 _res = l_Lean_registerBuiltinAttribute(v___x_2092_);
v___y_2093_ = _res.v0;
v___y_2094_ = _res.v1;
}
if (v___y_2094_ == 0)
{
lean_object* v___x_2095_; uint8_t v_tag_2096_; 
lean_dec(v___y_2093_);
v___x_2095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2095_, 0, v___x_2092_);
lean_ctor_set(v___x_2095_, 1, v___y_2088_);
v_tag_2096_ = 0;
struct lean_results_1 _res = {v___x_2095_, v_tag_2096_};
return _res;
}
else
{
uint8_t v_tag_2097_; 
lean_dec_ref_known(v___x_2092_, 4);
lean_dec(v___y_2088_);
v_tag_2097_ = 1;
struct lean_results_1 _res = {v___y_2093_, v_tag_2097_};
return _res;
}
}
else
{
uint8_t v_tag_2098_; 
lean_dec_ref(v___f_2081_);
lean_dec(v_ref_2071_);
lean_dec_ref(v_validate_2070_);
lean_dec_ref(v_descr_2069_);
lean_dec(v_name_2068_);
v_tag_2098_ = 1;
struct lean_results_1 _res = {v___y_2088_, v_tag_2098_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___boxed(lean_object* v_name_2099_, lean_object* v_descr_2100_, lean_object* v_validate_2101_, lean_object* v_ref_2102_, lean_object* v_applicationTime_2103_, lean_object* v_asyncMode_2104_, lean_object* v_logWrites_2105_, lean_object* v_a_2106_){
_start:
{
uint8_t v_applicationTime_boxed_2107_; uint8_t v_logWrites_boxed_2108_; lean_object* v_res_2109_; 
v_applicationTime_boxed_2107_ = lean_unbox(v_applicationTime_2103_);
v_logWrites_boxed_2108_ = lean_unbox(v_logWrites_2105_);
{
struct lean_results_1 _res = l_Lean_registerTagAttribute(v_name_2099_, v_descr_2100_, v_validate_2101_, v_ref_2102_, v_applicationTime_boxed_2107_, v_asyncMode_2104_, v_logWrites_boxed_2108_);
v_res_2109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2109_, 0, _res.v0);
}
return v_res_2109_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1(lean_object* v_init_2110_, lean_object* v_t_2111_){
_start:
{
lean_object* v___x_2112_; 
v___x_2112_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v_init_2110_, v_t_2111_);
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3(lean_object* v_n_2113_, lean_object* v_as_2114_, size_t v_lo_2115_, size_t v_hi_2116_, size_t v_i_2117_, size_t v_k_2118_, lean_object* v_hli_2119_, lean_object* v_hik_2120_, lean_object* v_hkh_2121_, lean_object* v_hhn_2122_){
_start:
{
lean_object* v___x_2123_; 
v___x_2123_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_as_2114_, v_lo_2115_, v_hi_2116_, v_i_2117_, v_k_2118_);
return v___x_2123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___boxed(lean_object* v_n_2124_, lean_object* v_as_2125_, lean_object* v_lo_2126_, lean_object* v_hi_2127_, lean_object* v_i_2128_, lean_object* v_k_2129_, lean_object* v_hli_2130_, lean_object* v_hik_2131_, lean_object* v_hkh_2132_, lean_object* v_hhn_2133_){
_start:
{
size_t v_lo_boxed_2134_; size_t v_hi_boxed_2135_; size_t v_i_boxed_2136_; size_t v_k_boxed_2137_; lean_object* v_res_2138_; 
v_lo_boxed_2134_ = lean_unbox_usize(v_lo_2126_);
lean_dec(v_lo_2126_);
v_hi_boxed_2135_ = lean_unbox_usize(v_hi_2127_);
lean_dec(v_hi_2127_);
v_i_boxed_2136_ = lean_unbox_usize(v_i_2128_);
lean_dec(v_i_2128_);
v_k_boxed_2137_ = lean_unbox_usize(v_k_2129_);
lean_dec(v_k_2129_);
v_res_2138_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3(v_n_2124_, v_as_2125_, v_lo_boxed_2134_, v_hi_boxed_2135_, v_i_boxed_2136_, v_k_boxed_2137_, v_hli_2130_, v_hik_2131_, v_hkh_2132_, v_hhn_2133_);
lean_dec(v_n_2124_);
return v_res_2138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(lean_object* v_00_u03b1_2139_, lean_object* v_attrName_2140_, lean_object* v_declName_2141_, lean_object* v_asyncPrefix_x3f_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_){
_start:
{
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_attrName_2140_, v_declName_2141_, v_asyncPrefix_x3f_2142_, v___y_2143_, v___y_2144_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___boxed(lean_object* v_00_u03b1_2148_, lean_object* v_attrName_2149_, lean_object* v_declName_2150_, lean_object* v_asyncPrefix_x3f_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_){
_start:
{
lean_object* v_res_2155_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(v_00_u03b1_2148_, v_attrName_2149_, v_declName_2150_, v_asyncPrefix_x3f_2151_, v___y_2152_, v___y_2153_);
v_res_2155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2155_, 0, _res.v0);
}
lean_dec(v___y_2153_);
lean_dec_ref(v___y_2152_);
return v_res_2155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(lean_object* v_00_u03b1_2156_, lean_object* v_attrName_2157_, lean_object* v_declName_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_){
_start:
{
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_attrName_2157_, v_declName_2158_, v___y_2159_, v___y_2160_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___boxed(lean_object* v_00_u03b1_2164_, lean_object* v_attrName_2165_, lean_object* v_declName_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_){
_start:
{
lean_object* v_res_2170_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(v_00_u03b1_2164_, v_attrName_2165_, v_declName_2166_, v___y_2167_, v___y_2168_);
v_res_2170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2170_, 0, _res.v0);
}
lean_dec(v___y_2168_);
lean_dec_ref(v___y_2167_);
return v_res_2170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(lean_object* v_00_u03b1_2171_, lean_object* v_name_2172_, uint8_t v_kind_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_){
_start:
{
return l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2172_, v_kind_2173_, v___y_2174_, v___y_2175_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___boxed(lean_object* v_00_u03b1_2179_, lean_object* v_name_2180_, lean_object* v_kind_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_){
_start:
{
uint8_t v_kind_boxed_2185_; lean_object* v_res_2186_; 
v_kind_boxed_2185_ = lean_unbox(v_kind_2181_);
{
struct lean_results_1 _res = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(v_00_u03b1_2179_, v_name_2180_, v_kind_boxed_2185_, v___y_2182_, v___y_2183_);
v_res_2186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2186_, 0, _res.v0);
}
lean_dec(v___y_2183_);
lean_dec_ref(v___y_2182_);
return v_res_2186_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__0(lean_object* v_addEntryFn_2187_, lean_object* v_decl_2188_, lean_object* v_s_2189_){
_start:
{
lean_object* v_importedEntries_2190_; lean_object* v_state_2191_; lean_object* v___x_2193_; uint8_t v_isShared_2194_; uint8_t v_isSharedCheck_2199_; 
v_importedEntries_2190_ = lean_ctor_get(v_s_2189_, 0);
v_state_2191_ = lean_ctor_get(v_s_2189_, 1);
v_isSharedCheck_2199_ = !lean_is_exclusive(v_s_2189_);
if (v_isSharedCheck_2199_ == 0)
{
v___x_2193_ = v_s_2189_;
v_isShared_2194_ = v_isSharedCheck_2199_;
goto v_resetjp_2192_;
}
else
{
lean_inc(v_state_2191_);
lean_inc(v_importedEntries_2190_);
lean_dec(v_s_2189_);
v___x_2193_ = lean_box(0);
v_isShared_2194_ = v_isSharedCheck_2199_;
goto v_resetjp_2192_;
}
v_resetjp_2192_:
{
lean_object* v_state_2195_; lean_object* v___x_2197_; 
v_state_2195_ = lean_apply_2(v_addEntryFn_2187_, v_state_2191_, v_decl_2188_);
if (v_isShared_2194_ == 0)
{
lean_ctor_set(v___x_2193_, 1, v_state_2195_);
v___x_2197_ = v___x_2193_;
goto v_reusejp_2196_;
}
else
{
lean_object* v_reuseFailAlloc_2198_; 
v_reuseFailAlloc_2198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2198_, 0, v_importedEntries_2190_);
lean_ctor_set(v_reuseFailAlloc_2198_, 1, v_state_2195_);
v___x_2197_ = v_reuseFailAlloc_2198_;
goto v_reusejp_2196_;
}
v_reusejp_2196_:
{
return v___x_2197_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__1(lean_object* v_attr_2200_, lean_object* v_decl_2201_, lean_object* v_env_2202_){
_start:
{
lean_object* v_ext_2203_; lean_object* v_toEnvExtension_2204_; lean_object* v_addEntryFn_2205_; lean_object* v_asyncMode_2206_; uint8_t v_logWrites_2207_; lean_object* v___f_2208_; uint8_t v___x_2209_; 
v_ext_2203_ = lean_ctor_get(v_attr_2200_, 1);
lean_inc_ref(v_ext_2203_);
lean_dec_ref(v_attr_2200_);
v_toEnvExtension_2204_ = lean_ctor_get(v_ext_2203_, 0);
lean_inc_ref(v_toEnvExtension_2204_);
v_addEntryFn_2205_ = lean_ctor_get(v_ext_2203_, 3);
lean_inc(v_addEntryFn_2205_);
lean_dec_ref(v_ext_2203_);
v_asyncMode_2206_ = lean_ctor_get(v_toEnvExtension_2204_, 2);
lean_inc(v_asyncMode_2206_);
v_logWrites_2207_ = lean_ctor_get_uint8(v_toEnvExtension_2204_, sizeof(void*)*6);
lean_inc(v_decl_2201_);
v___f_2208_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2208_, 0, v_addEntryFn_2205_);
lean_closure_set(v___f_2208_, 1, v_decl_2201_);
v___x_2209_ = 1;
if (v_logWrites_2207_ == 0)
{
lean_object* v___x_2210_; 
v___x_2210_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2204_, v_env_2202_, v___f_2208_, v_asyncMode_2206_, v_decl_2201_, v___x_2209_);
lean_dec(v_asyncMode_2206_);
return v___x_2210_;
}
else
{
lean_object* v___x_2211_; lean_object* v___x_2212_; 
lean_inc_ref(v_toEnvExtension_2204_);
v___x_2211_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2204_, v_env_2202_);
lean_dec_ref(v_env_2202_);
v___x_2212_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2204_, v___x_2211_, v___f_2208_, v_asyncMode_2206_, v_decl_2201_, v___x_2209_);
lean_dec(v_asyncMode_2206_);
return v___x_2212_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__2(lean_object* v_modifyEnv_2213_, lean_object* v___f_2214_, lean_object* v_____r_2215_){
_start:
{
lean_object* v___x_2216_; 
v___x_2216_ = lean_apply_1(v_modifyEnv_2213_, v___f_2214_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__3(lean_object* v_attr_2217_, lean_object* v_env_2218_, lean_object* v_decl_2219_, lean_object* v_inst_2220_, lean_object* v_inst_2221_, lean_object* v_toBind_2222_, lean_object* v___f_2223_, lean_object* v_modifyEnv_2224_, lean_object* v___f_2225_, lean_object* v_____r_2226_){
_start:
{
lean_object* v_ext_2227_; lean_object* v_toEnvExtension_2228_; lean_object* v_attr_2229_; lean_object* v_asyncMode_2230_; uint8_t v___x_2231_; 
v_ext_2227_ = lean_ctor_get(v_attr_2217_, 1);
v_toEnvExtension_2228_ = lean_ctor_get(v_ext_2227_, 0);
lean_inc_ref(v_toEnvExtension_2228_);
v_attr_2229_ = lean_ctor_get(v_attr_2217_, 0);
lean_inc_ref(v_attr_2229_);
lean_dec_ref(v_attr_2217_);
v_asyncMode_2230_ = lean_ctor_get(v_toEnvExtension_2228_, 2);
lean_inc(v_asyncMode_2230_);
lean_dec_ref(v_toEnvExtension_2228_);
lean_inc(v_decl_2219_);
lean_inc_ref(v_env_2218_);
v___x_2231_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_2218_, v_decl_2219_, v_asyncMode_2230_);
lean_dec(v_asyncMode_2230_);
if (v___x_2231_ == 0)
{
lean_object* v_toAttributeImplCore_2232_; lean_object* v_name_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
lean_dec_ref(v___f_2225_);
lean_dec(v_modifyEnv_2224_);
v_toAttributeImplCore_2232_ = lean_ctor_get(v_attr_2229_, 0);
lean_inc_ref(v_toAttributeImplCore_2232_);
lean_dec_ref(v_attr_2229_);
v_name_2233_ = lean_ctor_get(v_toAttributeImplCore_2232_, 1);
lean_inc(v_name_2233_);
lean_dec_ref(v_toAttributeImplCore_2232_);
v___x_2234_ = l_Lean_Environment_asyncPrefix_x3f(v_env_2218_);
v___x_2235_ = l_Lean_throwAttrNotInAsyncCtx___redArg(v_inst_2220_, v_inst_2221_, v_name_2233_, v_decl_2219_, v___x_2234_);
v___x_2236_ = lean_apply_4(v_toBind_2222_, lean_box(0), lean_box(0), v___x_2235_, v___f_2223_);
return v___x_2236_;
}
else
{
lean_object* v___x_2237_; 
lean_dec_ref(v_attr_2229_);
lean_dec(v___f_2223_);
lean_dec(v_toBind_2222_);
lean_dec_ref(v_inst_2221_);
lean_dec_ref(v_inst_2220_);
lean_dec(v_decl_2219_);
lean_dec_ref(v_env_2218_);
v___x_2237_ = lean_apply_1(v_modifyEnv_2224_, v___f_2225_);
return v___x_2237_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__4(lean_object* v___f_2238_, lean_object* v_____r_2239_){
_start:
{
lean_object* v___x_2240_; 
v___x_2240_ = lean_apply_1(v___f_2238_, v_____r_2239_);
return v___x_2240_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__5(lean_object* v_attr_2241_, lean_object* v_decl_2242_, lean_object* v_inst_2243_, lean_object* v_inst_2244_, lean_object* v_toBind_2245_, lean_object* v___f_2246_, lean_object* v_modifyEnv_2247_, lean_object* v___f_2248_, lean_object* v_env_2249_){
_start:
{
lean_object* v___f_2250_; lean_object* v___x_2251_; 
lean_inc_ref(v___f_2248_);
lean_inc(v_modifyEnv_2247_);
lean_inc(v___f_2246_);
lean_inc(v_toBind_2245_);
lean_inc_ref(v_inst_2244_);
lean_inc_ref(v_inst_2243_);
lean_inc(v_decl_2242_);
lean_inc_ref(v_env_2249_);
lean_inc_ref(v_attr_2241_);
v___f_2250_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__3), 10, 9);
lean_closure_set(v___f_2250_, 0, v_attr_2241_);
lean_closure_set(v___f_2250_, 1, v_env_2249_);
lean_closure_set(v___f_2250_, 2, v_decl_2242_);
lean_closure_set(v___f_2250_, 3, v_inst_2243_);
lean_closure_set(v___f_2250_, 4, v_inst_2244_);
lean_closure_set(v___f_2250_, 5, v_toBind_2245_);
lean_closure_set(v___f_2250_, 6, v___f_2246_);
lean_closure_set(v___f_2250_, 7, v_modifyEnv_2247_);
lean_closure_set(v___f_2250_, 8, v___f_2248_);
v___x_2251_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2249_, v_decl_2242_);
if (!lean_is_scalar(v___x_2251_))
{
lean_object* v_attr_2254_; lean_object* v_toAttributeImplCore_2255_; lean_object* v_name_2256_; lean_object* v___f_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
lean_dec_ref_known(v___x_2251_, 1);
lean_dec_ref(v_env_2249_);
lean_dec_ref(v___f_2248_);
lean_dec(v_modifyEnv_2247_);
lean_dec(v___f_2246_);
v_attr_2254_ = lean_ctor_get(v_attr_2241_, 0);
lean_inc_ref(v_attr_2254_);
lean_dec_ref(v_attr_2241_);
v_toAttributeImplCore_2255_ = lean_ctor_get(v_attr_2254_, 0);
lean_inc_ref(v_toAttributeImplCore_2255_);
lean_dec_ref(v_attr_2254_);
v_name_2256_ = lean_ctor_get(v_toAttributeImplCore_2255_, 1);
lean_inc(v_name_2256_);
lean_dec_ref(v_toAttributeImplCore_2255_);
v___f_2257_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__4), 2, 1);
lean_closure_set(v___f_2257_, 0, v___f_2250_);
v___x_2258_ = l_Lean_throwAttrDeclInImportedModule___redArg(v_inst_2243_, v_inst_2244_, v_name_2256_, v_decl_2242_);
v___x_2259_ = lean_apply_4(v_toBind_2245_, lean_box(0), lean_box(0), v___x_2258_, v___f_2257_);
return v___x_2259_;
}
else
{
lean_object* v___x_2252_; lean_object* v___x_2253_; 
lean_dec_ref(v___f_2250_);
v___x_2252_ = lean_box(0);
v___x_2253_ = l_Lean_TagAttribute_setTag___redArg___lam__3(v_attr_2241_, v_env_2249_, v_decl_2242_, v_inst_2243_, v_inst_2244_, v_toBind_2245_, v___f_2246_, v_modifyEnv_2247_, v___f_2248_, v___x_2252_);
return v___x_2253_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg(lean_object* v_inst_2260_, lean_object* v_inst_2261_, lean_object* v_inst_2262_, lean_object* v_attr_2263_, lean_object* v_decl_2264_){
_start:
{
lean_object* v_toBind_2265_; lean_object* v_getEnv_2266_; lean_object* v_modifyEnv_2267_; lean_object* v___f_2268_; lean_object* v___f_2269_; lean_object* v___f_2270_; lean_object* v___x_2271_; 
v_toBind_2265_ = lean_ctor_get(v_inst_2260_, 1);
lean_inc_n(v_toBind_2265_, 2);
v_getEnv_2266_ = lean_ctor_get(v_inst_2262_, 0);
lean_inc(v_getEnv_2266_);
v_modifyEnv_2267_ = lean_ctor_get(v_inst_2262_, 1);
lean_inc_n(v_modifyEnv_2267_, 2);
lean_dec_ref(v_inst_2262_);
lean_inc(v_decl_2264_);
lean_inc_ref(v_attr_2263_);
v___f_2268_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2268_, 0, v_attr_2263_);
lean_closure_set(v___f_2268_, 1, v_decl_2264_);
lean_inc_ref(v___f_2268_);
v___f_2269_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2269_, 0, v_modifyEnv_2267_);
lean_closure_set(v___f_2269_, 1, v___f_2268_);
v___f_2270_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__5), 9, 8);
lean_closure_set(v___f_2270_, 0, v_attr_2263_);
lean_closure_set(v___f_2270_, 1, v_decl_2264_);
lean_closure_set(v___f_2270_, 2, v_inst_2260_);
lean_closure_set(v___f_2270_, 3, v_inst_2261_);
lean_closure_set(v___f_2270_, 4, v_toBind_2265_);
lean_closure_set(v___f_2270_, 5, v___f_2269_);
lean_closure_set(v___f_2270_, 6, v_modifyEnv_2267_);
lean_closure_set(v___f_2270_, 7, v___f_2268_);
v___x_2271_ = lean_apply_4(v_toBind_2265_, lean_box(0), lean_box(0), v_getEnv_2266_, v___f_2270_);
return v___x_2271_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag(lean_object* v_m_2272_, lean_object* v_inst_2273_, lean_object* v_inst_2274_, lean_object* v_inst_2275_, lean_object* v_attr_2276_, lean_object* v_decl_2277_){
_start:
{
lean_object* v___x_2278_; 
v___x_2278_ = l_Lean_TagAttribute_setTag___redArg(v_inst_2273_, v_inst_2274_, v_inst_2275_, v_attr_2276_, v_decl_2277_);
return v___x_2278_;
}
}
static lean_object* _init_l_Lean_TagAttribute_hasTag___closed__0(void){
_start:
{
lean_object* v___x_2279_; lean_object* v___x_2280_; 
v___x_2279_ = lean_box(1);
v___x_2280_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2279_);
return v___x_2280_;
}
}
LEAN_EXPORT uint8_t l_Lean_TagAttribute_hasTag(lean_object* v_attr_2281_, lean_object* v_env_2282_, lean_object* v_decl_2283_){
_start:
{
lean_object* v___x_2284_; lean_object* v___x_2285_; 
v___x_2284_ = lean_box(1);
v___x_2285_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2282_, v_decl_2283_);
if (!lean_is_scalar(v___x_2285_))
{
lean_object* v_val_2294_; lean_object* v_ext_2295_; uint8_t v___x_2296_; lean_object* v___x_2297_; uint8_t v___x_2298_; 
v_val_2294_ = lean_ctor_get(v___x_2285_, 0);
lean_inc(v_val_2294_);
lean_dec_ref_known(v___x_2285_, 1);
v_ext_2295_ = lean_ctor_get(v_attr_2281_, 1);
v___x_2296_ = 0;
v___x_2297_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2284_, v_ext_2295_, v_env_2282_, v_val_2294_, v___x_2296_);
lean_dec(v_val_2294_);
v___x_2298_ = l_Lean_containsSortedName(v___x_2297_, v_decl_2283_);
lean_dec(v_decl_2283_);
lean_dec_ref(v___x_2297_);
return v___x_2298_;
}
else
{
lean_object* v_ext_2286_; lean_object* v_toEnvExtension_2287_; lean_object* v_asyncMode_2288_; uint8_t v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v_state_2292_; uint8_t v___x_2293_; 
v_ext_2286_ = lean_ctor_get(v_attr_2281_, 1);
v_toEnvExtension_2287_ = lean_ctor_get(v_ext_2286_, 0);
v_asyncMode_2288_ = lean_ctor_get(v_toEnvExtension_2287_, 2);
v___x_2289_ = 0;
v___x_2290_ = lean_obj_once(&l_Lean_TagAttribute_hasTag___closed__0, &l_Lean_TagAttribute_hasTag___closed__0_once, _init_l_Lean_TagAttribute_hasTag___closed__0);
lean_inc(v_decl_2283_);
v___x_2291_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2290_, v_toEnvExtension_2287_, v_env_2282_, v_asyncMode_2288_, v_decl_2283_, v___x_2289_);
v_state_2292_ = lean_ctor_get(v___x_2291_, 1);
lean_inc(v_state_2292_);
lean_dec(v___x_2291_);
v___x_2293_ = l_Lean_NameSet_contains(v_state_2292_, v_decl_2283_);
lean_dec(v_decl_2283_);
lean_dec(v_state_2292_);
return v___x_2293_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_hasTag___boxed(lean_object* v_attr_2299_, lean_object* v_env_2300_, lean_object* v_decl_2301_){
_start:
{
uint8_t v_res_2302_; lean_object* v_r_2303_; 
v_res_2302_ = l_Lean_TagAttribute_hasTag(v_attr_2299_, v_env_2300_, v_decl_2301_);
lean_dec_ref(v_env_2300_);
lean_dec_ref(v_attr_2299_);
v_r_2303_ = lean_box(v_res_2302_);
return v_r_2303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(lean_object* v_x_2304_, lean_object* v___y_2305_){
_start:
{
lean_object* v___x_2307_; uint8_t v_tag_2308_; 
v___x_2307_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v_tag_2308_ = 1;
struct lean_results_1 _res = {v___x_2307_, v_tag_2308_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0___boxed(lean_object* v_x_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_){
_start:
{
lean_object* v_res_2312_; 
{
struct lean_results_1 _res = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(v_x_2309_, v___y_2310_);
v_res_2312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2312_, 0, _res.v0);
}
lean_dec_ref(v___y_2310_);
lean_dec_ref(v_x_2309_);
return v_res_2312_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(lean_object* v_s_2313_, lean_object* v_x_2314_){
_start:
{
lean_inc_ref(v_s_2313_);
return v_s_2313_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1___boxed(lean_object* v_s_2315_, lean_object* v_x_2316_){
_start:
{
lean_object* v_res_2317_; 
v_res_2317_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(v_s_2315_, v_x_2316_);
lean_dec_ref(v_x_2316_);
lean_dec_ref(v_s_2315_);
return v_res_2317_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(lean_object* v_x_2322_, lean_object* v_x_2323_){
_start:
{
lean_object* v___x_2324_; 
v___x_2324_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1));
return v___x_2324_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___boxed(lean_object* v_x_2325_, lean_object* v_x_2326_){
_start:
{
lean_object* v_res_2327_; 
v_res_2327_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(v_x_2325_, v_x_2326_);
lean_dec_ref(v_x_2326_);
lean_dec_ref(v_x_2325_);
return v_res_2327_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(lean_object* v_x_2328_){
_start:
{
lean_object* v___x_2329_; 
v___x_2329_ = lean_box(0);
return v___x_2329_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3___boxed(lean_object* v_x_2330_){
_start:
{
lean_object* v_res_2331_; 
v_res_2331_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(v_x_2330_);
lean_dec_ref(v_x_2330_);
return v_res_2331_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4(void){
_start:
{
lean_object* v___f_2336_; lean_object* v___f_2337_; lean_object* v___f_2338_; lean_object* v___f_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; 
v___f_2336_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__3));
v___f_2337_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__2));
v___f_2338_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__1));
v___f_2339_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__0));
v___x_2340_ = lean_box(0);
v___x_2341_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_2342_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2341_);
lean_ctor_set(v___x_2342_, 1, v___x_2340_);
lean_ctor_set(v___x_2342_, 2, v___f_2339_);
lean_ctor_set(v___x_2342_, 3, v___f_2338_);
lean_ctor_set(v___x_2342_, 4, v___f_2337_);
lean_ctor_set(v___x_2342_, 5, v___f_2336_);
return v___x_2342_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5(void){
_start:
{
uint8_t v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; 
v___x_2343_ = 0;
v___x_2344_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4, &l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4_once, _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4);
v___x_2345_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default));
v___x_2346_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2346_, 0, v___x_2345_);
lean_ctor_set(v___x_2346_, 1, v___x_2344_);
lean_ctor_set_uint8(v___x_2346_, sizeof(void*)*2, v___x_2343_);
return v___x_2346_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg(){
_start:
{
lean_object* v___x_2348_; 
v___x_2348_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5, &l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5_once, _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5);
return v___x_2348_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___boxed(lean_object* v___dummy_2349_){
_start:
{
lean_object* v_res_2350_; 
v_res_2350_ = l_Lean_instInhabitedParametricAttribute_default___redArg();
return v_res_2350_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___closed__0(void){
_start:
{
lean_object* v___x_2351_; 
v___x_2351_ = l_Lean_instInhabitedParametricAttribute_default___redArg();
return v___x_2351_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default(lean_object* v_00_u03b1_2352_){
_start:
{
lean_object* v___x_2353_; 
v___x_2353_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2353_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg(){
_start:
{
lean_object* v___x_2355_; 
v___x_2355_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2355_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg___boxed(lean_object* v___dummy_2356_){
_start:
{
lean_object* v_res_2357_; 
v_res_2357_ = l_Lean_instInhabitedParametricAttribute___redArg();
return v_res_2357_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute(lean_object* v_a_2358_){
_start:
{
lean_object* v___x_2359_; 
v___x_2359_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2359_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__0(lean_object* v_x_2360_, lean_object* v_p_2361_){
_start:
{
lean_object* v_fst_2362_; lean_object* v_snd_2363_; lean_object* v___x_2365_; uint8_t v_isShared_2366_; uint8_t v_isSharedCheck_2380_; 
v_fst_2362_ = lean_ctor_get(v_x_2360_, 0);
v_snd_2363_ = lean_ctor_get(v_x_2360_, 1);
v_isSharedCheck_2380_ = !lean_is_exclusive(v_x_2360_);
if (v_isSharedCheck_2380_ == 0)
{
v___x_2365_ = v_x_2360_;
v_isShared_2366_ = v_isSharedCheck_2380_;
goto v_resetjp_2364_;
}
else
{
lean_inc(v_snd_2363_);
lean_inc(v_fst_2362_);
lean_dec(v_x_2360_);
v___x_2365_ = lean_box(0);
v_isShared_2366_ = v_isSharedCheck_2380_;
goto v_resetjp_2364_;
}
v_resetjp_2364_:
{
lean_object* v_fst_2367_; lean_object* v_snd_2368_; lean_object* v___x_2370_; uint8_t v_isShared_2371_; uint8_t v_isSharedCheck_2379_; 
v_fst_2367_ = lean_ctor_get(v_p_2361_, 0);
v_snd_2368_ = lean_ctor_get(v_p_2361_, 1);
v_isSharedCheck_2379_ = !lean_is_exclusive(v_p_2361_);
if (v_isSharedCheck_2379_ == 0)
{
v___x_2370_ = v_p_2361_;
v_isShared_2371_ = v_isSharedCheck_2379_;
goto v_resetjp_2369_;
}
else
{
lean_inc(v_snd_2368_);
lean_inc(v_fst_2367_);
lean_dec(v_p_2361_);
v___x_2370_ = lean_box(0);
v_isShared_2371_ = v_isSharedCheck_2379_;
goto v_resetjp_2369_;
}
v_resetjp_2369_:
{
lean_object* v___x_2373_; 
lean_inc(v_fst_2367_);
if (v_isShared_2366_ == 0)
{
lean_ctor_set_tag(v___x_2365_, 1);
lean_ctor_set(v___x_2365_, 1, v_fst_2362_);
lean_ctor_set(v___x_2365_, 0, v_fst_2367_);
v___x_2373_ = v___x_2365_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2378_; 
v_reuseFailAlloc_2378_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2378_, 0, v_fst_2367_);
lean_ctor_set(v_reuseFailAlloc_2378_, 1, v_fst_2362_);
v___x_2373_ = v_reuseFailAlloc_2378_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
lean_object* v___x_2374_; lean_object* v___x_2376_; 
v___x_2374_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_2367_, v_snd_2368_, v_snd_2363_);
if (v_isShared_2371_ == 0)
{
lean_ctor_set(v___x_2370_, 1, v___x_2374_);
lean_ctor_set(v___x_2370_, 0, v___x_2373_);
v___x_2376_ = v___x_2370_;
goto v_reusejp_2375_;
}
else
{
lean_object* v_reuseFailAlloc_2377_; 
v_reuseFailAlloc_2377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2377_, 0, v___x_2373_);
lean_ctor_set(v_reuseFailAlloc_2377_, 1, v___x_2374_);
v___x_2376_ = v_reuseFailAlloc_2377_;
goto v_reusejp_2375_;
}
v_reusejp_2375_:
{
return v___x_2376_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_registerParametricAttributeExt___redArg___lam__1(lean_object* v_a_2381_, lean_object* v_b_2382_){
_start:
{
lean_object* v_fst_2383_; lean_object* v_fst_2384_; uint8_t v___x_2385_; 
v_fst_2383_ = lean_ctor_get(v_a_2381_, 0);
v_fst_2384_ = lean_ctor_get(v_b_2382_, 0);
v___x_2385_ = l_Lean_Name_quickLt(v_fst_2383_, v_fst_2384_);
return v___x_2385_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed(lean_object* v_a_2386_, lean_object* v_b_2387_){
_start:
{
uint8_t v_res_2388_; lean_object* v_r_2389_; 
v_res_2388_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v_a_2386_, v_b_2387_);
lean_dec_ref(v_b_2387_);
lean_dec_ref(v_a_2386_);
v_r_2389_ = lean_box(v_res_2388_);
return v_r_2389_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(lean_object* v_init_2390_, lean_object* v_x_2391_){
_start:
{
if (!lean_is_scalar(v_x_2391_))
{
lean_object* v_k_2392_; lean_object* v_v_2393_; lean_object* v_l_2394_; lean_object* v_r_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; 
v_k_2392_ = lean_ctor_get(v_x_2391_, 1);
v_v_2393_ = lean_ctor_get(v_x_2391_, 2);
v_l_2394_ = lean_ctor_get(v_x_2391_, 3);
v_r_2395_ = lean_ctor_get(v_x_2391_, 4);
v___x_2396_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2390_, v_l_2394_);
lean_inc(v_v_2393_);
lean_inc(v_k_2392_);
v___x_2397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2397_, 0, v_k_2392_);
lean_ctor_set(v___x_2397_, 1, v_v_2393_);
v___x_2398_ = lean_array_push(v___x_2396_, v___x_2397_);
v_init_2390_ = v___x_2398_;
v_x_2391_ = v_r_2395_;
goto _start;
}
else
{
return v_init_2390_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg___boxed(lean_object* v_init_2400_, lean_object* v_x_2401_){
_start:
{
lean_object* v_res_2402_; 
v_res_2402_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2400_, v_x_2401_);
lean_dec(v_x_2401_);
return v_res_2402_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg(lean_object* v_snd_2403_, lean_object* v_as_2404_, size_t v_i_2405_, size_t v_stop_2406_, lean_object* v_b_2407_){
_start:
{
lean_object* v___y_2409_; uint8_t v___x_2413_; 
v___x_2413_ = lean_usize_dec_eq(v_i_2405_, v_stop_2406_);
if (v___x_2413_ == 0)
{
lean_object* v___x_2414_; lean_object* v___x_2415_; 
v___x_2414_ = lean_array_uget_borrowed(v_as_2404_, v_i_2405_);
v___x_2415_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_2403_, v___x_2414_);
if (!lean_is_scalar(v___x_2415_))
{
lean_object* v_val_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
v_val_2416_ = lean_ctor_get(v___x_2415_, 0);
lean_inc(v_val_2416_);
lean_dec_ref_known(v___x_2415_, 1);
lean_inc(v___x_2414_);
v___x_2417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2417_, 0, v___x_2414_);
lean_ctor_set(v___x_2417_, 1, v_val_2416_);
v___x_2418_ = lean_array_push(v_b_2407_, v___x_2417_);
v___y_2409_ = v___x_2418_;
goto v___jp_2408_;
}
else
{
v___y_2409_ = v_b_2407_;
goto v___jp_2408_;
}
}
else
{
return v_b_2407_;
}
v___jp_2408_:
{
size_t v___x_2410_; size_t v___x_2411_; 
v___x_2410_ = ((size_t)1ULL);
v___x_2411_ = lean_usize_add(v_i_2405_, v___x_2410_);
v_i_2405_ = v___x_2411_;
v_b_2407_ = v___y_2409_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg___boxed(lean_object* v_snd_2419_, lean_object* v_as_2420_, lean_object* v_i_2421_, lean_object* v_stop_2422_, lean_object* v_b_2423_){
_start:
{
size_t v_i_boxed_2424_; size_t v_stop_boxed_2425_; lean_object* v_res_2426_; 
v_i_boxed_2424_ = lean_unbox_usize(v_i_2421_);
lean_dec(v_i_2421_);
v_stop_boxed_2425_ = lean_unbox_usize(v_stop_2422_);
lean_dec(v_stop_2422_);
v_res_2426_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg(v_snd_2419_, v_as_2420_, v_i_boxed_2424_, v_stop_boxed_2425_, v_b_2423_);
lean_dec_ref(v_as_2420_);
lean_dec(v_snd_2419_);
return v_res_2426_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(lean_object* v_snd_2427_, lean_object* v_as_2428_, lean_object* v_start_2429_, lean_object* v_stop_2430_){
_start:
{
lean_object* v___x_2431_; uint8_t v___x_2432_; 
v___x_2431_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_2432_ = lean_nat_dec_lt(v_start_2429_, v_stop_2430_);
if (v___x_2432_ == 0)
{
return v___x_2431_;
}
else
{
lean_object* v___x_2433_; uint8_t v___x_2434_; 
v___x_2433_ = lean_array_get_size(v_as_2428_);
v___x_2434_ = lean_nat_dec_le(v_stop_2430_, v___x_2433_);
if (v___x_2434_ == 0)
{
uint8_t v___x_2435_; 
v___x_2435_ = lean_nat_dec_lt(v_start_2429_, v___x_2433_);
if (v___x_2435_ == 0)
{
return v___x_2431_;
}
else
{
size_t v___x_2436_; size_t v___x_2437_; lean_object* v___x_2438_; 
v___x_2436_ = lean_usize_of_nat(v_start_2429_);
v___x_2437_ = lean_usize_of_nat(v___x_2433_);
v___x_2438_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg(v_snd_2427_, v_as_2428_, v___x_2436_, v___x_2437_, v___x_2431_);
return v___x_2438_;
}
}
else
{
size_t v___x_2439_; size_t v___x_2440_; lean_object* v___x_2441_; 
v___x_2439_ = lean_usize_of_nat(v_start_2429_);
v___x_2440_ = lean_usize_of_nat(v_stop_2430_);
v___x_2441_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg(v_snd_2427_, v_as_2428_, v___x_2439_, v___x_2440_, v___x_2431_);
return v___x_2441_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg___boxed(lean_object* v_snd_2442_, lean_object* v_as_2443_, lean_object* v_start_2444_, lean_object* v_stop_2445_){
_start:
{
lean_object* v_res_2446_; 
v_res_2446_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2442_, v_as_2443_, v_start_2444_, v_stop_2445_);
lean_dec(v_stop_2445_);
lean_dec(v_start_2444_);
lean_dec_ref(v_as_2443_);
lean_dec(v_snd_2442_);
return v_res_2446_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(lean_object* v_as_2447_, size_t v_lo_2448_, size_t v_hi_2449_, size_t v_i_2450_, size_t v_k_2451_){
_start:
{
uint8_t v___x_2452_; 
v___x_2452_ = lean_usize_dec_lt(v_k_2451_, v_hi_2449_);
if (v___x_2452_ == 0)
{
uint8_t v___x_2453_; 
v___x_2453_ = lean_usize_dec_eq(v_lo_2448_, v_hi_2449_);
if (v___x_2453_ == 0)
{
lean_object* v_as_2454_; uint8_t v___x_2455_; 
v_as_2454_ = lean_array_uswap(v_as_2447_, v_i_2450_, v_hi_2449_);
v___x_2455_ = lean_usize_dec_le(v_hi_2449_, v_i_2450_);
if (v___x_2455_ == 0)
{
lean_object* v___x_2456_; size_t v___x_2457_; size_t v___x_2458_; 
v___x_2456_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_as_2454_, v_lo_2448_, v_i_2450_, v_lo_2448_, v_lo_2448_);
v___x_2457_ = ((size_t)1ULL);
v___x_2458_ = lean_usize_add(v_i_2450_, v___x_2457_);
v_as_2447_ = v___x_2456_;
v_lo_2448_ = v___x_2458_;
v_i_2450_ = v___x_2458_;
v_k_2451_ = v___x_2458_;
goto _start;
}
else
{
return v_as_2454_;
}
}
else
{
return v_as_2447_;
}
}
else
{
lean_object* v___y_2461_; uint8_t v___x_2473_; 
v___x_2473_ = lean_usize_dec_eq(v_k_2451_, v_lo_2448_);
if (v___x_2473_ == 0)
{
v___y_2461_ = v_as_2447_;
goto v___jp_2460_;
}
else
{
size_t v___x_2474_; size_t v___x_2475_; size_t v___x_2476_; size_t v_mid_2477_; lean_object* v___y_2479_; lean_object* v___y_2485_; lean_object* v___x_2490_; lean_object* v___x_2491_; uint8_t v___x_2492_; 
v___x_2474_ = lean_usize_sub(v_hi_2449_, v_lo_2448_);
v___x_2475_ = ((size_t)1ULL);
v___x_2476_ = lean_usize_shift_right(v___x_2474_, v___x_2475_);
v_mid_2477_ = lean_usize_add(v_lo_2448_, v___x_2476_);
v___x_2490_ = lean_array_uget_borrowed(v_as_2447_, v_mid_2477_);
v___x_2491_ = lean_array_uget_borrowed(v_as_2447_, v_lo_2448_);
v___x_2492_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v___x_2490_, v___x_2491_);
if (v___x_2492_ == 0)
{
v___y_2485_ = v_as_2447_;
goto v___jp_2484_;
}
else
{
lean_object* v___x_2493_; 
v___x_2493_ = lean_array_uswap(v_as_2447_, v_lo_2448_, v_mid_2477_);
v___y_2485_ = v___x_2493_;
goto v___jp_2484_;
}
v___jp_2478_:
{
lean_object* v___x_2480_; lean_object* v___x_2481_; uint8_t v___x_2482_; 
v___x_2480_ = lean_array_uget_borrowed(v___y_2479_, v_mid_2477_);
v___x_2481_ = lean_array_uget_borrowed(v___y_2479_, v_hi_2449_);
v___x_2482_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v___x_2480_, v___x_2481_);
if (v___x_2482_ == 0)
{
v___y_2461_ = v___y_2479_;
goto v___jp_2460_;
}
else
{
lean_object* v___x_2483_; 
v___x_2483_ = lean_array_uswap(v___y_2479_, v_mid_2477_, v_hi_2449_);
v___y_2461_ = v___x_2483_;
goto v___jp_2460_;
}
}
v___jp_2484_:
{
lean_object* v___x_2486_; lean_object* v___x_2487_; uint8_t v___x_2488_; 
v___x_2486_ = lean_array_uget_borrowed(v___y_2485_, v_hi_2449_);
v___x_2487_ = lean_array_uget_borrowed(v___y_2485_, v_lo_2448_);
v___x_2488_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v___x_2486_, v___x_2487_);
if (v___x_2488_ == 0)
{
v___y_2479_ = v___y_2485_;
goto v___jp_2478_;
}
else
{
lean_object* v___x_2489_; 
v___x_2489_ = lean_array_uswap(v___y_2485_, v_lo_2448_, v_hi_2449_);
v___y_2479_ = v___x_2489_;
goto v___jp_2478_;
}
}
}
v___jp_2460_:
{
lean_object* v___x_2462_; lean_object* v___x_2463_; uint8_t v___x_2464_; 
v___x_2462_ = lean_array_uget_borrowed(v___y_2461_, v_k_2451_);
v___x_2463_ = lean_array_uget_borrowed(v___y_2461_, v_hi_2449_);
v___x_2464_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v___x_2462_, v___x_2463_);
if (v___x_2464_ == 0)
{
size_t v___x_2465_; size_t v___x_2466_; 
v___x_2465_ = ((size_t)1ULL);
v___x_2466_ = lean_usize_add(v_k_2451_, v___x_2465_);
v_as_2447_ = v___y_2461_;
v_k_2451_ = v___x_2466_;
goto _start;
}
else
{
lean_object* v___x_2468_; size_t v___x_2469_; size_t v___x_2470_; size_t v___x_2471_; 
v___x_2468_ = lean_array_uswap(v___y_2461_, v_i_2450_, v_k_2451_);
v___x_2469_ = ((size_t)1ULL);
v___x_2470_ = lean_usize_add(v_i_2450_, v___x_2469_);
v___x_2471_ = lean_usize_add(v_k_2451_, v___x_2469_);
v_as_2447_ = v___x_2468_;
v_i_2450_ = v___x_2470_;
v_k_2451_ = v___x_2471_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___boxed(lean_object* v_as_2494_, lean_object* v_lo_2495_, lean_object* v_hi_2496_, lean_object* v_i_2497_, lean_object* v_k_2498_){
_start:
{
size_t v_lo_boxed_2499_; size_t v_hi_boxed_2500_; size_t v_i_boxed_2501_; size_t v_k_boxed_2502_; lean_object* v_res_2503_; 
v_lo_boxed_2499_ = lean_unbox_usize(v_lo_2495_);
lean_dec(v_lo_2495_);
v_hi_boxed_2500_ = lean_unbox_usize(v_hi_2496_);
lean_dec(v_hi_2496_);
v_i_boxed_2501_ = lean_unbox_usize(v_i_2497_);
lean_dec(v_i_2497_);
v_k_boxed_2502_ = lean_unbox_usize(v_k_2498_);
lean_dec(v_k_2498_);
v_res_2503_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_as_2494_, v_lo_boxed_2499_, v_hi_boxed_2500_, v_i_boxed_2501_, v_k_boxed_2502_);
return v_res_2503_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(lean_object* v_filterExport_2504_, lean_object* v_env_2505_, lean_object* v_as_2506_, size_t v_i_2507_, size_t v_stop_2508_, lean_object* v_b_2509_){
_start:
{
lean_object* v___y_2511_; uint8_t v___x_2515_; 
v___x_2515_ = lean_usize_dec_eq(v_i_2507_, v_stop_2508_);
if (v___x_2515_ == 0)
{
lean_object* v___x_2516_; lean_object* v_fst_2517_; lean_object* v_snd_2518_; lean_object* v___x_2519_; uint8_t v___x_2520_; 
v___x_2516_ = lean_array_uget_borrowed(v_as_2506_, v_i_2507_);
v_fst_2517_ = lean_ctor_get(v___x_2516_, 0);
v_snd_2518_ = lean_ctor_get(v___x_2516_, 1);
lean_inc_ref(v_filterExport_2504_);
lean_inc(v_snd_2518_);
lean_inc(v_fst_2517_);
lean_inc_ref(v_env_2505_);
v___x_2519_ = lean_apply_3(v_filterExport_2504_, v_env_2505_, v_fst_2517_, v_snd_2518_);
v___x_2520_ = lean_unbox(v___x_2519_);
if (v___x_2520_ == 0)
{
v___y_2511_ = v_b_2509_;
goto v___jp_2510_;
}
else
{
lean_object* v___x_2521_; 
lean_inc(v___x_2516_);
v___x_2521_ = lean_array_push(v_b_2509_, v___x_2516_);
v___y_2511_ = v___x_2521_;
goto v___jp_2510_;
}
}
else
{
lean_dec_ref(v_env_2505_);
lean_dec_ref(v_filterExport_2504_);
return v_b_2509_;
}
v___jp_2510_:
{
size_t v___x_2512_; size_t v___x_2513_; 
v___x_2512_ = ((size_t)1ULL);
v___x_2513_ = lean_usize_add(v_i_2507_, v___x_2512_);
v_i_2507_ = v___x_2513_;
v_b_2509_ = v___y_2511_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg___boxed(lean_object* v_filterExport_2522_, lean_object* v_env_2523_, lean_object* v_as_2524_, lean_object* v_i_2525_, lean_object* v_stop_2526_, lean_object* v_b_2527_){
_start:
{
size_t v_i_boxed_2528_; size_t v_stop_boxed_2529_; lean_object* v_res_2530_; 
v_i_boxed_2528_ = lean_unbox_usize(v_i_2525_);
lean_dec(v_i_2525_);
v_stop_boxed_2529_ = lean_unbox_usize(v_stop_2526_);
lean_dec(v_stop_2526_);
v_res_2530_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2522_, v_env_2523_, v_as_2524_, v_i_boxed_2528_, v_stop_boxed_2529_, v_b_2527_);
lean_dec_ref(v_as_2524_);
return v_res_2530_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2(lean_object* v_filterExport_2531_, uint8_t v_preserveOrder_2532_, lean_object* v___f_2533_, lean_object* v_env_2534_, lean_object* v_x_2535_){
_start:
{
lean_object* v___y_2537_; 
if (v_preserveOrder_2532_ == 0)
{
lean_object* v_snd_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v_r_2550_; lean_object* v___x_2551_; lean_object* v___y_2553_; lean_object* v___y_2554_; uint8_t v___x_2562_; 
v_snd_2547_ = lean_ctor_get(v_x_2535_, 1);
lean_inc(v_snd_2547_);
lean_dec_ref(v_x_2535_);
v___x_2548_ = lean_unsigned_to_nat(0u);
v___x_2549_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v_r_2550_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v___x_2549_, v_snd_2547_);
lean_dec(v_snd_2547_);
v___x_2551_ = lean_array_get_size(v_r_2550_);
v___x_2562_ = lean_nat_dec_eq(v___x_2551_, v___x_2548_);
if (v___x_2562_ == 0)
{
lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___y_2566_; uint8_t v___x_2568_; 
v___x_2563_ = lean_unsigned_to_nat(1u);
v___x_2564_ = lean_nat_sub(v___x_2551_, v___x_2563_);
v___x_2568_ = lean_nat_dec_le(v___x_2548_, v___x_2564_);
if (v___x_2568_ == 0)
{
lean_inc(v___x_2564_);
v___y_2566_ = v___x_2564_;
goto v___jp_2565_;
}
else
{
v___y_2566_ = v___x_2548_;
goto v___jp_2565_;
}
v___jp_2565_:
{
uint8_t v___x_2567_; 
v___x_2567_ = lean_nat_dec_le(v___y_2566_, v___x_2564_);
if (v___x_2567_ == 0)
{
lean_dec(v___x_2564_);
lean_inc(v___y_2566_);
v___y_2553_ = v___y_2566_;
v___y_2554_ = v___y_2566_;
goto v___jp_2552_;
}
else
{
v___y_2553_ = v___y_2566_;
v___y_2554_ = v___x_2564_;
goto v___jp_2552_;
}
}
}
else
{
lean_dec_ref(v___f_2533_);
v___y_2537_ = v_r_2550_;
goto v___jp_2536_;
}
v___jp_2552_:
{
size_t v___x_2555_; lean_object* v___x_2556_; uint8_t v___x_2557_; 
v___x_2555_ = lean_usize_of_nat(v___x_2551_);
v___x_2556_ = lean_usize_to_nat(v___x_2555_);
v___x_2557_ = lean_nat_dec_eq(v___x_2556_, v___x_2551_);
lean_dec(v___x_2556_);
if (v___x_2557_ == 0)
{
lean_object* v___x_2558_; 
v___x_2558_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2533_, v___x_2551_, v_r_2550_, v___y_2553_, v___y_2554_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2554_);
v___y_2537_ = v___x_2558_;
goto v___jp_2536_;
}
else
{
size_t v_lo_2559_; size_t v_hi_2560_; lean_object* v___x_2561_; 
lean_dec_ref(v___f_2533_);
v_lo_2559_ = lean_usize_of_nat(v___y_2553_);
lean_dec(v___y_2553_);
v_hi_2560_ = lean_usize_of_nat(v___y_2554_);
lean_dec(v___y_2554_);
v___x_2561_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_r_2550_, v_lo_2559_, v_hi_2560_, v_lo_2559_, v_lo_2559_);
v___y_2537_ = v___x_2561_;
goto v___jp_2536_;
}
}
}
else
{
lean_object* v_fst_2569_; lean_object* v_snd_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; 
lean_dec_ref(v___f_2533_);
v_fst_2569_ = lean_ctor_get(v_x_2535_, 0);
lean_inc(v_fst_2569_);
v_snd_2570_ = lean_ctor_get(v_x_2535_, 1);
lean_inc(v_snd_2570_);
lean_dec_ref(v_x_2535_);
v___x_2571_ = lean_array_mk(v_fst_2569_);
v___x_2572_ = l_Array_reverse___redArg(v___x_2571_);
v___x_2573_ = lean_unsigned_to_nat(0u);
v___x_2574_ = lean_array_get_size(v___x_2572_);
v___x_2575_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2570_, v___x_2572_, v___x_2573_, v___x_2574_);
lean_dec_ref(v___x_2572_);
lean_dec(v_snd_2570_);
v___y_2537_ = v___x_2575_;
goto v___jp_2536_;
}
v___jp_2536_:
{
lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; uint8_t v___x_2541_; 
v___x_2538_ = lean_unsigned_to_nat(0u);
v___x_2539_ = lean_array_get_size(v___y_2537_);
v___x_2540_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_2541_ = lean_nat_dec_lt(v___x_2538_, v___x_2539_);
if (v___x_2541_ == 0)
{
lean_object* v___x_2542_; 
lean_dec_ref(v_env_2534_);
lean_dec_ref(v_filterExport_2531_);
v___x_2542_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2542_, 0, v___x_2540_);
lean_ctor_set(v___x_2542_, 1, v___x_2540_);
lean_ctor_set(v___x_2542_, 2, v___y_2537_);
return v___x_2542_;
}
else
{
size_t v___x_2543_; size_t v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; 
v___x_2543_ = ((size_t)0ULL);
v___x_2544_ = lean_usize_of_nat(v___x_2539_);
v___x_2545_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2531_, v_env_2534_, v___y_2537_, v___x_2543_, v___x_2544_, v___x_2540_);
lean_inc_ref(v___x_2545_);
v___x_2546_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2546_, 0, v___x_2545_);
lean_ctor_set(v___x_2546_, 1, v___x_2545_);
lean_ctor_set(v___x_2546_, 2, v___y_2537_);
return v___x_2546_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2___boxed(lean_object* v_filterExport_2576_, lean_object* v_preserveOrder_2577_, lean_object* v___f_2578_, lean_object* v_env_2579_, lean_object* v_x_2580_){
_start:
{
uint8_t v_preserveOrder_boxed_2581_; lean_object* v_res_2582_; 
v_preserveOrder_boxed_2581_ = lean_unbox(v_preserveOrder_2577_);
v_res_2582_ = l_Lean_registerParametricAttributeExt___redArg___lam__2(v_filterExport_2576_, v_preserveOrder_boxed_2581_, v___f_2578_, v_env_2579_, v_x_2580_);
return v_res_2582_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3(lean_object* v_x_2592_){
_start:
{
lean_object* v_snd_2593_; lean_object* v___x_2595_; uint8_t v_isShared_2596_; uint8_t v_isSharedCheck_2607_; 
v_snd_2593_ = lean_ctor_get(v_x_2592_, 1);
v_isSharedCheck_2607_ = !lean_is_exclusive(v_x_2592_);
if (v_isSharedCheck_2607_ == 0)
{
lean_object* v_unused_2608_; 
v_unused_2608_ = lean_ctor_get(v_x_2592_, 0);
lean_dec(v_unused_2608_);
v___x_2595_ = v_x_2592_;
v_isShared_2596_ = v_isSharedCheck_2607_;
goto v_resetjp_2594_;
}
else
{
lean_inc(v_snd_2593_);
lean_dec(v_x_2592_);
v___x_2595_ = lean_box(0);
v_isShared_2596_ = v_isSharedCheck_2607_;
goto v_resetjp_2594_;
}
v_resetjp_2594_:
{
lean_object* v___x_2597_; lean_object* v___y_2599_; 
v___x_2597_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__3));
if (!lean_is_scalar(v_snd_2593_))
{
lean_object* v_size_2605_; 
v_size_2605_ = lean_ctor_get(v_snd_2593_, 0);
lean_inc(v_size_2605_);
lean_dec_ref_known(v_snd_2593_, 5);
v___y_2599_ = v_size_2605_;
goto v___jp_2598_;
}
else
{
lean_object* v___x_2606_; 
v___x_2606_ = lean_unsigned_to_nat(0u);
v___y_2599_ = v___x_2606_;
goto v___jp_2598_;
}
v___jp_2598_:
{
lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2603_; 
v___x_2600_ = l_Nat_reprFast(v___y_2599_);
lean_dec(v___y_2599_);
v___x_2601_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2601_, 0, v___x_2600_);
if (v_isShared_2596_ == 0)
{
lean_ctor_set_tag(v___x_2595_, 5);
lean_ctor_set(v___x_2595_, 1, v___x_2601_);
lean_ctor_set(v___x_2595_, 0, v___x_2597_);
v___x_2603_ = v___x_2595_;
goto v_reusejp_2602_;
}
else
{
lean_object* v_reuseFailAlloc_2604_; 
v_reuseFailAlloc_2604_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2604_, 0, v___x_2597_);
lean_ctor_set(v_reuseFailAlloc_2604_, 1, v___x_2601_);
v___x_2603_ = v_reuseFailAlloc_2604_;
goto v_reusejp_2602_;
}
v_reusejp_2602_:
{
return v___x_2603_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4(lean_object* v_x_2609_){
_start:
{
lean_object* v___x_2610_; 
v___x_2610_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
return v___x_2610_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4___boxed(lean_object* v_x_2611_){
_start:
{
lean_object* v_res_2612_; 
v_res_2612_ = l_Lean_registerParametricAttributeExt___redArg___lam__4(v_x_2611_);
lean_dec_ref(v_x_2611_);
return v_res_2612_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeExt___redArg___lam__5(lean_object* v___x_2613_){
_start:
{
uint8_t v_tag_2615_; 
v_tag_2615_ = 0;
struct lean_results_1 _res = {v___x_2613_, v_tag_2615_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5___boxed(lean_object* v___x_2616_, lean_object* v___y_2617_){
_start:
{
lean_object* v_res_2618_; 
{
struct lean_results_1 _res = l_Lean_registerParametricAttributeExt___redArg___lam__5(v___x_2616_);
v_res_2618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2618_, 0, _res.v0);
}
return v_res_2618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeExt___redArg___lam__6(lean_object* v___x_2619_, lean_object* v_x_2620_, lean_object* v___y_2621_){
_start:
{
uint8_t v_tag_2623_; 
v_tag_2623_ = 0;
struct lean_results_1 _res = {v___x_2619_, v_tag_2623_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__6___boxed(lean_object* v___x_2624_, lean_object* v_x_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_){
_start:
{
lean_object* v_res_2628_; 
{
struct lean_results_1 _res = l_Lean_registerParametricAttributeExt___redArg___lam__6(v___x_2624_, v_x_2625_, v___y_2626_);
v_res_2628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2628_, 0, _res.v0);
}
lean_dec_ref(v___y_2626_);
lean_dec_ref(v_x_2625_);
return v_res_2628_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeExt___redArg(lean_object* v_ref_2640_, uint8_t v_preserveOrder_2641_, lean_object* v_filterExport_2642_, uint8_t v_logWrites_2643_){
_start:
{
lean_object* v___f_2645_; lean_object* v___f_2646_; lean_object* v___x_2647_; lean_object* v___f_2648_; lean_object* v___f_2649_; lean_object* v___f_2650_; lean_object* v___f_2651_; lean_object* v___f_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; uint8_t v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; 
v___f_2645_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__0));
v___f_2646_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__1));
v___x_2647_ = lean_box(v_preserveOrder_2641_);
v___f_2648_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeExt___redArg___lam__2___boxed), 5, 3);
lean_closure_set(v___f_2648_, 0, v_filterExport_2642_);
lean_closure_set(v___f_2648_, 1, v___x_2647_);
lean_closure_set(v___f_2648_, 2, v___f_2646_);
v___f_2649_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__2));
v___f_2650_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__3));
v___f_2651_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__5));
v___f_2652_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__6));
v___x_2653_ = lean_box(2);
v___x_2654_ = lean_box(0);
v___x_2655_ = 0;
v___x_2656_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_2656_, 0, v_ref_2640_);
lean_ctor_set(v___x_2656_, 1, v___f_2651_);
lean_ctor_set(v___x_2656_, 2, v___f_2652_);
lean_ctor_set(v___x_2656_, 3, v___f_2645_);
lean_ctor_set(v___x_2656_, 4, v___f_2648_);
lean_ctor_set(v___x_2656_, 5, v___f_2649_);
lean_ctor_set(v___x_2656_, 6, v___x_2653_);
lean_ctor_set(v___x_2656_, 7, v___x_2654_);
lean_ctor_set_uint8(v___x_2656_, sizeof(void*)*8, v___x_2655_);
lean_ctor_set_uint8(v___x_2656_, sizeof(void*)*8 + 1, v_logWrites_2643_);
v___x_2657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2657_, 0, v___x_2656_);
lean_ctor_set(v___x_2657_, 1, v___f_2650_);
return l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2657_);
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___boxed(lean_object* v_ref_2660_, lean_object* v_preserveOrder_2661_, lean_object* v_filterExport_2662_, lean_object* v_logWrites_2663_, lean_object* v_a_2664_){
_start:
{
uint8_t v_preserveOrder_boxed_2665_; uint8_t v_logWrites_boxed_2666_; lean_object* v_res_2667_; 
v_preserveOrder_boxed_2665_ = lean_unbox(v_preserveOrder_2661_);
v_logWrites_boxed_2666_ = lean_unbox(v_logWrites_2663_);
{
struct lean_results_1 _res = l_Lean_registerParametricAttributeExt___redArg(v_ref_2660_, v_preserveOrder_boxed_2665_, v_filterExport_2662_, v_logWrites_boxed_2666_);
v_res_2667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2667_, 0, _res.v0);
}
return v_res_2667_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeExt(lean_object* v_00_u03b1_2668_, lean_object* v_ref_2669_, uint8_t v_preserveOrder_2670_, lean_object* v_filterExport_2671_, uint8_t v_logWrites_2672_){
_start:
{
return l_Lean_registerParametricAttributeExt___redArg(v_ref_2669_, v_preserveOrder_2670_, v_filterExport_2671_, v_logWrites_2672_);
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___boxed(lean_object* v_00_u03b1_2676_, lean_object* v_ref_2677_, lean_object* v_preserveOrder_2678_, lean_object* v_filterExport_2679_, lean_object* v_logWrites_2680_, lean_object* v_a_2681_){
_start:
{
uint8_t v_preserveOrder_boxed_2682_; uint8_t v_logWrites_boxed_2683_; lean_object* v_res_2684_; 
v_preserveOrder_boxed_2682_ = lean_unbox(v_preserveOrder_2678_);
v_logWrites_boxed_2683_ = lean_unbox(v_logWrites_2680_);
{
struct lean_results_1 _res = l_Lean_registerParametricAttributeExt(v_00_u03b1_2676_, v_ref_2677_, v_preserveOrder_boxed_2682_, v_filterExport_2679_, v_logWrites_boxed_2683_);
v_res_2684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2684_, 0, _res.v0);
}
return v_res_2684_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0(lean_object* v_00_u03b1_2685_, lean_object* v_filterExport_2686_, lean_object* v_env_2687_, lean_object* v_as_2688_, size_t v_i_2689_, size_t v_stop_2690_, lean_object* v_b_2691_){
_start:
{
lean_object* v___x_2692_; 
v___x_2692_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2686_, v_env_2687_, v_as_2688_, v_i_2689_, v_stop_2690_, v_b_2691_);
return v___x_2692_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___boxed(lean_object* v_00_u03b1_2693_, lean_object* v_filterExport_2694_, lean_object* v_env_2695_, lean_object* v_as_2696_, lean_object* v_i_2697_, lean_object* v_stop_2698_, lean_object* v_b_2699_){
_start:
{
size_t v_i_boxed_2700_; size_t v_stop_boxed_2701_; lean_object* v_res_2702_; 
v_i_boxed_2700_ = lean_unbox_usize(v_i_2697_);
lean_dec(v_i_2697_);
v_stop_boxed_2701_ = lean_unbox_usize(v_stop_2698_);
lean_dec(v_stop_2698_);
v_res_2702_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0(v_00_u03b1_2693_, v_filterExport_2694_, v_env_2695_, v_as_2696_, v_i_boxed_2700_, v_stop_boxed_2701_, v_b_2699_);
lean_dec_ref(v_as_2696_);
return v_res_2702_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg(lean_object* v_init_2703_, lean_object* v_t_2704_){
_start:
{
lean_object* v___x_2705_; 
v___x_2705_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2703_, v_t_2704_);
return v___x_2705_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg___boxed(lean_object* v_init_2706_, lean_object* v_t_2707_){
_start:
{
lean_object* v_res_2708_; 
v_res_2708_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg(v_init_2706_, v_t_2707_);
lean_dec(v_t_2707_);
return v_res_2708_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1(lean_object* v_00_u03b1_2709_, lean_object* v_init_2710_, lean_object* v_t_2711_){
_start:
{
lean_object* v___x_2712_; 
v___x_2712_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2710_, v_t_2711_);
return v___x_2712_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___boxed(lean_object* v_00_u03b1_2713_, lean_object* v_init_2714_, lean_object* v_t_2715_){
_start:
{
lean_object* v_res_2716_; 
v_res_2716_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1(v_00_u03b1_2713_, v_init_2714_, v_t_2715_);
lean_dec(v_t_2715_);
return v_res_2716_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2(lean_object* v_00_u03b1_2717_, lean_object* v_n_2718_, lean_object* v_as_2719_, size_t v_lo_2720_, size_t v_hi_2721_, size_t v_i_2722_, size_t v_k_2723_, lean_object* v_hli_2724_, lean_object* v_hik_2725_, lean_object* v_hkh_2726_, lean_object* v_hhn_2727_){
_start:
{
lean_object* v___x_2728_; 
v___x_2728_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_as_2719_, v_lo_2720_, v_hi_2721_, v_i_2722_, v_k_2723_);
return v___x_2728_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___boxed(lean_object* v_00_u03b1_2729_, lean_object* v_n_2730_, lean_object* v_as_2731_, lean_object* v_lo_2732_, lean_object* v_hi_2733_, lean_object* v_i_2734_, lean_object* v_k_2735_, lean_object* v_hli_2736_, lean_object* v_hik_2737_, lean_object* v_hkh_2738_, lean_object* v_hhn_2739_){
_start:
{
size_t v_lo_boxed_2740_; size_t v_hi_boxed_2741_; size_t v_i_boxed_2742_; size_t v_k_boxed_2743_; lean_object* v_res_2744_; 
v_lo_boxed_2740_ = lean_unbox_usize(v_lo_2732_);
lean_dec(v_lo_2732_);
v_hi_boxed_2741_ = lean_unbox_usize(v_hi_2733_);
lean_dec(v_hi_2733_);
v_i_boxed_2742_ = lean_unbox_usize(v_i_2734_);
lean_dec(v_i_2734_);
v_k_boxed_2743_ = lean_unbox_usize(v_k_2735_);
lean_dec(v_k_2735_);
v_res_2744_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2(v_00_u03b1_2729_, v_n_2730_, v_as_2731_, v_lo_boxed_2740_, v_hi_boxed_2741_, v_i_boxed_2742_, v_k_boxed_2743_, v_hli_2736_, v_hik_2737_, v_hkh_2738_, v_hhn_2739_);
lean_dec(v_n_2730_);
return v_res_2744_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(lean_object* v_00_u03b1_2745_, lean_object* v_snd_2746_, lean_object* v_as_2747_, lean_object* v_start_2748_, lean_object* v_stop_2749_){
_start:
{
lean_object* v___x_2750_; 
v___x_2750_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2746_, v_as_2747_, v_start_2748_, v_stop_2749_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___boxed(lean_object* v_00_u03b1_2751_, lean_object* v_snd_2752_, lean_object* v_as_2753_, lean_object* v_start_2754_, lean_object* v_stop_2755_){
_start:
{
lean_object* v_res_2756_; 
v_res_2756_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(v_00_u03b1_2751_, v_snd_2752_, v_as_2753_, v_start_2754_, v_stop_2755_);
lean_dec(v_stop_2755_);
lean_dec(v_start_2754_);
lean_dec_ref(v_as_2753_);
lean_dec(v_snd_2752_);
return v_res_2756_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(lean_object* v_00_u03b1_2757_, lean_object* v_init_2758_, lean_object* v_x_2759_){
_start:
{
lean_object* v___x_2760_; 
v___x_2760_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2758_, v_x_2759_);
return v___x_2760_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2761_, lean_object* v_init_2762_, lean_object* v_x_2763_){
_start:
{
lean_object* v_res_2764_; 
v_res_2764_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(v_00_u03b1_2761_, v_init_2762_, v_x_2763_);
lean_dec(v_x_2763_);
return v_res_2764_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4(lean_object* v_00_u03b1_2765_, lean_object* v_snd_2766_, lean_object* v_as_2767_, size_t v_i_2768_, size_t v_stop_2769_, lean_object* v_b_2770_){
_start:
{
lean_object* v___x_2771_; 
v___x_2771_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg(v_snd_2766_, v_as_2767_, v_i_2768_, v_stop_2769_, v_b_2770_);
return v___x_2771_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___boxed(lean_object* v_00_u03b1_2772_, lean_object* v_snd_2773_, lean_object* v_as_2774_, lean_object* v_i_2775_, lean_object* v_stop_2776_, lean_object* v_b_2777_){
_start:
{
size_t v_i_boxed_2778_; size_t v_stop_boxed_2779_; lean_object* v_res_2780_; 
v_i_boxed_2778_ = lean_unbox_usize(v_i_2775_);
lean_dec(v_i_2775_);
v_stop_boxed_2779_ = lean_unbox_usize(v_stop_2776_);
lean_dec(v_stop_2776_);
v_res_2780_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4(v_00_u03b1_2772_, v_snd_2773_, v_as_2774_, v_i_boxed_2778_, v_stop_boxed_2779_, v_b_2777_);
lean_dec_ref(v_as_2774_);
lean_dec(v_snd_2773_);
return v_res_2780_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(lean_object* v_env_2781_, lean_object* v___y_2782_){
_start:
{
lean_object* v___x_2784_; lean_object* v_nextMacroScope_2785_; lean_object* v_ngen_2786_; lean_object* v_auxDeclNGen_2787_; lean_object* v_traceState_2788_; lean_object* v_recordedDeps_2789_; lean_object* v_messages_2790_; lean_object* v_infoState_2791_; lean_object* v_snapshotTasks_2792_; lean_object* v___x_2794_; uint8_t v_isShared_2795_; uint8_t v_isSharedCheck_2803_; 
v___x_2784_ = lean_st_ref_take(v___y_2782_);
v_nextMacroScope_2785_ = lean_ctor_get(v___x_2784_, 1);
v_ngen_2786_ = lean_ctor_get(v___x_2784_, 2);
v_auxDeclNGen_2787_ = lean_ctor_get(v___x_2784_, 3);
v_traceState_2788_ = lean_ctor_get(v___x_2784_, 4);
v_recordedDeps_2789_ = lean_ctor_get(v___x_2784_, 6);
v_messages_2790_ = lean_ctor_get(v___x_2784_, 7);
v_infoState_2791_ = lean_ctor_get(v___x_2784_, 8);
v_snapshotTasks_2792_ = lean_ctor_get(v___x_2784_, 9);
v_isSharedCheck_2803_ = !lean_is_exclusive(v___x_2784_);
if (v_isSharedCheck_2803_ == 0)
{
lean_object* v_unused_2804_; lean_object* v_unused_2805_; 
v_unused_2804_ = lean_ctor_get(v___x_2784_, 5);
lean_dec(v_unused_2804_);
v_unused_2805_ = lean_ctor_get(v___x_2784_, 0);
lean_dec(v_unused_2805_);
v___x_2794_ = v___x_2784_;
v_isShared_2795_ = v_isSharedCheck_2803_;
goto v_resetjp_2793_;
}
else
{
lean_inc(v_snapshotTasks_2792_);
lean_inc(v_infoState_2791_);
lean_inc(v_messages_2790_);
lean_inc(v_recordedDeps_2789_);
lean_inc(v_traceState_2788_);
lean_inc(v_auxDeclNGen_2787_);
lean_inc(v_ngen_2786_);
lean_inc(v_nextMacroScope_2785_);
lean_dec(v___x_2784_);
v___x_2794_ = lean_box(0);
v_isShared_2795_ = v_isSharedCheck_2803_;
goto v_resetjp_2793_;
}
v_resetjp_2793_:
{
lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2799_; 
v___x_2796_ = lean_box(0);
v___x_2797_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
if (v_isShared_2795_ == 0)
{
lean_ctor_set(v___x_2794_, 5, v___x_2797_);
lean_ctor_set(v___x_2794_, 0, v_env_2781_);
v___x_2799_ = v___x_2794_;
goto v_reusejp_2798_;
}
else
{
lean_object* v_reuseFailAlloc_2802_; 
v_reuseFailAlloc_2802_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2802_, 0, v_env_2781_);
lean_ctor_set(v_reuseFailAlloc_2802_, 1, v_nextMacroScope_2785_);
lean_ctor_set(v_reuseFailAlloc_2802_, 2, v_ngen_2786_);
lean_ctor_set(v_reuseFailAlloc_2802_, 3, v_auxDeclNGen_2787_);
lean_ctor_set(v_reuseFailAlloc_2802_, 4, v_traceState_2788_);
lean_ctor_set(v_reuseFailAlloc_2802_, 5, v___x_2797_);
lean_ctor_set(v_reuseFailAlloc_2802_, 6, v_recordedDeps_2789_);
lean_ctor_set(v_reuseFailAlloc_2802_, 7, v_messages_2790_);
lean_ctor_set(v_reuseFailAlloc_2802_, 8, v_infoState_2791_);
lean_ctor_set(v_reuseFailAlloc_2802_, 9, v_snapshotTasks_2792_);
v___x_2799_ = v_reuseFailAlloc_2802_;
goto v_reusejp_2798_;
}
v_reusejp_2798_:
{
lean_object* v___x_2800_; uint8_t v_tag_2801_; 
v___x_2800_ = lean_st_ref_put(v___y_2782_, v___x_2799_);
v_tag_2801_ = 0;
struct lean_results_1 _res = {v___x_2796_, v_tag_2801_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg___boxed(lean_object* v_env_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_){
_start:
{
lean_object* v_res_2809_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v_env_2806_, v___y_2807_);
v_res_2809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2809_, 0, _res.v0);
}
lean_dec(v___y_2807_);
return v_res_2809_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(lean_object* v_env_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_){
_start:
{
return l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v_env_2810_, v___y_2812_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___boxed(lean_object* v_env_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_){
_start:
{
lean_object* v_res_2820_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(v_env_2816_, v___y_2817_, v___y_2818_);
v_res_2820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2820_, 0, _res.v0);
}
lean_dec(v___y_2818_);
lean_dec_ref(v___y_2817_);
return v_res_2820_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__1(lean_object* v_addEntryFn_2821_, lean_object* v___x_2822_, lean_object* v_s_2823_){
_start:
{
lean_object* v_importedEntries_2824_; lean_object* v_state_2825_; lean_object* v___x_2827_; uint8_t v_isShared_2828_; uint8_t v_isSharedCheck_2833_; 
v_importedEntries_2824_ = lean_ctor_get(v_s_2823_, 0);
v_state_2825_ = lean_ctor_get(v_s_2823_, 1);
v_isSharedCheck_2833_ = !lean_is_exclusive(v_s_2823_);
if (v_isSharedCheck_2833_ == 0)
{
v___x_2827_ = v_s_2823_;
v_isShared_2828_ = v_isSharedCheck_2833_;
goto v_resetjp_2826_;
}
else
{
lean_inc(v_state_2825_);
lean_inc(v_importedEntries_2824_);
lean_dec(v_s_2823_);
v___x_2827_ = lean_box(0);
v_isShared_2828_ = v_isSharedCheck_2833_;
goto v_resetjp_2826_;
}
v_resetjp_2826_:
{
lean_object* v_state_2829_; lean_object* v___x_2831_; 
v_state_2829_ = lean_apply_2(v_addEntryFn_2821_, v_state_2825_, v___x_2822_);
if (v_isShared_2828_ == 0)
{
lean_ctor_set(v___x_2827_, 1, v_state_2829_);
v___x_2831_ = v___x_2827_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v_importedEntries_2824_);
lean_ctor_set(v_reuseFailAlloc_2832_, 1, v_state_2829_);
v___x_2831_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
return v___x_2831_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeForExt___redArg___lam__0(lean_object* v_afterSet_2834_, lean_object* v_getParam_2835_, lean_object* v_ext_2836_, lean_object* v_toAttributeImplCore_2837_, lean_object* v_decl_2838_, lean_object* v_stx_2839_, uint8_t v_kind_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_){
_start:
{
lean_object* v___y_2845_; lean_object* v___y_2846_; lean_object* v___y_2847_; lean_object* v___y_2848_; lean_object* v_nextMacroScope_2849_; lean_object* v_ngen_2850_; lean_object* v_auxDeclNGen_2851_; lean_object* v_traceState_2852_; lean_object* v_recordedDeps_2853_; lean_object* v_messages_2854_; lean_object* v_infoState_2855_; lean_object* v_snapshotTasks_2856_; lean_object* v___y_2857_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2870_; uint8_t v___x_2902_; uint8_t v___x_2903_; 
v___x_2902_ = 0;
v___x_2903_ = l_Lean_instBEqAttributeKind_beq(v_kind_2840_, v___x_2902_);
if (v___x_2903_ == 0)
{
lean_object* v_name_2904_; 
lean_dec(v_stx_2839_);
lean_dec(v_decl_2838_);
lean_dec_ref(v_ext_2836_);
lean_dec_ref(v_getParam_2835_);
lean_dec_ref(v_afterSet_2834_);
v_name_2904_ = lean_ctor_get(v_toAttributeImplCore_2837_, 1);
lean_inc(v_name_2904_);
lean_dec_ref(v_toAttributeImplCore_2837_);
return l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2904_, v_kind_2840_, v___y_2841_, v___y_2842_);
}
else
{
goto v___jp_2895_;
}
v___jp_2844_:
{
lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; 
v___x_2858_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_2859_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2859_, 0, v___y_2857_);
lean_ctor_set(v___x_2859_, 1, v_nextMacroScope_2849_);
lean_ctor_set(v___x_2859_, 2, v_ngen_2850_);
lean_ctor_set(v___x_2859_, 3, v_auxDeclNGen_2851_);
lean_ctor_set(v___x_2859_, 4, v_traceState_2852_);
lean_ctor_set(v___x_2859_, 5, v___x_2858_);
lean_ctor_set(v___x_2859_, 6, v_recordedDeps_2853_);
lean_ctor_set(v___x_2859_, 7, v_messages_2854_);
lean_ctor_set(v___x_2859_, 8, v_infoState_2855_);
lean_ctor_set(v___x_2859_, 9, v_snapshotTasks_2856_);
v___x_2860_ = lean_st_ref_put(v___y_2846_, v___x_2859_);
lean_inc(v___y_2846_);
lean_inc_ref(v___y_2848_);
v___x_2861_ = lean_apply_5(v_afterSet_2834_, v_decl_2838_, v___y_2845_, v___y_2848_, v___y_2846_, lean_box(0));
if (lean_ptr_tag(v___x_2861_) == 0)
{
lean_dec_ref(v___y_2847_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2861_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2861_);
lean_dec_ref(v___x_2861_);
return _res;
}
else
{
lean_object* v_a_2862_; uint8_t v___x_2863_; 
v_a_2862_ = lean_ctor_get(v___x_2861_, 0);
lean_inc(v_a_2862_);
v___x_2863_ = l_Lean_Exception_isInterrupt(v_a_2862_);
if (v___x_2863_ == 0)
{
uint8_t v___x_2864_; 
v___x_2864_ = l_Lean_Exception_isRuntime(v_a_2862_);
if (v___x_2864_ == 0)
{
lean_dec_ref_known(v___x_2861_, 1);
return l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v___y_2847_, v___y_2846_);
}
else
{
lean_dec_ref(v___y_2847_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2861_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2861_);
lean_dec_ref(v___x_2861_);
return _res;
}
}
else
{
lean_dec(v_a_2862_);
lean_dec_ref(v___y_2847_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2861_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2861_);
lean_dec_ref(v___x_2861_);
return _res;
}
}
}
v___jp_2867_:
{
lean_object* v___x_2871_; 
lean_inc(v___y_2870_);
lean_inc_ref(v___y_2869_);
lean_inc(v_decl_2838_);
v___x_2871_ = lean_apply_5(v_getParam_2835_, v_decl_2838_, v_stx_2839_, v___y_2869_, v___y_2870_, lean_box(0));
if (lean_ptr_tag(v___x_2871_) == 0)
{
lean_object* v_a_2872_; lean_object* v___x_2873_; lean_object* v_toEnvExtension_2874_; lean_object* v_env_2875_; lean_object* v_nextMacroScope_2876_; lean_object* v_ngen_2877_; lean_object* v_auxDeclNGen_2878_; lean_object* v_traceState_2879_; lean_object* v_recordedDeps_2880_; lean_object* v_messages_2881_; lean_object* v_infoState_2882_; lean_object* v_snapshotTasks_2883_; lean_object* v_addEntryFn_2884_; lean_object* v_asyncMode_2885_; uint8_t v_logWrites_2886_; lean_object* v___x_2887_; lean_object* v___f_2888_; uint8_t v___x_2889_; 
v_a_2872_ = lean_ctor_get(v___x_2871_, 0);
lean_inc_n(v_a_2872_, 2);
lean_dec_ref_known(v___x_2871_, 1);
v___x_2873_ = lean_st_ref_take(v___y_2870_);
v_toEnvExtension_2874_ = lean_ctor_get(v_ext_2836_, 0);
lean_inc_ref(v_toEnvExtension_2874_);
v_env_2875_ = lean_ctor_get(v___x_2873_, 0);
lean_inc_ref(v_env_2875_);
v_nextMacroScope_2876_ = lean_ctor_get(v___x_2873_, 1);
lean_inc(v_nextMacroScope_2876_);
v_ngen_2877_ = lean_ctor_get(v___x_2873_, 2);
lean_inc_ref(v_ngen_2877_);
v_auxDeclNGen_2878_ = lean_ctor_get(v___x_2873_, 3);
lean_inc_ref(v_auxDeclNGen_2878_);
v_traceState_2879_ = lean_ctor_get(v___x_2873_, 4);
lean_inc_ref(v_traceState_2879_);
v_recordedDeps_2880_ = lean_ctor_get(v___x_2873_, 6);
lean_inc_ref(v_recordedDeps_2880_);
v_messages_2881_ = lean_ctor_get(v___x_2873_, 7);
lean_inc_ref(v_messages_2881_);
v_infoState_2882_ = lean_ctor_get(v___x_2873_, 8);
lean_inc_ref(v_infoState_2882_);
v_snapshotTasks_2883_ = lean_ctor_get(v___x_2873_, 9);
lean_inc_ref(v_snapshotTasks_2883_);
lean_dec(v___x_2873_);
v_addEntryFn_2884_ = lean_ctor_get(v_ext_2836_, 3);
lean_inc(v_addEntryFn_2884_);
lean_dec_ref(v_ext_2836_);
v_asyncMode_2885_ = lean_ctor_get(v_toEnvExtension_2874_, 2);
lean_inc(v_asyncMode_2885_);
v_logWrites_2886_ = lean_ctor_get_uint8(v_toEnvExtension_2874_, sizeof(void*)*6);
lean_inc(v_decl_2838_);
v___x_2887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2887_, 0, v_decl_2838_);
lean_ctor_set(v___x_2887_, 1, v_a_2872_);
v___f_2888_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2888_, 0, v_addEntryFn_2884_);
lean_closure_set(v___f_2888_, 1, v___x_2887_);
v___x_2889_ = 1;
if (v_logWrites_2886_ == 0)
{
lean_object* v___x_2890_; 
lean_inc(v_decl_2838_);
v___x_2890_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2874_, v_env_2875_, v___f_2888_, v_asyncMode_2885_, v_decl_2838_, v___x_2889_);
lean_dec(v_asyncMode_2885_);
v___y_2845_ = v_a_2872_;
v___y_2846_ = v___y_2870_;
v___y_2847_ = v___y_2868_;
v___y_2848_ = v___y_2869_;
v_nextMacroScope_2849_ = v_nextMacroScope_2876_;
v_ngen_2850_ = v_ngen_2877_;
v_auxDeclNGen_2851_ = v_auxDeclNGen_2878_;
v_traceState_2852_ = v_traceState_2879_;
v_recordedDeps_2853_ = v_recordedDeps_2880_;
v_messages_2854_ = v_messages_2881_;
v_infoState_2855_ = v_infoState_2882_;
v_snapshotTasks_2856_ = v_snapshotTasks_2883_;
v___y_2857_ = v___x_2890_;
goto v___jp_2844_;
}
else
{
lean_object* v___x_2891_; lean_object* v___x_2892_; 
lean_inc_n(v_decl_2838_, 2);
v___x_2891_ = l_Lean_Environment_logDeclChange(v_env_2875_, v_decl_2838_);
v___x_2892_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2874_, v___x_2891_, v___f_2888_, v_asyncMode_2885_, v_decl_2838_, v___x_2889_);
lean_dec(v_asyncMode_2885_);
v___y_2845_ = v_a_2872_;
v___y_2846_ = v___y_2870_;
v___y_2847_ = v___y_2868_;
v___y_2848_ = v___y_2869_;
v_nextMacroScope_2849_ = v_nextMacroScope_2876_;
v_ngen_2850_ = v_ngen_2877_;
v_auxDeclNGen_2851_ = v_auxDeclNGen_2878_;
v_traceState_2852_ = v_traceState_2879_;
v_recordedDeps_2853_ = v_recordedDeps_2880_;
v_messages_2854_ = v_messages_2881_;
v_infoState_2855_ = v_infoState_2882_;
v_snapshotTasks_2856_ = v_snapshotTasks_2883_;
v___y_2857_ = v___x_2892_;
goto v___jp_2844_;
}
}
else
{
lean_object* v_a_2893_; uint8_t v_tag_2894_; 
lean_dec_ref(v___y_2868_);
lean_dec(v_decl_2838_);
lean_dec_ref(v_ext_2836_);
lean_dec_ref(v_afterSet_2834_);
v_a_2893_ = lean_ctor_get(v___x_2871_, 0);
lean_inc(v_a_2893_);
lean_dec_ref_known(v___x_2871_, 1);
v_tag_2894_ = 1;
struct lean_results_1 _res = {v_a_2893_, v_tag_2894_};
return _res;
}
}
v___jp_2895_:
{
lean_object* v___x_2896_; lean_object* v_env_2897_; lean_object* v___x_2898_; 
v___x_2896_ = lean_st_ref_get(v___y_2842_);
v_env_2897_ = lean_ctor_get(v___x_2896_, 0);
lean_inc_ref(v_env_2897_);
lean_dec(v___x_2896_);
v___x_2898_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2897_, v_decl_2838_);
if (!lean_is_scalar(v___x_2898_))
{
lean_object* v_name_2899_; 
lean_dec_ref_known(v___x_2898_, 1);
lean_dec_ref(v_env_2897_);
lean_dec(v_stx_2839_);
lean_dec_ref(v_ext_2836_);
lean_dec_ref(v_getParam_2835_);
lean_dec_ref(v_afterSet_2834_);
v_name_2899_ = lean_ctor_get(v_toAttributeImplCore_2837_, 1);
lean_inc(v_name_2899_);
lean_dec_ref(v_toAttributeImplCore_2837_);
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_name_2899_, v_decl_2838_, v___y_2841_, v___y_2842_);
}
else
{
lean_dec_ref(v_toAttributeImplCore_2837_);
v___y_2868_ = v_env_2897_;
v___y_2869_ = v___y_2841_;
v___y_2870_ = v___y_2842_;
goto v___jp_2867_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed(lean_object* v_afterSet_2907_, lean_object* v_getParam_2908_, lean_object* v_ext_2909_, lean_object* v_toAttributeImplCore_2910_, lean_object* v_decl_2911_, lean_object* v_stx_2912_, lean_object* v_kind_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_){
_start:
{
uint8_t v_kind_boxed_2917_; lean_object* v_res_2918_; 
v_kind_boxed_2917_ = lean_unbox(v_kind_2913_);
{
struct lean_results_1 _res = l_Lean_registerParametricAttributeForExt___redArg___lam__0(v_afterSet_2907_, v_getParam_2908_, v_ext_2909_, v_toAttributeImplCore_2910_, v_decl_2911_, v_stx_2912_, v_kind_boxed_2917_, v___y_2914_, v___y_2915_);
v_res_2918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2918_, 0, _res.v0);
}
lean_dec(v___y_2915_);
lean_dec_ref(v___y_2914_);
return v_res_2918_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeForExt___redArg___lam__2(lean_object* v_toAttributeImplCore_2919_, lean_object* v_decl_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_){
_start:
{
lean_object* v_name_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; 
v_name_2924_ = lean_ctor_get(v_toAttributeImplCore_2919_, 1);
lean_inc(v_name_2924_);
lean_dec_ref(v_toAttributeImplCore_2919_);
v___x_2925_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_2926_ = l_Lean_MessageData_ofName(v_name_2924_);
v___x_2927_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2927_, 0, v___x_2925_);
lean_ctor_set(v___x_2927_, 1, v___x_2926_);
v___x_2928_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_2929_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2929_, 0, v___x_2927_);
lean_ctor_set(v___x_2929_, 1, v___x_2928_);
return l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_2929_, v___y_2921_, v___y_2922_);
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed(lean_object* v_toAttributeImplCore_2932_, lean_object* v_decl_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_){
_start:
{
lean_object* v_res_2937_; 
{
struct lean_results_1 _res = l_Lean_registerParametricAttributeForExt___redArg___lam__2(v_toAttributeImplCore_2932_, v_decl_2933_, v___y_2934_, v___y_2935_);
v_res_2937_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2937_, 0, _res.v0);
}
lean_dec(v___y_2935_);
lean_dec_ref(v___y_2934_);
lean_dec(v_decl_2933_);
return v_res_2937_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeForExt___redArg(lean_object* v_impl_2938_, lean_object* v_ext_2939_){
_start:
{
lean_object* v_toAttributeImplCore_2941_; lean_object* v_getParam_2942_; lean_object* v_afterSet_2943_; uint8_t v_preserveOrder_2944_; lean_object* v___f_2945_; lean_object* v___f_2946_; lean_object* v___f_2947_; lean_object* v_attrImpl_2948_; lean_object* v___y_2949_; uint8_t v___y_2950_; 
v_toAttributeImplCore_2941_ = lean_ctor_get(v_impl_2938_, 0);
lean_inc_ref_n(v_toAttributeImplCore_2941_, 3);
v_getParam_2942_ = lean_ctor_get(v_impl_2938_, 1);
lean_inc_ref(v_getParam_2942_);
v_afterSet_2943_ = lean_ctor_get(v_impl_2938_, 2);
lean_inc_ref(v_afterSet_2943_);
v_preserveOrder_2944_ = lean_ctor_get_uint8(v_impl_2938_, sizeof(void*)*4);
lean_dec_ref(v_impl_2938_);
v___f_2945_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
lean_inc_ref(v_ext_2939_);
v___f_2946_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_2946_, 0, v_afterSet_2943_);
lean_closure_set(v___f_2946_, 1, v_getParam_2942_);
lean_closure_set(v___f_2946_, 2, v_ext_2939_);
lean_closure_set(v___f_2946_, 3, v_toAttributeImplCore_2941_);
v___f_2947_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed), 5, 1);
lean_closure_set(v___f_2947_, 0, v_toAttributeImplCore_2941_);
v_attrImpl_2948_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_attrImpl_2948_, 0, v_toAttributeImplCore_2941_);
lean_ctor_set(v_attrImpl_2948_, 1, v___f_2946_);
lean_ctor_set(v_attrImpl_2948_, 2, v___f_2947_);
lean_ctor_set(v_attrImpl_2948_, 3, v___f_2945_);
lean_inc_ref(v_attrImpl_2948_);
{
struct lean_results_1 _res = l_Lean_registerBuiltinAttribute(v_attrImpl_2948_);
v___y_2949_ = _res.v0;
v___y_2950_ = _res.v1;
}
if (v___y_2950_ == 0)
{
lean_object* v___x_2951_; uint8_t v_tag_2952_; 
lean_dec(v___y_2949_);
v___x_2951_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2951_, 0, v_attrImpl_2948_);
lean_ctor_set(v___x_2951_, 1, v_ext_2939_);
lean_ctor_set_uint8(v___x_2951_, sizeof(void*)*2, v_preserveOrder_2944_);
v_tag_2952_ = 0;
struct lean_results_1 _res = {v___x_2951_, v_tag_2952_};
return _res;
}
else
{
uint8_t v_tag_2953_; 
lean_dec_ref_known(v_attrImpl_2948_, 4);
lean_dec_ref(v_ext_2939_);
v_tag_2953_ = 1;
struct lean_results_1 _res = {v___y_2949_, v_tag_2953_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___boxed(lean_object* v_impl_2954_, lean_object* v_ext_2955_, lean_object* v_a_2956_){
_start:
{
lean_object* v_res_2957_; 
{
struct lean_results_1 _res = l_Lean_registerParametricAttributeForExt___redArg(v_impl_2954_, v_ext_2955_);
v_res_2957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2957_, 0, _res.v0);
}
return v_res_2957_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttributeForExt(lean_object* v_00_u03b1_2958_, lean_object* v_impl_2959_, lean_object* v_ext_2960_){
_start:
{
return l_Lean_registerParametricAttributeForExt___redArg(v_impl_2959_, v_ext_2960_);
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___boxed(lean_object* v_00_u03b1_2964_, lean_object* v_impl_2965_, lean_object* v_ext_2966_, lean_object* v_a_2967_){
_start:
{
lean_object* v_res_2968_; 
{
struct lean_results_1 _res = l_Lean_registerParametricAttributeForExt(v_00_u03b1_2964_, v_impl_2965_, v_ext_2966_);
v_res_2968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2968_, 0, _res.v0);
}
return v_res_2968_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttribute___redArg(lean_object* v_impl_2969_){
_start:
{
lean_object* v_toAttributeImplCore_2971_; uint8_t v_preserveOrder_2972_; lean_object* v_filterExport_2973_; lean_object* v_ref_2974_; uint8_t v___x_2975_; lean_object* v___y_2976_; uint8_t v___y_2977_; 
v_toAttributeImplCore_2971_ = lean_ctor_get(v_impl_2969_, 0);
v_preserveOrder_2972_ = lean_ctor_get_uint8(v_impl_2969_, sizeof(void*)*4);
v_filterExport_2973_ = lean_ctor_get(v_impl_2969_, 3);
v_ref_2974_ = lean_ctor_get(v_toAttributeImplCore_2971_, 0);
v___x_2975_ = 0;
lean_inc_ref(v_filterExport_2973_);
lean_inc(v_ref_2974_);
{
struct lean_results_1 _res = l_Lean_registerParametricAttributeExt___redArg(v_ref_2974_, v_preserveOrder_2972_, v_filterExport_2973_, v___x_2975_);
v___y_2976_ = _res.v0;
v___y_2977_ = _res.v1;
}
if (v___y_2977_ == 0)
{
return l_Lean_registerParametricAttributeForExt___redArg(v_impl_2969_, v___y_2976_);
}
else
{
uint8_t v_tag_2980_; 
lean_dec_ref(v_impl_2969_);
v_tag_2980_ = 1;
struct lean_results_1 _res = {v___y_2976_, v_tag_2980_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg___boxed(lean_object* v_impl_2981_, lean_object* v_a_2982_){
_start:
{
lean_object* v_res_2983_; 
{
struct lean_results_1 _res = l_Lean_registerParametricAttribute___redArg(v_impl_2981_);
v_res_2983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2983_, 0, _res.v0);
}
return v_res_2983_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerParametricAttribute(lean_object* v_00_u03b1_2984_, lean_object* v_impl_2985_){
_start:
{
return l_Lean_registerParametricAttribute___redArg(v_impl_2985_);
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___boxed(lean_object* v_00_u03b1_2989_, lean_object* v_impl_2990_, lean_object* v_a_2991_){
_start:
{
lean_object* v_res_2992_; 
{
struct lean_results_1 _res = l_Lean_registerParametricAttribute(v_00_u03b1_2989_, v_impl_2990_);
v_res_2992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2992_, 0, _res.v0);
}
return v_res_2992_;
}
}
static lean_object* _init_l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1(void){
_start:
{
lean_object* v___x_2996_; lean_object* v___x_2997_; 
v___x_2996_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0));
v___x_2997_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2996_);
return v___x_2997_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(lean_object* v_inst_2999_, lean_object* v_ext_3000_, uint8_t v_preserveOrder_3001_, lean_object* v_env_3002_, lean_object* v_decl_3003_, lean_object* v_modIdx_x3f_3004_){
_start:
{
lean_object* v___y_3006_; lean_object* v___x_3017_; 
v___x_3017_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0));
if (!lean_is_scalar(v_modIdx_x3f_3004_))
{
if (v_preserveOrder_3001_ == 0)
{
lean_object* v_val_3027_; uint8_t v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; uint8_t v___x_3032_; 
v_val_3027_ = lean_ctor_get(v_modIdx_x3f_3004_, 0);
v___x_3028_ = 0;
v___x_3029_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3017_, v_ext_3000_, v_env_3002_, v_val_3027_, v___x_3028_);
v___x_3030_ = lean_unsigned_to_nat(0u);
v___x_3031_ = lean_array_get_size(v___x_3029_);
v___x_3032_ = lean_nat_dec_lt(v___x_3030_, v___x_3031_);
if (v___x_3032_ == 0)
{
lean_object* v___x_3033_; 
lean_dec_ref(v___x_3029_);
lean_dec(v_decl_3003_);
lean_dec(v_inst_2999_);
v___x_3033_ = lean_box(0);
return v___x_3033_;
}
else
{
lean_object* v___x_3034_; lean_object* v___x_3035_; uint8_t v___x_3036_; 
v___x_3034_ = lean_unsigned_to_nat(1u);
v___x_3035_ = lean_nat_sub(v___x_3031_, v___x_3034_);
v___x_3036_ = lean_nat_dec_le(v___x_3030_, v___x_3035_);
if (v___x_3036_ == 0)
{
lean_object* v___x_3037_; 
lean_dec(v___x_3035_);
lean_dec_ref(v___x_3029_);
lean_dec(v_decl_3003_);
lean_dec(v_inst_2999_);
v___x_3037_ = lean_box(0);
return v___x_3037_;
}
else
{
lean_object* v___f_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; 
v___f_3038_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__1));
v___x_3039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3039_, 0, v_decl_3003_);
lean_ctor_set(v___x_3039_, 1, v_inst_2999_);
v___x_3040_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2));
v___x_3041_ = l_Array_binSearchAux___redArg(v___f_3038_, v___x_3040_, v___x_3029_, v___x_3039_, v___x_3030_, v___x_3035_);
lean_dec_ref(v___x_3029_);
v___y_3006_ = v___x_3041_;
goto v___jp_3005_;
}
}
}
else
{
lean_object* v_val_3042_; uint8_t v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; 
lean_dec(v_inst_2999_);
v_val_3042_ = lean_ctor_get(v_modIdx_x3f_3004_, 0);
v___x_3043_ = 0;
v___x_3044_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3017_, v_ext_3000_, v_env_3002_, v_val_3042_, v___x_3043_);
v___x_3045_ = l_Lean_findByName_x3f___redArg(v___x_3044_, v_decl_3003_);
lean_dec(v_decl_3003_);
lean_dec_ref(v___x_3044_);
v___y_3006_ = v___x_3045_;
goto v___jp_3005_;
}
}
else
{
lean_object* v_toEnvExtension_3018_; lean_object* v_asyncMode_3019_; lean_object* v___x_3020_; uint8_t v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v_state_3024_; lean_object* v_snd_3025_; lean_object* v___x_3026_; 
lean_dec(v_inst_2999_);
v_toEnvExtension_3018_ = lean_ctor_get(v_ext_3000_, 0);
v_asyncMode_3019_ = lean_ctor_get(v_toEnvExtension_3018_, 2);
v___x_3020_ = lean_box(0);
v___x_3021_ = 0;
v___x_3022_ = lean_obj_once(&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1, &l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1_once, _init_l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1);
v___x_3023_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3022_, v_toEnvExtension_3018_, v_env_3002_, v_asyncMode_3019_, v___x_3020_, v___x_3021_);
v_state_3024_ = lean_ctor_get(v___x_3023_, 1);
lean_inc(v_state_3024_);
lean_dec(v___x_3023_);
v_snd_3025_ = lean_ctor_get(v_state_3024_, 1);
lean_inc(v_snd_3025_);
lean_dec(v_state_3024_);
v___x_3026_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_3025_, v_decl_3003_);
lean_dec(v_decl_3003_);
lean_dec(v_snd_3025_);
return v___x_3026_;
}
v___jp_3005_:
{
if (!lean_is_scalar(v___y_3006_))
{
lean_object* v_val_3008_; lean_object* v___x_3010_; uint8_t v_isShared_3011_; uint8_t v_isSharedCheck_3016_; 
v_val_3008_ = lean_ctor_get(v___y_3006_, 0);
v_isSharedCheck_3016_ = !lean_is_exclusive(v___y_3006_);
if (v_isSharedCheck_3016_ == 0)
{
v___x_3010_ = v___y_3006_;
v_isShared_3011_ = v_isSharedCheck_3016_;
goto v_resetjp_3009_;
}
else
{
lean_inc(v_val_3008_);
lean_dec(v___y_3006_);
v___x_3010_ = lean_box(0);
v_isShared_3011_ = v_isSharedCheck_3016_;
goto v_resetjp_3009_;
}
v_resetjp_3009_:
{
lean_object* v_snd_3012_; lean_object* v___x_3014_; 
v_snd_3012_ = lean_ctor_get(v_val_3008_, 1);
lean_inc(v_snd_3012_);
lean_dec(v_val_3008_);
if (v_isShared_3011_ == 0)
{
lean_ctor_set(v___x_3010_, 0, v_snd_3012_);
v___x_3014_ = v___x_3010_;
goto v_reusejp_3013_;
}
else
{
lean_object* v_reuseFailAlloc_3015_; 
v_reuseFailAlloc_3015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3015_, 0, v_snd_3012_);
v___x_3014_ = v_reuseFailAlloc_3015_;
goto v_reusejp_3013_;
}
v_reusejp_3013_:
{
return v___x_3014_;
}
}
}
else
{
lean_object* v___x_3007_; 
v___x_3007_ = lean_box(0);
return v___x_3007_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___boxed(lean_object* v_inst_3046_, lean_object* v_ext_3047_, lean_object* v_preserveOrder_3048_, lean_object* v_env_3049_, lean_object* v_decl_3050_, lean_object* v_modIdx_x3f_3051_){
_start:
{
uint8_t v_preserveOrder_boxed_3052_; lean_object* v_res_3053_; 
v_preserveOrder_boxed_3052_ = lean_unbox(v_preserveOrder_3048_);
v_res_3053_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3046_, v_ext_3047_, v_preserveOrder_boxed_3052_, v_env_3049_, v_decl_3050_, v_modIdx_x3f_3051_);
lean_dec(v_modIdx_x3f_3051_);
lean_dec_ref(v_env_3049_);
lean_dec_ref(v_ext_3047_);
return v_res_3053_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f(lean_object* v_00_u03b1_3054_, lean_object* v_inst_3055_, lean_object* v_ext_3056_, uint8_t v_preserveOrder_3057_, lean_object* v_env_3058_, lean_object* v_decl_3059_, lean_object* v_modIdx_x3f_3060_){
_start:
{
lean_object* v___x_3061_; 
v___x_3061_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3055_, v_ext_3056_, v_preserveOrder_3057_, v_env_3058_, v_decl_3059_, v_modIdx_x3f_3060_);
return v___x_3061_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___boxed(lean_object* v_00_u03b1_3062_, lean_object* v_inst_3063_, lean_object* v_ext_3064_, lean_object* v_preserveOrder_3065_, lean_object* v_env_3066_, lean_object* v_decl_3067_, lean_object* v_modIdx_x3f_3068_){
_start:
{
uint8_t v_preserveOrder_boxed_3069_; lean_object* v_res_3070_; 
v_preserveOrder_boxed_3069_ = lean_unbox(v_preserveOrder_3065_);
v_res_3070_ = l_Lean_ParametricAttribute_getParamFromExt_x3f(v_00_u03b1_3062_, v_inst_3063_, v_ext_3064_, v_preserveOrder_boxed_3069_, v_env_3066_, v_decl_3067_, v_modIdx_x3f_3068_);
lean_dec(v_modIdx_x3f_3068_);
lean_dec_ref(v_env_3066_);
lean_dec_ref(v_ext_3064_);
return v_res_3070_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object* v_inst_3071_, lean_object* v_attr_3072_, lean_object* v_env_3073_, lean_object* v_decl_3074_, lean_object* v_modIdx_x3f_3075_){
_start:
{
lean_object* v_ext_3076_; uint8_t v_preserveOrder_3077_; lean_object* v___x_3078_; 
v_ext_3076_ = lean_ctor_get(v_attr_3072_, 1);
v_preserveOrder_3077_ = lean_ctor_get_uint8(v_attr_3072_, sizeof(void*)*2);
v___x_3078_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3071_, v_ext_3076_, v_preserveOrder_3077_, v_env_3073_, v_decl_3074_, v_modIdx_x3f_3075_);
return v___x_3078_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg___boxed(lean_object* v_inst_3079_, lean_object* v_attr_3080_, lean_object* v_env_3081_, lean_object* v_decl_3082_, lean_object* v_modIdx_x3f_3083_){
_start:
{
lean_object* v_res_3084_; 
v_res_3084_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v_inst_3079_, v_attr_3080_, v_env_3081_, v_decl_3082_, v_modIdx_x3f_3083_);
lean_dec(v_modIdx_x3f_3083_);
lean_dec_ref(v_env_3081_);
lean_dec_ref(v_attr_3080_);
return v_res_3084_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f(lean_object* v_00_u03b1_3085_, lean_object* v_inst_3086_, lean_object* v_attr_3087_, lean_object* v_env_3088_, lean_object* v_decl_3089_, lean_object* v_modIdx_x3f_3090_){
_start:
{
lean_object* v___x_3091_; 
v___x_3091_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v_inst_3086_, v_attr_3087_, v_env_3088_, v_decl_3089_, v_modIdx_x3f_3090_);
return v___x_3091_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___boxed(lean_object* v_00_u03b1_3092_, lean_object* v_inst_3093_, lean_object* v_attr_3094_, lean_object* v_env_3095_, lean_object* v_decl_3096_, lean_object* v_modIdx_x3f_3097_){
_start:
{
lean_object* v_res_3098_; 
v_res_3098_ = l_Lean_ParametricAttribute_getParam_x3f(v_00_u03b1_3092_, v_inst_3093_, v_attr_3094_, v_env_3095_, v_decl_3096_, v_modIdx_x3f_3097_);
lean_dec(v_modIdx_x3f_3097_);
lean_dec_ref(v_env_3095_);
lean_dec_ref(v_attr_3094_);
return v_res_3098_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParametricAttribute_setParamFromExt___redArg(lean_object* v_ext_3103_, lean_object* v_attr_3104_, lean_object* v_env_3105_, lean_object* v_decl_3106_, lean_object* v_param_3107_){
_start:
{
lean_object* v___x_3108_; 
v___x_3108_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3105_, v_decl_3106_);
if (!lean_is_scalar(v___x_3108_))
{
lean_object* v_toAttributeImplCore_3148_; lean_object* v_name_3149_; uint8_t v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; uint8_t v_tag_3160_; 
lean_dec_ref_known(v___x_3108_, 1);
lean_dec(v_param_3107_);
lean_dec_ref(v_env_3105_);
lean_dec_ref(v_ext_3103_);
v_toAttributeImplCore_3148_ = lean_ctor_get(v_attr_3104_, 0);
lean_inc_ref(v_toAttributeImplCore_3148_);
lean_dec_ref(v_attr_3104_);
v_name_3149_ = lean_ctor_get(v_toAttributeImplCore_3148_, 1);
lean_inc(v_name_3149_);
lean_dec_ref(v_toAttributeImplCore_3148_);
v___x_3150_ = 1;
v___x_3151_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0));
v___x_3152_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3149_, v___x_3150_);
v___x_3153_ = lean_string_append(v___x_3151_, v___x_3152_);
lean_dec_ref(v___x_3152_);
v___x_3154_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1));
v___x_3155_ = lean_string_append(v___x_3153_, v___x_3154_);
v___x_3156_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3106_, v___x_3150_);
v___x_3157_ = lean_string_append(v___x_3155_, v___x_3156_);
lean_dec_ref(v___x_3156_);
v___x_3158_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__3));
v___x_3159_ = lean_string_append(v___x_3157_, v___x_3158_);
v_tag_3160_ = 0;
struct lean_results_1 _res = {v___x_3159_, v_tag_3160_};
return _res;
}
else
{
lean_object* v_toEnvExtension_3109_; lean_object* v_addEntryFn_3110_; lean_object* v_asyncMode_3111_; uint8_t v_logWrites_3112_; uint8_t v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v_state_3117_; lean_object* v_snd_3118_; lean_object* v___x_3120_; uint8_t v_isShared_3121_; uint8_t v_isSharedCheck_3146_; 
v_toEnvExtension_3109_ = lean_ctor_get(v_ext_3103_, 0);
lean_inc_ref(v_toEnvExtension_3109_);
v_addEntryFn_3110_ = lean_ctor_get(v_ext_3103_, 3);
lean_inc(v_addEntryFn_3110_);
lean_dec_ref(v_ext_3103_);
v_asyncMode_3111_ = lean_ctor_get(v_toEnvExtension_3109_, 2);
lean_inc(v_asyncMode_3111_);
v_logWrites_3112_ = lean_ctor_get_uint8(v_toEnvExtension_3109_, sizeof(void*)*6);
v___x_3113_ = 0;
v___x_3114_ = lean_box(0);
v___x_3115_ = lean_obj_once(&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1, &l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1_once, _init_l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1);
v___x_3116_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3115_, v_toEnvExtension_3109_, v_env_3105_, v_asyncMode_3111_, v___x_3114_, v___x_3113_);
v_state_3117_ = lean_ctor_get(v___x_3116_, 1);
lean_inc(v_state_3117_);
lean_dec(v___x_3116_);
v_snd_3118_ = lean_ctor_get(v_state_3117_, 1);
v_isSharedCheck_3146_ = !lean_is_exclusive(v_state_3117_);
if (v_isSharedCheck_3146_ == 0)
{
lean_object* v_unused_3147_; 
v_unused_3147_ = lean_ctor_get(v_state_3117_, 0);
lean_dec(v_unused_3147_);
v___x_3120_ = v_state_3117_;
v_isShared_3121_ = v_isSharedCheck_3146_;
goto v_resetjp_3119_;
}
else
{
lean_inc(v_snd_3118_);
lean_dec(v_state_3117_);
v___x_3120_ = lean_box(0);
v_isShared_3121_ = v_isSharedCheck_3146_;
goto v_resetjp_3119_;
}
v_resetjp_3119_:
{
lean_object* v___x_3122_; 
v___x_3122_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_3118_, v_decl_3106_);
lean_dec(v_snd_3118_);
if (!lean_is_scalar(v___x_3122_))
{
lean_object* v_toAttributeImplCore_3133_; lean_object* v_name_3134_; uint8_t v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; uint8_t v_tag_3145_; 
lean_dec_ref_known(v___x_3122_, 1);
lean_del_object(v___x_3120_);
lean_dec(v_asyncMode_3111_);
lean_dec(v_addEntryFn_3110_);
lean_dec_ref(v_toEnvExtension_3109_);
lean_dec(v_param_3107_);
lean_dec_ref(v_env_3105_);
v_toAttributeImplCore_3133_ = lean_ctor_get(v_attr_3104_, 0);
lean_inc_ref(v_toAttributeImplCore_3133_);
lean_dec_ref(v_attr_3104_);
v_name_3134_ = lean_ctor_get(v_toAttributeImplCore_3133_, 1);
lean_inc(v_name_3134_);
lean_dec_ref(v_toAttributeImplCore_3133_);
v___x_3135_ = 1;
v___x_3136_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0));
v___x_3137_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3134_, v___x_3135_);
v___x_3138_ = lean_string_append(v___x_3136_, v___x_3137_);
lean_dec_ref(v___x_3137_);
v___x_3139_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1));
v___x_3140_ = lean_string_append(v___x_3138_, v___x_3139_);
v___x_3141_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3106_, v___x_3135_);
v___x_3142_ = lean_string_append(v___x_3140_, v___x_3141_);
lean_dec_ref(v___x_3141_);
v___x_3143_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__2));
v___x_3144_ = lean_string_append(v___x_3142_, v___x_3143_);
v_tag_3145_ = 0;
struct lean_results_1 _res = {v___x_3144_, v_tag_3145_};
return _res;
}
else
{
lean_object* v___x_3124_; 
lean_dec_ref(v_attr_3104_);
if (v_isShared_3121_ == 0)
{
lean_ctor_set(v___x_3120_, 1, v_param_3107_);
lean_ctor_set(v___x_3120_, 0, v_decl_3106_);
v___x_3124_ = v___x_3120_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3132_; 
v_reuseFailAlloc_3132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3132_, 0, v_decl_3106_);
lean_ctor_set(v_reuseFailAlloc_3132_, 1, v_param_3107_);
v___x_3124_ = v_reuseFailAlloc_3132_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
lean_object* v___f_3125_; uint8_t v___x_3126_; 
v___f_3125_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3125_, 0, v_addEntryFn_3110_);
lean_closure_set(v___f_3125_, 1, v___x_3124_);
v___x_3126_ = 1;
if (v_logWrites_3112_ == 0)
{
lean_object* v___x_3127_; uint8_t v_tag_3128_; 
v___x_3127_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3109_, v_env_3105_, v___f_3125_, v_asyncMode_3111_, v___x_3114_, v___x_3126_);
lean_dec(v_asyncMode_3111_);
v_tag_3128_ = 1;
struct lean_results_1 _res = {v___x_3127_, v_tag_3128_};
return _res;
}
else
{
lean_object* v___x_3129_; lean_object* v___x_3130_; uint8_t v_tag_3131_; 
lean_inc_ref(v_toEnvExtension_3109_);
v___x_3129_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3109_, v_env_3105_);
lean_dec_ref(v_env_3105_);
v___x_3130_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3109_, v___x_3129_, v___f_3125_, v_asyncMode_3111_, v___x_3114_, v___x_3126_);
lean_dec(v_asyncMode_3111_);
v_tag_3131_ = 1;
struct lean_results_1 _res = {v___x_3130_, v_tag_3131_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt___redArg___boxed(lean_object* v_ext_3161_, lean_object* v_attr_3162_, lean_object* v_env_3163_, lean_object* v_decl_3164_, lean_object* v_param_3165_){
_start:
{
lean_object* v_res_3166_; 
{
struct lean_results_1 _res = l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3161_, v_attr_3162_, v_env_3163_, v_decl_3164_, v_param_3165_);
v_res_3166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3166_, 0, _res.v0);
}
return v_res_3166_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParametricAttribute_setParamFromExt(lean_object* v_00_u03b1_3167_, lean_object* v_ext_3168_, lean_object* v_attr_3169_, lean_object* v_env_3170_, lean_object* v_decl_3171_, lean_object* v_param_3172_){
_start:
{
return l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3168_, v_attr_3169_, v_env_3170_, v_decl_3171_, v_param_3172_);
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt___boxed(lean_object* v_00_u03b1_3175_, lean_object* v_ext_3176_, lean_object* v_attr_3177_, lean_object* v_env_3178_, lean_object* v_decl_3179_, lean_object* v_param_3180_){
_start:
{
lean_object* v_res_3181_; 
{
struct lean_results_1 _res = l_Lean_ParametricAttribute_setParamFromExt(v_00_u03b1_3175_, v_ext_3176_, v_attr_3177_, v_env_3178_, v_decl_3179_, v_param_3180_);
v_res_3181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3181_, 0, _res.v0);
}
return v_res_3181_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParametricAttribute_setParam___redArg(lean_object* v_attr_3182_, lean_object* v_env_3183_, lean_object* v_decl_3184_, lean_object* v_param_3185_){
_start:
{
lean_object* v_attr_3186_; lean_object* v_ext_3187_; 
v_attr_3186_ = lean_ctor_get(v_attr_3182_, 0);
lean_inc_ref(v_attr_3186_);
v_ext_3187_ = lean_ctor_get(v_attr_3182_, 1);
lean_inc_ref(v_ext_3187_);
lean_dec_ref(v_attr_3182_);
return l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3187_, v_attr_3186_, v_env_3183_, v_decl_3184_, v_param_3185_);
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam___redArg___boxed(lean_object* v_attr_3190_, lean_object* v_env_3191_, lean_object* v_decl_3192_, lean_object* v_param_3193_){
_start:
{
lean_object* v_res_3194_; 
{
struct lean_results_1 _res = l_Lean_ParametricAttribute_setParam___redArg(v_attr_3190_, v_env_3191_, v_decl_3192_, v_param_3193_);
v_res_3194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3194_, 0, _res.v0);
}
return v_res_3194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ParametricAttribute_setParam(lean_object* v_00_u03b1_3195_, lean_object* v_attr_3196_, lean_object* v_env_3197_, lean_object* v_decl_3198_, lean_object* v_param_3199_){
_start:
{
return l_Lean_ParametricAttribute_setParam___redArg(v_attr_3196_, v_env_3197_, v_decl_3198_, v_param_3199_);
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam___boxed(lean_object* v_00_u03b1_3202_, lean_object* v_attr_3203_, lean_object* v_env_3204_, lean_object* v_decl_3205_, lean_object* v_param_3206_){
_start:
{
lean_object* v_res_3207_; 
{
struct lean_results_1 _res = l_Lean_ParametricAttribute_setParam(v_00_u03b1_3202_, v_attr_3203_, v_env_3204_, v_decl_3205_, v_param_3206_);
v_res_3207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3207_, 0, _res.v0);
}
return v_res_3207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(lean_object* v_x_3208_, lean_object* v___y_3209_){
_start:
{
lean_object* v___x_3211_; uint8_t v_tag_3212_; 
v___x_3211_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v_tag_3212_ = 1;
struct lean_results_1 _res = {v___x_3211_, v_tag_3212_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0___boxed(lean_object* v_x_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_){
_start:
{
lean_object* v_res_3216_; 
{
struct lean_results_1 _res = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(v_x_3213_, v___y_3214_);
v_res_3216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3216_, 0, _res.v0);
}
lean_dec_ref(v___y_3214_);
lean_dec_ref(v_x_3213_);
return v_res_3216_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(lean_object* v_s_3217_, lean_object* v_x_3218_){
_start:
{
lean_inc(v_s_3217_);
return v_s_3217_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1___boxed(lean_object* v_s_3219_, lean_object* v_x_3220_){
_start:
{
lean_object* v_res_3221_; 
v_res_3221_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(v_s_3219_, v_x_3220_);
lean_dec_ref(v_x_3220_);
lean_dec(v_s_3219_);
return v_res_3221_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(lean_object* v_x_3222_, lean_object* v_x_3223_){
_start:
{
lean_object* v___x_3224_; 
v___x_3224_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1));
return v___x_3224_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2___boxed(lean_object* v_x_3225_, lean_object* v_x_3226_){
_start:
{
lean_object* v_res_3227_; 
v_res_3227_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(v_x_3225_, v_x_3226_);
lean_dec(v_x_3226_);
lean_dec_ref(v_x_3225_);
return v_res_3227_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3(void){
_start:
{
lean_object* v___f_3231_; lean_object* v___f_3232_; lean_object* v___f_3233_; lean_object* v___f_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; 
v___f_3231_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__3));
v___f_3232_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__2));
v___f_3233_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__1));
v___f_3234_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__0));
v___x_3235_ = lean_box(0);
v___x_3236_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_3237_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3237_, 0, v___x_3236_);
lean_ctor_set(v___x_3237_, 1, v___x_3235_);
lean_ctor_set(v___x_3237_, 2, v___f_3234_);
lean_ctor_set(v___x_3237_, 3, v___f_3233_);
lean_ctor_set(v___x_3237_, 4, v___f_3232_);
lean_ctor_set(v___x_3237_, 5, v___f_3231_);
return v___x_3237_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; 
v___x_3238_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3, &l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3_once, _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3);
v___x_3239_ = lean_box(0);
v___x_3240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3240_, 0, v___x_3239_);
lean_ctor_set(v___x_3240_, 1, v___x_3238_);
return v___x_3240_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg(){
_start:
{
lean_object* v___x_3242_; 
v___x_3242_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4, &l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4_once, _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4);
return v___x_3242_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___boxed(lean_object* v___dummy_3243_){
_start:
{
lean_object* v_res_3244_; 
v_res_3244_ = l_Lean_instInhabitedEnumAttributes_default___redArg();
return v_res_3244_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___closed__0(void){
_start:
{
lean_object* v___x_3245_; 
v___x_3245_ = l_Lean_instInhabitedEnumAttributes_default___redArg();
return v___x_3245_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default(lean_object* v_00_u03b1_3246_){
_start:
{
lean_object* v___x_3247_; 
v___x_3247_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3247_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg(){
_start:
{
lean_object* v___x_3249_; 
v___x_3249_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3249_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg___boxed(lean_object* v___dummy_3250_){
_start:
{
lean_object* v_res_3251_; 
v_res_3251_ = l_Lean_instInhabitedEnumAttributes___redArg();
return v_res_3251_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes(lean_object* v_a_3252_){
_start:
{
lean_object* v___x_3253_; 
v___x_3253_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3253_;
}
}
static lean_object* _init_l_Lean_registerEnumAttributes___auto__1(void){
_start:
{
lean_object* v___x_3254_; 
v___x_3254_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_3254_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0(lean_object* v_x_3255_){
_start:
{
lean_object* v___x_3256_; 
v___x_3256_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
return v___x_3256_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0___boxed(lean_object* v_x_3257_){
_start:
{
lean_object* v_res_3258_; 
v_res_3258_ = l_Lean_registerEnumAttributes___redArg___lam__0(v_x_3257_);
lean_dec(v_x_3257_);
return v_res_3258_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(lean_object* v_newState_3259_, lean_object* v_x_3260_, lean_object* v_x_3261_){
_start:
{
if (!lean_is_scalar(v_x_3261_))
{
lean_object* v_head_3262_; lean_object* v_tail_3263_; lean_object* v___x_3264_; 
v_head_3262_ = lean_ctor_get(v_x_3261_, 0);
lean_inc(v_head_3262_);
v_tail_3263_ = lean_ctor_get(v_x_3261_, 1);
lean_inc(v_tail_3263_);
lean_dec_ref_known(v_x_3261_, 2);
v___x_3264_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_newState_3259_, v_head_3262_);
if (lean_obj_tag(v___x_3264_) == 1)
{
lean_object* v_val_3265_; lean_object* v___x_3266_; 
v_val_3265_ = lean_ctor_get(v___x_3264_, 0);
lean_inc(v_val_3265_);
lean_dec_ref_known(v___x_3264_, 1);
v___x_3266_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_head_3262_, v_val_3265_, v_x_3260_);
v_x_3260_ = v___x_3266_;
v_x_3261_ = v_tail_3263_;
goto _start;
}
else
{
lean_dec(v___x_3264_);
lean_dec(v_head_3262_);
v_x_3261_ = v_tail_3263_;
goto _start;
}
}
else
{
return v_x_3260_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg___boxed(lean_object* v_newState_3269_, lean_object* v_x_3270_, lean_object* v_x_3271_){
_start:
{
lean_object* v_res_3272_; 
v_res_3272_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3269_, v_x_3270_, v_x_3271_);
lean_dec(v_newState_3269_);
return v_res_3272_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1(lean_object* v_x_3273_, lean_object* v_newState_3274_, lean_object* v_consts_3275_, lean_object* v_st_3276_){
_start:
{
lean_object* v___x_3277_; 
v___x_3277_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3274_, v_st_3276_, v_consts_3275_);
return v___x_3277_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1___boxed(lean_object* v_x_3278_, lean_object* v_newState_3279_, lean_object* v_consts_3280_, lean_object* v_st_3281_){
_start:
{
lean_object* v_res_3282_; 
v_res_3282_ = l_Lean_registerEnumAttributes___redArg___lam__1(v_x_3278_, v_newState_3279_, v_consts_3280_, v_st_3281_);
lean_dec(v_newState_3279_);
lean_dec(v_x_3278_);
return v_res_3282_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2(lean_object* v_s_3292_){
_start:
{
lean_object* v___x_3293_; lean_object* v___y_3295_; 
v___x_3293_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___lam__2___closed__3));
if (!lean_is_scalar(v_s_3292_))
{
lean_object* v_size_3299_; 
v_size_3299_ = lean_ctor_get(v_s_3292_, 0);
v___y_3295_ = v_size_3299_;
goto v___jp_3294_;
}
else
{
lean_object* v___x_3300_; 
v___x_3300_ = lean_unsigned_to_nat(0u);
v___y_3295_ = v___x_3300_;
goto v___jp_3294_;
}
v___jp_3294_:
{
lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; 
v___x_3296_ = l_Nat_reprFast(v___y_3295_);
v___x_3297_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3297_, 0, v___x_3296_);
v___x_3298_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3298_, 0, v___x_3293_);
lean_ctor_set(v___x_3298_, 1, v___x_3297_);
return v___x_3298_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2___boxed(lean_object* v_s_3301_){
_start:
{
lean_object* v_res_3302_; 
v_res_3302_ = l_Lean_registerEnumAttributes___redArg___lam__2(v_s_3301_);
lean_dec(v_s_3301_);
return v_res_3302_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(lean_object* v_env_3303_, lean_object* v_as_3304_, size_t v_i_3305_, size_t v_stop_3306_, lean_object* v_b_3307_){
_start:
{
lean_object* v___y_3309_; uint8_t v___x_3313_; 
v___x_3313_ = lean_usize_dec_eq(v_i_3305_, v_stop_3306_);
if (v___x_3313_ == 0)
{
lean_object* v___x_3314_; lean_object* v_fst_3315_; uint8_t v___x_3316_; lean_object* v___x_3317_; uint8_t v___x_3318_; 
v___x_3314_ = lean_array_uget_borrowed(v_as_3304_, v_i_3305_);
v_fst_3315_ = lean_ctor_get(v___x_3314_, 0);
v___x_3316_ = 1;
lean_inc_ref(v_env_3303_);
v___x_3317_ = l_Lean_Environment_setExporting(v_env_3303_, v___x_3316_);
v___x_3318_ = l_Lean_Environment_contains(v___x_3317_, v_fst_3315_, v___x_3316_);
lean_dec_ref(v___x_3317_);
if (v___x_3318_ == 0)
{
v___y_3309_ = v_b_3307_;
goto v___jp_3308_;
}
else
{
lean_object* v___x_3319_; 
lean_inc(v___x_3314_);
v___x_3319_ = lean_array_push(v_b_3307_, v___x_3314_);
v___y_3309_ = v___x_3319_;
goto v___jp_3308_;
}
}
else
{
lean_dec_ref(v_env_3303_);
return v_b_3307_;
}
v___jp_3308_:
{
size_t v___x_3310_; size_t v___x_3311_; 
v___x_3310_ = ((size_t)1ULL);
v___x_3311_ = lean_usize_add(v_i_3305_, v___x_3310_);
v_i_3305_ = v___x_3311_;
v_b_3307_ = v___y_3309_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg___boxed(lean_object* v_env_3320_, lean_object* v_as_3321_, lean_object* v_i_3322_, lean_object* v_stop_3323_, lean_object* v_b_3324_){
_start:
{
size_t v_i_boxed_3325_; size_t v_stop_boxed_3326_; lean_object* v_res_3327_; 
v_i_boxed_3325_ = lean_unbox_usize(v_i_3322_);
lean_dec(v_i_3322_);
v_stop_boxed_3326_ = lean_unbox_usize(v_stop_3323_);
lean_dec(v_stop_3323_);
v_res_3327_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3320_, v_as_3321_, v_i_boxed_3325_, v_stop_boxed_3326_, v_b_3324_);
lean_dec_ref(v_as_3321_);
return v_res_3327_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__4(lean_object* v___f_3328_, lean_object* v_env_3329_, lean_object* v_m_3330_){
_start:
{
lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___y_3334_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___y_3345_; lean_object* v___y_3346_; uint8_t v___x_3354_; 
v___x_3331_ = lean_unsigned_to_nat(0u);
v___x_3332_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_3342_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v___x_3332_, v_m_3330_);
v___x_3343_ = lean_array_get_size(v___x_3342_);
v___x_3354_ = lean_nat_dec_eq(v___x_3343_, v___x_3331_);
if (v___x_3354_ == 0)
{
lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___y_3358_; uint8_t v___x_3360_; 
v___x_3355_ = lean_unsigned_to_nat(1u);
v___x_3356_ = lean_nat_sub(v___x_3343_, v___x_3355_);
v___x_3360_ = lean_nat_dec_le(v___x_3331_, v___x_3356_);
if (v___x_3360_ == 0)
{
lean_inc(v___x_3356_);
v___y_3358_ = v___x_3356_;
goto v___jp_3357_;
}
else
{
v___y_3358_ = v___x_3331_;
goto v___jp_3357_;
}
v___jp_3357_:
{
uint8_t v___x_3359_; 
v___x_3359_ = lean_nat_dec_le(v___y_3358_, v___x_3356_);
if (v___x_3359_ == 0)
{
lean_dec(v___x_3356_);
lean_inc(v___y_3358_);
v___y_3345_ = v___y_3358_;
v___y_3346_ = v___y_3358_;
goto v___jp_3344_;
}
else
{
v___y_3345_ = v___y_3358_;
v___y_3346_ = v___x_3356_;
goto v___jp_3344_;
}
}
}
else
{
lean_dec_ref(v___f_3328_);
v___y_3334_ = v___x_3342_;
goto v___jp_3333_;
}
v___jp_3333_:
{
lean_object* v___x_3335_; uint8_t v___x_3336_; 
v___x_3335_ = lean_array_get_size(v___y_3334_);
v___x_3336_ = lean_nat_dec_lt(v___x_3331_, v___x_3335_);
if (v___x_3336_ == 0)
{
lean_object* v___x_3337_; 
lean_dec_ref(v_env_3329_);
v___x_3337_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3337_, 0, v___x_3332_);
lean_ctor_set(v___x_3337_, 1, v___x_3332_);
lean_ctor_set(v___x_3337_, 2, v___y_3334_);
return v___x_3337_;
}
else
{
size_t v___x_3338_; size_t v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; 
v___x_3338_ = ((size_t)0ULL);
v___x_3339_ = lean_usize_of_nat(v___x_3335_);
v___x_3340_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3329_, v___y_3334_, v___x_3338_, v___x_3339_, v___x_3332_);
lean_inc_ref(v___x_3340_);
v___x_3341_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3341_, 0, v___x_3340_);
lean_ctor_set(v___x_3341_, 1, v___x_3340_);
lean_ctor_set(v___x_3341_, 2, v___y_3334_);
return v___x_3341_;
}
}
v___jp_3344_:
{
size_t v___x_3347_; lean_object* v___x_3348_; uint8_t v___x_3349_; 
v___x_3347_ = lean_usize_of_nat(v___x_3343_);
v___x_3348_ = lean_usize_to_nat(v___x_3347_);
v___x_3349_ = lean_nat_dec_eq(v___x_3348_, v___x_3343_);
lean_dec(v___x_3348_);
if (v___x_3349_ == 0)
{
lean_object* v___x_3350_; 
v___x_3350_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3328_, v___x_3343_, v___x_3342_, v___y_3345_, v___y_3346_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3346_);
v___y_3334_ = v___x_3350_;
goto v___jp_3333_;
}
else
{
size_t v_lo_3351_; size_t v_hi_3352_; lean_object* v___x_3353_; 
lean_dec_ref(v___f_3328_);
v_lo_3351_ = lean_usize_of_nat(v___y_3345_);
lean_dec(v___y_3345_);
v_hi_3352_ = lean_usize_of_nat(v___y_3346_);
lean_dec(v___y_3346_);
v___x_3353_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v___x_3342_, v_lo_3351_, v_hi_3352_, v_lo_3351_, v_lo_3351_);
v___y_3334_ = v___x_3353_;
goto v___jp_3333_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__4___boxed(lean_object* v___f_3361_, lean_object* v_env_3362_, lean_object* v_m_3363_){
_start:
{
lean_object* v_res_3364_; 
v_res_3364_ = l_Lean_registerEnumAttributes___redArg___lam__4(v___f_3361_, v_env_3362_, v_m_3363_);
lean_dec(v_m_3363_);
return v_res_3364_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3(lean_object* v_s_3365_, lean_object* v_p_3366_){
_start:
{
lean_object* v_fst_3367_; lean_object* v_snd_3368_; lean_object* v___x_3369_; 
v_fst_3367_ = lean_ctor_get(v_p_3366_, 0);
lean_inc(v_fst_3367_);
v_snd_3368_ = lean_ctor_get(v_p_3366_, 1);
lean_inc(v_snd_3368_);
lean_dec_ref(v_p_3366_);
v___x_3369_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_3367_, v_snd_3368_, v_s_3365_);
return v___x_3369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerEnumAttributes___redArg___lam__6(lean_object* v___x_3370_, lean_object* v_x_3371_, lean_object* v_x_3372_){
_start:
{
uint8_t v_tag_3374_; 
v_tag_3374_ = 0;
struct lean_results_1 _res = {v___x_3370_, v_tag_3374_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6___boxed(lean_object* v___x_3375_, lean_object* v_x_3376_, lean_object* v_x_3377_, lean_object* v___y_3378_){
_start:
{
lean_object* v_res_3379_; 
{
struct lean_results_1 _res = l_Lean_registerEnumAttributes___redArg___lam__6(v___x_3375_, v_x_3376_, v_x_3377_);
v_res_3379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3379_, 0, _res.v0);
}
lean_dec_ref(v_x_3377_);
lean_dec_ref(v_x_3376_);
return v_res_3379_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_registerEnumAttributes_spec__3(lean_object* v_as_3380_){
_start:
{
if (!lean_is_scalar(v_as_3380_))
{
lean_object* v_head_3384_; lean_object* v_tail_3385_; lean_object* v___y_3386_; uint8_t v___y_3387_; 
v_head_3384_ = lean_ctor_get(v_as_3380_, 0);
lean_inc(v_head_3384_);
v_tail_3385_ = lean_ctor_get(v_as_3380_, 1);
lean_inc(v_tail_3385_);
lean_dec_ref_known(v_as_3380_, 2);
{
struct lean_results_1 _res = l_Lean_registerBuiltinAttribute(v_head_3384_);
v___y_3386_ = _res.v0;
v___y_3387_ = _res.v1;
}
if (v___y_3387_ == 0)
{
lean_dec(v___y_3386_);
v_as_3380_ = v_tail_3385_;
goto _start;
}
else
{
lean_dec(v_tail_3385_);
struct lean_results_1 _res = {v___y_3386_, v___y_3387_};
return _res;
}
}
else
{
lean_object* v___x_3382_; uint8_t v_tag_3383_; 
v___x_3382_ = lean_box(0);
v_tag_3383_ = 0;
struct lean_results_1 _res = {v___x_3382_, v_tag_3383_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3___boxed(lean_object* v_as_3390_, lean_object* v___y_3391_){
_start:
{
lean_object* v_res_3392_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_registerEnumAttributes_spec__3(v_as_3390_);
v_res_3392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3392_, 0, _res.v0);
}
return v_res_3392_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0(lean_object* v_addEntryFn_3393_, lean_object* v___x_3394_, lean_object* v_s_3395_){
_start:
{
lean_object* v_importedEntries_3396_; lean_object* v_state_3397_; lean_object* v___x_3399_; uint8_t v_isShared_3400_; uint8_t v_isSharedCheck_3405_; 
v_importedEntries_3396_ = lean_ctor_get(v_s_3395_, 0);
v_state_3397_ = lean_ctor_get(v_s_3395_, 1);
v_isSharedCheck_3405_ = !lean_is_exclusive(v_s_3395_);
if (v_isSharedCheck_3405_ == 0)
{
v___x_3399_ = v_s_3395_;
v_isShared_3400_ = v_isSharedCheck_3405_;
goto v_resetjp_3398_;
}
else
{
lean_inc(v_state_3397_);
lean_inc(v_importedEntries_3396_);
lean_dec(v_s_3395_);
v___x_3399_ = lean_box(0);
v_isShared_3400_ = v_isSharedCheck_3405_;
goto v_resetjp_3398_;
}
v_resetjp_3398_:
{
lean_object* v_state_3401_; lean_object* v___x_3403_; 
v_state_3401_ = lean_apply_2(v_addEntryFn_3393_, v_state_3397_, v___x_3394_);
if (v_isShared_3400_ == 0)
{
lean_ctor_set(v___x_3399_, 1, v_state_3401_);
v___x_3403_ = v___x_3399_;
goto v_reusejp_3402_;
}
else
{
lean_object* v_reuseFailAlloc_3404_; 
v_reuseFailAlloc_3404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3404_, 0, v_importedEntries_3396_);
lean_ctor_set(v_reuseFailAlloc_3404_, 1, v_state_3401_);
v___x_3403_ = v_reuseFailAlloc_3404_;
goto v_reusejp_3402_;
}
v_reusejp_3402_:
{
return v___x_3403_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(lean_object* v_validate_3406_, lean_object* v_snd_3407_, lean_object* v_a_3408_, lean_object* v_fst_3409_, lean_object* v_decl_3410_, lean_object* v_stx_3411_, uint8_t v_kind_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_){
_start:
{
lean_object* v___y_3417_; lean_object* v_nextMacroScope_3418_; lean_object* v_ngen_3419_; lean_object* v_auxDeclNGen_3420_; lean_object* v_traceState_3421_; lean_object* v_recordedDeps_3422_; lean_object* v_messages_3423_; lean_object* v_infoState_3424_; lean_object* v_snapshotTasks_3425_; lean_object* v___y_3426_; lean_object* v___y_3427_; lean_object* v___y_3433_; lean_object* v___y_3434_; lean_object* v___y_3463_; uint8_t v___y_3464_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_3411_, v___y_3413_, v___y_3414_);
v___y_3463_ = _res.v0;
v___y_3464_ = _res.v1;
}
if (v___y_3464_ == 0)
{
uint8_t v___x_3465_; uint8_t v___x_3466_; 
lean_dec(v___y_3463_);
v___x_3465_ = 0;
v___x_3466_ = l_Lean_instBEqAttributeKind_beq(v_kind_3412_, v___x_3465_);
if (v___x_3466_ == 0)
{
lean_dec(v_decl_3410_);
lean_dec_ref(v_a_3408_);
lean_dec(v_snd_3407_);
lean_dec_ref(v_validate_3406_);
return l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_fst_3409_, v_kind_3412_, v___y_3413_, v___y_3414_);
}
else
{
goto v___jp_3457_;
}
}
else
{
lean_dec(v_decl_3410_);
lean_dec(v_fst_3409_);
lean_dec_ref(v_a_3408_);
lean_dec(v_snd_3407_);
lean_dec_ref(v_validate_3406_);
struct lean_results_1 _res = {v___y_3463_, v___y_3464_};
return _res;
}
v___jp_3416_:
{
lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; uint8_t v_tag_3431_; 
v___x_3428_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_3429_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3429_, 0, v___y_3427_);
lean_ctor_set(v___x_3429_, 1, v_nextMacroScope_3418_);
lean_ctor_set(v___x_3429_, 2, v_ngen_3419_);
lean_ctor_set(v___x_3429_, 3, v_auxDeclNGen_3420_);
lean_ctor_set(v___x_3429_, 4, v_traceState_3421_);
lean_ctor_set(v___x_3429_, 5, v___x_3428_);
lean_ctor_set(v___x_3429_, 6, v_recordedDeps_3422_);
lean_ctor_set(v___x_3429_, 7, v_messages_3423_);
lean_ctor_set(v___x_3429_, 8, v_infoState_3424_);
lean_ctor_set(v___x_3429_, 9, v_snapshotTasks_3425_);
v___x_3430_ = lean_st_ref_put(v___y_3426_, v___x_3429_);
v_tag_3431_ = 0;
struct lean_results_1 _res = {v___y_3417_, v_tag_3431_};
return _res;
}
v___jp_3432_:
{
lean_object* v___x_3435_; 
lean_inc(v___y_3434_);
lean_inc_ref(v___y_3433_);
lean_inc(v_snd_3407_);
lean_inc(v_decl_3410_);
v___x_3435_ = lean_apply_5(v_validate_3406_, v_decl_3410_, v_snd_3407_, v___y_3433_, v___y_3434_, lean_box(0));
if (lean_ptr_tag(v___x_3435_) == 0)
{
lean_object* v___x_3436_; lean_object* v_toEnvExtension_3437_; lean_object* v_env_3438_; lean_object* v_nextMacroScope_3439_; lean_object* v_ngen_3440_; lean_object* v_auxDeclNGen_3441_; lean_object* v_traceState_3442_; lean_object* v_recordedDeps_3443_; lean_object* v_messages_3444_; lean_object* v_infoState_3445_; lean_object* v_snapshotTasks_3446_; lean_object* v_addEntryFn_3447_; lean_object* v_asyncMode_3448_; uint8_t v_logWrites_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___f_3452_; uint8_t v___x_3453_; 
lean_dec_ref_known(v___x_3435_, 1);
v___x_3436_ = lean_st_ref_take(v___y_3434_);
v_toEnvExtension_3437_ = lean_ctor_get(v_a_3408_, 0);
lean_inc_ref(v_toEnvExtension_3437_);
v_env_3438_ = lean_ctor_get(v___x_3436_, 0);
lean_inc_ref(v_env_3438_);
v_nextMacroScope_3439_ = lean_ctor_get(v___x_3436_, 1);
lean_inc(v_nextMacroScope_3439_);
v_ngen_3440_ = lean_ctor_get(v___x_3436_, 2);
lean_inc_ref(v_ngen_3440_);
v_auxDeclNGen_3441_ = lean_ctor_get(v___x_3436_, 3);
lean_inc_ref(v_auxDeclNGen_3441_);
v_traceState_3442_ = lean_ctor_get(v___x_3436_, 4);
lean_inc_ref(v_traceState_3442_);
v_recordedDeps_3443_ = lean_ctor_get(v___x_3436_, 6);
lean_inc_ref(v_recordedDeps_3443_);
v_messages_3444_ = lean_ctor_get(v___x_3436_, 7);
lean_inc_ref(v_messages_3444_);
v_infoState_3445_ = lean_ctor_get(v___x_3436_, 8);
lean_inc_ref(v_infoState_3445_);
v_snapshotTasks_3446_ = lean_ctor_get(v___x_3436_, 9);
lean_inc_ref(v_snapshotTasks_3446_);
lean_dec(v___x_3436_);
v_addEntryFn_3447_ = lean_ctor_get(v_a_3408_, 3);
lean_inc(v_addEntryFn_3447_);
lean_dec_ref(v_a_3408_);
v_asyncMode_3448_ = lean_ctor_get(v_toEnvExtension_3437_, 2);
lean_inc(v_asyncMode_3448_);
v_logWrites_3449_ = lean_ctor_get_uint8(v_toEnvExtension_3437_, sizeof(void*)*6);
v___x_3450_ = lean_box(0);
lean_inc(v_decl_3410_);
v___x_3451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3451_, 0, v_decl_3410_);
lean_ctor_set(v___x_3451_, 1, v_snd_3407_);
v___f_3452_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3452_, 0, v_addEntryFn_3447_);
lean_closure_set(v___f_3452_, 1, v___x_3451_);
v___x_3453_ = 1;
if (v_logWrites_3449_ == 0)
{
lean_object* v___x_3454_; 
v___x_3454_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3437_, v_env_3438_, v___f_3452_, v_asyncMode_3448_, v_decl_3410_, v___x_3453_);
lean_dec(v_asyncMode_3448_);
v___y_3417_ = v___x_3450_;
v_nextMacroScope_3418_ = v_nextMacroScope_3439_;
v_ngen_3419_ = v_ngen_3440_;
v_auxDeclNGen_3420_ = v_auxDeclNGen_3441_;
v_traceState_3421_ = v_traceState_3442_;
v_recordedDeps_3422_ = v_recordedDeps_3443_;
v_messages_3423_ = v_messages_3444_;
v_infoState_3424_ = v_infoState_3445_;
v_snapshotTasks_3425_ = v_snapshotTasks_3446_;
v___y_3426_ = v___y_3434_;
v___y_3427_ = v___x_3454_;
goto v___jp_3416_;
}
else
{
lean_object* v___x_3455_; lean_object* v___x_3456_; 
lean_inc_ref(v_toEnvExtension_3437_);
v___x_3455_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3437_, v_env_3438_);
lean_dec_ref(v_env_3438_);
v___x_3456_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3437_, v___x_3455_, v___f_3452_, v_asyncMode_3448_, v_decl_3410_, v___x_3453_);
lean_dec(v_asyncMode_3448_);
v___y_3417_ = v___x_3450_;
v_nextMacroScope_3418_ = v_nextMacroScope_3439_;
v_ngen_3419_ = v_ngen_3440_;
v_auxDeclNGen_3420_ = v_auxDeclNGen_3441_;
v_traceState_3421_ = v_traceState_3442_;
v_recordedDeps_3422_ = v_recordedDeps_3443_;
v_messages_3423_ = v_messages_3444_;
v_infoState_3424_ = v_infoState_3445_;
v_snapshotTasks_3425_ = v_snapshotTasks_3446_;
v___y_3426_ = v___y_3434_;
v___y_3427_ = v___x_3456_;
goto v___jp_3416_;
}
}
else
{
lean_dec(v_decl_3410_);
lean_dec_ref(v_a_3408_);
lean_dec(v_snd_3407_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3435_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3435_);
lean_dec_ref(v___x_3435_);
return _res;
}
}
v___jp_3457_:
{
lean_object* v___x_3458_; lean_object* v_env_3459_; lean_object* v___x_3460_; 
v___x_3458_ = lean_st_ref_get(v___y_3414_);
v_env_3459_ = lean_ctor_get(v___x_3458_, 0);
lean_inc_ref(v_env_3459_);
lean_dec(v___x_3458_);
v___x_3460_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3459_, v_decl_3410_);
lean_dec_ref(v_env_3459_);
if (!lean_is_scalar(v___x_3460_))
{
lean_dec_ref_known(v___x_3460_, 1);
lean_dec_ref(v_a_3408_);
lean_dec(v_snd_3407_);
lean_dec_ref(v_validate_3406_);
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_fst_3409_, v_decl_3410_, v___y_3413_, v___y_3414_);
}
else
{
lean_dec(v_fst_3409_);
v___y_3433_ = v___y_3413_;
v___y_3434_ = v___y_3414_;
goto v___jp_3432_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed(lean_object* v_validate_3469_, lean_object* v_snd_3470_, lean_object* v_a_3471_, lean_object* v_fst_3472_, lean_object* v_decl_3473_, lean_object* v_stx_3474_, lean_object* v_kind_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_){
_start:
{
uint8_t v_kind_boxed_3479_; lean_object* v_res_3480_; 
v_kind_boxed_3479_ = lean_unbox(v_kind_3475_);
{
struct lean_results_1 _res = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(v_validate_3469_, v_snd_3470_, v_a_3471_, v_fst_3472_, v_decl_3473_, v_stx_3474_, v_kind_boxed_3479_, v___y_3476_, v___y_3477_);
v_res_3480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3480_, 0, _res.v0);
}
lean_dec(v___y_3477_);
lean_dec_ref(v___y_3476_);
return v_res_3480_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(lean_object* v_fst_3481_, lean_object* v_decl_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_){
_start:
{
lean_object* v___x_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; 
v___x_3486_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_3487_ = l_Lean_MessageData_ofName(v_fst_3481_);
v___x_3488_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3488_, 0, v___x_3486_);
lean_ctor_set(v___x_3488_, 1, v___x_3487_);
v___x_3489_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_3490_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3490_, 0, v___x_3488_);
lean_ctor_set(v___x_3490_, 1, v___x_3489_);
return l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_3490_, v___y_3483_, v___y_3484_);
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1___boxed(lean_object* v_fst_3493_, lean_object* v_decl_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_){
_start:
{
lean_object* v_res_3498_; 
{
struct lean_results_1 _res = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(v_fst_3493_, v_decl_3494_, v___y_3495_, v___y_3496_);
v_res_3498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3498_, 0, _res.v0);
}
lean_dec(v___y_3496_);
lean_dec_ref(v___y_3495_);
lean_dec(v_decl_3494_);
return v_res_3498_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(lean_object* v_validate_3499_, lean_object* v_a_3500_, lean_object* v_ref_3501_, uint8_t v_applicationTime_3502_, lean_object* v_a_3503_, lean_object* v_a_3504_){
_start:
{
if (!lean_is_scalar(v_a_3503_))
{
lean_object* v_head_3506_; lean_object* v_snd_3507_; lean_object* v_tail_3508_; lean_object* v___x_3510_; uint8_t v_isShared_3511_; uint8_t v_isSharedCheck_3524_; 
v_head_3506_ = lean_ctor_get(v_a_3503_, 0);
lean_inc(v_head_3506_);
v_snd_3507_ = lean_ctor_get(v_head_3506_, 1);
lean_inc(v_snd_3507_);
v_tail_3508_ = lean_ctor_get(v_a_3503_, 1);
v_isSharedCheck_3524_ = !lean_is_exclusive(v_a_3503_);
if (v_isSharedCheck_3524_ == 0)
{
lean_object* v_unused_3525_; 
v_unused_3525_ = lean_ctor_get(v_a_3503_, 0);
lean_dec(v_unused_3525_);
v___x_3510_ = v_a_3503_;
v_isShared_3511_ = v_isSharedCheck_3524_;
goto v_resetjp_3509_;
}
else
{
lean_inc(v_tail_3508_);
lean_dec(v_a_3503_);
v___x_3510_ = lean_box(0);
v_isShared_3511_ = v_isSharedCheck_3524_;
goto v_resetjp_3509_;
}
v_resetjp_3509_:
{
lean_object* v_fst_3512_; lean_object* v_fst_3513_; lean_object* v_snd_3514_; lean_object* v___f_3515_; lean_object* v___f_3516_; lean_object* v___f_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3521_; 
v_fst_3512_ = lean_ctor_get(v_head_3506_, 0);
lean_inc_n(v_fst_3512_, 3);
lean_dec(v_head_3506_);
v_fst_3513_ = lean_ctor_get(v_snd_3507_, 0);
lean_inc(v_fst_3513_);
v_snd_3514_ = lean_ctor_get(v_snd_3507_, 1);
lean_inc(v_snd_3514_);
lean_dec(v_snd_3507_);
v___f_3515_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
v___f_3516_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_3516_, 0, v_fst_3512_);
lean_inc_ref(v_a_3500_);
lean_inc_ref(v_validate_3499_);
v___f_3517_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed), 10, 4);
lean_closure_set(v___f_3517_, 0, v_validate_3499_);
lean_closure_set(v___f_3517_, 1, v_snd_3514_);
lean_closure_set(v___f_3517_, 2, v_a_3500_);
lean_closure_set(v___f_3517_, 3, v_fst_3512_);
lean_inc(v_ref_3501_);
v___x_3518_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3518_, 0, v_ref_3501_);
lean_ctor_set(v___x_3518_, 1, v_fst_3512_);
lean_ctor_set(v___x_3518_, 2, v_fst_3513_);
lean_ctor_set_uint8(v___x_3518_, sizeof(void*)*3, v_applicationTime_3502_);
v___x_3519_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3519_, 0, v___x_3518_);
lean_ctor_set(v___x_3519_, 1, v___f_3517_);
lean_ctor_set(v___x_3519_, 2, v___f_3516_);
lean_ctor_set(v___x_3519_, 3, v___f_3515_);
if (v_isShared_3511_ == 0)
{
lean_ctor_set(v___x_3510_, 1, v_a_3504_);
lean_ctor_set(v___x_3510_, 0, v___x_3519_);
v___x_3521_ = v___x_3510_;
goto v_reusejp_3520_;
}
else
{
lean_object* v_reuseFailAlloc_3523_; 
v_reuseFailAlloc_3523_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3523_, 0, v___x_3519_);
lean_ctor_set(v_reuseFailAlloc_3523_, 1, v_a_3504_);
v___x_3521_ = v_reuseFailAlloc_3523_;
goto v_reusejp_3520_;
}
v_reusejp_3520_:
{
v_a_3503_ = v_tail_3508_;
v_a_3504_ = v___x_3521_;
goto _start;
}
}
}
else
{
lean_object* v___x_3505_; 
lean_dec(v_ref_3501_);
lean_dec_ref(v_a_3500_);
lean_dec_ref(v_validate_3499_);
v___x_3505_ = l_List_reverse___redArg(v_a_3504_);
return v___x_3505_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___boxed(lean_object* v_validate_3526_, lean_object* v_a_3527_, lean_object* v_ref_3528_, lean_object* v_applicationTime_3529_, lean_object* v_a_3530_, lean_object* v_a_3531_){
_start:
{
uint8_t v_applicationTime_boxed_3532_; lean_object* v_res_3533_; 
v_applicationTime_boxed_3532_ = lean_unbox(v_applicationTime_3529_);
v_res_3533_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3526_, v_a_3527_, v_ref_3528_, v_applicationTime_boxed_3532_, v_a_3530_, v_a_3531_);
return v_res_3533_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerEnumAttributes___redArg(lean_object* v_attrDescrs_3548_, lean_object* v_validate_3549_, uint8_t v_applicationTime_3550_, lean_object* v_ref_3551_){
_start:
{
lean_object* v___f_3553_; lean_object* v___f_3554_; lean_object* v___f_3555_; lean_object* v___f_3556_; lean_object* v___f_3557_; lean_object* v___f_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; uint8_t v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___y_3564_; uint8_t v___y_3565_; 
v___f_3553_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__0));
v___f_3554_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__2));
v___f_3555_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__3));
v___f_3556_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__4));
v___f_3557_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__5));
v___f_3558_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__6));
v___x_3559_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__7));
v___x_3560_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__8));
v___x_3561_ = 0;
lean_inc(v_ref_3551_);
v___x_3562_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_3562_, 0, v_ref_3551_);
lean_ctor_set(v___x_3562_, 1, v___f_3557_);
lean_ctor_set(v___x_3562_, 2, v___f_3558_);
lean_ctor_set(v___x_3562_, 3, v___f_3556_);
lean_ctor_set(v___x_3562_, 4, v___f_3555_);
lean_ctor_set(v___x_3562_, 5, v___f_3554_);
lean_ctor_set(v___x_3562_, 6, v___x_3559_);
lean_ctor_set(v___x_3562_, 7, v___x_3560_);
lean_ctor_set_uint8(v___x_3562_, sizeof(void*)*8, v___x_3561_);
lean_ctor_set_uint8(v___x_3562_, sizeof(void*)*8 + 1, v___x_3561_);
v___x_3563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3563_, 0, v___x_3562_);
lean_ctor_set(v___x_3563_, 1, v___f_3553_);
{
struct lean_results_1 _res = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_3563_);
v___y_3564_ = _res.v0;
v___y_3565_ = _res.v1;
}
if (v___y_3565_ == 0)
{
lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___y_3568_; uint8_t v___y_3569_; 
v___x_3566_ = lean_box(0);
lean_inc(v___y_3564_);
v___x_3567_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3549_, v___y_3564_, v_ref_3551_, v_applicationTime_3550_, v_attrDescrs_3548_, v___x_3566_);
lean_inc(v___x_3567_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_registerEnumAttributes_spec__3(v___x_3567_);
v___y_3568_ = _res.v0;
v___y_3569_ = _res.v1;
}
if (v___y_3569_ == 0)
{
lean_object* v___x_3570_; uint8_t v_tag_3571_; 
lean_dec(v___y_3568_);
v___x_3570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3570_, 0, v___x_3567_);
lean_ctor_set(v___x_3570_, 1, v___y_3564_);
v_tag_3571_ = 0;
struct lean_results_1 _res = {v___x_3570_, v_tag_3571_};
return _res;
}
else
{
uint8_t v_tag_3572_; 
lean_dec(v___x_3567_);
lean_dec(v___y_3564_);
v_tag_3572_ = 1;
struct lean_results_1 _res = {v___y_3568_, v_tag_3572_};
return _res;
}
}
else
{
uint8_t v_tag_3573_; 
lean_dec(v_ref_3551_);
lean_dec_ref(v_validate_3549_);
lean_dec(v_attrDescrs_3548_);
v_tag_3573_ = 1;
struct lean_results_1 _res = {v___y_3564_, v_tag_3573_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___boxed(lean_object* v_attrDescrs_3574_, lean_object* v_validate_3575_, lean_object* v_applicationTime_3576_, lean_object* v_ref_3577_, lean_object* v_a_3578_){
_start:
{
uint8_t v_applicationTime_boxed_3579_; lean_object* v_res_3580_; 
v_applicationTime_boxed_3579_ = lean_unbox(v_applicationTime_3576_);
{
struct lean_results_1 _res = l_Lean_registerEnumAttributes___redArg(v_attrDescrs_3574_, v_validate_3575_, v_applicationTime_boxed_3579_, v_ref_3577_);
v_res_3580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3580_, 0, _res.v0);
}
return v_res_3580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerEnumAttributes(lean_object* v_00_u03b1_3581_, lean_object* v_attrDescrs_3582_, lean_object* v_validate_3583_, uint8_t v_applicationTime_3584_, lean_object* v_ref_3585_){
_start:
{
return l_Lean_registerEnumAttributes___redArg(v_attrDescrs_3582_, v_validate_3583_, v_applicationTime_3584_, v_ref_3585_);
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___boxed(lean_object* v_00_u03b1_3589_, lean_object* v_attrDescrs_3590_, lean_object* v_validate_3591_, lean_object* v_applicationTime_3592_, lean_object* v_ref_3593_, lean_object* v_a_3594_){
_start:
{
uint8_t v_applicationTime_boxed_3595_; lean_object* v_res_3596_; 
v_applicationTime_boxed_3595_ = lean_unbox(v_applicationTime_3592_);
{
struct lean_results_1 _res = l_Lean_registerEnumAttributes(v_00_u03b1_3589_, v_attrDescrs_3590_, v_validate_3591_, v_applicationTime_boxed_3595_, v_ref_3593_);
v_res_3596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3596_, 0, _res.v0);
}
return v_res_3596_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(lean_object* v_00_u03b1_3597_, lean_object* v_env_3598_, lean_object* v_as_3599_, size_t v_i_3600_, size_t v_stop_3601_, lean_object* v_b_3602_){
_start:
{
lean_object* v___x_3603_; 
v___x_3603_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3598_, v_as_3599_, v_i_3600_, v_stop_3601_, v_b_3602_);
return v___x_3603_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___boxed(lean_object* v_00_u03b1_3604_, lean_object* v_env_3605_, lean_object* v_as_3606_, lean_object* v_i_3607_, lean_object* v_stop_3608_, lean_object* v_b_3609_){
_start:
{
size_t v_i_boxed_3610_; size_t v_stop_boxed_3611_; lean_object* v_res_3612_; 
v_i_boxed_3610_ = lean_unbox_usize(v_i_3607_);
lean_dec(v_i_3607_);
v_stop_boxed_3611_ = lean_unbox_usize(v_stop_3608_);
lean_dec(v_stop_3608_);
v_res_3612_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(v_00_u03b1_3604_, v_env_3605_, v_as_3606_, v_i_boxed_3610_, v_stop_boxed_3611_, v_b_3609_);
lean_dec_ref(v_as_3606_);
return v_res_3612_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(lean_object* v_00_u03b1_3613_, lean_object* v_newState_3614_, lean_object* v_x_3615_, lean_object* v_x_3616_){
_start:
{
lean_object* v___x_3617_; 
v___x_3617_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3614_, v_x_3615_, v_x_3616_);
return v___x_3617_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___boxed(lean_object* v_00_u03b1_3618_, lean_object* v_newState_3619_, lean_object* v_x_3620_, lean_object* v_x_3621_){
_start:
{
lean_object* v_res_3622_; 
v_res_3622_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(v_00_u03b1_3618_, v_newState_3619_, v_x_3620_, v_x_3621_);
lean_dec(v_newState_3619_);
return v_res_3622_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(lean_object* v_00_u03b1_3623_, lean_object* v_validate_3624_, lean_object* v_a_3625_, lean_object* v_ref_3626_, uint8_t v_applicationTime_3627_, lean_object* v_a_3628_, lean_object* v_a_3629_){
_start:
{
lean_object* v___x_3630_; 
v___x_3630_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3624_, v_a_3625_, v_ref_3626_, v_applicationTime_3627_, v_a_3628_, v_a_3629_);
return v___x_3630_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___boxed(lean_object* v_00_u03b1_3631_, lean_object* v_validate_3632_, lean_object* v_a_3633_, lean_object* v_ref_3634_, lean_object* v_applicationTime_3635_, lean_object* v_a_3636_, lean_object* v_a_3637_){
_start:
{
uint8_t v_applicationTime_boxed_3638_; lean_object* v_res_3639_; 
v_applicationTime_boxed_3638_ = lean_unbox(v_applicationTime_3635_);
v_res_3639_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(v_00_u03b1_3631_, v_validate_3632_, v_a_3633_, v_ref_3634_, v_applicationTime_boxed_3638_, v_a_3636_, v_a_3637_);
return v_res_3639_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___redArg(lean_object* v_inst_3640_, lean_object* v_attr_3641_, lean_object* v_env_3642_, lean_object* v_decl_3643_){
_start:
{
lean_object* v___x_3644_; lean_object* v___x_3645_; 
v___x_3644_ = lean_box(1);
v___x_3645_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3642_, v_decl_3643_);
if (!lean_is_scalar(v___x_3645_))
{
lean_object* v_val_3654_; lean_object* v_ext_3655_; lean_object* v___x_3657_; uint8_t v_isShared_3658_; uint8_t v_isSharedCheck_3685_; 
v_val_3654_ = lean_ctor_get(v___x_3645_, 0);
lean_inc(v_val_3654_);
lean_dec_ref_known(v___x_3645_, 1);
v_ext_3655_ = lean_ctor_get(v_attr_3641_, 1);
v_isSharedCheck_3685_ = !lean_is_exclusive(v_attr_3641_);
if (v_isSharedCheck_3685_ == 0)
{
lean_object* v_unused_3686_; 
v_unused_3686_ = lean_ctor_get(v_attr_3641_, 0);
lean_dec(v_unused_3686_);
v___x_3657_ = v_attr_3641_;
v_isShared_3658_ = v_isSharedCheck_3685_;
goto v_resetjp_3656_;
}
else
{
lean_inc(v_ext_3655_);
lean_dec(v_attr_3641_);
v___x_3657_ = lean_box(0);
v_isShared_3658_ = v_isSharedCheck_3685_;
goto v_resetjp_3656_;
}
v_resetjp_3656_:
{
uint8_t v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; uint8_t v___x_3663_; 
v___x_3659_ = 0;
v___x_3660_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3644_, v_ext_3655_, v_env_3642_, v_val_3654_, v___x_3659_);
lean_dec(v_val_3654_);
lean_dec_ref(v_ext_3655_);
v___x_3661_ = lean_unsigned_to_nat(0u);
v___x_3662_ = lean_array_get_size(v___x_3660_);
v___x_3663_ = lean_nat_dec_lt(v___x_3661_, v___x_3662_);
if (v___x_3663_ == 0)
{
lean_object* v___x_3664_; 
lean_dec_ref(v___x_3660_);
lean_del_object(v___x_3657_);
lean_dec(v_decl_3643_);
lean_dec(v_inst_3640_);
v___x_3664_ = lean_box(0);
return v___x_3664_;
}
else
{
lean_object* v___x_3665_; lean_object* v___x_3666_; uint8_t v___x_3667_; 
v___x_3665_ = lean_unsigned_to_nat(1u);
v___x_3666_ = lean_nat_sub(v___x_3662_, v___x_3665_);
v___x_3667_ = lean_nat_dec_le(v___x_3661_, v___x_3666_);
if (v___x_3667_ == 0)
{
lean_object* v___x_3668_; 
lean_dec(v___x_3666_);
lean_dec_ref(v___x_3660_);
lean_del_object(v___x_3657_);
lean_dec(v_decl_3643_);
lean_dec(v_inst_3640_);
v___x_3668_ = lean_box(0);
return v___x_3668_;
}
else
{
lean_object* v___f_3669_; lean_object* v___x_3671_; 
v___f_3669_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__1));
if (v_isShared_3658_ == 0)
{
lean_ctor_set(v___x_3657_, 1, v_inst_3640_);
lean_ctor_set(v___x_3657_, 0, v_decl_3643_);
v___x_3671_ = v___x_3657_;
goto v_reusejp_3670_;
}
else
{
lean_object* v_reuseFailAlloc_3684_; 
v_reuseFailAlloc_3684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3684_, 0, v_decl_3643_);
lean_ctor_set(v_reuseFailAlloc_3684_, 1, v_inst_3640_);
v___x_3671_ = v_reuseFailAlloc_3684_;
goto v_reusejp_3670_;
}
v_reusejp_3670_:
{
lean_object* v___x_3672_; lean_object* v___x_3673_; 
v___x_3672_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2));
v___x_3673_ = l_Array_binSearchAux___redArg(v___f_3669_, v___x_3672_, v___x_3660_, v___x_3671_, v___x_3661_, v___x_3666_);
lean_dec_ref(v___x_3660_);
if (!lean_is_scalar(v___x_3673_))
{
lean_object* v_val_3675_; lean_object* v___x_3677_; uint8_t v_isShared_3678_; uint8_t v_isSharedCheck_3683_; 
v_val_3675_ = lean_ctor_get(v___x_3673_, 0);
v_isSharedCheck_3683_ = !lean_is_exclusive(v___x_3673_);
if (v_isSharedCheck_3683_ == 0)
{
v___x_3677_ = v___x_3673_;
v_isShared_3678_ = v_isSharedCheck_3683_;
goto v_resetjp_3676_;
}
else
{
lean_inc(v_val_3675_);
lean_dec(v___x_3673_);
v___x_3677_ = lean_box(0);
v_isShared_3678_ = v_isSharedCheck_3683_;
goto v_resetjp_3676_;
}
v_resetjp_3676_:
{
lean_object* v_snd_3679_; lean_object* v___x_3681_; 
v_snd_3679_ = lean_ctor_get(v_val_3675_, 1);
lean_inc(v_snd_3679_);
lean_dec(v_val_3675_);
if (v_isShared_3678_ == 0)
{
lean_ctor_set(v___x_3677_, 0, v_snd_3679_);
v___x_3681_ = v___x_3677_;
goto v_reusejp_3680_;
}
else
{
lean_object* v_reuseFailAlloc_3682_; 
v_reuseFailAlloc_3682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3682_, 0, v_snd_3679_);
v___x_3681_ = v_reuseFailAlloc_3682_;
goto v_reusejp_3680_;
}
v_reusejp_3680_:
{
return v___x_3681_;
}
}
}
else
{
lean_object* v___x_3674_; 
v___x_3674_ = lean_box(0);
return v___x_3674_;
}
}
}
}
}
}
else
{
lean_object* v_ext_3646_; lean_object* v_toEnvExtension_3647_; lean_object* v_asyncMode_3648_; uint8_t v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v_state_3652_; lean_object* v___x_3653_; 
lean_dec(v_inst_3640_);
v_ext_3646_ = lean_ctor_get(v_attr_3641_, 1);
lean_inc_ref(v_ext_3646_);
lean_dec_ref(v_attr_3641_);
v_toEnvExtension_3647_ = lean_ctor_get(v_ext_3646_, 0);
lean_inc_ref(v_toEnvExtension_3647_);
lean_dec_ref(v_ext_3646_);
v_asyncMode_3648_ = lean_ctor_get(v_toEnvExtension_3647_, 2);
lean_inc(v_asyncMode_3648_);
v___x_3649_ = 0;
v___x_3650_ = lean_obj_once(&l_Lean_TagAttribute_hasTag___closed__0, &l_Lean_TagAttribute_hasTag___closed__0_once, _init_l_Lean_TagAttribute_hasTag___closed__0);
lean_inc(v_decl_3643_);
v___x_3651_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3650_, v_toEnvExtension_3647_, v_env_3642_, v_asyncMode_3648_, v_decl_3643_, v___x_3649_);
lean_dec(v_asyncMode_3648_);
lean_dec_ref(v_toEnvExtension_3647_);
v_state_3652_ = lean_ctor_get(v___x_3651_, 1);
lean_inc(v_state_3652_);
lean_dec(v___x_3651_);
v___x_3653_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_state_3652_, v_decl_3643_);
lean_dec(v_decl_3643_);
lean_dec(v_state_3652_);
return v___x_3653_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___redArg___boxed(lean_object* v_inst_3687_, lean_object* v_attr_3688_, lean_object* v_env_3689_, lean_object* v_decl_3690_){
_start:
{
lean_object* v_res_3691_; 
v_res_3691_ = l_Lean_EnumAttributes_getValue___redArg(v_inst_3687_, v_attr_3688_, v_env_3689_, v_decl_3690_);
lean_dec_ref(v_env_3689_);
return v_res_3691_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue(lean_object* v_00_u03b1_3692_, lean_object* v_inst_3693_, lean_object* v_attr_3694_, lean_object* v_env_3695_, lean_object* v_decl_3696_){
_start:
{
lean_object* v___x_3697_; 
v___x_3697_ = l_Lean_EnumAttributes_getValue___redArg(v_inst_3693_, v_attr_3694_, v_env_3695_, v_decl_3696_);
return v___x_3697_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___boxed(lean_object* v_00_u03b1_3698_, lean_object* v_inst_3699_, lean_object* v_attr_3700_, lean_object* v_env_3701_, lean_object* v_decl_3702_){
_start:
{
lean_object* v_res_3703_; 
v_res_3703_ = l_Lean_EnumAttributes_getValue(v_00_u03b1_3698_, v_inst_3699_, v_attr_3700_, v_env_3701_, v_decl_3702_);
lean_dec_ref(v_env_3701_);
return v_res_3703_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_EnumAttributes_setValue___redArg(lean_object* v_attrs_3712_, lean_object* v_env_3713_, lean_object* v_decl_3714_, lean_object* v_val_3715_){
_start:
{
lean_object* v_ext_3716_; lean_object* v_toEnvExtension_3717_; lean_object* v_name_3718_; lean_object* v_addEntryFn_3719_; lean_object* v___x_3720_; uint8_t v___x_3721_; lean_object* v___x_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v_pfx_3729_; lean_object* v___x_3730_; 
v_ext_3716_ = lean_ctor_get(v_attrs_3712_, 1);
lean_inc_ref(v_ext_3716_);
lean_dec_ref(v_attrs_3712_);
v_toEnvExtension_3717_ = lean_ctor_get(v_ext_3716_, 0);
lean_inc_ref(v_toEnvExtension_3717_);
v_name_3718_ = lean_ctor_get(v_ext_3716_, 1);
lean_inc(v_name_3718_);
v_addEntryFn_3719_ = lean_ctor_get(v_ext_3716_, 3);
lean_inc(v_addEntryFn_3719_);
lean_dec_ref(v_ext_3716_);
v___x_3720_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__0));
v___x_3721_ = 1;
v___x_3722_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3718_, v___x_3721_);
v___x_3723_ = lean_string_append(v___x_3720_, v___x_3722_);
lean_dec_ref(v___x_3722_);
v___x_3724_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__1));
v___x_3725_ = lean_string_append(v___x_3723_, v___x_3724_);
lean_inc(v_decl_3714_);
v___x_3726_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3714_, v___x_3721_);
v___x_3727_ = lean_string_append(v___x_3725_, v___x_3726_);
lean_dec_ref(v___x_3726_);
v___x_3728_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v_pfx_3729_ = lean_string_append(v___x_3727_, v___x_3728_);
v___x_3730_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3713_, v_decl_3714_);
if (!lean_is_scalar(v___x_3730_))
{
lean_object* v___x_3772_; lean_object* v___x_3773_; uint8_t v_tag_3774_; 
lean_dec_ref_known(v___x_3730_, 1);
lean_dec(v_addEntryFn_3719_);
lean_dec_ref(v_toEnvExtension_3717_);
lean_dec(v_val_3715_);
lean_dec(v_decl_3714_);
lean_dec_ref(v_env_3713_);
v___x_3772_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__7));
v___x_3773_ = lean_string_append(v_pfx_3729_, v___x_3772_);
v_tag_3774_ = 0;
struct lean_results_1 _res = {v___x_3773_, v_tag_3774_};
return _res;
}
else
{
lean_object* v_asyncMode_3731_; uint8_t v_logWrites_3732_; uint8_t v___x_3733_; 
v_asyncMode_3731_ = lean_ctor_get(v_toEnvExtension_3717_, 2);
lean_inc(v_asyncMode_3731_);
v_logWrites_3732_ = lean_ctor_get_uint8(v_toEnvExtension_3717_, sizeof(void*)*6);
lean_inc(v_decl_3714_);
lean_inc_ref(v_env_3713_);
v___x_3733_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_3713_, v_decl_3714_, v_asyncMode_3731_);
if (v___x_3733_ == 0)
{
lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___y_3737_; lean_object* v___x_3741_; 
lean_dec(v_asyncMode_3731_);
lean_dec(v_addEntryFn_3719_);
lean_dec_ref(v_toEnvExtension_3717_);
lean_dec(v_val_3715_);
lean_dec(v_decl_3714_);
v___x_3734_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__2));
v___x_3735_ = lean_string_append(v_pfx_3729_, v___x_3734_);
v___x_3741_ = l_Lean_Environment_asyncPrefix_x3f(v_env_3713_);
if (!lean_is_scalar(v___x_3741_))
{
lean_object* v_val_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; 
v_val_3743_ = lean_ctor_get(v___x_3741_, 0);
lean_inc(v_val_3743_);
lean_dec_ref_known(v___x_3741_, 1);
v___x_3744_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__4));
v___x_3745_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_3743_, v___x_3721_);
v___x_3746_ = l_addParenHeuristic(v___x_3745_);
v___x_3747_ = lean_string_append(v___x_3744_, v___x_3746_);
lean_dec_ref(v___x_3746_);
v___x_3748_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__5));
v___x_3749_ = lean_string_append(v___x_3747_, v___x_3748_);
v___y_3737_ = v___x_3749_;
goto v___jp_3736_;
}
else
{
lean_object* v___x_3742_; 
v___x_3742_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__3));
v___y_3737_ = v___x_3742_;
goto v___jp_3736_;
}
v___jp_3736_:
{
lean_object* v___x_3738_; lean_object* v___x_3739_; uint8_t v_tag_3740_; 
v___x_3738_ = lean_string_append(v___x_3735_, v___y_3737_);
lean_dec_ref(v___y_3737_);
v___x_3739_ = lean_string_append(v___x_3738_, v___x_3728_);
v_tag_3740_ = 0;
struct lean_results_1 _res = {v___x_3739_, v_tag_3740_};
return _res;
}
}
else
{
uint8_t v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v_state_3753_; lean_object* v___x_3755_; uint8_t v_isShared_3756_; uint8_t v_isSharedCheck_3770_; 
v___x_3750_ = 0;
v___x_3751_ = lean_obj_once(&l_Lean_TagAttribute_hasTag___closed__0, &l_Lean_TagAttribute_hasTag___closed__0_once, _init_l_Lean_TagAttribute_hasTag___closed__0);
lean_inc(v_decl_3714_);
v___x_3752_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3751_, v_toEnvExtension_3717_, v_env_3713_, v_asyncMode_3731_, v_decl_3714_, v___x_3750_);
v_state_3753_ = lean_ctor_get(v___x_3752_, 1);
v_isSharedCheck_3770_ = !lean_is_exclusive(v___x_3752_);
if (v_isSharedCheck_3770_ == 0)
{
lean_object* v_unused_3771_; 
v_unused_3771_ = lean_ctor_get(v___x_3752_, 0);
lean_dec(v_unused_3771_);
v___x_3755_ = v___x_3752_;
v_isShared_3756_ = v_isSharedCheck_3770_;
goto v_resetjp_3754_;
}
else
{
lean_inc(v_state_3753_);
lean_dec(v___x_3752_);
v___x_3755_ = lean_box(0);
v_isShared_3756_ = v_isSharedCheck_3770_;
goto v_resetjp_3754_;
}
v_resetjp_3754_:
{
lean_object* v___x_3757_; 
v___x_3757_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_state_3753_, v_decl_3714_);
lean_dec(v_state_3753_);
if (!lean_is_scalar(v___x_3757_))
{
lean_object* v___x_3767_; lean_object* v___x_3768_; uint8_t v_tag_3769_; 
lean_dec_ref_known(v___x_3757_, 1);
lean_del_object(v___x_3755_);
lean_dec(v_asyncMode_3731_);
lean_dec(v_addEntryFn_3719_);
lean_dec_ref(v_toEnvExtension_3717_);
lean_dec(v_val_3715_);
lean_dec(v_decl_3714_);
lean_dec_ref(v_env_3713_);
v___x_3767_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__6));
v___x_3768_ = lean_string_append(v_pfx_3729_, v___x_3767_);
v_tag_3769_ = 0;
struct lean_results_1 _res = {v___x_3768_, v_tag_3769_};
return _res;
}
else
{
lean_object* v___x_3759_; 
lean_dec_ref(v_pfx_3729_);
lean_inc(v_decl_3714_);
if (v_isShared_3756_ == 0)
{
lean_ctor_set(v___x_3755_, 1, v_val_3715_);
lean_ctor_set(v___x_3755_, 0, v_decl_3714_);
v___x_3759_ = v___x_3755_;
goto v_reusejp_3758_;
}
else
{
lean_object* v_reuseFailAlloc_3766_; 
v_reuseFailAlloc_3766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3766_, 0, v_decl_3714_);
lean_ctor_set(v_reuseFailAlloc_3766_, 1, v_val_3715_);
v___x_3759_ = v_reuseFailAlloc_3766_;
goto v_reusejp_3758_;
}
v_reusejp_3758_:
{
lean_object* v___f_3760_; 
v___f_3760_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3760_, 0, v_addEntryFn_3719_);
lean_closure_set(v___f_3760_, 1, v___x_3759_);
if (v_logWrites_3732_ == 0)
{
lean_object* v___x_3761_; uint8_t v_tag_3762_; 
v___x_3761_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3717_, v_env_3713_, v___f_3760_, v_asyncMode_3731_, v_decl_3714_, v___x_3733_);
lean_dec(v_asyncMode_3731_);
v_tag_3762_ = 1;
struct lean_results_1 _res = {v___x_3761_, v_tag_3762_};
return _res;
}
else
{
lean_object* v___x_3763_; lean_object* v___x_3764_; uint8_t v_tag_3765_; 
lean_inc_ref(v_toEnvExtension_3717_);
v___x_3763_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3717_, v_env_3713_);
lean_dec_ref(v_env_3713_);
v___x_3764_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3717_, v___x_3763_, v___f_3760_, v_asyncMode_3731_, v_decl_3714_, v___x_3733_);
lean_dec(v_asyncMode_3731_);
v_tag_3765_ = 1;
struct lean_results_1 _res = {v___x_3764_, v_tag_3765_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue___redArg___boxed(lean_object* v_attrs_3775_, lean_object* v_env_3776_, lean_object* v_decl_3777_, lean_object* v_val_3778_){
_start:
{
lean_object* v_res_3779_; 
{
struct lean_results_1 _res = l_Lean_EnumAttributes_setValue___redArg(v_attrs_3775_, v_env_3776_, v_decl_3777_, v_val_3778_);
v_res_3779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3779_, 0, _res.v0);
}
return v_res_3779_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_EnumAttributes_setValue(lean_object* v_00_u03b1_3780_, lean_object* v_attrs_3781_, lean_object* v_env_3782_, lean_object* v_decl_3783_, lean_object* v_val_3784_){
_start:
{
return l_Lean_EnumAttributes_setValue___redArg(v_attrs_3781_, v_env_3782_, v_decl_3783_, v_val_3784_);
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue___boxed(lean_object* v_00_u03b1_3787_, lean_object* v_attrs_3788_, lean_object* v_env_3789_, lean_object* v_decl_3790_, lean_object* v_val_3791_){
_start:
{
lean_object* v_res_3792_; 
{
struct lean_results_1 _res = l_Lean_EnumAttributes_setValue(v_00_u03b1_3787_, v_attrs_3788_, v_env_3789_, v_decl_3790_, v_val_3791_);
v_res_3792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3792_, 0, _res.v0);
}
return v_res_3792_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3794_; lean_object* v___x_3795_; uint8_t v_tag_3796_; 
v___x_3794_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_3795_ = lean_st_mk_ref(v___x_3794_);
v_tag_3796_ = 0;
struct lean_results_1 _res = {v___x_3795_, v_tag_3796_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2____boxed(lean_object* v_a_3797_){
_start:
{
lean_object* v_res_3798_; 
{
struct lean_results_1 _res = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_();
v_res_3798_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3798_, 0, _res.v0);
}
return v_res_3798_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerAttributeImplBuilder(lean_object* v_builderId_3801_, lean_object* v_builder_3802_){
_start:
{
lean_object* v___x_3804_; lean_object* v___x_3805_; uint8_t v___x_3806_; 
v___x_3804_ = l_Lean_attributeImplBuilderTableRef;
v___x_3805_ = lean_st_ref_get(v___x_3804_);
v___x_3806_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_3805_, v_builderId_3801_);
lean_dec(v___x_3805_);
if (v___x_3806_ == 0)
{
lean_object* v___x_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; uint8_t v_tag_3810_; 
v___x_3807_ = lean_st_ref_take(v___x_3804_);
v___x_3808_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v___x_3807_, v_builderId_3801_, v_builder_3802_);
v___x_3809_ = lean_st_ref_put(v___x_3804_, v___x_3808_);
v_tag_3810_ = 0;
struct lean_results_1 _res = {v___x_3809_, v_tag_3810_};
return _res;
}
else
{
lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; uint8_t v_tag_3817_; 
lean_dec_ref(v_builder_3802_);
v___x_3811_ = ((lean_object*)(l_Lean_registerAttributeImplBuilder___closed__0));
v___x_3812_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_builderId_3801_, v___x_3806_);
v___x_3813_ = lean_string_append(v___x_3811_, v___x_3812_);
lean_dec_ref(v___x_3812_);
v___x_3814_ = ((lean_object*)(l_Lean_registerAttributeImplBuilder___closed__1));
v___x_3815_ = lean_string_append(v___x_3813_, v___x_3814_);
v___x_3816_ = lean_mk_io_user_error(v___x_3815_);
v_tag_3817_ = 1;
struct lean_results_1 _res = {v___x_3816_, v_tag_3817_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder___boxed(lean_object* v_builderId_3818_, lean_object* v_builder_3819_, lean_object* v_a_3820_){
_start:
{
lean_object* v_res_3821_; 
{
struct lean_results_1 _res = l_Lean_registerAttributeImplBuilder(v_builderId_3818_, v_builder_3819_);
v_res_3821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3821_, 0, _res.v0);
}
return v_res_3821_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(lean_object* v_e_3822_){
_start:
{
if (lean_ptr_tag(v_e_3822_) == 0)
{
lean_object* v_a_3824_; lean_object* v___x_3825_; uint8_t v_tag_3826_; 
v_a_3824_ = lean_ctor_get(v_e_3822_, 0);
lean_inc(v_a_3824_);
lean_dec_ref_known(v_e_3822_, 1);
v___x_3825_ = lean_mk_io_user_error(v_a_3824_);
v_tag_3826_ = 1;
struct lean_results_1 _res = {v___x_3825_, v_tag_3826_};
return _res;
}
else
{
lean_object* v_a_3827_; uint8_t v_tag_3828_; 
v_a_3827_ = lean_ctor_get(v_e_3822_, 0);
lean_inc(v_a_3827_);
lean_dec_ref_known(v_e_3822_, 1);
v_tag_3828_ = 0;
struct lean_results_1 _res = {v_a_3827_, v_tag_3828_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg___boxed(lean_object* v_e_3829_, lean_object* v_a_3830_){
_start:
{
lean_object* v_res_3831_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v_e_3829_);
v_res_3831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3831_, 0, _res.v0);
}
return v_res_3831_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(lean_object* v_00_u03b1_3832_, lean_object* v_e_3833_){
_start:
{
return l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v_e_3833_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___boxed(lean_object* v_00_u03b1_3837_, lean_object* v_e_3838_, lean_object* v_a_3839_){
_start:
{
lean_object* v_res_3840_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(v_00_u03b1_3837_, v_e_3838_);
v_res_3840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3840_, 0, _res.v0);
}
return v_res_3840_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(lean_object* v_a_3841_, lean_object* v_x_3842_){
_start:
{
if (!lean_is_scalar(v_x_3842_))
{
lean_object* v_key_3844_; lean_object* v_value_3845_; lean_object* v_tail_3846_; uint8_t v___x_3847_; 
v_key_3844_ = lean_ctor_get(v_x_3842_, 0);
v_value_3845_ = lean_ctor_get(v_x_3842_, 1);
v_tail_3846_ = lean_ctor_get(v_x_3842_, 2);
v___x_3847_ = lean_name_eq(v_key_3844_, v_a_3841_);
if (v___x_3847_ == 0)
{
v_x_3842_ = v_tail_3846_;
goto _start;
}
else
{
lean_object* v___x_3849_; 
lean_inc(v_value_3845_);
v___x_3849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3849_, 0, v_value_3845_);
return v___x_3849_;
}
}
else
{
lean_object* v___x_3843_; 
v___x_3843_ = lean_box(0);
return v___x_3843_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg___boxed(lean_object* v_a_3850_, lean_object* v_x_3851_){
_start:
{
lean_object* v_res_3852_; 
v_res_3852_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3850_, v_x_3851_);
lean_dec(v_x_3851_);
lean_dec(v_a_3850_);
return v_res_3852_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(lean_object* v_m_3853_, lean_object* v_a_3854_){
_start:
{
lean_object* v_buckets_3855_; lean_object* v___x_3856_; uint64_t v___y_3858_; 
v_buckets_3855_ = lean_ctor_get(v_m_3853_, 1);
v___x_3856_ = lean_array_get_size(v_buckets_3855_);
if (lean_obj_tag(v_a_3854_) == 0)
{
uint64_t v___x_3872_; 
v___x_3872_ = 1723ULL;
v___y_3858_ = v___x_3872_;
goto v___jp_3857_;
}
else
{
uint64_t v_hash_3873_; 
v_hash_3873_ = lean_ctor_get_uint64(v_a_3854_, sizeof(void*)*2);
v___y_3858_ = v_hash_3873_;
goto v___jp_3857_;
}
v___jp_3857_:
{
uint64_t v___x_3859_; uint64_t v___x_3860_; uint64_t v_fold_3861_; uint64_t v___x_3862_; uint64_t v___x_3863_; uint64_t v___x_3864_; size_t v___x_3865_; size_t v___x_3866_; size_t v___x_3867_; size_t v___x_3868_; size_t v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; 
v___x_3859_ = 32ULL;
v___x_3860_ = lean_uint64_shift_right(v___y_3858_, v___x_3859_);
v_fold_3861_ = lean_uint64_xor(v___y_3858_, v___x_3860_);
v___x_3862_ = 16ULL;
v___x_3863_ = lean_uint64_shift_right(v_fold_3861_, v___x_3862_);
v___x_3864_ = lean_uint64_xor(v_fold_3861_, v___x_3863_);
v___x_3865_ = lean_uint64_to_usize(v___x_3864_);
v___x_3866_ = lean_usize_of_nat(v___x_3856_);
v___x_3867_ = ((size_t)1ULL);
v___x_3868_ = lean_usize_sub(v___x_3866_, v___x_3867_);
v___x_3869_ = lean_usize_land(v___x_3865_, v___x_3868_);
v___x_3870_ = lean_array_uget_borrowed(v_buckets_3855_, v___x_3869_);
v___x_3871_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3854_, v___x_3870_);
return v___x_3871_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg___boxed(lean_object* v_m_3874_, lean_object* v_a_3875_){
_start:
{
lean_object* v_res_3876_; 
v_res_3876_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_m_3874_, v_a_3875_);
lean_dec(v_a_3875_);
lean_dec_ref(v_m_3874_);
return v_res_3876_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkAttributeImplOfEntry(lean_object* v_e_3878_){
_start:
{
lean_object* v___x_3880_; lean_object* v___x_3881_; lean_object* v_builderId_3882_; lean_object* v_ref_3883_; lean_object* v_args_3884_; lean_object* v___x_3885_; 
v___x_3880_ = l_Lean_attributeImplBuilderTableRef;
v___x_3881_ = lean_st_ref_get(v___x_3880_);
v_builderId_3882_ = lean_ctor_get(v_e_3878_, 0);
lean_inc(v_builderId_3882_);
v_ref_3883_ = lean_ctor_get(v_e_3878_, 1);
lean_inc(v_ref_3883_);
v_args_3884_ = lean_ctor_get(v_e_3878_, 2);
lean_inc(v_args_3884_);
lean_dec_ref(v_e_3878_);
v___x_3885_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v___x_3881_, v_builderId_3882_);
lean_dec(v___x_3881_);
if (!lean_is_scalar(v___x_3885_))
{
lean_object* v_val_3894_; lean_object* v___x_3895_; 
lean_dec(v_builderId_3882_);
v_val_3894_ = lean_ctor_get(v___x_3885_, 0);
lean_inc(v_val_3894_);
lean_dec_ref_known(v___x_3885_, 1);
v___x_3895_ = lean_apply_2(v_val_3894_, v_ref_3883_, v_args_3884_);
return l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v___x_3895_);
}
else
{
lean_object* v___x_3886_; uint8_t v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; uint8_t v_tag_3893_; 
lean_dec(v_args_3884_);
lean_dec(v_ref_3883_);
v___x_3886_ = ((lean_object*)(l_Lean_mkAttributeImplOfEntry___closed__0));
v___x_3887_ = 1;
v___x_3888_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_builderId_3882_, v___x_3887_);
v___x_3889_ = lean_string_append(v___x_3886_, v___x_3888_);
lean_dec_ref(v___x_3888_);
v___x_3890_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_3891_ = lean_string_append(v___x_3889_, v___x_3890_);
v___x_3892_ = lean_mk_io_user_error(v___x_3891_);
v_tag_3893_ = 1;
struct lean_results_1 _res = {v___x_3892_, v_tag_3893_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry___boxed(lean_object* v_e_3898_, lean_object* v_a_3899_){
_start:
{
lean_object* v_res_3900_; 
{
struct lean_results_1 _res = l_Lean_mkAttributeImplOfEntry(v_e_3898_);
v_res_3900_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3900_, 0, _res.v0);
}
return v_res_3900_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(lean_object* v_00_u03b2_3901_, lean_object* v_m_3902_, lean_object* v_a_3903_){
_start:
{
lean_object* v___x_3904_; 
v___x_3904_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_m_3902_, v_a_3903_);
return v___x_3904_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___boxed(lean_object* v_00_u03b2_3905_, lean_object* v_m_3906_, lean_object* v_a_3907_){
_start:
{
lean_object* v_res_3908_; 
v_res_3908_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(v_00_u03b2_3905_, v_m_3906_, v_a_3907_);
lean_dec(v_a_3907_);
lean_dec_ref(v_m_3906_);
return v_res_3908_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(lean_object* v_00_u03b2_3909_, lean_object* v_a_3910_, lean_object* v_x_3911_){
_start:
{
lean_object* v___x_3912_; 
v___x_3912_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3910_, v_x_3911_);
return v___x_3912_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3913_, lean_object* v_a_3914_, lean_object* v_x_3915_){
_start:
{
lean_object* v_res_3916_; 
v_res_3916_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(v_00_u03b2_3913_, v_a_3914_, v_x_3915_);
lean_dec(v_x_3915_);
lean_dec(v_a_3914_);
return v_res_3916_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState_default___closed__0(void){
_start:
{
lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; 
v___x_3917_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_3918_ = lean_box(0);
v___x_3919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3919_, 0, v___x_3918_);
lean_ctor_set(v___x_3919_, 1, v___x_3917_);
return v___x_3919_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState_default(void){
_start:
{
lean_object* v___x_3920_; 
v___x_3920_ = lean_obj_once(&l_Lean_instInhabitedAttributeExtensionState_default___closed__0, &l_Lean_instInhabitedAttributeExtensionState_default___closed__0_once, _init_l_Lean_instInhabitedAttributeExtensionState_default___closed__0);
return v___x_3920_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState(void){
_start:
{
lean_object* v___x_3921_; 
v___x_3921_ = l_Lean_instInhabitedAttributeExtensionState_default;
return v___x_3921_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial(){
_start:
{
lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; uint8_t v_tag_3927_; 
v___x_3923_ = l_Lean_attributeMapRef;
v___x_3924_ = lean_st_ref_get(v___x_3923_);
v___x_3925_ = lean_box(0);
v___x_3926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3926_, 0, v___x_3925_);
lean_ctor_set(v___x_3926_, 1, v___x_3924_);
v_tag_3927_ = 0;
struct lean_results_1 _res = {v___x_3926_, v_tag_3927_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed(lean_object* v_a_3928_){
_start:
{
lean_object* v_res_3929_; 
{
struct lean_results_1 _res = l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial();
v_res_3929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3929_, 0, _res.v0);
}
return v_res_3929_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkAttributeImplOfConstantUnsafe(lean_object* v_env_3935_, lean_object* v_opts_3936_, lean_object* v_declName_3937_){
_start:
{
uint8_t v___x_3940_; lean_object* v___x_3941_; 
v___x_3940_ = 0;
v___x_3941_ = l_Lean_Environment_find_x3f(v_env_3935_, v_declName_3937_, v___x_3940_);
if (!lean_is_scalar(v___x_3941_))
{
lean_object* v_val_3949_; lean_object* v___x_3950_; 
v_val_3949_ = lean_ctor_get(v___x_3941_, 0);
lean_inc(v_val_3949_);
lean_dec_ref_known(v___x_3941_, 1);
v___x_3950_ = l_Lean_ConstantInfo_type(v_val_3949_);
lean_dec(v_val_3949_);
if (lean_ptr_tag(v___x_3950_) == 4)
{
lean_object* v_declName_3951_; 
v_declName_3951_ = lean_ctor_get(v___x_3950_, 0);
lean_inc(v_declName_3951_);
lean_dec_ref_known(v___x_3950_, 2);
if (lean_obj_tag(v_declName_3951_) == 1)
{
lean_object* v_pre_3952_; 
v_pre_3952_ = lean_ctor_get(v_declName_3951_, 0);
lean_inc(v_pre_3952_);
if (lean_obj_tag(v_pre_3952_) == 1)
{
lean_object* v_pre_3953_; 
v_pre_3953_ = lean_ctor_get(v_pre_3952_, 0);
if (lean_obj_tag(v_pre_3953_) == 0)
{
lean_object* v_str_3954_; lean_object* v_str_3955_; lean_object* v___x_3956_; uint8_t v___x_3957_; 
v_str_3954_ = lean_ctor_get(v_declName_3951_, 1);
lean_inc_ref(v_str_3954_);
lean_dec_ref_known(v_declName_3951_, 2);
v_str_3955_ = lean_ctor_get(v_pre_3952_, 1);
lean_inc_ref(v_str_3955_);
lean_dec_ref_known(v_pre_3952_, 2);
v___x_3956_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__0));
v___x_3957_ = lean_string_dec_eq(v_str_3955_, v___x_3956_);
lean_dec_ref(v_str_3955_);
if (v___x_3957_ == 0)
{
lean_dec_ref(v_str_3954_);
lean_dec(v_declName_3937_);
goto v___jp_3938_;
}
else
{
lean_object* v___x_3958_; uint8_t v___x_3959_; 
v___x_3958_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__3));
v___x_3959_ = lean_string_dec_eq(v_str_3954_, v___x_3958_);
lean_dec_ref(v_str_3954_);
if (v___x_3959_ == 0)
{
lean_dec(v_declName_3937_);
goto v___jp_3938_;
}
else
{
lean_object* v___y_3960_; uint8_t v___y_3961_; 
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_3935_, v_opts_3936_, v_declName_3937_, v___x_3959_);
v___y_3960_ = _res.v0;
v___y_3961_ = _res.v1;
}
lean_dec(v_declName_3937_);
struct lean_results_1 _res = {v___y_3960_, v___y_3961_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_pre_3952_, 2);
lean_dec_ref_known(v_declName_3951_, 2);
lean_dec(v_declName_3937_);
goto v___jp_3938_;
}
}
else
{
lean_dec_ref_known(v_declName_3951_, 2);
lean_dec(v_pre_3952_);
lean_dec(v_declName_3937_);
goto v___jp_3938_;
}
}
else
{
lean_dec(v_declName_3951_);
lean_dec(v_declName_3937_);
goto v___jp_3938_;
}
}
else
{
lean_dec_ref(v___x_3950_);
lean_dec(v_declName_3937_);
goto v___jp_3938_;
}
}
else
{
lean_object* v___x_3942_; uint8_t v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; uint8_t v_tag_3948_; 
v___x_3942_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__2));
v___x_3943_ = 1;
v___x_3944_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_3937_, v___x_3943_);
v___x_3945_ = lean_string_append(v___x_3942_, v___x_3944_);
lean_dec_ref(v___x_3944_);
v___x_3946_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_3947_ = lean_string_append(v___x_3945_, v___x_3946_);
v_tag_3948_ = 0;
struct lean_results_1 _res = {v___x_3947_, v_tag_3948_};
return _res;
}
v___jp_3938_:
{
lean_object* v___x_3939_; 
v___x_3939_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3939_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3939_);
lean_dec_ref(v___x_3939_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___boxed(lean_object* v_env_3962_, lean_object* v_opts_3963_, lean_object* v_declName_3964_){
_start:
{
lean_object* v_res_3965_; 
{
struct lean_results_1 _res = l_Lean_mkAttributeImplOfConstantUnsafe(v_env_3962_, v_opts_3963_, v_declName_3964_);
v_res_3965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3965_, 0, _res.v0);
}
lean_dec_ref(v_opts_3963_);
lean_dec_ref(v_env_3962_);
return v_res_3965_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(lean_object* v_as_3966_, size_t v_i_3967_, size_t v_stop_3968_, lean_object* v_b_3969_){
_start:
{
uint8_t v___x_3971_; 
v___x_3971_ = lean_usize_dec_eq(v_i_3967_, v_stop_3968_);
if (v___x_3971_ == 0)
{
lean_object* v___x_3972_; lean_object* v___y_3973_; uint8_t v___y_3974_; 
v___x_3972_ = lean_array_uget_borrowed(v_as_3966_, v_i_3967_);
lean_inc(v___x_3972_);
{
struct lean_results_1 _res = l_Lean_mkAttributeImplOfEntry(v___x_3972_);
v___y_3973_ = _res.v0;
v___y_3974_ = _res.v1;
}
if (v___y_3974_ == 0)
{
lean_object* v_toAttributeImplCore_3975_; lean_object* v_name_3976_; lean_object* v___x_3977_; size_t v___x_3978_; size_t v___x_3979_; 
v_toAttributeImplCore_3975_ = lean_ctor_get(v___y_3973_, 0);
v_name_3976_ = lean_ctor_get(v_toAttributeImplCore_3975_, 1);
lean_inc(v_name_3976_);
v___x_3977_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_b_3969_, v_name_3976_, v___y_3973_);
v___x_3978_ = ((size_t)1ULL);
v___x_3979_ = lean_usize_add(v_i_3967_, v___x_3978_);
v_i_3967_ = v___x_3979_;
v_b_3969_ = v___x_3977_;
goto _start;
}
else
{
uint8_t v_tag_3982_; 
lean_dec_ref(v_b_3969_);
v_tag_3982_ = 1;
struct lean_results_1 _res = {v___y_3973_, v_tag_3982_};
return _res;
}
}
else
{
uint8_t v_tag_3983_; 
v_tag_3983_ = 0;
struct lean_results_1 _res = {v_b_3969_, v_tag_3983_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg___boxed(lean_object* v_as_3984_, lean_object* v_i_3985_, lean_object* v_stop_3986_, lean_object* v_b_3987_, lean_object* v___y_3988_){
_start:
{
size_t v_i_boxed_3989_; size_t v_stop_boxed_3990_; lean_object* v_res_3991_; 
v_i_boxed_3989_ = lean_unbox_usize(v_i_3985_);
lean_dec(v_i_3985_);
v_stop_boxed_3990_ = lean_unbox_usize(v_stop_3986_);
lean_dec(v_stop_3986_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v_as_3984_, v_i_boxed_3989_, v_stop_boxed_3990_, v_b_3987_);
v_res_3991_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3991_, 0, _res.v0);
}
lean_dec_ref(v_as_3984_);
return v_res_3991_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(lean_object* v_as_3992_, size_t v_i_3993_, size_t v_stop_3994_, lean_object* v_b_3995_, lean_object* v___y_3996_){
_start:
{
lean_object* v_a_3999_; uint8_t v___x_4004_; 
v___x_4004_ = lean_usize_dec_eq(v_i_3993_, v_stop_3994_);
if (v___x_4004_ == 0)
{
lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; uint8_t v___x_4008_; 
v___x_4005_ = lean_array_uget_borrowed(v_as_3992_, v_i_3993_);
v___x_4006_ = lean_unsigned_to_nat(0u);
v___x_4007_ = lean_array_get_size(v___x_4005_);
v___x_4008_ = lean_nat_dec_lt(v___x_4006_, v___x_4007_);
if (v___x_4008_ == 0)
{
v_a_3999_ = v_b_3995_;
goto v___jp_3998_;
}
else
{
size_t v___x_4009_; size_t v___x_4010_; lean_object* v___y_4011_; uint8_t v___y_4012_; 
v___x_4009_ = ((size_t)0ULL);
v___x_4010_ = lean_usize_of_nat(v___x_4007_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v___x_4005_, v___x_4009_, v___x_4010_, v_b_3995_);
v___y_4011_ = _res.v0;
v___y_4012_ = _res.v1;
}
if (v___y_4012_ == 0)
{
v_a_3999_ = v___y_4011_;
goto v___jp_3998_;
}
else
{
struct lean_results_1 _res = {v___y_4011_, v___y_4012_};
return _res;
}
}
}
else
{
uint8_t v_tag_4013_; 
v_tag_4013_ = 0;
struct lean_results_1 _res = {v_b_3995_, v_tag_4013_};
return _res;
}
v___jp_3998_:
{
size_t v___x_4000_; size_t v___x_4001_; 
v___x_4000_ = ((size_t)1ULL);
v___x_4001_ = lean_usize_add(v_i_3993_, v___x_4000_);
v_i_3993_ = v___x_4001_;
v_b_3995_ = v_a_3999_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1___boxed(lean_object* v_as_4014_, lean_object* v_i_4015_, lean_object* v_stop_4016_, lean_object* v_b_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_){
_start:
{
size_t v_i_boxed_4020_; size_t v_stop_boxed_4021_; lean_object* v_res_4022_; 
v_i_boxed_4020_ = lean_unbox_usize(v_i_4015_);
lean_dec(v_i_4015_);
v_stop_boxed_4021_ = lean_unbox_usize(v_stop_4016_);
lean_dec(v_stop_4016_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(v_as_4014_, v_i_boxed_4020_, v_stop_boxed_4021_, v_b_4017_, v___y_4018_);
v_res_4022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4022_, 0, _res.v0);
}
lean_dec_ref(v___y_4018_);
lean_dec_ref(v_as_4014_);
return v_res_4022_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(lean_object* v_es_4023_, lean_object* v_a_4024_){
_start:
{
lean_object* v_a_4027_; lean_object* v___x_4031_; lean_object* v___x_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; uint8_t v___x_4035_; 
v___x_4031_ = l_Lean_attributeMapRef;
v___x_4032_ = lean_st_ref_get(v___x_4031_);
v___x_4033_ = lean_unsigned_to_nat(0u);
v___x_4034_ = lean_array_get_size(v_es_4023_);
v___x_4035_ = lean_nat_dec_lt(v___x_4033_, v___x_4034_);
if (v___x_4035_ == 0)
{
v_a_4027_ = v___x_4032_;
goto v___jp_4026_;
}
else
{
size_t v___x_4036_; size_t v___x_4037_; lean_object* v___y_4038_; uint8_t v___y_4039_; 
v___x_4036_ = ((size_t)0ULL);
v___x_4037_ = lean_usize_of_nat(v___x_4034_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(v_es_4023_, v___x_4036_, v___x_4037_, v___x_4032_, v_a_4024_);
v___y_4038_ = _res.v0;
v___y_4039_ = _res.v1;
}
if (v___y_4039_ == 0)
{
v_a_4027_ = v___y_4038_;
goto v___jp_4026_;
}
else
{
uint8_t v_tag_4040_; 
v_tag_4040_ = 1;
struct lean_results_1 _res = {v___y_4038_, v_tag_4040_};
return _res;
}
}
v___jp_4026_:
{
lean_object* v___x_4028_; lean_object* v___x_4029_; uint8_t v_tag_4030_; 
v___x_4028_ = lean_box(0);
v___x_4029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4029_, 0, v___x_4028_);
lean_ctor_set(v___x_4029_, 1, v_a_4027_);
v_tag_4030_ = 0;
struct lean_results_1 _res = {v___x_4029_, v_tag_4030_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported___boxed(lean_object* v_es_4041_, lean_object* v_a_4042_, lean_object* v_a_4043_){
_start:
{
lean_object* v_res_4044_; 
{
struct lean_results_1 _res = l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(v_es_4041_, v_a_4042_);
v_res_4044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4044_, 0, _res.v0);
}
lean_dec_ref(v_a_4042_);
lean_dec_ref(v_es_4041_);
return v_res_4044_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(lean_object* v_as_4045_, size_t v_i_4046_, size_t v_stop_4047_, lean_object* v_b_4048_, lean_object* v___y_4049_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v_as_4045_, v_i_4046_, v_stop_4047_, v_b_4048_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___boxed(lean_object* v_as_4053_, lean_object* v_i_4054_, lean_object* v_stop_4055_, lean_object* v_b_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_){
_start:
{
size_t v_i_boxed_4059_; size_t v_stop_boxed_4060_; lean_object* v_res_4061_; 
v_i_boxed_4059_ = lean_unbox_usize(v_i_4054_);
lean_dec(v_i_4054_);
v_stop_boxed_4060_ = lean_unbox_usize(v_stop_4055_);
lean_dec(v_stop_4055_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(v_as_4053_, v_i_boxed_4059_, v_stop_boxed_4060_, v_b_4056_, v___y_4057_);
v_res_4061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4061_, 0, _res.v0);
}
lean_dec_ref(v___y_4057_);
lean_dec_ref(v_as_4053_);
return v_res_4061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_addAttrEntry(lean_object* v_s_4062_, lean_object* v_e_4063_){
_start:
{
lean_object* v_snd_4064_; lean_object* v_toAttributeImplCore_4065_; lean_object* v_fst_4066_; lean_object* v___x_4068_; uint8_t v_isShared_4069_; uint8_t v_isSharedCheck_4084_; 
v_snd_4064_ = lean_ctor_get(v_e_4063_, 1);
lean_inc(v_snd_4064_);
v_toAttributeImplCore_4065_ = lean_ctor_get(v_snd_4064_, 0);
v_fst_4066_ = lean_ctor_get(v_e_4063_, 0);
v_isSharedCheck_4084_ = !lean_is_exclusive(v_e_4063_);
if (v_isSharedCheck_4084_ == 0)
{
lean_object* v_unused_4085_; 
v_unused_4085_ = lean_ctor_get(v_e_4063_, 1);
lean_dec(v_unused_4085_);
v___x_4068_ = v_e_4063_;
v_isShared_4069_ = v_isSharedCheck_4084_;
goto v_resetjp_4067_;
}
else
{
lean_inc(v_fst_4066_);
lean_dec(v_e_4063_);
v___x_4068_ = lean_box(0);
v_isShared_4069_ = v_isSharedCheck_4084_;
goto v_resetjp_4067_;
}
v_resetjp_4067_:
{
lean_object* v_newEntries_4070_; lean_object* v_map_4071_; lean_object* v___x_4073_; uint8_t v_isShared_4074_; uint8_t v_isSharedCheck_4083_; 
v_newEntries_4070_ = lean_ctor_get(v_s_4062_, 0);
v_map_4071_ = lean_ctor_get(v_s_4062_, 1);
v_isSharedCheck_4083_ = !lean_is_exclusive(v_s_4062_);
if (v_isSharedCheck_4083_ == 0)
{
v___x_4073_ = v_s_4062_;
v_isShared_4074_ = v_isSharedCheck_4083_;
goto v_resetjp_4072_;
}
else
{
lean_inc(v_map_4071_);
lean_inc(v_newEntries_4070_);
lean_dec(v_s_4062_);
v___x_4073_ = lean_box(0);
v_isShared_4074_ = v_isSharedCheck_4083_;
goto v_resetjp_4072_;
}
v_resetjp_4072_:
{
lean_object* v_name_4075_; lean_object* v___x_4077_; 
v_name_4075_ = lean_ctor_get(v_toAttributeImplCore_4065_, 1);
lean_inc(v_name_4075_);
if (v_isShared_4069_ == 0)
{
lean_ctor_set_tag(v___x_4068_, 1);
lean_ctor_set(v___x_4068_, 1, v_newEntries_4070_);
v___x_4077_ = v___x_4068_;
goto v_reusejp_4076_;
}
else
{
lean_object* v_reuseFailAlloc_4082_; 
v_reuseFailAlloc_4082_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4082_, 0, v_fst_4066_);
lean_ctor_set(v_reuseFailAlloc_4082_, 1, v_newEntries_4070_);
v___x_4077_ = v_reuseFailAlloc_4082_;
goto v_reusejp_4076_;
}
v_reusejp_4076_:
{
lean_object* v___x_4078_; lean_object* v___x_4080_; 
v___x_4078_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_map_4071_, v_name_4075_, v_snd_4064_);
if (v_isShared_4074_ == 0)
{
lean_ctor_set(v___x_4073_, 1, v___x_4078_);
lean_ctor_set(v___x_4073_, 0, v___x_4077_);
v___x_4080_ = v___x_4073_;
goto v_reusejp_4079_;
}
else
{
lean_object* v_reuseFailAlloc_4081_; 
v_reuseFailAlloc_4081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4081_, 0, v___x_4077_);
lean_ctor_set(v_reuseFailAlloc_4081_, 1, v___x_4078_);
v___x_4080_ = v_reuseFailAlloc_4081_;
goto v_reusejp_4079_;
}
v_reusejp_4079_:
{
return v___x_4080_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_x_4086_, lean_object* v_s_4087_){
_start:
{
lean_object* v_newEntries_4088_; lean_object* v___x_4089_; lean_object* v___x_4090_; lean_object* v___x_4091_; 
v_newEntries_4088_ = lean_ctor_get(v_s_4087_, 0);
lean_inc(v_newEntries_4088_);
lean_dec_ref(v_s_4087_);
v___x_4089_ = l_List_reverse___redArg(v_newEntries_4088_);
v___x_4090_ = lean_array_mk(v___x_4089_);
lean_inc_ref_n(v___x_4090_, 2);
v___x_4091_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4091_, 0, v___x_4090_);
lean_ctor_set(v___x_4091_, 1, v___x_4090_);
lean_ctor_set(v___x_4091_, 2, v___x_4090_);
return v___x_4091_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object* v_x_4092_, lean_object* v_s_4093_){
_start:
{
lean_object* v_res_4094_; 
v_res_4094_ = l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(v_x_4092_, v_s_4093_);
lean_dec_ref(v_x_4092_);
return v_res_4094_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_s_4095_){
_start:
{
lean_object* v_newEntries_4096_; lean_object* v___x_4098_; uint8_t v_isShared_4099_; uint8_t v_isSharedCheck_4107_; 
v_newEntries_4096_ = lean_ctor_get(v_s_4095_, 0);
v_isSharedCheck_4107_ = !lean_is_exclusive(v_s_4095_);
if (v_isSharedCheck_4107_ == 0)
{
lean_object* v_unused_4108_; 
v_unused_4108_ = lean_ctor_get(v_s_4095_, 1);
lean_dec(v_unused_4108_);
v___x_4098_ = v_s_4095_;
v_isShared_4099_ = v_isSharedCheck_4107_;
goto v_resetjp_4097_;
}
else
{
lean_inc(v_newEntries_4096_);
lean_dec(v_s_4095_);
v___x_4098_ = lean_box(0);
v_isShared_4099_ = v_isSharedCheck_4107_;
goto v_resetjp_4097_;
}
v_resetjp_4097_:
{
lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; lean_object* v___x_4105_; 
v___x_4100_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__2___closed__4));
v___x_4101_ = l_List_lengthTR___redArg(v_newEntries_4096_);
lean_dec(v_newEntries_4096_);
v___x_4102_ = l_Nat_reprFast(v___x_4101_);
lean_dec(v___x_4101_);
v___x_4103_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4103_, 0, v___x_4102_);
if (v_isShared_4099_ == 0)
{
lean_ctor_set_tag(v___x_4098_, 5);
lean_ctor_set(v___x_4098_, 1, v___x_4103_);
lean_ctor_set(v___x_4098_, 0, v___x_4100_);
v___x_4105_ = v___x_4098_;
goto v_reusejp_4104_;
}
else
{
lean_object* v_reuseFailAlloc_4106_; 
v_reuseFailAlloc_4106_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4106_, 0, v___x_4100_);
lean_ctor_set(v_reuseFailAlloc_4106_, 1, v___x_4103_);
v___x_4105_ = v_reuseFailAlloc_4106_;
goto v_reusejp_4104_;
}
v_reusejp_4104_:
{
return v___x_4105_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_s_4109_){
_start:
{
lean_object* v_newEntries_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; 
v_newEntries_4110_ = lean_ctor_get(v_s_4109_, 0);
lean_inc(v_newEntries_4110_);
lean_dec_ref(v_s_4109_);
v___x_4111_ = l_List_reverse___redArg(v_newEntries_4110_);
v___x_4112_ = lean_array_mk(v___x_4111_);
return v___x_4112_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_4122_; lean_object* v___x_4123_; lean_object* v___x_4124_; lean_object* v___f_4125_; lean_object* v___f_4126_; lean_object* v___x_4127_; lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v___x_4130_; lean_object* v___x_4131_; 
v___x_4122_ = 0;
v___x_4123_ = lean_box(0);
v___x_4124_ = lean_box(2);
v___f_4125_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___f_4126_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4127_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__6_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4128_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__5_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4129_ = lean_alloc_closure((void*)(l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed), 1, 0);
v___x_4130_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__4_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4131_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_4131_, 0, v___x_4130_);
lean_ctor_set(v___x_4131_, 1, v___x_4129_);
lean_ctor_set(v___x_4131_, 2, v___x_4128_);
lean_ctor_set(v___x_4131_, 3, v___x_4127_);
lean_ctor_set(v___x_4131_, 4, v___f_4126_);
lean_ctor_set(v___x_4131_, 5, v___f_4125_);
lean_ctor_set(v___x_4131_, 6, v___x_4124_);
lean_ctor_set(v___x_4131_, 7, v___x_4123_);
lean_ctor_set_uint8(v___x_4131_, sizeof(void*)*8, v___x_4122_);
lean_ctor_set_uint8(v___x_4131_, sizeof(void*)*8 + 1, v___x_4122_);
return v___x_4131_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_4132_; lean_object* v___x_4133_; lean_object* v___x_4134_; 
v___f_4132_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4133_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_);
v___x_4134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4134_, 0, v___x_4133_);
lean_ctor_set(v___x_4134_, 1, v___f_4132_);
return v___x_4134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4136_; 
v___x_4136_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_);
return l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_4136_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object* v_a_4139_){
_start:
{
lean_object* v_res_4140_; 
{
struct lean_results_1 _res = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_();
v_res_4140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4140_, 0, _res.v0);
}
return v_res_4140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isBuiltinAttribute(lean_object* v_n_4141_){
_start:
{
lean_object* v___x_4143_; lean_object* v___x_4144_; uint8_t v___x_4145_; uint8_t v_tag_4146_; lean_object* v___x_4147_; 
v___x_4143_ = l_Lean_attributeMapRef;
v___x_4144_ = lean_st_ref_get(v___x_4143_);
v___x_4145_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_4144_, v_n_4141_);
lean_dec(v___x_4144_);
v_tag_4146_ = 0;
v___x_4147_ = lean_box(v___x_4145_);
struct lean_results_1 _res = {v___x_4147_, v_tag_4146_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute___boxed(lean_object* v_n_4148_, lean_object* v_a_4149_){
_start:
{
lean_object* v_res_4150_; 
{
struct lean_results_1 _res = l_Lean_isBuiltinAttribute(v_n_4148_);
v_res_4150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4150_, 0, _res.v0);
}
lean_dec(v_n_4148_);
return v_res_4150_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(lean_object* v_x_4151_, lean_object* v_x_4152_){
_start:
{
if (!lean_is_scalar(v_x_4152_))
{
lean_object* v_key_4153_; lean_object* v_tail_4154_; lean_object* v___x_4155_; 
v_key_4153_ = lean_ctor_get(v_x_4152_, 0);
v_tail_4154_ = lean_ctor_get(v_x_4152_, 2);
lean_inc(v_key_4153_);
v___x_4155_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4155_, 0, v_key_4153_);
lean_ctor_set(v___x_4155_, 1, v_x_4151_);
v_x_4151_ = v___x_4155_;
v_x_4152_ = v_tail_4154_;
goto _start;
}
else
{
return v_x_4151_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0___boxed(lean_object* v_x_4157_, lean_object* v_x_4158_){
_start:
{
lean_object* v_res_4159_; 
v_res_4159_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(v_x_4157_, v_x_4158_);
lean_dec(v_x_4158_);
return v_res_4159_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(lean_object* v_as_4160_, size_t v_i_4161_, size_t v_stop_4162_, lean_object* v_b_4163_){
_start:
{
uint8_t v___x_4164_; 
v___x_4164_ = lean_usize_dec_eq(v_i_4161_, v_stop_4162_);
if (v___x_4164_ == 0)
{
lean_object* v___x_4165_; lean_object* v___x_4166_; size_t v___x_4167_; size_t v___x_4168_; 
v___x_4165_ = lean_array_uget_borrowed(v_as_4160_, v_i_4161_);
v___x_4166_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(v_b_4163_, v___x_4165_);
v___x_4167_ = ((size_t)1ULL);
v___x_4168_ = lean_usize_add(v_i_4161_, v___x_4167_);
v_i_4161_ = v___x_4168_;
v_b_4163_ = v___x_4166_;
goto _start;
}
else
{
return v_b_4163_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1___boxed(lean_object* v_as_4170_, lean_object* v_i_4171_, lean_object* v_stop_4172_, lean_object* v_b_4173_){
_start:
{
size_t v_i_boxed_4174_; size_t v_stop_boxed_4175_; lean_object* v_res_4176_; 
v_i_boxed_4174_ = lean_unbox_usize(v_i_4171_);
lean_dec(v_i_4171_);
v_stop_boxed_4175_ = lean_unbox_usize(v_stop_4172_);
lean_dec(v_stop_4172_);
v_res_4176_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_as_4170_, v_i_boxed_4174_, v_stop_boxed_4175_, v_b_4173_);
lean_dec_ref(v_as_4170_);
return v_res_4176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getBuiltinAttributeNames(){
_start:
{
lean_object* v___x_4178_; lean_object* v___x_4179_; lean_object* v_buckets_4180_; lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; uint8_t v___x_4184_; 
v___x_4178_ = l_Lean_attributeMapRef;
v___x_4179_ = lean_st_ref_get(v___x_4178_);
v_buckets_4180_ = lean_ctor_get(v___x_4179_, 1);
lean_inc_ref(v_buckets_4180_);
lean_dec(v___x_4179_);
v___x_4181_ = lean_box(0);
v___x_4182_ = lean_unsigned_to_nat(0u);
v___x_4183_ = lean_array_get_size(v_buckets_4180_);
v___x_4184_ = lean_nat_dec_lt(v___x_4182_, v___x_4183_);
if (v___x_4184_ == 0)
{
uint8_t v_tag_4185_; 
lean_dec_ref(v_buckets_4180_);
v_tag_4185_ = 0;
struct lean_results_1 _res = {v___x_4181_, v_tag_4185_};
return _res;
}
else
{
size_t v___x_4186_; size_t v___x_4187_; lean_object* v___x_4188_; uint8_t v_tag_4189_; 
v___x_4186_ = ((size_t)0ULL);
v___x_4187_ = lean_usize_of_nat(v___x_4183_);
v___x_4188_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_buckets_4180_, v___x_4186_, v___x_4187_, v___x_4181_);
lean_dec_ref(v_buckets_4180_);
v_tag_4189_ = 0;
struct lean_results_1 _res = {v___x_4188_, v_tag_4189_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames___boxed(lean_object* v_a_4190_){
_start:
{
lean_object* v_res_4191_; 
{
struct lean_results_1 _res = l_Lean_getBuiltinAttributeNames();
v_res_4191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4191_, 0, _res.v0);
}
return v_res_4191_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getBuiltinAttributeImpl(lean_object* v_attrName_4193_){
_start:
{
lean_object* v___x_4195_; lean_object* v___x_4196_; lean_object* v___x_4197_; 
v___x_4195_ = l_Lean_attributeMapRef;
v___x_4196_ = lean_st_ref_get(v___x_4195_);
v___x_4197_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v___x_4196_, v_attrName_4193_);
lean_dec(v___x_4196_);
if (!lean_is_scalar(v___x_4197_))
{
lean_object* v_val_4206_; uint8_t v_tag_4207_; 
lean_dec(v_attrName_4193_);
v_val_4206_ = lean_ctor_get(v___x_4197_, 0);
lean_inc(v_val_4206_);
lean_dec_ref_known(v___x_4197_, 1);
v_tag_4207_ = 0;
struct lean_results_1 _res = {v_val_4206_, v_tag_4207_};
return _res;
}
else
{
lean_object* v___x_4198_; uint8_t v___x_4199_; lean_object* v___x_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; uint8_t v_tag_4205_; 
v___x_4198_ = ((lean_object*)(l_Lean_getBuiltinAttributeImpl___closed__0));
v___x_4199_ = 1;
v___x_4200_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4193_, v___x_4199_);
v___x_4201_ = lean_string_append(v___x_4198_, v___x_4200_);
lean_dec_ref(v___x_4200_);
v___x_4202_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4203_ = lean_string_append(v___x_4201_, v___x_4202_);
v___x_4204_ = lean_mk_io_user_error(v___x_4203_);
v_tag_4205_ = 1;
struct lean_results_1 _res = {v___x_4204_, v_tag_4205_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl___boxed(lean_object* v_attrName_4208_, lean_object* v_a_4209_){
_start:
{
lean_object* v_res_4210_; 
{
struct lean_results_1 _res = l_Lean_getBuiltinAttributeImpl(v_attrName_4208_);
v_res_4210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4210_, 0, _res.v0);
}
return v_res_4210_;
}
}
static lean_object* _init_l_Lean_isAttribute___closed__0(void){
_start:
{
lean_object* v___x_4211_; lean_object* v___x_4212_; 
v___x_4211_ = l_Lean_instInhabitedAttributeExtensionState_default;
v___x_4212_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_4211_);
return v___x_4212_;
}
}
LEAN_EXPORT uint8_t l_Lean_isAttribute(lean_object* v_env_4213_, lean_object* v_attrName_4214_){
_start:
{
lean_object* v___x_4215_; lean_object* v_toEnvExtension_4216_; lean_object* v_asyncMode_4217_; lean_object* v___x_4218_; uint8_t v___x_4219_; lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v_state_4222_; lean_object* v_map_4223_; uint8_t v___x_4224_; 
v___x_4215_ = l_Lean_attributeExtension;
v_toEnvExtension_4216_ = lean_ctor_get(v___x_4215_, 0);
v_asyncMode_4217_ = lean_ctor_get(v_toEnvExtension_4216_, 2);
v___x_4218_ = lean_box(0);
v___x_4219_ = 0;
v___x_4220_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4221_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4220_, v_toEnvExtension_4216_, v_env_4213_, v_asyncMode_4217_, v___x_4218_, v___x_4219_);
v_state_4222_ = lean_ctor_get(v___x_4221_, 1);
lean_inc(v_state_4222_);
lean_dec(v___x_4221_);
v_map_4223_ = lean_ctor_get(v_state_4222_, 1);
lean_inc_ref(v_map_4223_);
lean_dec(v_state_4222_);
v___x_4224_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_map_4223_, v_attrName_4214_);
lean_dec_ref(v_map_4223_);
return v___x_4224_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAttribute___boxed(lean_object* v_env_4225_, lean_object* v_attrName_4226_){
_start:
{
uint8_t v_res_4227_; lean_object* v_r_4228_; 
v_res_4227_ = l_Lean_isAttribute(v_env_4225_, v_attrName_4226_);
lean_dec(v_attrName_4226_);
lean_dec_ref(v_env_4225_);
v_r_4228_ = lean_box(v_res_4227_);
return v_r_4228_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeNames(lean_object* v_env_4229_){
_start:
{
lean_object* v___x_4230_; lean_object* v_toEnvExtension_4231_; lean_object* v_asyncMode_4232_; lean_object* v___x_4233_; uint8_t v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v_state_4237_; lean_object* v_map_4238_; lean_object* v_buckets_4239_; lean_object* v___x_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; uint8_t v___x_4243_; 
v___x_4230_ = l_Lean_attributeExtension;
v_toEnvExtension_4231_ = lean_ctor_get(v___x_4230_, 0);
v_asyncMode_4232_ = lean_ctor_get(v_toEnvExtension_4231_, 2);
v___x_4233_ = lean_box(0);
v___x_4234_ = 0;
v___x_4235_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4236_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4235_, v_toEnvExtension_4231_, v_env_4229_, v_asyncMode_4232_, v___x_4233_, v___x_4234_);
v_state_4237_ = lean_ctor_get(v___x_4236_, 1);
lean_inc(v_state_4237_);
lean_dec(v___x_4236_);
v_map_4238_ = lean_ctor_get(v_state_4237_, 1);
lean_inc_ref(v_map_4238_);
lean_dec(v_state_4237_);
v_buckets_4239_ = lean_ctor_get(v_map_4238_, 1);
lean_inc_ref(v_buckets_4239_);
lean_dec_ref(v_map_4238_);
v___x_4240_ = lean_box(0);
v___x_4241_ = lean_unsigned_to_nat(0u);
v___x_4242_ = lean_array_get_size(v_buckets_4239_);
v___x_4243_ = lean_nat_dec_lt(v___x_4241_, v___x_4242_);
if (v___x_4243_ == 0)
{
lean_dec_ref(v_buckets_4239_);
return v___x_4240_;
}
else
{
size_t v___x_4244_; size_t v___x_4245_; lean_object* v___x_4246_; 
v___x_4244_ = ((size_t)0ULL);
v___x_4245_ = lean_usize_of_nat(v___x_4242_);
v___x_4246_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_buckets_4239_, v___x_4244_, v___x_4245_, v___x_4240_);
lean_dec_ref(v_buckets_4239_);
return v___x_4246_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeNames___boxed(lean_object* v_env_4247_){
_start:
{
lean_object* v_res_4248_; 
v_res_4248_ = l_Lean_getAttributeNames(v_env_4247_);
lean_dec_ref(v_env_4247_);
return v_res_4248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getAttributeImpl(lean_object* v_env_4249_, lean_object* v_attrName_4250_){
_start:
{
lean_object* v___x_4251_; lean_object* v_toEnvExtension_4252_; lean_object* v_asyncMode_4253_; lean_object* v___x_4254_; uint8_t v___x_4255_; lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v_state_4258_; lean_object* v_map_4259_; lean_object* v___x_4260_; 
v___x_4251_ = l_Lean_attributeExtension;
v_toEnvExtension_4252_ = lean_ctor_get(v___x_4251_, 0);
v_asyncMode_4253_ = lean_ctor_get(v_toEnvExtension_4252_, 2);
v___x_4254_ = lean_box(0);
v___x_4255_ = 0;
v___x_4256_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4257_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4256_, v_toEnvExtension_4252_, v_env_4249_, v_asyncMode_4253_, v___x_4254_, v___x_4255_);
v_state_4258_ = lean_ctor_get(v___x_4257_, 1);
lean_inc(v_state_4258_);
lean_dec(v___x_4257_);
v_map_4259_ = lean_ctor_get(v_state_4258_, 1);
lean_inc_ref(v_map_4259_);
lean_dec(v_state_4258_);
v___x_4260_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_map_4259_, v_attrName_4250_);
lean_dec_ref(v_map_4259_);
if (!lean_is_scalar(v___x_4260_))
{
lean_object* v_val_4268_; uint8_t v_tag_4269_; 
lean_dec(v_attrName_4250_);
v_val_4268_ = lean_ctor_get(v___x_4260_, 0);
lean_inc(v_val_4268_);
lean_dec_ref_known(v___x_4260_, 1);
v_tag_4269_ = 1;
struct lean_results_1 _res = {v_val_4268_, v_tag_4269_};
return _res;
}
else
{
lean_object* v___x_4261_; uint8_t v___x_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; lean_object* v___x_4265_; lean_object* v___x_4266_; uint8_t v_tag_4267_; 
v___x_4261_ = ((lean_object*)(l_Lean_getBuiltinAttributeImpl___closed__0));
v___x_4262_ = 1;
v___x_4263_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4250_, v___x_4262_);
v___x_4264_ = lean_string_append(v___x_4261_, v___x_4263_);
lean_dec_ref(v___x_4263_);
v___x_4265_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4266_ = lean_string_append(v___x_4264_, v___x_4265_);
v_tag_4267_ = 0;
struct lean_results_1 _res = {v___x_4266_, v_tag_4267_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl___boxed(lean_object* v_env_4270_, lean_object* v_attrName_4271_){
_start:
{
lean_object* v_res_4272_; 
{
struct lean_results_1 _res = l_Lean_getAttributeImpl(v_env_4270_, v_attrName_4271_);
v_res_4272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4272_, 0, _res.v0);
}
lean_dec_ref(v_env_4270_);
return v_res_4272_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___lam__0(lean_object* v_addEntryFn_4273_, lean_object* v___x_4274_, lean_object* v_s_4275_){
_start:
{
lean_object* v_importedEntries_4276_; lean_object* v_state_4277_; lean_object* v___x_4279_; uint8_t v_isShared_4280_; uint8_t v_isSharedCheck_4285_; 
v_importedEntries_4276_ = lean_ctor_get(v_s_4275_, 0);
v_state_4277_ = lean_ctor_get(v_s_4275_, 1);
v_isSharedCheck_4285_ = !lean_is_exclusive(v_s_4275_);
if (v_isSharedCheck_4285_ == 0)
{
v___x_4279_ = v_s_4275_;
v_isShared_4280_ = v_isSharedCheck_4285_;
goto v_resetjp_4278_;
}
else
{
lean_inc(v_state_4277_);
lean_inc(v_importedEntries_4276_);
lean_dec(v_s_4275_);
v___x_4279_ = lean_box(0);
v_isShared_4280_ = v_isSharedCheck_4285_;
goto v_resetjp_4278_;
}
v_resetjp_4278_:
{
lean_object* v_state_4281_; lean_object* v___x_4283_; 
v_state_4281_ = lean_apply_2(v_addEntryFn_4273_, v_state_4277_, v___x_4274_);
if (v_isShared_4280_ == 0)
{
lean_ctor_set(v___x_4279_, 1, v_state_4281_);
v___x_4283_ = v___x_4279_;
goto v_reusejp_4282_;
}
else
{
lean_object* v_reuseFailAlloc_4284_; 
v_reuseFailAlloc_4284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4284_, 0, v_importedEntries_4276_);
lean_ctor_set(v_reuseFailAlloc_4284_, 1, v_state_4281_);
v___x_4283_ = v_reuseFailAlloc_4284_;
goto v_reusejp_4282_;
}
v_reusejp_4282_:
{
return v___x_4283_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerAttributeOfBuilder(lean_object* v_env_4286_, lean_object* v_builderId_4287_, lean_object* v_ref_4288_, lean_object* v_args_4289_){
_start:
{
lean_object* v_entry_4291_; lean_object* v___y_4292_; uint8_t v___y_4293_; 
v_entry_4291_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_entry_4291_, 0, v_builderId_4287_);
lean_ctor_set(v_entry_4291_, 1, v_ref_4288_);
lean_ctor_set(v_entry_4291_, 2, v_args_4289_);
lean_inc_ref(v_entry_4291_);
{
struct lean_results_1 _res = l_Lean_mkAttributeImplOfEntry(v_entry_4291_);
v___y_4292_ = _res.v0;
v___y_4293_ = _res.v1;
}
if (v___y_4293_ == 0)
{
lean_object* v_toAttributeImplCore_4294_; lean_object* v_name_4295_; uint8_t v___x_4296_; 
v_toAttributeImplCore_4294_ = lean_ctor_get(v___y_4292_, 0);
v_name_4295_ = lean_ctor_get(v_toAttributeImplCore_4294_, 1);
v___x_4296_ = l_Lean_isAttribute(v_env_4286_, v_name_4295_);
if (v___x_4296_ == 0)
{
lean_object* v___x_4297_; lean_object* v_toEnvExtension_4298_; lean_object* v_addEntryFn_4299_; lean_object* v_asyncMode_4300_; uint8_t v_logWrites_4301_; lean_object* v___x_4302_; lean_object* v___f_4303_; lean_object* v___x_4304_; uint8_t v___x_4305_; 
v___x_4297_ = l_Lean_attributeExtension;
v_toEnvExtension_4298_ = lean_ctor_get(v___x_4297_, 0);
v_addEntryFn_4299_ = lean_ctor_get(v___x_4297_, 3);
v_asyncMode_4300_ = lean_ctor_get(v_toEnvExtension_4298_, 2);
v_logWrites_4301_ = lean_ctor_get_uint8(v_toEnvExtension_4298_, sizeof(void*)*6);
v___x_4302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4302_, 0, v_entry_4291_);
lean_ctor_set(v___x_4302_, 1, v___y_4292_);
lean_inc(v_addEntryFn_4299_);
v___f_4303_ = lean_alloc_closure((void*)(l_Lean_registerAttributeOfBuilder___lam__0), 3, 2);
lean_closure_set(v___f_4303_, 0, v_addEntryFn_4299_);
lean_closure_set(v___f_4303_, 1, v___x_4302_);
v___x_4304_ = lean_box(0);
v___x_4305_ = 1;
if (v_logWrites_4301_ == 0)
{
lean_object* v___x_4306_; uint8_t v_tag_4307_; 
lean_inc_ref(v_toEnvExtension_4298_);
v___x_4306_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4298_, v_env_4286_, v___f_4303_, v_asyncMode_4300_, v___x_4304_, v___x_4305_);
v_tag_4307_ = 0;
struct lean_results_1 _res = {v___x_4306_, v_tag_4307_};
return _res;
}
else
{
lean_object* v___x_4308_; lean_object* v___x_4309_; uint8_t v_tag_4310_; 
lean_inc_ref_n(v_toEnvExtension_4298_, 2);
v___x_4308_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4298_, v_env_4286_);
lean_dec_ref(v_env_4286_);
v___x_4309_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4298_, v___x_4308_, v___f_4303_, v_asyncMode_4300_, v___x_4304_, v___x_4305_);
v_tag_4310_ = 0;
struct lean_results_1 _res = {v___x_4309_, v_tag_4310_};
return _res;
}
}
else
{
lean_object* v___x_4311_; lean_object* v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; uint8_t v_tag_4317_; 
lean_inc(v_name_4295_);
lean_dec(v___y_4292_);
lean_dec_ref_known(v_entry_4291_, 3);
lean_dec_ref(v_env_4286_);
v___x_4311_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__2));
v___x_4312_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4295_, v___x_4296_);
v___x_4313_ = lean_string_append(v___x_4311_, v___x_4312_);
lean_dec_ref(v___x_4312_);
v___x_4314_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__3));
v___x_4315_ = lean_string_append(v___x_4313_, v___x_4314_);
v___x_4316_ = lean_mk_io_user_error(v___x_4315_);
v_tag_4317_ = 1;
struct lean_results_1 _res = {v___x_4316_, v_tag_4317_};
return _res;
}
}
else
{
uint8_t v_tag_4318_; 
lean_dec_ref_known(v_entry_4291_, 3);
lean_dec_ref(v_env_4286_);
v_tag_4318_ = 1;
struct lean_results_1 _res = {v___y_4292_, v_tag_4318_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___boxed(lean_object* v_env_4319_, lean_object* v_builderId_4320_, lean_object* v_ref_4321_, lean_object* v_args_4322_, lean_object* v_a_4323_){
_start:
{
lean_object* v_res_4324_; 
{
struct lean_results_1 _res = l_Lean_registerAttributeOfBuilder(v_env_4319_, v_builderId_4320_, v_ref_4321_, v_args_4322_);
v_res_4324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4324_, 0, _res.v0);
}
return v_res_4324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(lean_object* v_x_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_){
_start:
{
if (lean_ptr_tag(v_x_4325_) == 0)
{
lean_object* v_a_4329_; lean_object* v___x_4330_; 
v_a_4329_ = lean_ctor_get(v_x_4325_, 0);
lean_inc(v_a_4329_);
lean_dec_ref_known(v_x_4325_, 1);
v___x_4330_ = l_Lean_stringToMessageData(v_a_4329_);
return l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_4330_, v___y_4326_, v___y_4327_);
}
else
{
lean_object* v_a_4333_; uint8_t v_tag_4334_; 
v_a_4333_ = lean_ctor_get(v_x_4325_, 0);
lean_inc(v_a_4333_);
lean_dec_ref_known(v_x_4325_, 1);
v_tag_4334_ = 0;
struct lean_results_1 _res = {v_a_4333_, v_tag_4334_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg___boxed(lean_object* v_x_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_){
_start:
{
lean_object* v_res_4339_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v_x_4335_, v___y_4336_, v___y_4337_);
v_res_4339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4339_, 0, _res.v0);
}
lean_dec(v___y_4337_);
lean_dec_ref(v___y_4336_);
return v_res_4339_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_add(lean_object* v_declName_4340_, lean_object* v_attrName_4341_, lean_object* v_stx_4342_, uint8_t v_kind_4343_, lean_object* v_a_4344_, lean_object* v_a_4345_){
_start:
{
lean_object* v___x_4347_; lean_object* v_env_4348_; lean_object* v___x_4349_; lean_object* v___y_4350_; uint8_t v___y_4351_; 
v___x_4347_ = lean_st_ref_get(v_a_4345_);
v_env_4348_ = lean_ctor_get(v___x_4347_, 0);
lean_inc_ref(v_env_4348_);
lean_dec(v___x_4347_);
{
struct lean_results_1 _res = l_Lean_getAttributeImpl(v_env_4348_, v_attrName_4341_);
v___x_4349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4349_, 0, _res.v0);
}
lean_dec_ref(v_env_4348_);
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v___x_4349_, v_a_4344_, v_a_4345_);
v___y_4350_ = _res.v0;
v___y_4351_ = _res.v1;
}
if (v___y_4351_ == 0)
{
lean_object* v_add_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; 
v_add_4352_ = lean_ctor_get(v___y_4350_, 1);
lean_inc_ref(v_add_4352_);
lean_dec(v___y_4350_);
v___x_4353_ = lean_box(v_kind_4343_);
lean_inc(v_a_4345_);
lean_inc_ref(v_a_4344_);
v___x_4354_ = lean_apply_6(v_add_4352_, v_declName_4340_, v_stx_4342_, v___x_4353_, v_a_4344_, v_a_4345_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4354_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4354_);
lean_dec_ref(v___x_4354_);
return _res;
}
else
{
uint8_t v_tag_4355_; 
lean_dec(v_stx_4342_);
lean_dec(v_declName_4340_);
v_tag_4355_ = 1;
struct lean_results_1 _res = {v___y_4350_, v_tag_4355_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_add___boxed(lean_object* v_declName_4356_, lean_object* v_attrName_4357_, lean_object* v_stx_4358_, lean_object* v_kind_4359_, lean_object* v_a_4360_, lean_object* v_a_4361_, lean_object* v_a_4362_){
_start:
{
uint8_t v_kind_boxed_4363_; lean_object* v_res_4364_; 
v_kind_boxed_4363_ = lean_unbox(v_kind_4359_);
{
struct lean_results_1 _res = l_Lean_Attribute_add(v_declName_4356_, v_attrName_4357_, v_stx_4358_, v_kind_boxed_4363_, v_a_4360_, v_a_4361_);
v_res_4364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4364_, 0, _res.v0);
}
lean_dec(v_a_4361_);
lean_dec_ref(v_a_4360_);
return v_res_4364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(lean_object* v_00_u03b1_4365_, lean_object* v_x_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_){
_start:
{
return l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v_x_4366_, v___y_4367_, v___y_4368_);
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___boxed(lean_object* v_00_u03b1_4372_, lean_object* v_x_4373_, lean_object* v___y_4374_, lean_object* v___y_4375_, lean_object* v___y_4376_){
_start:
{
lean_object* v_res_4377_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(v_00_u03b1_4372_, v_x_4373_, v___y_4374_, v___y_4375_);
v_res_4377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4377_, 0, _res.v0);
}
lean_dec(v___y_4375_);
lean_dec_ref(v___y_4374_);
return v_res_4377_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Attribute_erase(lean_object* v_declName_4378_, lean_object* v_attrName_4379_, lean_object* v_a_4380_, lean_object* v_a_4381_){
_start:
{
lean_object* v___x_4383_; lean_object* v_env_4384_; lean_object* v___x_4385_; lean_object* v___y_4386_; uint8_t v___y_4387_; 
v___x_4383_ = lean_st_ref_get(v_a_4381_);
v_env_4384_ = lean_ctor_get(v___x_4383_, 0);
lean_inc_ref(v_env_4384_);
lean_dec(v___x_4383_);
{
struct lean_results_1 _res = l_Lean_getAttributeImpl(v_env_4384_, v_attrName_4379_);
v___x_4385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4385_, 0, _res.v0);
}
lean_dec_ref(v_env_4384_);
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v___x_4385_, v_a_4380_, v_a_4381_);
v___y_4386_ = _res.v0;
v___y_4387_ = _res.v1;
}
if (v___y_4387_ == 0)
{
lean_object* v_erase_4388_; lean_object* v___x_4389_; 
v_erase_4388_ = lean_ctor_get(v___y_4386_, 2);
lean_inc_ref(v_erase_4388_);
lean_dec(v___y_4386_);
lean_inc(v_a_4381_);
lean_inc_ref(v_a_4380_);
v___x_4389_ = lean_apply_4(v_erase_4388_, v_declName_4378_, v_a_4380_, v_a_4381_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4389_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4389_);
lean_dec_ref(v___x_4389_);
return _res;
}
else
{
uint8_t v_tag_4390_; 
lean_dec(v_declName_4378_);
v_tag_4390_ = 1;
struct lean_results_1 _res = {v___y_4386_, v_tag_4390_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_erase___boxed(lean_object* v_declName_4391_, lean_object* v_attrName_4392_, lean_object* v_a_4393_, lean_object* v_a_4394_, lean_object* v_a_4395_){
_start:
{
lean_object* v_res_4396_; 
{
struct lean_results_1 _res = l_Lean_Attribute_erase(v_declName_4391_, v_attrName_4392_, v_a_4393_, v_a_4394_);
v_res_4396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4396_, 0, _res.v0);
}
lean_dec(v_a_4394_);
lean_dec_ref(v_a_4393_);
return v_res_4396_;
}
}
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___lam__0(lean_object* v___y_4397_, lean_object* v_ps_4398_){
_start:
{
lean_object* v_importedEntries_4399_; lean_object* v___x_4401_; uint8_t v_isShared_4402_; uint8_t v_isSharedCheck_4406_; 
v_importedEntries_4399_ = lean_ctor_get(v_ps_4398_, 0);
v_isSharedCheck_4406_ = !lean_is_exclusive(v_ps_4398_);
if (v_isSharedCheck_4406_ == 0)
{
lean_object* v_unused_4407_; 
v_unused_4407_ = lean_ctor_get(v_ps_4398_, 1);
lean_dec(v_unused_4407_);
v___x_4401_ = v_ps_4398_;
v_isShared_4402_ = v_isSharedCheck_4406_;
goto v_resetjp_4400_;
}
else
{
lean_inc(v_importedEntries_4399_);
lean_dec(v_ps_4398_);
v___x_4401_ = lean_box(0);
v_isShared_4402_ = v_isSharedCheck_4406_;
goto v_resetjp_4400_;
}
v_resetjp_4400_:
{
lean_object* v___x_4404_; 
if (v_isShared_4402_ == 0)
{
lean_ctor_set(v___x_4401_, 1, v___y_4397_);
v___x_4404_ = v___x_4401_;
goto v_reusejp_4403_;
}
else
{
lean_object* v_reuseFailAlloc_4405_; 
v_reuseFailAlloc_4405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4405_, 0, v_importedEntries_4399_);
lean_ctor_set(v_reuseFailAlloc_4405_, 1, v___y_4397_);
v___x_4404_ = v_reuseFailAlloc_4405_;
goto v_reusejp_4403_;
}
v_reusejp_4403_:
{
return v___x_4404_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(lean_object* v_x_4408_, lean_object* v_x_4409_){
_start:
{
if (!lean_is_scalar(v_x_4409_))
{
lean_object* v_key_4410_; lean_object* v_value_4411_; lean_object* v_tail_4412_; lean_object* v_newEntries_4413_; lean_object* v_map_4414_; uint8_t v___x_4415_; 
v_key_4410_ = lean_ctor_get(v_x_4409_, 0);
lean_inc(v_key_4410_);
v_value_4411_ = lean_ctor_get(v_x_4409_, 1);
lean_inc(v_value_4411_);
v_tail_4412_ = lean_ctor_get(v_x_4409_, 2);
lean_inc(v_tail_4412_);
lean_dec_ref_known(v_x_4409_, 3);
v_newEntries_4413_ = lean_ctor_get(v_x_4408_, 0);
v_map_4414_ = lean_ctor_get(v_x_4408_, 1);
v___x_4415_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_map_4414_, v_key_4410_);
if (v___x_4415_ == 0)
{
lean_object* v___x_4417_; uint8_t v_isShared_4418_; uint8_t v_isSharedCheck_4424_; 
lean_inc_ref(v_map_4414_);
lean_inc(v_newEntries_4413_);
v_isSharedCheck_4424_ = !lean_is_exclusive(v_x_4408_);
if (v_isSharedCheck_4424_ == 0)
{
lean_object* v_unused_4425_; lean_object* v_unused_4426_; 
v_unused_4425_ = lean_ctor_get(v_x_4408_, 1);
lean_dec(v_unused_4425_);
v_unused_4426_ = lean_ctor_get(v_x_4408_, 0);
lean_dec(v_unused_4426_);
v___x_4417_ = v_x_4408_;
v_isShared_4418_ = v_isSharedCheck_4424_;
goto v_resetjp_4416_;
}
else
{
lean_dec(v_x_4408_);
v___x_4417_ = lean_box(0);
v_isShared_4418_ = v_isSharedCheck_4424_;
goto v_resetjp_4416_;
}
v_resetjp_4416_:
{
lean_object* v___x_4419_; lean_object* v___x_4421_; 
v___x_4419_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_map_4414_, v_key_4410_, v_value_4411_);
if (v_isShared_4418_ == 0)
{
lean_ctor_set(v___x_4417_, 1, v___x_4419_);
v___x_4421_ = v___x_4417_;
goto v_reusejp_4420_;
}
else
{
lean_object* v_reuseFailAlloc_4423_; 
v_reuseFailAlloc_4423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4423_, 0, v_newEntries_4413_);
lean_ctor_set(v_reuseFailAlloc_4423_, 1, v___x_4419_);
v___x_4421_ = v_reuseFailAlloc_4423_;
goto v_reusejp_4420_;
}
v_reusejp_4420_:
{
v_x_4408_ = v___x_4421_;
v_x_4409_ = v_tail_4412_;
goto _start;
}
}
}
else
{
lean_dec(v_value_4411_);
lean_dec(v_key_4410_);
v_x_4409_ = v_tail_4412_;
goto _start;
}
}
else
{
return v_x_4408_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(lean_object* v_as_4428_, size_t v_i_4429_, size_t v_stop_4430_, lean_object* v_b_4431_){
_start:
{
uint8_t v___x_4432_; 
v___x_4432_ = lean_usize_dec_eq(v_i_4429_, v_stop_4430_);
if (v___x_4432_ == 0)
{
lean_object* v___x_4433_; lean_object* v___x_4434_; size_t v___x_4435_; size_t v___x_4436_; 
v___x_4433_ = lean_array_uget_borrowed(v_as_4428_, v_i_4429_);
lean_inc(v___x_4433_);
v___x_4434_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(v_b_4431_, v___x_4433_);
v___x_4435_ = ((size_t)1ULL);
v___x_4436_ = lean_usize_add(v_i_4429_, v___x_4435_);
v_i_4429_ = v___x_4436_;
v_b_4431_ = v___x_4434_;
goto _start;
}
else
{
return v_b_4431_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1___boxed(lean_object* v_as_4438_, lean_object* v_i_4439_, lean_object* v_stop_4440_, lean_object* v_b_4441_){
_start:
{
size_t v_i_boxed_4442_; size_t v_stop_boxed_4443_; lean_object* v_res_4444_; 
v_i_boxed_4442_ = lean_unbox_usize(v_i_4439_);
lean_dec(v_i_4439_);
v_stop_boxed_4443_ = lean_unbox_usize(v_stop_4440_);
lean_dec(v_stop_4440_);
v_res_4444_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(v_as_4438_, v_i_boxed_4442_, v_stop_boxed_4443_, v_b_4441_);
lean_dec_ref(v_as_4438_);
return v_res_4444_;
}
}
LEAN_EXPORT lean_object* lean_update_env_attributes(lean_object* v_env_4445_){
_start:
{
lean_object* v___x_4447_; lean_object* v___x_4448_; lean_object* v___x_4449_; lean_object* v_toEnvExtension_4450_; lean_object* v_asyncMode_4451_; uint8_t v_logWrites_4452_; lean_object* v___y_4454_; lean_object* v___x_4463_; uint8_t v___x_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v_state_4467_; lean_object* v_buckets_4468_; lean_object* v___x_4469_; lean_object* v___x_4470_; uint8_t v___x_4471_; 
v___x_4447_ = l_Lean_attributeMapRef;
v___x_4448_ = lean_st_ref_get(v___x_4447_);
v___x_4449_ = l_Lean_attributeExtension;
v_toEnvExtension_4450_ = lean_ctor_get(v___x_4449_, 0);
v_asyncMode_4451_ = lean_ctor_get(v_toEnvExtension_4450_, 2);
v_logWrites_4452_ = lean_ctor_get_uint8(v_toEnvExtension_4450_, sizeof(void*)*6);
v___x_4463_ = lean_box(0);
v___x_4464_ = 0;
v___x_4465_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4466_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4465_, v_toEnvExtension_4450_, v_env_4445_, v_asyncMode_4451_, v___x_4463_, v___x_4464_);
v_state_4467_ = lean_ctor_get(v___x_4466_, 1);
lean_inc(v_state_4467_);
lean_dec(v___x_4466_);
v_buckets_4468_ = lean_ctor_get(v___x_4448_, 1);
lean_inc_ref(v_buckets_4468_);
lean_dec(v___x_4448_);
v___x_4469_ = lean_unsigned_to_nat(0u);
v___x_4470_ = lean_array_get_size(v_buckets_4468_);
v___x_4471_ = lean_nat_dec_lt(v___x_4469_, v___x_4470_);
if (v___x_4471_ == 0)
{
lean_dec_ref(v_buckets_4468_);
v___y_4454_ = v_state_4467_;
goto v___jp_4453_;
}
else
{
size_t v___x_4472_; size_t v___x_4473_; lean_object* v___x_4474_; 
v___x_4472_ = ((size_t)0ULL);
v___x_4473_ = lean_usize_of_nat(v___x_4470_);
v___x_4474_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(v_buckets_4468_, v___x_4472_, v___x_4473_, v_state_4467_);
lean_dec_ref(v_buckets_4468_);
v___y_4454_ = v___x_4474_;
goto v___jp_4453_;
}
v___jp_4453_:
{
lean_object* v___f_4455_; lean_object* v___x_4456_; uint8_t v___x_4457_; 
v___f_4455_ = lean_alloc_closure((void*)(l_Lean_updateEnvAttributesImpl___lam__0), 2, 1);
lean_closure_set(v___f_4455_, 0, v___y_4454_);
v___x_4456_ = lean_box(0);
v___x_4457_ = 1;
if (v_logWrites_4452_ == 0)
{
lean_object* v___x_4458_; lean_object* v___x_4459_; 
lean_inc_ref(v_toEnvExtension_4450_);
v___x_4458_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4450_, v_env_4445_, v___f_4455_, v_asyncMode_4451_, v___x_4456_, v___x_4457_);
v___x_4459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4459_, 0, v___x_4458_);
return v___x_4459_;
}
else
{
lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; 
lean_inc_ref_n(v_toEnvExtension_4450_, 2);
v___x_4460_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4450_, v_env_4445_);
lean_dec_ref(v_env_4445_);
v___x_4461_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4450_, v___x_4460_, v___f_4455_, v_asyncMode_4451_, v___x_4456_, v___x_4457_);
v___x_4462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4462_, 0, v___x_4461_);
return v___x_4462_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___boxed(lean_object* v_env_4475_, lean_object* v_a_4476_){
_start:
{
lean_object* v_res_4477_; 
v_res_4477_ = lean_update_env_attributes(v_env_4475_);
return v_res_4477_;
}
}
LEAN_EXPORT lean_object* lean_get_num_attributes(){
_start:
{
lean_object* v___x_4479_; lean_object* v___x_4480_; lean_object* v_size_4481_; lean_object* v___x_4482_; 
v___x_4479_ = l_Lean_attributeMapRef;
v___x_4480_ = lean_st_ref_get(v___x_4479_);
v_size_4481_ = lean_ctor_get(v___x_4480_, 0);
lean_inc(v_size_4481_);
lean_dec(v___x_4480_);
v___x_4482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4482_, 0, v_size_4481_);
return v___x_4482_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNumBuiltinAttributesImpl___boxed(lean_object* v_a_4483_){
_start:
{
lean_object* v_res_4484_; 
v_res_4484_ = lean_get_num_attributes();
return v_res_4484_;
}
}
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_MetaAttr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Attributes(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_MetaAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedAttributeApplicationTime_default = _init_l_Lean_instInhabitedAttributeApplicationTime_default();
l_Lean_instInhabitedAttributeApplicationTime = _init_l_Lean_instInhabitedAttributeApplicationTime();
l_Lean_instInhabitedAttributeKind_default = _init_l_Lean_instInhabitedAttributeKind_default();
l_Lean_instInhabitedAttributeKind = _init_l_Lean_instInhabitedAttributeKind();
res = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_attributeMapRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_attributeMapRef);
lean_dec_ref(res);
res = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_automationAttrsRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_automationAttrsRef);
lean_dec_ref(res);
l_Lean_instInhabitedTagAttribute_default = _init_l_Lean_instInhabitedTagAttribute_default();
lean_mark_persistent(l_Lean_instInhabitedTagAttribute_default);
l_Lean_instInhabitedTagAttribute = _init_l_Lean_instInhabitedTagAttribute();
lean_mark_persistent(l_Lean_instInhabitedTagAttribute);
res = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_attributeImplBuilderTableRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_attributeImplBuilderTableRef);
lean_dec_ref(res);
l_Lean_instInhabitedAttributeExtensionState_default = _init_l_Lean_instInhabitedAttributeExtensionState_default();
lean_mark_persistent(l_Lean_instInhabitedAttributeExtensionState_default);
l_Lean_instInhabitedAttributeExtensionState = _init_l_Lean_instInhabitedAttributeExtensionState();
lean_mark_persistent(l_Lean_instInhabitedAttributeExtensionState);
res = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_attributeExtension = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_attributeExtension);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Attributes(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_AttributeImplCore_ref___autoParam = _init_l_Lean_AttributeImplCore_ref___autoParam();
lean_mark_persistent(l_Lean_AttributeImplCore_ref___autoParam);
l_Lean_registerTagAttribute___auto__1 = _init_l_Lean_registerTagAttribute___auto__1();
lean_mark_persistent(l_Lean_registerTagAttribute___auto__1);
l_Lean_registerEnumAttributes___auto__1 = _init_l_Lean_registerEnumAttributes___auto__1();
lean_mark_persistent(l_Lean_registerEnumAttributes___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_CoreM(uint8_t builtin);
lean_object* initialize_Lean_Compiler_MetaAttr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Attributes(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_MetaAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Attributes(builtin);
}
#ifdef __cplusplus
}
#endif
