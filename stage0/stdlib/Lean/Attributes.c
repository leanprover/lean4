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
lean_object* l_Lean_registerPersistentEnvExtensionUnsafe___redArg(lean_object*);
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
lean_object* l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Array_reverse___redArg(lean_object*);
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
uint8_t l_Lean_EnvExtension_asyncMayModify___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_asyncPrefix_x3f(lean_object*);
extern lean_object* l_Lean_ResolveName_backward_privateInPublic_warn;
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Syntax_isNatLit_x3f(lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_addParenHeuristic(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_instMonadLiftImportMAttrM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Attribute `["};
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__0 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1;
static const lean_string_object l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` cannot be erased"};
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__2 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3;
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT const lean_object* l_Lean_instInhabitedAttributeImpl = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__3_value;
static lean_once_cell_t l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_registerBuiltinAttribute(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_automationAttrsRef;
LEAN_EXPORT lean_object* l_Lean_registerAutomationAttr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerAutomationAttr___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isAutomationAttr(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isAutomationAttr___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isAutomationAttrGuardedBy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isAutomationAttrGuardedBy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_ensureNoArgs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Attribute_Builtin_getIdent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "Unexpected attribute argument: Expected identifier, but found"};
static const lean_object* l_Lean_Attribute_Builtin_getIdent___closed__0 = (const lean_object*)&l_Lean_Attribute_Builtin_getIdent___closed__0_value;
static lean_once_cell_t l_Lean_Attribute_Builtin_getIdent___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Attribute_Builtin_getIdent___closed__1;
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getAttrParamOptPrio___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "Unexpected attribute argument: Expected a priority, but found"};
static const lean_object* l_Lean_getAttrParamOptPrio___closed__0 = (const lean_object*)&l_Lean_getAttrParamOptPrio___closed__0_value;
static lean_once_cell_t l_Lean_getAttrParamOptPrio___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getAttrParamOptPrio___closed__1;
LEAN_EXPORT lean_object* l_Lean_getAttrParamOptPrio(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAttrParamOptPrio___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Attribute_Builtin_getPrio___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "Unexpected attribute argument: Expected an optional priority, but found"};
static const lean_object* l_Lean_Attribute_Builtin_getPrio___closed__0 = (const lean_object*)&l_Lean_Attribute_Builtin_getPrio___closed__0_value;
static lean_once_cell_t l_Lean_Attribute_Builtin_getPrio___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Attribute_Builtin_getPrio___closed__1;
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getPrio(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Private declaration `"};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__0 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1;
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 167, .m_capacity = 167, .m_length = 166, .m_data = "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning."};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__2 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ensureAttrDeclIsPublic___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "` must be public"};
static const lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0___closed__0 = (const lean_object*)&l_Lean_ensureAttrDeclIsPublic___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ensureAttrDeclIsMeta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` must be marked as `meta`"};
static const lean_object* l_Lean_ensureAttrDeclIsMeta___closed__0 = (const lean_object*)&l_Lean_ensureAttrDeclIsMeta___closed__0_value;
static lean_once_cell_t l_Lean_ensureAttrDeclIsMeta___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureAttrDeclIsMeta___closed__1;
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsMeta(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsMeta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instInhabitedTagAttribute_default___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "(`Inhabited.default` for `IO.Error`)"};
static const lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0___closed__0 = (const lean_object*)&l_Lean_instInhabitedTagAttribute_default___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l_Lean_instInhabitedTagAttribute_default___lam__0___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1 = (const lean_object*)&l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__6(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg(lean_object*, uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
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
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_attributeImplBuilderTableRef;
static const lean_string_object l_Lean_registerAttributeImplBuilder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Attribute implementation builder `"};
static const lean_object* l_Lean_registerAttributeImplBuilder___closed__0 = (const lean_object*)&l_Lean_registerAttributeImplBuilder___closed__0_value;
static const lean_string_object l_Lean_registerAttributeImplBuilder___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "` has already been declared"};
static const lean_object* l_Lean_registerAttributeImplBuilder___closed__1 = (const lean_object*)&l_Lean_registerAttributeImplBuilder___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkAttributeImplOfEntry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Unknown attribute implementation builder `"};
static const lean_object* l_Lean_mkAttributeImplOfEntry___closed__0 = (const lean_object*)&l_Lean_mkAttributeImplOfEntry___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instInhabitedAttributeExtensionState_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedAttributeExtensionState_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeExtensionState_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeExtensionState;
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial();
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed(lean_object*);
static const lean_string_object l_Lean_mkAttributeImplOfConstantUnsafe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 104, .m_capacity = 104, .m_length = 103, .m_data = "Unexpected attribute implementation type: `{.ofConstName declName}` is not of type `Lean.AttributeImpl`"};
static const lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___closed__0 = (const lean_object*)&l_Lean_mkAttributeImplOfConstantUnsafe___closed__0_value;
static const lean_ctor_object l_Lean_mkAttributeImplOfConstantUnsafe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_mkAttributeImplOfConstantUnsafe___closed__0_value)}};
static const lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___closed__1 = (const lean_object*)&l_Lean_mkAttributeImplOfConstantUnsafe___closed__1_value;
static const lean_string_object l_Lean_mkAttributeImplOfConstantUnsafe___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___closed__2 = (const lean_object*)&l_Lean_mkAttributeImplOfConstantUnsafe___closed__2_value;
static const lean_string_object l_Lean_mkAttributeImplOfConstantUnsafe___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "AttributeImpl"};
static const lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___closed__3 = (const lean_object*)&l_Lean_mkAttributeImplOfConstantUnsafe___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_attributeExtension;
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute(lean_object*);
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames();
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames___boxed(lean_object*);
static const lean_string_object l_Lean_getBuiltinAttributeImpl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Unknown attribute `"};
static const lean_object* l_Lean_getBuiltinAttributeImpl___closed__0 = (const lean_object*)&l_Lean_getBuiltinAttributeImpl___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_isAttribute___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isAttribute___closed__0;
LEAN_EXPORT uint8_t l_Lean_isAttribute(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isAttribute___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAttributeNames(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAttributeNames___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_add(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_add___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Attribute_erase(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_instMonadLiftImportMAttrM___lam__0(lean_object* v_00_u03b1_78_, lean_object* v_x_79_, lean_object* v___y_80_, lean_object* v___y_81_){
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
lean_object* v_a_89_; lean_object* v___x_91_; uint8_t v_isShared_92_; uint8_t v_isSharedCheck_96_; 
v_a_89_ = lean_ctor_get(v___x_88_, 0);
v_isSharedCheck_96_ = !lean_is_exclusive(v___x_88_);
if (v_isSharedCheck_96_ == 0)
{
v___x_91_ = v___x_88_;
v_isShared_92_ = v_isSharedCheck_96_;
goto v_resetjp_90_;
}
else
{
lean_inc(v_a_89_);
lean_dec(v___x_88_);
v___x_91_ = lean_box(0);
v_isShared_92_ = v_isSharedCheck_96_;
goto v_resetjp_90_;
}
v_resetjp_90_:
{
lean_object* v___x_94_; 
if (v_isShared_92_ == 0)
{
v___x_94_ = v___x_91_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_95_; 
v_reuseFailAlloc_95_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_95_, 0, v_a_89_);
v___x_94_ = v_reuseFailAlloc_95_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
return v___x_94_;
}
}
}
else
{
lean_object* v_a_97_; lean_object* v___x_99_; uint8_t v_isShared_100_; uint8_t v_isSharedCheck_108_; 
v_a_97_ = lean_ctor_get(v___x_88_, 0);
v_isSharedCheck_108_ = !lean_is_exclusive(v___x_88_);
if (v_isSharedCheck_108_ == 0)
{
v___x_99_ = v___x_88_;
v_isShared_100_ = v_isSharedCheck_108_;
goto v_resetjp_98_;
}
else
{
lean_inc(v_a_97_);
lean_dec(v___x_88_);
v___x_99_ = lean_box(0);
v_isShared_100_ = v_isSharedCheck_108_;
goto v_resetjp_98_;
}
v_resetjp_98_:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_106_; 
v___x_101_ = lean_io_error_to_string(v_a_97_);
v___x_102_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_102_, 0, v___x_101_);
v___x_103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_103_, 0, v___x_102_);
lean_inc(v_ref_85_);
v___x_104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_104_, 0, v_ref_85_);
lean_ctor_set(v___x_104_, 1, v___x_103_);
if (v_isShared_100_ == 0)
{
lean_ctor_set(v___x_99_, 0, v___x_104_);
v___x_106_ = v___x_99_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v___x_104_);
v___x_106_ = v_reuseFailAlloc_107_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
return v___x_106_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadLiftImportMAttrM___lam__0___boxed(lean_object* v_00_u03b1_109_, lean_object* v_x_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_){
_start:
{
lean_object* v_res_114_; 
v_res_114_ = l_Lean_instMonadLiftImportMAttrM___lam__0(v_00_u03b1_109_, v_x_110_, v___y_111_, v___y_112_);
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
return v_res_114_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__12(void){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_143_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__10));
v___x_144_ = l_Lean_mkAtom(v___x_143_);
return v___x_144_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__13(void){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_145_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__12, &l_Lean_AttributeImplCore_ref___autoParam___closed__12_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__12);
v___x_146_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__5));
v___x_147_ = lean_array_push(v___x_146_, v___x_145_);
return v___x_147_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__18(void){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_156_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__17));
v___x_157_ = l_Lean_mkAtom(v___x_156_);
return v___x_157_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__19(void){
_start:
{
lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_158_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__18, &l_Lean_AttributeImplCore_ref___autoParam___closed__18_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__18);
v___x_159_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__5));
v___x_160_ = lean_array_push(v___x_159_, v___x_158_);
return v___x_160_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__20(void){
_start:
{
lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; 
v___x_161_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__19, &l_Lean_AttributeImplCore_ref___autoParam___closed__19_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__19);
v___x_162_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__16));
v___x_163_ = lean_box(2);
v___x_164_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_164_, 0, v___x_163_);
lean_ctor_set(v___x_164_, 1, v___x_162_);
lean_ctor_set(v___x_164_, 2, v___x_161_);
return v___x_164_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__21(void){
_start:
{
lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; 
v___x_165_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__20, &l_Lean_AttributeImplCore_ref___autoParam___closed__20_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__20);
v___x_166_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__13, &l_Lean_AttributeImplCore_ref___autoParam___closed__13_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__13);
v___x_167_ = lean_array_push(v___x_166_, v___x_165_);
return v___x_167_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__22(void){
_start:
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_168_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__21, &l_Lean_AttributeImplCore_ref___autoParam___closed__21_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__21);
v___x_169_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__11));
v___x_170_ = lean_box(2);
v___x_171_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_171_, 0, v___x_170_);
lean_ctor_set(v___x_171_, 1, v___x_169_);
lean_ctor_set(v___x_171_, 2, v___x_168_);
return v___x_171_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__23(void){
_start:
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_172_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__22, &l_Lean_AttributeImplCore_ref___autoParam___closed__22_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__22);
v___x_173_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__5));
v___x_174_ = lean_array_push(v___x_173_, v___x_172_);
return v___x_174_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__24(void){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_175_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__23, &l_Lean_AttributeImplCore_ref___autoParam___closed__23_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__23);
v___x_176_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__9));
v___x_177_ = lean_box(2);
v___x_178_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_178_, 0, v___x_177_);
lean_ctor_set(v___x_178_, 1, v___x_176_);
lean_ctor_set(v___x_178_, 2, v___x_175_);
return v___x_178_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__25(void){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_179_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__24, &l_Lean_AttributeImplCore_ref___autoParam___closed__24_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__24);
v___x_180_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__5));
v___x_181_ = lean_array_push(v___x_180_, v___x_179_);
return v___x_181_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__26(void){
_start:
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_182_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__25, &l_Lean_AttributeImplCore_ref___autoParam___closed__25_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__25);
v___x_183_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__7));
v___x_184_ = lean_box(2);
v___x_185_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_185_, 0, v___x_184_);
lean_ctor_set(v___x_185_, 1, v___x_183_);
lean_ctor_set(v___x_185_, 2, v___x_182_);
return v___x_185_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__27(void){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_186_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__26, &l_Lean_AttributeImplCore_ref___autoParam___closed__26_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__26);
v___x_187_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__5));
v___x_188_ = lean_array_push(v___x_187_, v___x_186_);
return v___x_188_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28(void){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_189_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__27, &l_Lean_AttributeImplCore_ref___autoParam___closed__27_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__27);
v___x_190_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__4));
v___x_191_ = lean_box(2);
v___x_192_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_192_, 0, v___x_191_);
lean_ctor_set(v___x_192_, 1, v___x_190_);
lean_ctor_set(v___x_192_, 2, v___x_189_);
return v___x_192_;
}
}
static lean_object* _init_l_Lean_AttributeImplCore_ref___autoParam(void){
_start:
{
lean_object* v___x_193_; 
v___x_193_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorIdx___impl(uint8_t v_x_208_){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; 
v___x_209_ = lean_box(v_x_208_);
v___x_210_ = lean_obj_tag_nat(v___x_209_);
lean_dec(v___x_209_);
return v___x_210_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorIdx___impl___boxed(lean_object* v_x_211_){
_start:
{
uint8_t v_x_4__boxed_212_; lean_object* v_res_213_; 
v_x_4__boxed_212_ = lean_unbox(v_x_211_);
v_res_213_ = l_Lean_AttributeKind_ctorIdx___impl(v_x_4__boxed_212_);
return v_res_213_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorElim___redArg(lean_object* v_k_214_){
_start:
{
lean_inc(v_k_214_);
return v_k_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorElim___redArg___boxed(lean_object* v_k_215_){
_start:
{
lean_object* v_res_216_; 
v_res_216_ = l_Lean_AttributeKind_ctorElim___redArg(v_k_215_);
lean_dec(v_k_215_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorElim(lean_object* v_motive_217_, lean_object* v_ctorIdx_218_, uint8_t v_t_219_, lean_object* v_h_220_, lean_object* v_k_221_){
_start:
{
lean_inc(v_k_221_);
return v_k_221_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_ctorElim___boxed(lean_object* v_motive_222_, lean_object* v_ctorIdx_223_, lean_object* v_t_224_, lean_object* v_h_225_, lean_object* v_k_226_){
_start:
{
uint8_t v_t_boxed_227_; lean_object* v_res_228_; 
v_t_boxed_227_ = lean_unbox(v_t_224_);
v_res_228_ = l_Lean_AttributeKind_ctorElim(v_motive_222_, v_ctorIdx_223_, v_t_boxed_227_, v_h_225_, v_k_226_);
lean_dec(v_k_226_);
lean_dec(v_ctorIdx_223_);
return v_res_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_global_elim___redArg(lean_object* v_global_229_){
_start:
{
lean_inc(v_global_229_);
return v_global_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_global_elim___redArg___boxed(lean_object* v_global_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l_Lean_AttributeKind_global_elim___redArg(v_global_230_);
lean_dec(v_global_230_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_global_elim(lean_object* v_motive_232_, uint8_t v_t_233_, lean_object* v_h_234_, lean_object* v_global_235_){
_start:
{
lean_inc(v_global_235_);
return v_global_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_global_elim___boxed(lean_object* v_motive_236_, lean_object* v_t_237_, lean_object* v_h_238_, lean_object* v_global_239_){
_start:
{
uint8_t v_t_boxed_240_; lean_object* v_res_241_; 
v_t_boxed_240_ = lean_unbox(v_t_237_);
v_res_241_ = l_Lean_AttributeKind_global_elim(v_motive_236_, v_t_boxed_240_, v_h_238_, v_global_239_);
lean_dec(v_global_239_);
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_local_elim___redArg(lean_object* v_local_242_){
_start:
{
lean_inc(v_local_242_);
return v_local_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_local_elim___redArg___boxed(lean_object* v_local_243_){
_start:
{
lean_object* v_res_244_; 
v_res_244_ = l_Lean_AttributeKind_local_elim___redArg(v_local_243_);
lean_dec(v_local_243_);
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_local_elim(lean_object* v_motive_245_, uint8_t v_t_246_, lean_object* v_h_247_, lean_object* v_local_248_){
_start:
{
lean_inc(v_local_248_);
return v_local_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_local_elim___boxed(lean_object* v_motive_249_, lean_object* v_t_250_, lean_object* v_h_251_, lean_object* v_local_252_){
_start:
{
uint8_t v_t_boxed_253_; lean_object* v_res_254_; 
v_t_boxed_253_ = lean_unbox(v_t_250_);
v_res_254_ = l_Lean_AttributeKind_local_elim(v_motive_249_, v_t_boxed_253_, v_h_251_, v_local_252_);
lean_dec(v_local_252_);
return v_res_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_scoped_elim___redArg(lean_object* v_scoped_255_){
_start:
{
lean_inc(v_scoped_255_);
return v_scoped_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_scoped_elim___redArg___boxed(lean_object* v_scoped_256_){
_start:
{
lean_object* v_res_257_; 
v_res_257_ = l_Lean_AttributeKind_scoped_elim___redArg(v_scoped_256_);
lean_dec(v_scoped_256_);
return v_res_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_scoped_elim(lean_object* v_motive_258_, uint8_t v_t_259_, lean_object* v_h_260_, lean_object* v_scoped_261_){
_start:
{
lean_inc(v_scoped_261_);
return v_scoped_261_;
}
}
LEAN_EXPORT lean_object* l_Lean_AttributeKind_scoped_elim___boxed(lean_object* v_motive_262_, lean_object* v_t_263_, lean_object* v_h_264_, lean_object* v_scoped_265_){
_start:
{
uint8_t v_t_boxed_266_; lean_object* v_res_267_; 
v_t_boxed_266_ = lean_unbox(v_t_263_);
v_res_267_ = l_Lean_AttributeKind_scoped_elim(v_motive_262_, v_t_boxed_266_, v_h_264_, v_scoped_265_);
lean_dec(v_scoped_265_);
return v_res_267_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqAttributeKind_beq(uint8_t v_x_268_, uint8_t v_y_269_){
_start:
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
v___x_270_ = lean_box(v_x_268_);
v___x_271_ = lean_obj_tag_nat(v___x_270_);
lean_dec(v___x_270_);
v___x_272_ = lean_box(v_y_269_);
v___x_273_ = lean_obj_tag_nat(v___x_272_);
lean_dec(v___x_272_);
v___x_274_ = lean_nat_dec_eq(v___x_271_, v___x_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqAttributeKind_beq___boxed(lean_object* v_x_275_, lean_object* v_y_276_){
_start:
{
uint8_t v_x_24__boxed_277_; uint8_t v_y_25__boxed_278_; uint8_t v_res_279_; lean_object* v_r_280_; 
v_x_24__boxed_277_ = lean_unbox(v_x_275_);
v_y_25__boxed_278_ = lean_unbox(v_y_276_);
v_res_279_ = l_Lean_instBEqAttributeKind_beq(v_x_24__boxed_277_, v_y_25__boxed_278_);
v_r_280_ = lean_box(v_res_279_);
return v_r_280_;
}
}
static uint8_t _init_l_Lean_instInhabitedAttributeKind_default(void){
_start:
{
uint8_t v___x_283_; 
v___x_283_ = 0;
return v___x_283_;
}
}
static uint8_t _init_l_Lean_instInhabitedAttributeKind(void){
_start:
{
uint8_t v___x_284_; 
v___x_284_ = 0;
return v___x_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToStringAttributeKind___lam__0(uint8_t v_x_288_){
_start:
{
switch(v_x_288_)
{
case 0:
{
lean_object* v___x_289_; 
v___x_289_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__0));
return v___x_289_;
}
case 1:
{
lean_object* v___x_290_; 
v___x_290_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__1));
return v___x_290_;
}
case 2:
{
lean_object* v___x_291_; 
v___x_291_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
return v___x_291_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToStringAttributeKind___lam__0___boxed(lean_object* v_x_292_){
_start:
{
uint8_t v_x_36__boxed_293_; lean_object* v_res_294_; 
v_x_36__boxed_293_ = lean_unbox(v_x_292_);
v_res_294_ = l_Lean_instToStringAttributeKind___lam__0(v_x_36__boxed_293_);
return v_res_294_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeImpl_default___lam__0___closed__0(void){
_start:
{
lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_297_ = l_Lean_instInhabitedMessageData_default;
v___x_298_ = lean_box(0);
v___x_299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
lean_ctor_set(v___x_299_, 1, v___x_297_);
return v___x_299_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__0(lean_object* v_x_300_, lean_object* v___y_301_, uint8_t v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_){
_start:
{
lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_306_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__0___closed__0, &l_Lean_instInhabitedAttributeImpl_default___lam__0___closed__0_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__0___closed__0);
v___x_307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_307_, 0, v___x_306_);
return v___x_307_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__0___boxed(lean_object* v_x_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_){
_start:
{
uint8_t v___y_893__boxed_314_; lean_object* v_res_315_; 
v___y_893__boxed_314_ = lean_unbox(v___y_310_);
v_res_315_ = l_Lean_instInhabitedAttributeImpl_default___lam__0(v_x_308_, v___y_309_, v___y_893__boxed_314_, v___y_311_, v___y_312_);
lean_dec(v___y_312_);
lean_dec_ref(v___y_311_);
lean_dec(v___y_309_);
lean_dec(v_x_308_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1(lean_object* v_stx_318_){
_start:
{
lean_object* v___x_319_; 
v___x_319_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__0));
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1___boxed(lean_object* v_stx_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_Lean_instInhabitedAttributeImpl_default___lam__1(v_stx_320_);
lean_dec(v_stx_320_);
return v_res_321_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_322_; 
v___x_322_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_322_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_323_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0);
v___x_324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_324_, 0, v___x_323_);
return v___x_324_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_325_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1);
v___x_326_ = lean_unsigned_to_nat(0u);
v___x_327_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
lean_ctor_set(v___x_327_, 2, v___x_326_);
lean_ctor_set(v___x_327_, 3, v___x_326_);
lean_ctor_set(v___x_327_, 4, v___x_325_);
lean_ctor_set(v___x_327_, 5, v___x_325_);
lean_ctor_set(v___x_327_, 6, v___x_325_);
lean_ctor_set(v___x_327_, 7, v___x_325_);
lean_ctor_set(v___x_327_, 8, v___x_325_);
lean_ctor_set(v___x_327_, 9, v___x_325_);
lean_ctor_set(v___x_327_, 10, v___x_325_);
return v___x_327_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_328_ = lean_unsigned_to_nat(32u);
v___x_329_ = lean_mk_empty_array_with_capacity(v___x_328_);
v___x_330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
return v___x_330_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__4(void){
_start:
{
size_t v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_331_ = ((size_t)5ULL);
v___x_332_ = lean_unsigned_to_nat(0u);
v___x_333_ = lean_unsigned_to_nat(32u);
v___x_334_ = lean_mk_empty_array_with_capacity(v___x_333_);
v___x_335_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__3);
v___x_336_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_336_, 0, v___x_335_);
lean_ctor_set(v___x_336_, 1, v___x_334_);
lean_ctor_set(v___x_336_, 2, v___x_332_);
lean_ctor_set(v___x_336_, 3, v___x_332_);
lean_ctor_set_usize(v___x_336_, 4, v___x_331_);
return v___x_336_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_337_ = lean_box(1);
v___x_338_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__4);
v___x_339_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__1);
v___x_340_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_340_, 0, v___x_339_);
lean_ctor_set(v___x_340_, 1, v___x_338_);
lean_ctor_set(v___x_340_, 2, v___x_337_);
return v___x_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(lean_object* v_msgData_341_, lean_object* v___y_342_, lean_object* v___y_343_){
_start:
{
lean_object* v___x_345_; lean_object* v_toCold_346_; lean_object* v_env_347_; lean_object* v_options_348_; uint8_t v___x_349_; lean_object* v_env_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_345_ = lean_st_ref_get(v___y_343_);
v_toCold_346_ = lean_ctor_get(v___y_342_, 0);
v_env_347_ = lean_ctor_get(v___x_345_, 0);
lean_inc_ref(v_env_347_);
lean_dec(v___x_345_);
v_options_348_ = lean_ctor_get(v_toCold_346_, 2);
v___x_349_ = 0;
v_env_350_ = l_Lean_Environment_setRecordingDeps(v_env_347_, v___x_349_);
v___x_351_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__2);
v___x_352_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__5);
lean_inc_ref(v_options_348_);
v___x_353_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_353_, 0, v_env_350_);
lean_ctor_set(v___x_353_, 1, v___x_351_);
lean_ctor_set(v___x_353_, 2, v___x_352_);
lean_ctor_set(v___x_353_, 3, v_options_348_);
v___x_354_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_354_, 0, v___x_353_);
lean_ctor_set(v___x_354_, 1, v_msgData_341_);
v___x_355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___boxed(lean_object* v_msgData_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(v_msgData_356_, v___y_357_, v___y_358_);
lean_dec(v___y_358_);
lean_dec_ref(v___y_357_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(lean_object* v_msg_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
lean_object* v_ref_365_; lean_object* v___x_366_; lean_object* v_a_367_; lean_object* v___x_369_; uint8_t v_isShared_370_; uint8_t v_isSharedCheck_375_; 
v_ref_365_ = lean_ctor_get(v___y_362_, 2);
v___x_366_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(v_msg_361_, v___y_362_, v___y_363_);
v_a_367_ = lean_ctor_get(v___x_366_, 0);
v_isSharedCheck_375_ = !lean_is_exclusive(v___x_366_);
if (v_isSharedCheck_375_ == 0)
{
v___x_369_ = v___x_366_;
v_isShared_370_ = v_isSharedCheck_375_;
goto v_resetjp_368_;
}
else
{
lean_inc(v_a_367_);
lean_dec(v___x_366_);
v___x_369_ = lean_box(0);
v_isShared_370_ = v_isSharedCheck_375_;
goto v_resetjp_368_;
}
v_resetjp_368_:
{
lean_object* v___x_371_; lean_object* v___x_373_; 
lean_inc(v_ref_365_);
v___x_371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_371_, 0, v_ref_365_);
lean_ctor_set(v___x_371_, 1, v_a_367_);
if (v_isShared_370_ == 0)
{
lean_ctor_set_tag(v___x_369_, 1);
lean_ctor_set(v___x_369_, 0, v___x_371_);
v___x_373_ = v___x_369_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v___x_371_);
v___x_373_ = v_reuseFailAlloc_374_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
return v___x_373_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg___boxed(lean_object* v_msg_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_){
_start:
{
lean_object* v_res_380_; 
v_res_380_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v_msg_376_, v___y_377_, v___y_378_);
lean_dec(v___y_378_);
lean_dec_ref(v___y_377_);
return v_res_380_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1(void){
_start:
{
lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_382_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__0));
v___x_383_ = l_Lean_stringToMessageData(v___x_382_);
return v___x_383_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3(void){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; 
v___x_385_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__2));
v___x_386_ = l_Lean_stringToMessageData(v___x_385_);
return v___x_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2(lean_object* v___x_387_, lean_object* v_decl_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
lean_object* v_name_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v_name_392_ = lean_ctor_get(v___x_387_, 1);
lean_inc(v_name_392_);
lean_dec_ref(v___x_387_);
v___x_393_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_394_ = l_Lean_MessageData_ofName(v_name_392_);
v___x_395_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_395_, 0, v___x_393_);
lean_ctor_set(v___x_395_, 1, v___x_394_);
v___x_396_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_397_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_397_, 0, v___x_395_);
lean_ctor_set(v___x_397_, 1, v___x_396_);
v___x_398_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_397_, v___y_389_, v___y_390_);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__2___boxed(lean_object* v___x_399_, lean_object* v_decl_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_){
_start:
{
lean_object* v_res_404_; 
v_res_404_ = l_Lean_instInhabitedAttributeImpl_default___lam__2(v___x_399_, v_decl_400_, v___y_401_, v___y_402_);
lean_dec(v___y_402_);
lean_dec_ref(v___y_401_);
lean_dec(v_decl_400_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0(lean_object* v_00_u03b1_415_, lean_object* v_msg_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v_msg_416_, v___y_417_, v___y_418_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___boxed(lean_object* v_00_u03b1_421_, lean_object* v_msg_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0(v_00_u03b1_421_, v_msg_422_, v___y_423_, v___y_424_);
lean_dec(v___y_424_);
lean_dec_ref(v___y_423_);
return v_res_426_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_428_ = lean_box(0);
v___x_429_ = lean_unsigned_to_nat(16u);
v___x_430_ = lean_mk_array(v___x_429_, v___x_428_);
return v___x_430_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_431_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_432_ = lean_unsigned_to_nat(0u);
v___x_433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_433_, 0, v___x_432_);
lean_ctor_set(v___x_433_, 1, v___x_431_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_435_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_436_ = lean_st_mk_ref(v___x_435_);
v___x_437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_437_, 0, v___x_436_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2____boxed(lean_object* v_a_438_){
_start:
{
lean_object* v_res_439_; 
v_res_439_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_();
return v_res_439_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(lean_object* v_a_440_, lean_object* v_x_441_){
_start:
{
if (!lean_is_scalar(v_x_441_))
{
lean_object* v_key_443_; lean_object* v_tail_444_; uint8_t v___x_445_; 
v_key_443_ = lean_ctor_get(v_x_441_, 0);
v_tail_444_ = lean_ctor_get(v_x_441_, 2);
v___x_445_ = lean_name_eq(v_key_443_, v_a_440_);
if (v___x_445_ == 0)
{
v_x_441_ = v_tail_444_;
goto _start;
}
else
{
return v___x_445_;
}
}
else
{
uint8_t v___x_442_; 
v___x_442_ = 0;
return v___x_442_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg___boxed(lean_object* v_a_447_, lean_object* v_x_448_){
_start:
{
uint8_t v_res_449_; lean_object* v_r_450_; 
v_res_449_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_447_, v_x_448_);
lean_dec(v_x_448_);
lean_dec(v_a_447_);
v_r_450_ = lean_box(v_res_449_);
return v_r_450_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(lean_object* v_m_451_, lean_object* v_a_452_){
_start:
{
lean_object* v_buckets_453_; lean_object* v___x_454_; uint64_t v___y_456_; 
v_buckets_453_ = lean_ctor_get(v_m_451_, 1);
v___x_454_ = lean_array_get_size(v_buckets_453_);
if (lean_obj_tag(v_a_452_) == 0)
{
uint64_t v___x_470_; 
v___x_470_ = 1723ULL;
v___y_456_ = v___x_470_;
goto v___jp_455_;
}
else
{
uint64_t v_hash_471_; 
v_hash_471_ = lean_ctor_get_uint64(v_a_452_, sizeof(void*)*2);
v___y_456_ = v_hash_471_;
goto v___jp_455_;
}
v___jp_455_:
{
uint64_t v___x_457_; uint64_t v___x_458_; uint64_t v_fold_459_; uint64_t v___x_460_; uint64_t v___x_461_; uint64_t v___x_462_; size_t v___x_463_; size_t v___x_464_; size_t v___x_465_; size_t v___x_466_; size_t v___x_467_; lean_object* v___x_468_; uint8_t v___x_469_; 
v___x_457_ = 32ULL;
v___x_458_ = lean_uint64_shift_right(v___y_456_, v___x_457_);
v_fold_459_ = lean_uint64_xor(v___y_456_, v___x_458_);
v___x_460_ = 16ULL;
v___x_461_ = lean_uint64_shift_right(v_fold_459_, v___x_460_);
v___x_462_ = lean_uint64_xor(v_fold_459_, v___x_461_);
v___x_463_ = lean_uint64_to_usize(v___x_462_);
v___x_464_ = lean_usize_of_nat(v___x_454_);
v___x_465_ = ((size_t)1ULL);
v___x_466_ = lean_usize_sub(v___x_464_, v___x_465_);
v___x_467_ = lean_usize_land(v___x_463_, v___x_466_);
v___x_468_ = lean_array_uget_borrowed(v_buckets_453_, v___x_467_);
v___x_469_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_452_, v___x_468_);
return v___x_469_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg___boxed(lean_object* v_m_472_, lean_object* v_a_473_){
_start:
{
uint8_t v_res_474_; lean_object* v_r_475_; 
v_res_474_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_m_472_, v_a_473_);
lean_dec(v_a_473_);
lean_dec_ref(v_m_472_);
v_r_475_ = lean_box(v_res_474_);
return v_r_475_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(lean_object* v_a_476_, lean_object* v_b_477_, lean_object* v_x_478_){
_start:
{
if (!lean_is_scalar(v_x_478_))
{
lean_object* v_key_479_; lean_object* v_value_480_; lean_object* v_tail_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_493_; 
v_key_479_ = lean_ctor_get(v_x_478_, 0);
v_value_480_ = lean_ctor_get(v_x_478_, 1);
v_tail_481_ = lean_ctor_get(v_x_478_, 2);
v_isSharedCheck_493_ = !lean_is_exclusive(v_x_478_);
if (v_isSharedCheck_493_ == 0)
{
v___x_483_ = v_x_478_;
v_isShared_484_ = v_isSharedCheck_493_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_tail_481_);
lean_inc(v_value_480_);
lean_inc(v_key_479_);
lean_dec(v_x_478_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_493_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
uint8_t v___x_485_; 
v___x_485_ = lean_name_eq(v_key_479_, v_a_476_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; lean_object* v___x_488_; 
v___x_486_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(v_a_476_, v_b_477_, v_tail_481_);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 2, v___x_486_);
v___x_488_ = v___x_483_;
goto v_reusejp_487_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v_key_479_);
lean_ctor_set(v_reuseFailAlloc_489_, 1, v_value_480_);
lean_ctor_set(v_reuseFailAlloc_489_, 2, v___x_486_);
v___x_488_ = v_reuseFailAlloc_489_;
goto v_reusejp_487_;
}
v_reusejp_487_:
{
return v___x_488_;
}
}
else
{
lean_object* v___x_491_; 
lean_dec(v_value_480_);
lean_dec(v_key_479_);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 1, v_b_477_);
lean_ctor_set(v___x_483_, 0, v_a_476_);
v___x_491_ = v___x_483_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v_a_476_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v_b_477_);
lean_ctor_set(v_reuseFailAlloc_492_, 2, v_tail_481_);
v___x_491_ = v_reuseFailAlloc_492_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
return v___x_491_;
}
}
}
}
else
{
lean_dec(v_b_477_);
lean_dec(v_a_476_);
return v_x_478_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_494_, lean_object* v_x_495_){
_start:
{
if (!lean_is_scalar(v_x_495_))
{
lean_object* v_key_496_; lean_object* v_value_497_; lean_object* v_tail_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_524_; 
v_key_496_ = lean_ctor_get(v_x_495_, 0);
v_value_497_ = lean_ctor_get(v_x_495_, 1);
v_tail_498_ = lean_ctor_get(v_x_495_, 2);
v_isSharedCheck_524_ = !lean_is_exclusive(v_x_495_);
if (v_isSharedCheck_524_ == 0)
{
v___x_500_ = v_x_495_;
v_isShared_501_ = v_isSharedCheck_524_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_tail_498_);
lean_inc(v_value_497_);
lean_inc(v_key_496_);
lean_dec(v_x_495_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_524_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_502_; uint64_t v___y_504_; 
v___x_502_ = lean_array_get_size(v_x_494_);
if (lean_obj_tag(v_key_496_) == 0)
{
uint64_t v___x_522_; 
v___x_522_ = 1723ULL;
v___y_504_ = v___x_522_;
goto v___jp_503_;
}
else
{
uint64_t v_hash_523_; 
v_hash_523_ = lean_ctor_get_uint64(v_key_496_, sizeof(void*)*2);
v___y_504_ = v_hash_523_;
goto v___jp_503_;
}
v___jp_503_:
{
uint64_t v___x_505_; uint64_t v___x_506_; uint64_t v_fold_507_; uint64_t v___x_508_; uint64_t v___x_509_; uint64_t v___x_510_; size_t v___x_511_; size_t v___x_512_; size_t v___x_513_; size_t v___x_514_; size_t v___x_515_; lean_object* v___x_516_; lean_object* v___x_518_; 
v___x_505_ = 32ULL;
v___x_506_ = lean_uint64_shift_right(v___y_504_, v___x_505_);
v_fold_507_ = lean_uint64_xor(v___y_504_, v___x_506_);
v___x_508_ = 16ULL;
v___x_509_ = lean_uint64_shift_right(v_fold_507_, v___x_508_);
v___x_510_ = lean_uint64_xor(v_fold_507_, v___x_509_);
v___x_511_ = lean_uint64_to_usize(v___x_510_);
v___x_512_ = lean_usize_of_nat(v___x_502_);
v___x_513_ = ((size_t)1ULL);
v___x_514_ = lean_usize_sub(v___x_512_, v___x_513_);
v___x_515_ = lean_usize_land(v___x_511_, v___x_514_);
v___x_516_ = lean_array_uget_borrowed(v_x_494_, v___x_515_);
lean_inc(v___x_516_);
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 2, v___x_516_);
v___x_518_ = v___x_500_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v_key_496_);
lean_ctor_set(v_reuseFailAlloc_521_, 1, v_value_497_);
lean_ctor_set(v_reuseFailAlloc_521_, 2, v___x_516_);
v___x_518_ = v_reuseFailAlloc_521_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
lean_object* v___x_519_; 
v___x_519_ = lean_array_uset(v_x_494_, v___x_515_, v___x_518_);
v_x_494_ = v___x_519_;
v_x_495_ = v_tail_498_;
goto _start;
}
}
}
}
else
{
return v_x_494_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3___redArg(lean_object* v_i_525_, lean_object* v_source_526_, lean_object* v_target_527_){
_start:
{
lean_object* v___x_528_; uint8_t v___x_529_; 
v___x_528_ = lean_array_get_size(v_source_526_);
v___x_529_ = lean_nat_dec_lt(v_i_525_, v___x_528_);
if (v___x_529_ == 0)
{
lean_dec_ref(v_source_526_);
lean_dec(v_i_525_);
return v_target_527_;
}
else
{
lean_object* v_xs_530_; lean_object* v_es_531_; lean_object* v___x_532_; lean_object* v_source_533_; lean_object* v_target_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
v_xs_530_ = lean_ensure_exclusive_array(v_source_526_);
v_es_531_ = lean_array_fget_borrowed(v_xs_530_, v_i_525_);
v___x_532_ = lean_box(0);
v_source_533_ = lean_array_fset_exclusive_no_dec(v_xs_530_, v_i_525_, v___x_532_);
v_target_534_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(v_target_527_, v_es_531_);
v___x_535_ = lean_unsigned_to_nat(1u);
v___x_536_ = lean_nat_add(v_i_525_, v___x_535_);
lean_dec(v_i_525_);
v_i_525_ = v___x_536_;
v_source_526_ = v_source_533_;
v_target_527_ = v_target_534_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(lean_object* v_data_538_){
_start:
{
lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v_nbuckets_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_539_ = lean_array_get_size(v_data_538_);
v___x_540_ = lean_unsigned_to_nat(2u);
v_nbuckets_541_ = lean_nat_mul(v___x_539_, v___x_540_);
v___x_542_ = lean_unsigned_to_nat(0u);
v___x_543_ = lean_box(0);
v___x_544_ = lean_mk_array(v_nbuckets_541_, v___x_543_);
v___x_545_ = lean_array_propagate_mark(v_data_538_, v___x_544_);
v___x_546_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3___redArg(v___x_542_, v_data_538_, v___x_545_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(lean_object* v_m_547_, lean_object* v_a_548_, lean_object* v_b_549_){
_start:
{
lean_object* v_size_550_; lean_object* v_buckets_551_; lean_object* v___x_553_; uint8_t v_isShared_554_; uint8_t v_isSharedCheck_597_; 
v_size_550_ = lean_ctor_get(v_m_547_, 0);
v_buckets_551_ = lean_ctor_get(v_m_547_, 1);
v_isSharedCheck_597_ = !lean_is_exclusive(v_m_547_);
if (v_isSharedCheck_597_ == 0)
{
v___x_553_ = v_m_547_;
v_isShared_554_ = v_isSharedCheck_597_;
goto v_resetjp_552_;
}
else
{
lean_inc(v_buckets_551_);
lean_inc(v_size_550_);
lean_dec(v_m_547_);
v___x_553_ = lean_box(0);
v_isShared_554_ = v_isSharedCheck_597_;
goto v_resetjp_552_;
}
v_resetjp_552_:
{
lean_object* v___x_555_; uint64_t v___y_557_; 
v___x_555_ = lean_array_get_size(v_buckets_551_);
if (lean_obj_tag(v_a_548_) == 0)
{
uint64_t v___x_595_; 
v___x_595_ = 1723ULL;
v___y_557_ = v___x_595_;
goto v___jp_556_;
}
else
{
uint64_t v_hash_596_; 
v_hash_596_ = lean_ctor_get_uint64(v_a_548_, sizeof(void*)*2);
v___y_557_ = v_hash_596_;
goto v___jp_556_;
}
v___jp_556_:
{
uint64_t v___x_558_; uint64_t v___x_559_; uint64_t v_fold_560_; uint64_t v___x_561_; uint64_t v___x_562_; uint64_t v___x_563_; size_t v___x_564_; size_t v___x_565_; size_t v___x_566_; size_t v___x_567_; size_t v___x_568_; lean_object* v_bkt_569_; uint8_t v___x_570_; 
v___x_558_ = 32ULL;
v___x_559_ = lean_uint64_shift_right(v___y_557_, v___x_558_);
v_fold_560_ = lean_uint64_xor(v___y_557_, v___x_559_);
v___x_561_ = 16ULL;
v___x_562_ = lean_uint64_shift_right(v_fold_560_, v___x_561_);
v___x_563_ = lean_uint64_xor(v_fold_560_, v___x_562_);
v___x_564_ = lean_uint64_to_usize(v___x_563_);
v___x_565_ = lean_usize_of_nat(v___x_555_);
v___x_566_ = ((size_t)1ULL);
v___x_567_ = lean_usize_sub(v___x_565_, v___x_566_);
v___x_568_ = lean_usize_land(v___x_564_, v___x_567_);
v_bkt_569_ = lean_array_uget_borrowed(v_buckets_551_, v___x_568_);
v___x_570_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_548_, v_bkt_569_);
if (v___x_570_ == 0)
{
lean_object* v___x_571_; lean_object* v_size_x27_572_; lean_object* v___x_573_; lean_object* v_buckets_x27_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; uint8_t v___x_580_; 
v___x_571_ = lean_unsigned_to_nat(1u);
v_size_x27_572_ = lean_nat_add(v_size_550_, v___x_571_);
lean_dec(v_size_550_);
lean_inc(v_bkt_569_);
v___x_573_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_573_, 0, v_a_548_);
lean_ctor_set(v___x_573_, 1, v_b_549_);
lean_ctor_set(v___x_573_, 2, v_bkt_569_);
v_buckets_x27_574_ = lean_array_uset(v_buckets_551_, v___x_568_, v___x_573_);
v___x_575_ = lean_unsigned_to_nat(4u);
v___x_576_ = lean_nat_mul(v_size_x27_572_, v___x_575_);
v___x_577_ = lean_unsigned_to_nat(3u);
v___x_578_ = lean_nat_div(v___x_576_, v___x_577_);
lean_dec(v___x_576_);
v___x_579_ = lean_array_get_size(v_buckets_x27_574_);
v___x_580_ = lean_nat_dec_le(v___x_578_, v___x_579_);
lean_dec(v___x_578_);
if (v___x_580_ == 0)
{
lean_object* v_val_581_; lean_object* v___x_583_; 
v_val_581_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(v_buckets_x27_574_);
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 1, v_val_581_);
lean_ctor_set(v___x_553_, 0, v_size_x27_572_);
v___x_583_ = v___x_553_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v_size_x27_572_);
lean_ctor_set(v_reuseFailAlloc_584_, 1, v_val_581_);
v___x_583_ = v_reuseFailAlloc_584_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
return v___x_583_;
}
}
else
{
lean_object* v___x_586_; 
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 1, v_buckets_x27_574_);
lean_ctor_set(v___x_553_, 0, v_size_x27_572_);
v___x_586_ = v___x_553_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v_size_x27_572_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v_buckets_x27_574_);
v___x_586_ = v_reuseFailAlloc_587_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
return v___x_586_;
}
}
}
else
{
lean_object* v___x_588_; lean_object* v_buckets_x27_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_593_; 
lean_inc(v_bkt_569_);
v___x_588_ = lean_box(0);
v_buckets_x27_589_ = lean_array_uset(v_buckets_551_, v___x_568_, v___x_588_);
v___x_590_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(v_a_548_, v_b_549_, v_bkt_569_);
v___x_591_ = lean_array_uset(v_buckets_x27_589_, v___x_568_, v___x_590_);
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 1, v___x_591_);
v___x_593_ = v___x_553_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_size_550_);
lean_ctor_set(v_reuseFailAlloc_594_, 1, v___x_591_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
}
}
}
}
static lean_object* _init_l_Lean_registerBuiltinAttribute___closed__1(void){
_start:
{
lean_object* v___x_599_; lean_object* v___x_600_; 
v___x_599_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__0));
v___x_600_ = lean_mk_io_user_error(v___x_599_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerBuiltinAttribute(lean_object* v_attr_603_){
_start:
{
lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v_toAttributeImplCore_607_; lean_object* v_name_608_; uint8_t v___x_609_; 
v___x_605_ = l_Lean_attributeMapRef;
v___x_606_ = lean_st_ref_get(v___x_605_);
v_toAttributeImplCore_607_ = lean_ctor_get(v_attr_603_, 0);
v_name_608_ = lean_ctor_get(v_toAttributeImplCore_607_, 1);
lean_inc(v_name_608_);
v___x_609_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_606_, v_name_608_);
lean_dec(v___x_606_);
if (v___x_609_ == 0)
{
uint8_t v___x_610_; 
v___x_610_ = l_Lean_initializing();
if (v___x_610_ == 0)
{
lean_object* v___x_611_; lean_object* v___x_612_; 
lean_dec(v_name_608_);
lean_dec_ref(v_attr_603_);
v___x_611_ = lean_obj_once(&l_Lean_registerBuiltinAttribute___closed__1, &l_Lean_registerBuiltinAttribute___closed__1_once, _init_l_Lean_registerBuiltinAttribute___closed__1);
v___x_612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_612_, 0, v___x_611_);
return v___x_612_;
}
else
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_613_ = lean_st_ref_take(v___x_605_);
v___x_614_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v___x_613_, v_name_608_, v_attr_603_);
v___x_615_ = lean_st_ref_put(v___x_605_, v___x_614_);
v___x_616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_616_, 0, v___x_615_);
return v___x_616_;
}
}
else
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; 
lean_dec_ref(v_attr_603_);
v___x_617_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__2));
v___x_618_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_608_, v___x_609_);
v___x_619_ = lean_string_append(v___x_617_, v___x_618_);
lean_dec_ref(v___x_618_);
v___x_620_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__3));
v___x_621_ = lean_string_append(v___x_619_, v___x_620_);
v___x_622_ = lean_mk_io_user_error(v___x_621_);
v___x_623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_623_, 0, v___x_622_);
return v___x_623_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerBuiltinAttribute___boxed(lean_object* v_attr_624_, lean_object* v_a_625_){
_start:
{
lean_object* v_res_626_; 
v_res_626_ = l_Lean_registerBuiltinAttribute(v_attr_624_);
return v_res_626_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0(lean_object* v_00_u03b2_627_, lean_object* v_m_628_, lean_object* v_a_629_){
_start:
{
uint8_t v___x_630_; 
v___x_630_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_m_628_, v_a_629_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___boxed(lean_object* v_00_u03b2_631_, lean_object* v_m_632_, lean_object* v_a_633_){
_start:
{
uint8_t v_res_634_; lean_object* v_r_635_; 
v_res_634_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0(v_00_u03b2_631_, v_m_632_, v_a_633_);
lean_dec(v_a_633_);
lean_dec_ref(v_m_632_);
v_r_635_ = lean_box(v_res_634_);
return v_r_635_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1(lean_object* v_00_u03b2_636_, lean_object* v_m_637_, lean_object* v_a_638_, lean_object* v_b_639_){
_start:
{
lean_object* v___x_640_; 
v___x_640_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_m_637_, v_a_638_, v_b_639_);
return v___x_640_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0(lean_object* v_00_u03b2_641_, lean_object* v_a_642_, lean_object* v_x_643_){
_start:
{
uint8_t v___x_644_; 
v___x_644_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_642_, v_x_643_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___boxed(lean_object* v_00_u03b2_645_, lean_object* v_a_646_, lean_object* v_x_647_){
_start:
{
uint8_t v_res_648_; lean_object* v_r_649_; 
v_res_648_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0(v_00_u03b2_645_, v_a_646_, v_x_647_);
lean_dec(v_x_647_);
lean_dec(v_a_646_);
v_r_649_ = lean_box(v_res_648_);
return v_r_649_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2(lean_object* v_00_u03b2_650_, lean_object* v_data_651_){
_start:
{
lean_object* v___x_652_; 
v___x_652_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(v_data_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3(lean_object* v_00_u03b2_653_, lean_object* v_a_654_, lean_object* v_b_655_, lean_object* v_x_656_){
_start:
{
lean_object* v___x_657_; 
v___x_657_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(v_a_654_, v_b_655_, v_x_656_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_658_, lean_object* v_i_659_, lean_object* v_source_660_, lean_object* v_target_661_){
_start:
{
lean_object* v___x_662_; 
v___x_662_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3___redArg(v_i_659_, v_source_660_, v_target_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_663_, lean_object* v_x_664_, lean_object* v_x_665_){
_start:
{
lean_object* v___x_666_; 
v___x_666_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(v_x_664_, v_x_665_);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; 
v___x_668_ = lean_box(1);
v___x_669_ = lean_st_mk_ref(v___x_668_);
v___x_670_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_670_, 0, v___x_669_);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2____boxed(lean_object* v_a_671_){
_start:
{
lean_object* v_res_672_; 
v_res_672_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2_();
return v_res_672_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAutomationAttr(lean_object* v_attrName_673_, lean_object* v_isGuardedBy_674_){
_start:
{
lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_676_ = l_Lean_automationAttrsRef;
v___x_677_ = lean_st_ref_take(v___x_676_);
v___x_678_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_attrName_673_, v_isGuardedBy_674_, v___x_677_);
v___x_679_ = lean_st_ref_put(v___x_676_, v___x_678_);
v___x_680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_680_, 0, v___x_679_);
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAutomationAttr___boxed(lean_object* v_attrName_681_, lean_object* v_isGuardedBy_682_, lean_object* v_a_683_){
_start:
{
lean_object* v_res_684_; 
v_res_684_ = l_Lean_registerAutomationAttr(v_attrName_681_, v_isGuardedBy_682_);
return v_res_684_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttr(lean_object* v_attrName_685_){
_start:
{
lean_object* v___x_687_; lean_object* v___x_688_; uint8_t v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; 
v___x_687_ = l_Lean_automationAttrsRef;
v___x_688_ = lean_st_ref_get(v___x_687_);
v___x_689_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_attrName_685_, v___x_688_);
lean_dec(v___x_688_);
v___x_690_ = lean_box(v___x_689_);
v___x_691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_691_, 0, v___x_690_);
return v___x_691_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttr___boxed(lean_object* v_attrName_692_, lean_object* v_a_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l_Lean_isAutomationAttr(v_attrName_692_);
lean_dec(v_attrName_692_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttrGuardedBy(lean_object* v_attrName_695_, lean_object* v_p_696_, lean_object* v_declName_697_, lean_object* v_stx_698_, lean_object* v_a_699_, lean_object* v_a_700_){
_start:
{
lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; 
v___x_702_ = l_Lean_automationAttrsRef;
v___x_703_ = lean_st_ref_get(v___x_702_);
v___x_704_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_703_, v_attrName_695_);
lean_dec(v___x_703_);
if (lean_obj_tag(v___x_704_) == 1)
{
lean_object* v_val_705_; lean_object* v___x_706_; 
v_val_705_ = lean_ctor_get(v___x_704_, 0);
lean_inc(v_val_705_);
lean_dec_ref_known(v___x_704_, 1);
lean_inc(v_a_700_);
lean_inc_ref(v_a_699_);
v___x_706_ = lean_apply_6(v_val_705_, v_p_696_, v_declName_697_, v_stx_698_, v_a_699_, v_a_700_, lean_box(0));
return v___x_706_;
}
else
{
uint8_t v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; 
lean_dec(v___x_704_);
lean_dec(v_stx_698_);
lean_dec(v_declName_697_);
lean_dec_ref(v_p_696_);
v___x_707_ = 0;
v___x_708_ = lean_box(v___x_707_);
v___x_709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_709_, 0, v___x_708_);
return v___x_709_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttrGuardedBy___boxed(lean_object* v_attrName_710_, lean_object* v_p_711_, lean_object* v_declName_712_, lean_object* v_stx_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_){
_start:
{
lean_object* v_res_717_; 
v_res_717_ = l_Lean_isAutomationAttrGuardedBy(v_attrName_710_, v_p_711_, v_declName_712_, v_stx_713_, v_a_714_, v_a_715_);
lean_dec(v_a_715_);
lean_dec_ref(v_a_714_);
lean_dec(v_attrName_710_);
return v_res_717_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(lean_object* v_ref_718_, lean_object* v_msg_719_, lean_object* v___y_720_, lean_object* v___y_721_){
_start:
{
lean_object* v_toCold_723_; lean_object* v_currRecDepth_724_; lean_object* v_ref_725_; uint16_t v_optionFlags_726_; uint8_t v_suppressElabErrors_727_; uint8_t v_checkDeprecated_728_; uint8_t v_isRecordingDeps_729_; lean_object* v_ref_730_; lean_object* v___x_731_; lean_object* v___x_732_; 
v_toCold_723_ = lean_ctor_get(v___y_720_, 0);
v_currRecDepth_724_ = lean_ctor_get(v___y_720_, 1);
v_ref_725_ = lean_ctor_get(v___y_720_, 2);
v_optionFlags_726_ = lean_ctor_get_uint16(v___y_720_, sizeof(void*)*3);
v_suppressElabErrors_727_ = lean_ctor_get_uint8(v___y_720_, sizeof(void*)*3 + 2);
v_checkDeprecated_728_ = lean_ctor_get_uint8(v___y_720_, sizeof(void*)*3 + 3);
v_isRecordingDeps_729_ = lean_ctor_get_uint8(v___y_720_, sizeof(void*)*3 + 4);
v_ref_730_ = l_Lean_replaceRef(v_ref_718_, v_ref_725_);
lean_inc(v_currRecDepth_724_);
lean_inc_ref(v_toCold_723_);
v___x_731_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_731_, 0, v_toCold_723_);
lean_ctor_set(v___x_731_, 1, v_currRecDepth_724_);
lean_ctor_set(v___x_731_, 2, v_ref_730_);
lean_ctor_set_uint16(v___x_731_, sizeof(void*)*3, v_optionFlags_726_);
lean_ctor_set_uint8(v___x_731_, sizeof(void*)*3 + 2, v_suppressElabErrors_727_);
lean_ctor_set_uint8(v___x_731_, sizeof(void*)*3 + 3, v_checkDeprecated_728_);
lean_ctor_set_uint8(v___x_731_, sizeof(void*)*3 + 4, v_isRecordingDeps_729_);
v___x_732_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v_msg_719_, v___x_731_, v___y_721_);
lean_dec_ref_known(v___x_731_, 3);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg___boxed(lean_object* v_ref_733_, lean_object* v_msg_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_){
_start:
{
lean_object* v_res_738_; 
v_res_738_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_ref_733_, v_msg_734_, v___y_735_, v___y_736_);
lean_dec(v___y_736_);
lean_dec_ref(v___y_735_);
lean_dec(v_ref_733_);
return v_res_738_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_ensureNoArgs___closed__4(void){
_start:
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__3));
v___x_748_ = l_Lean_stringToMessageData(v___x_747_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_ensureNoArgs(lean_object* v_stx_755_, lean_object* v_a_756_, lean_object* v_a_757_){
_start:
{
lean_object* v___x_759_; lean_object* v___x_769_; uint8_t v___x_770_; 
lean_inc(v_stx_755_);
v___x_759_ = l_Lean_Syntax_getKind(v_stx_755_);
v___x_769_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__6));
v___x_770_ = lean_name_eq(v___x_759_, v___x_769_);
if (v___x_770_ == 0)
{
goto v___jp_760_;
}
else
{
lean_object* v___x_771_; lean_object* v___x_772_; uint8_t v___x_773_; 
v___x_771_ = lean_unsigned_to_nat(1u);
v___x_772_ = l_Lean_Syntax_getArg(v_stx_755_, v___x_771_);
v___x_773_ = l_Lean_Syntax_isNone(v___x_772_);
lean_dec(v___x_772_);
if (v___x_773_ == 0)
{
goto v___jp_760_;
}
else
{
lean_object* v___x_774_; lean_object* v___x_775_; uint8_t v___x_776_; 
v___x_774_ = lean_unsigned_to_nat(2u);
v___x_775_ = l_Lean_Syntax_getArg(v_stx_755_, v___x_774_);
v___x_776_ = l_Lean_Syntax_isNone(v___x_775_);
lean_dec(v___x_775_);
if (v___x_776_ == 0)
{
goto v___jp_760_;
}
else
{
lean_object* v___x_777_; lean_object* v___x_778_; 
lean_dec(v___x_759_);
lean_dec(v_stx_755_);
v___x_777_ = lean_box(0);
v___x_778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_778_, 0, v___x_777_);
return v___x_778_;
}
}
}
v___jp_760_:
{
lean_object* v___x_761_; uint8_t v___x_762_; 
v___x_761_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__2));
v___x_762_ = lean_name_eq(v___x_759_, v___x_761_);
lean_dec(v___x_759_);
if (v___x_762_ == 0)
{
if (lean_obj_tag(v_stx_755_) == 0)
{
lean_object* v___x_763_; lean_object* v___x_764_; 
v___x_763_ = lean_box(0);
v___x_764_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_764_, 0, v___x_763_);
return v___x_764_;
}
else
{
lean_object* v___x_765_; lean_object* v___x_766_; 
v___x_765_ = lean_obj_once(&l_Lean_Attribute_Builtin_ensureNoArgs___closed__4, &l_Lean_Attribute_Builtin_ensureNoArgs___closed__4_once, _init_l_Lean_Attribute_Builtin_ensureNoArgs___closed__4);
v___x_766_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_755_, v___x_765_, v_a_756_, v_a_757_);
lean_dec(v_stx_755_);
return v___x_766_;
}
}
else
{
lean_object* v___x_767_; lean_object* v___x_768_; 
lean_dec(v_stx_755_);
v___x_767_ = lean_box(0);
v___x_768_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_768_, 0, v___x_767_);
return v___x_768_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___boxed(lean_object* v_stx_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_){
_start:
{
lean_object* v_res_783_; 
v_res_783_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_779_, v_a_780_, v_a_781_);
lean_dec(v_a_781_);
lean_dec_ref(v_a_780_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0(lean_object* v_00_u03b1_784_, lean_object* v_ref_785_, lean_object* v_msg_786_, lean_object* v___y_787_, lean_object* v___y_788_){
_start:
{
lean_object* v___x_790_; 
v___x_790_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_ref_785_, v_msg_786_, v___y_787_, v___y_788_);
return v___x_790_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___boxed(lean_object* v_00_u03b1_791_, lean_object* v_ref_792_, lean_object* v_msg_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_){
_start:
{
lean_object* v_res_797_; 
v_res_797_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0(v_00_u03b1_791_, v_ref_792_, v_msg_793_, v___y_794_, v___y_795_);
lean_dec(v___y_795_);
lean_dec_ref(v___y_794_);
lean_dec(v_ref_792_);
return v_res_797_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_getIdent_x3f___closed__5(void){
_start:
{
lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_811_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent_x3f___closed__4));
v___x_812_ = l_Lean_stringToMessageData(v___x_811_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent_x3f(lean_object* v_stx_813_, lean_object* v_a_814_, lean_object* v_a_815_){
_start:
{
lean_object* v___x_825_; lean_object* v___x_826_; uint8_t v___x_827_; 
lean_inc(v_stx_813_);
v___x_825_ = l_Lean_Syntax_getKind(v_stx_813_);
v___x_826_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__6));
v___x_827_ = lean_name_eq(v___x_825_, v___x_826_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; uint8_t v___x_829_; 
v___x_828_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent_x3f___closed__1));
v___x_829_ = lean_name_eq(v___x_825_, v___x_828_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; uint8_t v___x_831_; 
v___x_830_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent_x3f___closed__3));
v___x_831_ = lean_name_eq(v___x_825_, v___x_830_);
lean_dec(v___x_825_);
if (v___x_831_ == 0)
{
lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_832_ = lean_obj_once(&l_Lean_Attribute_Builtin_getIdent_x3f___closed__5, &l_Lean_Attribute_Builtin_getIdent_x3f___closed__5_once, _init_l_Lean_Attribute_Builtin_getIdent_x3f___closed__5);
v___x_833_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_813_, v___x_832_, v_a_814_, v_a_815_);
lean_dec(v_stx_813_);
return v___x_833_;
}
else
{
goto v___jp_817_;
}
}
else
{
lean_dec(v___x_825_);
goto v___jp_817_;
}
}
else
{
lean_object* v___x_834_; lean_object* v___x_835_; uint8_t v___x_836_; 
lean_dec(v___x_825_);
v___x_834_ = lean_unsigned_to_nat(1u);
v___x_835_ = l_Lean_Syntax_getArg(v_stx_813_, v___x_834_);
lean_dec(v_stx_813_);
v___x_836_ = l_Lean_Syntax_isNone(v___x_835_);
if (v___x_836_ == 0)
{
lean_object* v___x_837_; lean_object* v___x_838_; uint8_t v___x_839_; 
v___x_837_ = lean_unsigned_to_nat(0u);
v___x_838_ = l_Lean_Syntax_getArg(v___x_835_, v___x_837_);
lean_dec(v___x_835_);
v___x_839_ = l_Lean_Syntax_isIdent(v___x_838_);
if (v___x_839_ == 0)
{
lean_dec(v___x_838_);
goto v___jp_822_;
}
else
{
lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_840_, 0, v___x_838_);
v___x_841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
return v___x_841_;
}
}
else
{
lean_dec(v___x_835_);
goto v___jp_822_;
}
}
v___jp_817_:
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; 
v___x_818_ = lean_unsigned_to_nat(1u);
v___x_819_ = l_Lean_Syntax_getArg(v_stx_813_, v___x_818_);
lean_dec(v_stx_813_);
v___x_820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_820_, 0, v___x_819_);
v___x_821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_821_, 0, v___x_820_);
return v___x_821_;
}
v___jp_822_:
{
lean_object* v___x_823_; lean_object* v___x_824_; 
v___x_823_ = lean_box(0);
v___x_824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_824_, 0, v___x_823_);
return v___x_824_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___boxed(lean_object* v_stx_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_){
_start:
{
lean_object* v_res_846_; 
v_res_846_ = l_Lean_Attribute_Builtin_getIdent_x3f(v_stx_842_, v_a_843_, v_a_844_);
lean_dec(v_a_844_);
lean_dec_ref(v_a_843_);
return v_res_846_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_getIdent___closed__1(void){
_start:
{
lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_848_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent___closed__0));
v___x_849_ = l_Lean_stringToMessageData(v___x_848_);
return v___x_849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent(lean_object* v_stx_850_, lean_object* v_a_851_, lean_object* v_a_852_){
_start:
{
lean_object* v___x_854_; 
lean_inc(v_stx_850_);
v___x_854_ = l_Lean_Attribute_Builtin_getIdent_x3f(v_stx_850_, v_a_851_, v_a_852_);
if (lean_ptr_tag(v___x_854_) == 0)
{
lean_object* v_a_855_; lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_868_; 
v_a_855_ = lean_ctor_get(v___x_854_, 0);
v_isSharedCheck_868_ = !lean_is_exclusive(v___x_854_);
if (v_isSharedCheck_868_ == 0)
{
v___x_857_ = v___x_854_;
v_isShared_858_ = v_isSharedCheck_868_;
goto v_resetjp_856_;
}
else
{
lean_inc(v_a_855_);
lean_dec(v___x_854_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_868_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
if (!lean_is_scalar(v_a_855_))
{
lean_object* v_val_864_; lean_object* v___x_866_; 
lean_dec(v_stx_850_);
v_val_864_ = lean_ctor_get(v_a_855_, 0);
lean_inc(v_val_864_);
lean_dec_ref_known(v_a_855_, 1);
if (v_isShared_858_ == 0)
{
lean_ctor_set(v___x_857_, 0, v_val_864_);
v___x_866_ = v___x_857_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v_val_864_);
v___x_866_ = v_reuseFailAlloc_867_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
return v___x_866_;
}
}
else
{
lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; 
lean_del_object(v___x_857_);
v___x_859_ = lean_obj_once(&l_Lean_Attribute_Builtin_getIdent___closed__1, &l_Lean_Attribute_Builtin_getIdent___closed__1_once, _init_l_Lean_Attribute_Builtin_getIdent___closed__1);
lean_inc(v_stx_850_);
v___x_860_ = l_Lean_MessageData_ofSyntax(v_stx_850_);
v___x_861_ = l_Lean_indentD(v___x_860_);
v___x_862_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_862_, 0, v___x_859_);
lean_ctor_set(v___x_862_, 1, v___x_861_);
v___x_863_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_850_, v___x_862_, v_a_851_, v_a_852_);
lean_dec(v_stx_850_);
return v___x_863_;
}
}
}
else
{
lean_object* v_a_869_; lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_876_; 
lean_dec(v_stx_850_);
v_a_869_ = lean_ctor_get(v___x_854_, 0);
v_isSharedCheck_876_ = !lean_is_exclusive(v___x_854_);
if (v_isSharedCheck_876_ == 0)
{
v___x_871_ = v___x_854_;
v_isShared_872_ = v_isSharedCheck_876_;
goto v_resetjp_870_;
}
else
{
lean_inc(v_a_869_);
lean_dec(v___x_854_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_876_;
goto v_resetjp_870_;
}
v_resetjp_870_:
{
lean_object* v___x_874_; 
if (v_isShared_872_ == 0)
{
v___x_874_ = v___x_871_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v_a_869_);
v___x_874_ = v_reuseFailAlloc_875_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
return v___x_874_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent___boxed(lean_object* v_stx_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_){
_start:
{
lean_object* v_res_881_; 
v_res_881_ = l_Lean_Attribute_Builtin_getIdent(v_stx_877_, v_a_878_, v_a_879_);
lean_dec(v_a_879_);
lean_dec_ref(v_a_878_);
return v_res_881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId_x3f(lean_object* v_stx_882_, lean_object* v_a_883_, lean_object* v_a_884_){
_start:
{
lean_object* v___x_886_; 
v___x_886_ = l_Lean_Attribute_Builtin_getIdent_x3f(v_stx_882_, v_a_883_, v_a_884_);
if (lean_ptr_tag(v___x_886_) == 0)
{
lean_object* v_a_887_; lean_object* v___x_889_; uint8_t v_isShared_890_; uint8_t v_isSharedCheck_907_; 
v_a_887_ = lean_ctor_get(v___x_886_, 0);
v_isSharedCheck_907_ = !lean_is_exclusive(v___x_886_);
if (v_isSharedCheck_907_ == 0)
{
v___x_889_ = v___x_886_;
v_isShared_890_ = v_isSharedCheck_907_;
goto v_resetjp_888_;
}
else
{
lean_inc(v_a_887_);
lean_dec(v___x_886_);
v___x_889_ = lean_box(0);
v_isShared_890_ = v_isSharedCheck_907_;
goto v_resetjp_888_;
}
v_resetjp_888_:
{
if (!lean_is_scalar(v_a_887_))
{
lean_object* v_val_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_906_; 
v_val_895_ = lean_ctor_get(v_a_887_, 0);
v_isSharedCheck_906_ = !lean_is_exclusive(v_a_887_);
if (v_isSharedCheck_906_ == 0)
{
v___x_897_ = v_a_887_;
v_isShared_898_ = v_isSharedCheck_906_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_val_895_);
lean_dec(v_a_887_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_906_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v___x_899_; lean_object* v___x_901_; 
v___x_899_ = l_Lean_Syntax_getId(v_val_895_);
lean_dec(v_val_895_);
if (v_isShared_898_ == 0)
{
lean_ctor_set(v___x_897_, 0, v___x_899_);
v___x_901_ = v___x_897_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v___x_899_);
v___x_901_ = v_reuseFailAlloc_905_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
lean_object* v___x_903_; 
if (v_isShared_890_ == 0)
{
lean_ctor_set(v___x_889_, 0, v___x_901_);
v___x_903_ = v___x_889_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v___x_901_);
v___x_903_ = v_reuseFailAlloc_904_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
return v___x_903_;
}
}
}
}
else
{
lean_object* v___x_891_; lean_object* v___x_893_; 
v___x_891_ = lean_box(0);
if (v_isShared_890_ == 0)
{
lean_ctor_set(v___x_889_, 0, v___x_891_);
v___x_893_ = v___x_889_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_894_; 
v_reuseFailAlloc_894_ = lean_alloc_ctor(0, 1, 0);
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
else
{
lean_object* v_a_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_915_; 
v_a_908_ = lean_ctor_get(v___x_886_, 0);
v_isSharedCheck_915_ = !lean_is_exclusive(v___x_886_);
if (v_isSharedCheck_915_ == 0)
{
v___x_910_ = v___x_886_;
v_isShared_911_ = v_isSharedCheck_915_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_a_908_);
lean_dec(v___x_886_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_915_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
lean_object* v___x_913_; 
if (v_isShared_911_ == 0)
{
v___x_913_ = v___x_910_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v_a_908_);
v___x_913_ = v_reuseFailAlloc_914_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
return v___x_913_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId_x3f___boxed(lean_object* v_stx_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l_Lean_Attribute_Builtin_getId_x3f(v_stx_916_, v_a_917_, v_a_918_);
lean_dec(v_a_918_);
lean_dec_ref(v_a_917_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId(lean_object* v_stx_921_, lean_object* v_a_922_, lean_object* v_a_923_){
_start:
{
lean_object* v___x_925_; 
v___x_925_ = l_Lean_Attribute_Builtin_getIdent(v_stx_921_, v_a_922_, v_a_923_);
if (lean_ptr_tag(v___x_925_) == 0)
{
lean_object* v_a_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_934_; 
v_a_926_ = lean_ctor_get(v___x_925_, 0);
v_isSharedCheck_934_ = !lean_is_exclusive(v___x_925_);
if (v_isSharedCheck_934_ == 0)
{
v___x_928_ = v___x_925_;
v_isShared_929_ = v_isSharedCheck_934_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_a_926_);
lean_dec(v___x_925_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_934_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_930_; lean_object* v___x_932_; 
v___x_930_ = l_Lean_Syntax_getId(v_a_926_);
lean_dec(v_a_926_);
if (v_isShared_929_ == 0)
{
lean_ctor_set(v___x_928_, 0, v___x_930_);
v___x_932_ = v___x_928_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v___x_930_);
v___x_932_ = v_reuseFailAlloc_933_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
return v___x_932_;
}
}
}
else
{
lean_object* v_a_935_; lean_object* v___x_937_; uint8_t v_isShared_938_; uint8_t v_isSharedCheck_942_; 
v_a_935_ = lean_ctor_get(v___x_925_, 0);
v_isSharedCheck_942_ = !lean_is_exclusive(v___x_925_);
if (v_isSharedCheck_942_ == 0)
{
v___x_937_ = v___x_925_;
v_isShared_938_ = v_isSharedCheck_942_;
goto v_resetjp_936_;
}
else
{
lean_inc(v_a_935_);
lean_dec(v___x_925_);
v___x_937_ = lean_box(0);
v_isShared_938_ = v_isSharedCheck_942_;
goto v_resetjp_936_;
}
v_resetjp_936_:
{
lean_object* v___x_940_; 
if (v_isShared_938_ == 0)
{
v___x_940_ = v___x_937_;
goto v_reusejp_939_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v_a_935_);
v___x_940_ = v_reuseFailAlloc_941_;
goto v_reusejp_939_;
}
v_reusejp_939_:
{
return v___x_940_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId___boxed(lean_object* v_stx_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_){
_start:
{
lean_object* v_res_947_; 
v_res_947_ = l_Lean_Attribute_Builtin_getId(v_stx_943_, v_a_944_, v_a_945_);
lean_dec(v_a_945_);
lean_dec_ref(v_a_944_);
return v_res_947_;
}
}
static lean_object* _init_l_Lean_getAttrParamOptPrio___closed__1(void){
_start:
{
lean_object* v___x_949_; lean_object* v___x_950_; 
v___x_949_ = ((lean_object*)(l_Lean_getAttrParamOptPrio___closed__0));
v___x_950_ = l_Lean_stringToMessageData(v___x_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAttrParamOptPrio(lean_object* v_optPrioStx_951_, lean_object* v_a_952_, lean_object* v_a_953_){
_start:
{
uint8_t v___x_955_; 
v___x_955_ = l_Lean_Syntax_isNone(v_optPrioStx_951_);
if (v___x_955_ == 0)
{
lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_956_ = lean_unsigned_to_nat(0u);
v___x_957_ = l_Lean_Syntax_getArg(v_optPrioStx_951_, v___x_956_);
v___x_958_ = l_Lean_Syntax_isNatLit_x3f(v___x_957_);
lean_dec(v___x_957_);
if (!lean_is_scalar(v___x_958_))
{
lean_object* v_val_964_; lean_object* v___x_966_; uint8_t v_isShared_967_; uint8_t v_isSharedCheck_971_; 
lean_dec(v_optPrioStx_951_);
v_val_964_ = lean_ctor_get(v___x_958_, 0);
v_isSharedCheck_971_ = !lean_is_exclusive(v___x_958_);
if (v_isSharedCheck_971_ == 0)
{
v___x_966_ = v___x_958_;
v_isShared_967_ = v_isSharedCheck_971_;
goto v_resetjp_965_;
}
else
{
lean_inc(v_val_964_);
lean_dec(v___x_958_);
v___x_966_ = lean_box(0);
v_isShared_967_ = v_isSharedCheck_971_;
goto v_resetjp_965_;
}
v_resetjp_965_:
{
lean_object* v___x_969_; 
if (v_isShared_967_ == 0)
{
lean_ctor_set_tag(v___x_966_, 0);
v___x_969_ = v___x_966_;
goto v_reusejp_968_;
}
else
{
lean_object* v_reuseFailAlloc_970_; 
v_reuseFailAlloc_970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_970_, 0, v_val_964_);
v___x_969_ = v_reuseFailAlloc_970_;
goto v_reusejp_968_;
}
v_reusejp_968_:
{
return v___x_969_;
}
}
}
else
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_959_ = lean_obj_once(&l_Lean_getAttrParamOptPrio___closed__1, &l_Lean_getAttrParamOptPrio___closed__1_once, _init_l_Lean_getAttrParamOptPrio___closed__1);
lean_inc(v_optPrioStx_951_);
v___x_960_ = l_Lean_MessageData_ofSyntax(v_optPrioStx_951_);
v___x_961_ = l_Lean_indentD(v___x_960_);
v___x_962_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_962_, 0, v___x_959_);
lean_ctor_set(v___x_962_, 1, v___x_961_);
v___x_963_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_optPrioStx_951_, v___x_962_, v_a_952_, v_a_953_);
lean_dec(v_optPrioStx_951_);
return v___x_963_;
}
}
else
{
lean_object* v___x_972_; lean_object* v___x_973_; 
lean_dec(v_optPrioStx_951_);
v___x_972_ = lean_unsigned_to_nat(1000u);
v___x_973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_973_, 0, v___x_972_);
return v___x_973_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttrParamOptPrio___boxed(lean_object* v_optPrioStx_974_, lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_){
_start:
{
lean_object* v_res_978_; 
v_res_978_ = l_Lean_getAttrParamOptPrio(v_optPrioStx_974_, v_a_975_, v_a_976_);
lean_dec(v_a_976_);
lean_dec_ref(v_a_975_);
return v_res_978_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_getPrio___closed__1(void){
_start:
{
lean_object* v___x_980_; lean_object* v___x_981_; 
v___x_980_ = ((lean_object*)(l_Lean_Attribute_Builtin_getPrio___closed__0));
v___x_981_ = l_Lean_stringToMessageData(v___x_980_);
return v___x_981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getPrio(lean_object* v_stx_982_, lean_object* v_a_983_, lean_object* v_a_984_){
_start:
{
lean_object* v___x_986_; lean_object* v___x_987_; uint8_t v___x_988_; 
lean_inc(v_stx_982_);
v___x_986_ = l_Lean_Syntax_getKind(v_stx_982_);
v___x_987_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__6));
v___x_988_ = lean_name_eq(v___x_986_, v___x_987_);
lean_dec(v___x_986_);
if (v___x_988_ == 0)
{
lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_989_ = lean_obj_once(&l_Lean_Attribute_Builtin_getPrio___closed__1, &l_Lean_Attribute_Builtin_getPrio___closed__1_once, _init_l_Lean_Attribute_Builtin_getPrio___closed__1);
lean_inc(v_stx_982_);
v___x_990_ = l_Lean_MessageData_ofSyntax(v_stx_982_);
v___x_991_ = l_Lean_indentD(v___x_990_);
v___x_992_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_992_, 0, v___x_989_);
lean_ctor_set(v___x_992_, 1, v___x_991_);
v___x_993_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_982_, v___x_992_, v_a_983_, v_a_984_);
lean_dec(v_stx_982_);
return v___x_993_;
}
else
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_994_ = lean_unsigned_to_nat(1u);
v___x_995_ = l_Lean_Syntax_getArg(v_stx_982_, v___x_994_);
lean_dec(v_stx_982_);
v___x_996_ = l_Lean_getAttrParamOptPrio(v___x_995_, v_a_983_, v_a_984_);
return v___x_996_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getPrio___boxed(lean_object* v_stx_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_){
_start:
{
lean_object* v_res_1001_; 
v_res_1001_ = l_Lean_Attribute_Builtin_getPrio(v_stx_997_, v_a_998_, v_a_999_);
lean_dec(v_a_999_);
lean_dec_ref(v_a_998_);
return v_res_1001_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1(void){
_start:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; 
v___x_1003_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__0));
v___x_1004_ = l_Lean_stringToMessageData(v___x_1003_);
return v___x_1004_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3(void){
_start:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___x_1006_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__2));
v___x_1007_ = l_Lean_stringToMessageData(v___x_1006_);
return v___x_1007_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5(void){
_start:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_1010_ = l_Lean_stringToMessageData(v___x_1009_);
return v___x_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___redArg(lean_object* v_inst_1011_, lean_object* v_inst_1012_, lean_object* v_name_1013_, uint8_t v_kind_1014_){
_start:
{
lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___y_1021_; 
v___x_1015_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1);
v___x_1016_ = l_Lean_MessageData_ofName(v_name_1013_);
v___x_1017_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1015_);
lean_ctor_set(v___x_1017_, 1, v___x_1016_);
v___x_1018_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3);
v___x_1019_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1019_, 0, v___x_1017_);
lean_ctor_set(v___x_1019_, 1, v___x_1018_);
switch(v_kind_1014_)
{
case 0:
{
lean_object* v___x_1028_; 
v___x_1028_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__0));
v___y_1021_ = v___x_1028_;
goto v___jp_1020_;
}
case 1:
{
lean_object* v___x_1029_; 
v___x_1029_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__1));
v___y_1021_ = v___x_1029_;
goto v___jp_1020_;
}
case 2:
{
lean_object* v___x_1030_; 
v___x_1030_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
v___y_1021_ = v___x_1030_;
goto v___jp_1020_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1020_:
{
lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
lean_inc_ref(v___y_1021_);
v___x_1022_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1022_, 0, v___y_1021_);
v___x_1023_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1022_);
v___x_1024_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1019_);
lean_ctor_set(v___x_1024_, 1, v___x_1023_);
v___x_1025_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_1026_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1024_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
v___x_1027_ = l_Lean_throwError___redArg(v_inst_1011_, v_inst_1012_, v___x_1026_);
return v___x_1027_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___redArg___boxed(lean_object* v_inst_1031_, lean_object* v_inst_1032_, lean_object* v_name_1033_, lean_object* v_kind_1034_){
_start:
{
uint8_t v_kind_boxed_1035_; lean_object* v_res_1036_; 
v_kind_boxed_1035_ = lean_unbox(v_kind_1034_);
v_res_1036_ = l_Lean_throwAttrMustBeGlobal___redArg(v_inst_1031_, v_inst_1032_, v_name_1033_, v_kind_boxed_1035_);
return v_res_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal(lean_object* v_m_1037_, lean_object* v_inst_1038_, lean_object* v_inst_1039_, lean_object* v_00_u03b1_1040_, lean_object* v_name_1041_, uint8_t v_kind_1042_){
_start:
{
lean_object* v___x_1043_; 
v___x_1043_ = l_Lean_throwAttrMustBeGlobal___redArg(v_inst_1038_, v_inst_1039_, v_name_1041_, v_kind_1042_);
return v___x_1043_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___boxed(lean_object* v_m_1044_, lean_object* v_inst_1045_, lean_object* v_inst_1046_, lean_object* v_00_u03b1_1047_, lean_object* v_name_1048_, lean_object* v_kind_1049_){
_start:
{
uint8_t v_kind_boxed_1050_; lean_object* v_res_1051_; 
v_kind_boxed_1050_ = lean_unbox(v_kind_1049_);
v_res_1051_ = l_Lean_throwAttrMustBeGlobal(v_m_1044_, v_inst_1045_, v_inst_1046_, v_00_u03b1_1047_, v_name_1048_, v_kind_boxed_1050_);
return v_res_1051_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1(void){
_start:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; 
v___x_1053_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___redArg___closed__0));
v___x_1054_ = l_Lean_stringToMessageData(v___x_1053_);
return v___x_1054_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3(void){
_start:
{
lean_object* v___x_1056_; lean_object* v___x_1057_; 
v___x_1056_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___redArg___closed__2));
v___x_1057_ = l_Lean_stringToMessageData(v___x_1056_);
return v___x_1057_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5(void){
_start:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1059_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___redArg___closed__4));
v___x_1060_ = l_Lean_stringToMessageData(v___x_1059_);
return v___x_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___redArg(lean_object* v_inst_1061_, lean_object* v_inst_1062_, lean_object* v_attrName_1063_, lean_object* v_declName_1064_){
_start:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; uint8_t v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; 
v___x_1065_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1066_ = l_Lean_MessageData_ofName(v_attrName_1063_);
v___x_1067_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1067_, 0, v___x_1065_);
lean_ctor_set(v___x_1067_, 1, v___x_1066_);
v___x_1068_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1069_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1069_, 0, v___x_1067_);
lean_ctor_set(v___x_1069_, 1, v___x_1068_);
v___x_1070_ = 0;
v___x_1071_ = l_Lean_MessageData_ofConstName(v_declName_1064_, v___x_1070_);
v___x_1072_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1069_);
lean_ctor_set(v___x_1072_, 1, v___x_1071_);
v___x_1073_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5);
v___x_1074_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1072_);
lean_ctor_set(v___x_1074_, 1, v___x_1073_);
v___x_1075_ = l_Lean_throwError___redArg(v_inst_1061_, v_inst_1062_, v___x_1074_);
return v___x_1075_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule(lean_object* v_m_1076_, lean_object* v_inst_1077_, lean_object* v_inst_1078_, lean_object* v_00_u03b1_1079_, lean_object* v_attrName_1080_, lean_object* v_declName_1081_){
_start:
{
lean_object* v___x_1082_; 
v___x_1082_ = l_Lean_throwAttrDeclInImportedModule___redArg(v_inst_1077_, v_inst_1078_, v_attrName_1080_, v_declName_1081_);
return v___x_1082_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1(void){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___redArg___closed__0));
v___x_1085_ = l_Lean_stringToMessageData(v___x_1084_);
return v___x_1085_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3(void){
_start:
{
lean_object* v___x_1087_; lean_object* v___x_1088_; 
v___x_1087_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___redArg___closed__2));
v___x_1088_ = l_Lean_stringToMessageData(v___x_1087_);
return v___x_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___redArg(lean_object* v_inst_1089_, lean_object* v_inst_1090_, lean_object* v_attrName_1091_, lean_object* v_declName_1092_, lean_object* v_asyncPrefix_x3f_1093_){
_start:
{
lean_object* v___y_1095_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_1093_))
{
lean_object* v_val_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; 
v_val_1109_ = lean_ctor_get(v_asyncPrefix_x3f_1093_, 0);
lean_inc(v_val_1109_);
lean_dec_ref_known(v_asyncPrefix_x3f_1093_, 1);
v___x_1110_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3);
v___x_1111_ = l_Lean_MessageData_ofName(v_val_1109_);
v___x_1112_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1112_, 0, v___x_1110_);
lean_ctor_set(v___x_1112_, 1, v___x_1111_);
v___x_1113_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_1114_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1114_, 0, v___x_1112_);
lean_ctor_set(v___x_1114_, 1, v___x_1113_);
v___y_1095_ = v___x_1114_;
goto v___jp_1094_;
}
else
{
lean_object* v___x_1108_; 
v___x_1108_ = l_Lean_MessageData_nil;
v___y_1095_ = v___x_1108_;
goto v___jp_1094_;
}
v___jp_1094_:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; uint8_t v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; 
v___x_1096_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1097_ = l_Lean_MessageData_ofName(v_attrName_1091_);
v___x_1098_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1096_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
v___x_1099_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1100_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1098_);
lean_ctor_set(v___x_1100_, 1, v___x_1099_);
v___x_1101_ = 0;
v___x_1102_ = l_Lean_MessageData_ofConstName(v_declName_1092_, v___x_1101_);
v___x_1103_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1103_, 0, v___x_1100_);
lean_ctor_set(v___x_1103_, 1, v___x_1102_);
v___x_1104_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1);
v___x_1105_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1105_, 0, v___x_1103_);
lean_ctor_set(v___x_1105_, 1, v___x_1104_);
v___x_1106_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1106_, 0, v___x_1105_);
lean_ctor_set(v___x_1106_, 1, v___y_1095_);
v___x_1107_ = l_Lean_throwError___redArg(v_inst_1089_, v_inst_1090_, v___x_1106_);
return v___x_1107_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx(lean_object* v_m_1115_, lean_object* v_inst_1116_, lean_object* v_inst_1117_, lean_object* v_00_u03b1_1118_, lean_object* v_attrName_1119_, lean_object* v_declName_1120_, lean_object* v_asyncPrefix_x3f_1121_){
_start:
{
lean_object* v___x_1122_; 
v___x_1122_ = l_Lean_throwAttrNotInAsyncCtx___redArg(v_inst_1116_, v_inst_1117_, v_attrName_1119_, v_declName_1120_, v_asyncPrefix_x3f_1121_);
return v___x_1122_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1(void){
_start:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1124_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__0));
v___x_1125_ = l_Lean_stringToMessageData(v___x_1124_);
return v___x_1125_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3(void){
_start:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; 
v___x_1127_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__2));
v___x_1128_ = l_Lean_stringToMessageData(v___x_1127_);
return v___x_1128_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5(void){
_start:
{
lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1130_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__4));
v___x_1131_ = l_Lean_stringToMessageData(v___x_1130_);
return v___x_1131_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7(void){
_start:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1133_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__6));
v___x_1134_ = l_Lean_stringToMessageData(v___x_1133_);
return v___x_1134_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg(lean_object* v_inst_1135_, lean_object* v_inst_1136_, lean_object* v_attrName_1137_, lean_object* v_declName_1138_, lean_object* v_givenType_1139_, lean_object* v_expectedType_1140_){
_start:
{
lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; uint8_t v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; 
v___x_1141_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1142_ = l_Lean_MessageData_ofName(v_attrName_1137_);
lean_inc_ref(v___x_1142_);
v___x_1143_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1143_, 0, v___x_1141_);
lean_ctor_set(v___x_1143_, 1, v___x_1142_);
v___x_1144_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1145_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1143_);
lean_ctor_set(v___x_1145_, 1, v___x_1144_);
v___x_1146_ = 0;
v___x_1147_ = l_Lean_MessageData_ofConstName(v_declName_1138_, v___x_1146_);
v___x_1148_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1145_);
lean_ctor_set(v___x_1148_, 1, v___x_1147_);
v___x_1149_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3);
v___x_1150_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1148_);
lean_ctor_set(v___x_1150_, 1, v___x_1149_);
v___x_1151_ = l_Lean_indentExpr(v_givenType_1139_);
v___x_1152_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1152_, 0, v___x_1150_);
lean_ctor_set(v___x_1152_, 1, v___x_1151_);
v___x_1153_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5);
v___x_1154_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1152_);
lean_ctor_set(v___x_1154_, 1, v___x_1153_);
v___x_1155_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
lean_ctor_set(v___x_1155_, 1, v___x_1142_);
v___x_1156_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7);
v___x_1157_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1155_);
lean_ctor_set(v___x_1157_, 1, v___x_1156_);
v___x_1158_ = l_Lean_indentExpr(v_expectedType_1140_);
v___x_1159_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1157_);
lean_ctor_set(v___x_1159_, 1, v___x_1158_);
v___x_1160_ = l_Lean_throwError___redArg(v_inst_1135_, v_inst_1136_, v___x_1159_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclNotOfExpectedType(lean_object* v_m_1161_, lean_object* v_inst_1162_, lean_object* v_inst_1163_, lean_object* v_00_u03b1_1164_, lean_object* v_attrName_1165_, lean_object* v_declName_1166_, lean_object* v_givenType_1167_, lean_object* v_expectedType_1168_){
_start:
{
lean_object* v___x_1169_; 
v___x_1169_ = l_Lean_throwAttrDeclNotOfExpectedType___redArg(v_inst_1162_, v_inst_1163_, v_attrName_1165_, v_declName_1166_, v_givenType_1167_, v_expectedType_1168_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(lean_object* v_constName_1170_, uint8_t v_skipRealize_1171_, lean_object* v___y_1172_){
_start:
{
lean_object* v___x_1174_; lean_object* v_env_1175_; uint8_t v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1174_ = lean_st_ref_get(v___y_1172_);
v_env_1175_ = lean_ctor_get(v___x_1174_, 0);
lean_inc_ref(v_env_1175_);
lean_dec(v___x_1174_);
v___x_1176_ = l_Lean_Environment_contains(v_env_1175_, v_constName_1170_, v_skipRealize_1171_);
lean_dec_ref(v_env_1175_);
v___x_1177_ = lean_box(v___x_1176_);
v___x_1178_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1178_, 0, v___x_1177_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg___boxed(lean_object* v_constName_1179_, lean_object* v_skipRealize_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
uint8_t v_skipRealize_boxed_1183_; lean_object* v_res_1184_; 
v_skipRealize_boxed_1183_ = lean_unbox(v_skipRealize_1180_);
v_res_1184_ = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(v_constName_1179_, v_skipRealize_boxed_1183_, v___y_1181_);
lean_dec(v___y_1181_);
lean_dec(v_constName_1179_);
return v_res_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1(lean_object* v_constName_1185_, uint8_t v_skipRealize_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_){
_start:
{
lean_object* v___x_1190_; 
v___x_1190_ = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(v_constName_1185_, v_skipRealize_1186_, v___y_1188_);
return v___x_1190_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___boxed(lean_object* v_constName_1191_, lean_object* v_skipRealize_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_){
_start:
{
uint8_t v_skipRealize_boxed_1196_; lean_object* v_res_1197_; 
v_skipRealize_boxed_1196_ = lean_unbox(v_skipRealize_1192_);
v_res_1197_ = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1(v_constName_1191_, v_skipRealize_boxed_1196_, v___y_1193_, v___y_1194_);
lean_dec(v___y_1194_);
lean_dec_ref(v___y_1193_);
lean_dec(v_constName_1191_);
return v_res_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(lean_object* v___y_1198_, uint8_t v_isExporting_1199_, lean_object* v___x_1200_, lean_object* v_a_x3f_1201_){
_start:
{
lean_object* v___x_1203_; lean_object* v_env_1204_; lean_object* v_nextMacroScope_1205_; lean_object* v_ngen_1206_; lean_object* v_auxDeclNGen_1207_; lean_object* v_traceState_1208_; lean_object* v_recordedDeps_1209_; lean_object* v_messages_1210_; lean_object* v_infoState_1211_; lean_object* v_snapshotTasks_1212_; lean_object* v___x_1214_; uint8_t v_isShared_1215_; uint8_t v_isSharedCheck_1223_; 
v___x_1203_ = lean_st_ref_take(v___y_1198_);
v_env_1204_ = lean_ctor_get(v___x_1203_, 0);
v_nextMacroScope_1205_ = lean_ctor_get(v___x_1203_, 1);
v_ngen_1206_ = lean_ctor_get(v___x_1203_, 2);
v_auxDeclNGen_1207_ = lean_ctor_get(v___x_1203_, 3);
v_traceState_1208_ = lean_ctor_get(v___x_1203_, 4);
v_recordedDeps_1209_ = lean_ctor_get(v___x_1203_, 6);
v_messages_1210_ = lean_ctor_get(v___x_1203_, 7);
v_infoState_1211_ = lean_ctor_get(v___x_1203_, 8);
v_snapshotTasks_1212_ = lean_ctor_get(v___x_1203_, 9);
v_isSharedCheck_1223_ = !lean_is_exclusive(v___x_1203_);
if (v_isSharedCheck_1223_ == 0)
{
lean_object* v_unused_1224_; 
v_unused_1224_ = lean_ctor_get(v___x_1203_, 5);
lean_dec(v_unused_1224_);
v___x_1214_ = v___x_1203_;
v_isShared_1215_ = v_isSharedCheck_1223_;
goto v_resetjp_1213_;
}
else
{
lean_inc(v_snapshotTasks_1212_);
lean_inc(v_infoState_1211_);
lean_inc(v_messages_1210_);
lean_inc(v_recordedDeps_1209_);
lean_inc(v_traceState_1208_);
lean_inc(v_auxDeclNGen_1207_);
lean_inc(v_ngen_1206_);
lean_inc(v_nextMacroScope_1205_);
lean_inc(v_env_1204_);
lean_dec(v___x_1203_);
v___x_1214_ = lean_box(0);
v_isShared_1215_ = v_isSharedCheck_1223_;
goto v_resetjp_1213_;
}
v_resetjp_1213_:
{
lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1219_; 
v___x_1216_ = lean_box(0);
v___x_1217_ = l_Lean_Environment_setExporting(v_env_1204_, v_isExporting_1199_);
if (v_isShared_1215_ == 0)
{
lean_ctor_set(v___x_1214_, 5, v___x_1200_);
lean_ctor_set(v___x_1214_, 0, v___x_1217_);
v___x_1219_ = v___x_1214_;
goto v_reusejp_1218_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v___x_1217_);
lean_ctor_set(v_reuseFailAlloc_1222_, 1, v_nextMacroScope_1205_);
lean_ctor_set(v_reuseFailAlloc_1222_, 2, v_ngen_1206_);
lean_ctor_set(v_reuseFailAlloc_1222_, 3, v_auxDeclNGen_1207_);
lean_ctor_set(v_reuseFailAlloc_1222_, 4, v_traceState_1208_);
lean_ctor_set(v_reuseFailAlloc_1222_, 5, v___x_1200_);
lean_ctor_set(v_reuseFailAlloc_1222_, 6, v_recordedDeps_1209_);
lean_ctor_set(v_reuseFailAlloc_1222_, 7, v_messages_1210_);
lean_ctor_set(v_reuseFailAlloc_1222_, 8, v_infoState_1211_);
lean_ctor_set(v_reuseFailAlloc_1222_, 9, v_snapshotTasks_1212_);
v___x_1219_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1218_;
}
v_reusejp_1218_:
{
lean_object* v___x_1220_; lean_object* v___x_1221_; 
v___x_1220_ = lean_st_ref_put(v___y_1198_, v___x_1219_);
v___x_1221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1221_, 0, v___x_1216_);
return v___x_1221_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0___boxed(lean_object* v___y_1225_, lean_object* v_isExporting_1226_, lean_object* v___x_1227_, lean_object* v_a_x3f_1228_, lean_object* v___y_1229_){
_start:
{
uint8_t v_isExporting_boxed_1230_; lean_object* v_res_1231_; 
v_isExporting_boxed_1230_ = lean_unbox(v_isExporting_1226_);
v_res_1231_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(v___y_1225_, v_isExporting_boxed_1230_, v___x_1227_, v_a_x3f_1228_);
lean_dec(v_a_x3f_1228_);
lean_dec(v___y_1225_);
return v_res_1231_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1232_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0);
v___x_1233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1233_, 0, v___x_1232_);
return v___x_1233_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___x_1234_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0);
v___x_1235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1235_, 0, v___x_1234_);
lean_ctor_set(v___x_1235_, 1, v___x_1234_);
return v___x_1235_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(lean_object* v_x_1236_, uint8_t v_isExporting_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_){
_start:
{
lean_object* v___x_1241_; lean_object* v_env_1242_; lean_object* v___x_1243_; uint8_t v_isModule_1244_; 
v___x_1241_ = lean_st_ref_get(v___y_1239_);
v_env_1242_ = lean_ctor_get(v___x_1241_, 0);
lean_inc_ref(v_env_1242_);
lean_dec(v___x_1241_);
v___x_1243_ = l_Lean_Environment_header(v_env_1242_);
v_isModule_1244_ = lean_ctor_get_uint8(v___x_1243_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1243_);
if (v_isModule_1244_ == 0)
{
lean_object* v___x_1245_; 
lean_dec_ref(v_env_1242_);
lean_inc(v___y_1239_);
lean_inc_ref(v___y_1238_);
v___x_1245_ = lean_apply_3(v_x_1236_, v___y_1238_, v___y_1239_, lean_box(0));
return v___x_1245_;
}
else
{
uint8_t v_isExporting_1246_; 
v_isExporting_1246_ = lean_ctor_get_uint8(v_env_1242_, sizeof(void*)*13);
lean_dec_ref(v_env_1242_);
if (v_isExporting_1237_ == 0)
{
if (v_isExporting_1246_ == 0)
{
lean_object* v___x_1298_; 
lean_inc(v___y_1239_);
lean_inc_ref(v___y_1238_);
v___x_1298_ = lean_apply_3(v_x_1236_, v___y_1238_, v___y_1239_, lean_box(0));
return v___x_1298_;
}
else
{
goto v___jp_1247_;
}
}
else
{
if (v_isExporting_1246_ == 0)
{
goto v___jp_1247_;
}
else
{
lean_object* v___x_1299_; 
lean_inc(v___y_1239_);
lean_inc_ref(v___y_1238_);
v___x_1299_ = lean_apply_3(v_x_1236_, v___y_1238_, v___y_1239_, lean_box(0));
return v___x_1299_;
}
}
v___jp_1247_:
{
lean_object* v___x_1248_; lean_object* v_env_1249_; lean_object* v_nextMacroScope_1250_; lean_object* v_ngen_1251_; lean_object* v_auxDeclNGen_1252_; lean_object* v_traceState_1253_; lean_object* v_recordedDeps_1254_; lean_object* v_messages_1255_; lean_object* v_infoState_1256_; lean_object* v_snapshotTasks_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1296_; 
v___x_1248_ = lean_st_ref_take(v___y_1239_);
v_env_1249_ = lean_ctor_get(v___x_1248_, 0);
v_nextMacroScope_1250_ = lean_ctor_get(v___x_1248_, 1);
v_ngen_1251_ = lean_ctor_get(v___x_1248_, 2);
v_auxDeclNGen_1252_ = lean_ctor_get(v___x_1248_, 3);
v_traceState_1253_ = lean_ctor_get(v___x_1248_, 4);
v_recordedDeps_1254_ = lean_ctor_get(v___x_1248_, 6);
v_messages_1255_ = lean_ctor_get(v___x_1248_, 7);
v_infoState_1256_ = lean_ctor_get(v___x_1248_, 8);
v_snapshotTasks_1257_ = lean_ctor_get(v___x_1248_, 9);
v_isSharedCheck_1296_ = !lean_is_exclusive(v___x_1248_);
if (v_isSharedCheck_1296_ == 0)
{
lean_object* v_unused_1297_; 
v_unused_1297_ = lean_ctor_get(v___x_1248_, 5);
lean_dec(v_unused_1297_);
v___x_1259_ = v___x_1248_;
v_isShared_1260_ = v_isSharedCheck_1296_;
goto v_resetjp_1258_;
}
else
{
lean_inc(v_snapshotTasks_1257_);
lean_inc(v_infoState_1256_);
lean_inc(v_messages_1255_);
lean_inc(v_recordedDeps_1254_);
lean_inc(v_traceState_1253_);
lean_inc(v_auxDeclNGen_1252_);
lean_inc(v_ngen_1251_);
lean_inc(v_nextMacroScope_1250_);
lean_inc(v_env_1249_);
lean_dec(v___x_1248_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1296_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1264_; 
v___x_1261_ = l_Lean_Environment_setExporting(v_env_1249_, v_isExporting_1237_);
v___x_1262_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
if (v_isShared_1260_ == 0)
{
lean_ctor_set(v___x_1259_, 5, v___x_1262_);
lean_ctor_set(v___x_1259_, 0, v___x_1261_);
v___x_1264_ = v___x_1259_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v___x_1261_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v_nextMacroScope_1250_);
lean_ctor_set(v_reuseFailAlloc_1295_, 2, v_ngen_1251_);
lean_ctor_set(v_reuseFailAlloc_1295_, 3, v_auxDeclNGen_1252_);
lean_ctor_set(v_reuseFailAlloc_1295_, 4, v_traceState_1253_);
lean_ctor_set(v_reuseFailAlloc_1295_, 5, v___x_1262_);
lean_ctor_set(v_reuseFailAlloc_1295_, 6, v_recordedDeps_1254_);
lean_ctor_set(v_reuseFailAlloc_1295_, 7, v_messages_1255_);
lean_ctor_set(v_reuseFailAlloc_1295_, 8, v_infoState_1256_);
lean_ctor_set(v_reuseFailAlloc_1295_, 9, v_snapshotTasks_1257_);
v___x_1264_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
lean_object* v___x_1265_; lean_object* v_r_1266_; 
v___x_1265_ = lean_st_ref_put(v___y_1239_, v___x_1264_);
lean_inc(v___y_1239_);
lean_inc_ref(v___y_1238_);
v_r_1266_ = lean_apply_3(v_x_1236_, v___y_1238_, v___y_1239_, lean_box(0));
if (lean_ptr_tag(v_r_1266_) == 0)
{
lean_object* v_a_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1283_; 
v_a_1267_ = lean_ctor_get(v_r_1266_, 0);
v_isSharedCheck_1283_ = !lean_is_exclusive(v_r_1266_);
if (v_isSharedCheck_1283_ == 0)
{
v___x_1269_ = v_r_1266_;
v_isShared_1270_ = v_isSharedCheck_1283_;
goto v_resetjp_1268_;
}
else
{
lean_inc(v_a_1267_);
lean_dec(v_r_1266_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1283_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v___x_1272_; 
lean_inc(v_a_1267_);
if (v_isShared_1270_ == 0)
{
lean_ctor_set_tag(v___x_1269_, 1);
v___x_1272_ = v___x_1269_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v_a_1267_);
v___x_1272_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
lean_object* v___x_1273_; lean_object* v___x_1275_; uint8_t v_isShared_1276_; uint8_t v_isSharedCheck_1280_; 
v___x_1273_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(v___y_1239_, v_isExporting_1246_, v___x_1262_, v___x_1272_);
lean_dec_ref(v___x_1272_);
v_isSharedCheck_1280_ = !lean_is_exclusive(v___x_1273_);
if (v_isSharedCheck_1280_ == 0)
{
lean_object* v_unused_1281_; 
v_unused_1281_ = lean_ctor_get(v___x_1273_, 0);
lean_dec(v_unused_1281_);
v___x_1275_ = v___x_1273_;
v_isShared_1276_ = v_isSharedCheck_1280_;
goto v_resetjp_1274_;
}
else
{
lean_dec(v___x_1273_);
v___x_1275_ = lean_box(0);
v_isShared_1276_ = v_isSharedCheck_1280_;
goto v_resetjp_1274_;
}
v_resetjp_1274_:
{
lean_object* v___x_1278_; 
if (v_isShared_1276_ == 0)
{
lean_ctor_set(v___x_1275_, 0, v_a_1267_);
v___x_1278_ = v___x_1275_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1279_; 
v_reuseFailAlloc_1279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1279_, 0, v_a_1267_);
v___x_1278_ = v_reuseFailAlloc_1279_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
return v___x_1278_;
}
}
}
}
}
else
{
lean_object* v_a_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1293_; 
v_a_1284_ = lean_ctor_get(v_r_1266_, 0);
lean_inc(v_a_1284_);
lean_dec_ref_known(v_r_1266_, 1);
v___x_1285_ = lean_box(0);
v___x_1286_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(v___y_1239_, v_isExporting_1246_, v___x_1262_, v___x_1285_);
v_isSharedCheck_1293_ = !lean_is_exclusive(v___x_1286_);
if (v_isSharedCheck_1293_ == 0)
{
lean_object* v_unused_1294_; 
v_unused_1294_ = lean_ctor_get(v___x_1286_, 0);
lean_dec(v_unused_1294_);
v___x_1288_ = v___x_1286_;
v_isShared_1289_ = v_isSharedCheck_1293_;
goto v_resetjp_1287_;
}
else
{
lean_dec(v___x_1286_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1293_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
lean_object* v___x_1291_; 
if (v_isShared_1289_ == 0)
{
lean_ctor_set_tag(v___x_1288_, 1);
lean_ctor_set(v___x_1288_, 0, v_a_1284_);
v___x_1291_ = v___x_1288_;
goto v_reusejp_1290_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v_a_1284_);
v___x_1291_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1290_;
}
v_reusejp_1290_:
{
return v___x_1291_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___boxed(lean_object* v_x_1300_, lean_object* v_isExporting_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
uint8_t v_isExporting_boxed_1305_; lean_object* v_res_1306_; 
v_isExporting_boxed_1305_ = lean_unbox(v_isExporting_1301_);
v_res_1306_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(v_x_1300_, v_isExporting_boxed_1305_, v___y_1302_, v___y_1303_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
return v_res_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2(lean_object* v_00_u03b1_1307_, lean_object* v_x_1308_, uint8_t v_isExporting_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_){
_start:
{
lean_object* v___x_1313_; 
v___x_1313_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(v_x_1308_, v_isExporting_1309_, v___y_1310_, v___y_1311_);
return v___x_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___boxed(lean_object* v_00_u03b1_1314_, lean_object* v_x_1315_, lean_object* v_isExporting_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
uint8_t v_isExporting_boxed_1320_; lean_object* v_res_1321_; 
v_isExporting_boxed_1320_ = lean_unbox(v_isExporting_1316_);
v_res_1321_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2(v_00_u03b1_1314_, v_x_1315_, v_isExporting_boxed_1320_, v___y_1317_, v___y_1318_);
lean_dec(v___y_1318_);
lean_dec_ref(v___y_1317_);
return v_res_1321_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(lean_object* v_opts_1322_, lean_object* v_opt_1323_){
_start:
{
lean_object* v_name_1324_; lean_object* v_defValue_1325_; lean_object* v_map_1326_; lean_object* v___x_1327_; 
v_name_1324_ = lean_ctor_get(v_opt_1323_, 0);
v_defValue_1325_ = lean_ctor_get(v_opt_1323_, 1);
v_map_1326_ = lean_ctor_get(v_opts_1322_, 0);
v___x_1327_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1326_, v_name_1324_);
if (!lean_is_scalar(v___x_1327_))
{
lean_object* v_val_1329_; 
v_val_1329_ = lean_ctor_get(v___x_1327_, 0);
lean_inc(v_val_1329_);
lean_dec_ref_known(v___x_1327_, 1);
if (lean_obj_tag(v_val_1329_) == 1)
{
uint8_t v_v_1330_; 
v_v_1330_ = lean_ctor_get_uint8(v_val_1329_, 0);
lean_dec_ref_known(v_val_1329_, 0);
return v_v_1330_;
}
else
{
uint8_t v___x_1331_; 
lean_dec(v_val_1329_);
v___x_1331_ = lean_unbox(v_defValue_1325_);
return v___x_1331_;
}
}
else
{
uint8_t v___x_1328_; 
v___x_1328_ = lean_unbox(v_defValue_1325_);
return v___x_1328_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3___boxed(lean_object* v_opts_1332_, lean_object* v_opt_1333_){
_start:
{
uint8_t v_res_1334_; lean_object* v_r_1335_; 
v_res_1334_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(v_opts_1332_, v_opt_1333_);
lean_dec_ref(v_opt_1333_);
lean_dec_ref(v_opts_1332_);
v_r_1335_ = lean_box(v_res_1334_);
return v_r_1335_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0(uint8_t v_suppressElabErrors_1343_, lean_object* v_x_1344_){
_start:
{
if (lean_obj_tag(v_x_1344_) == 1)
{
lean_object* v_pre_1345_; 
v_pre_1345_ = lean_ctor_get(v_x_1344_, 0);
switch(lean_obj_tag(v_pre_1345_))
{
case 1:
{
lean_object* v_pre_1346_; 
v_pre_1346_ = lean_ctor_get(v_pre_1345_, 0);
switch(lean_obj_tag(v_pre_1346_))
{
case 0:
{
lean_object* v_str_1347_; lean_object* v_str_1348_; lean_object* v___x_1349_; uint8_t v___x_1350_; 
v_str_1347_ = lean_ctor_get(v_x_1344_, 1);
v_str_1348_ = lean_ctor_get(v_pre_1345_, 1);
v___x_1349_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__0));
v___x_1350_ = lean_string_dec_eq(v_str_1348_, v___x_1349_);
if (v___x_1350_ == 0)
{
lean_object* v___x_1351_; uint8_t v___x_1352_; 
v___x_1351_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__2));
v___x_1352_ = lean_string_dec_eq(v_str_1348_, v___x_1351_);
if (v___x_1352_ == 0)
{
return v___x_1352_;
}
else
{
lean_object* v___x_1353_; uint8_t v___x_1354_; 
v___x_1353_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__1));
v___x_1354_ = lean_string_dec_eq(v_str_1347_, v___x_1353_);
if (v___x_1354_ == 0)
{
return v___x_1354_;
}
else
{
return v_suppressElabErrors_1343_;
}
}
}
else
{
lean_object* v___x_1355_; uint8_t v___x_1356_; 
v___x_1355_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__2));
v___x_1356_ = lean_string_dec_eq(v_str_1347_, v___x_1355_);
if (v___x_1356_ == 0)
{
return v___x_1356_;
}
else
{
return v_suppressElabErrors_1343_;
}
}
}
case 1:
{
lean_object* v_pre_1357_; 
v_pre_1357_ = lean_ctor_get(v_pre_1346_, 0);
if (lean_obj_tag(v_pre_1357_) == 0)
{
lean_object* v_str_1358_; lean_object* v_str_1359_; lean_object* v_str_1360_; lean_object* v___x_1361_; uint8_t v___x_1362_; 
v_str_1358_ = lean_ctor_get(v_x_1344_, 1);
v_str_1359_ = lean_ctor_get(v_pre_1345_, 1);
v_str_1360_ = lean_ctor_get(v_pre_1346_, 1);
v___x_1361_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__3));
v___x_1362_ = lean_string_dec_eq(v_str_1360_, v___x_1361_);
if (v___x_1362_ == 0)
{
return v___x_1362_;
}
else
{
lean_object* v___x_1363_; uint8_t v___x_1364_; 
v___x_1363_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__4));
v___x_1364_ = lean_string_dec_eq(v_str_1359_, v___x_1363_);
if (v___x_1364_ == 0)
{
return v___x_1364_;
}
else
{
lean_object* v___x_1365_; uint8_t v___x_1366_; 
v___x_1365_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__5));
v___x_1366_ = lean_string_dec_eq(v_str_1358_, v___x_1365_);
if (v___x_1366_ == 0)
{
return v___x_1366_;
}
else
{
return v_suppressElabErrors_1343_;
}
}
}
}
else
{
uint8_t v___x_1367_; 
v___x_1367_ = 0;
return v___x_1367_;
}
}
default: 
{
uint8_t v___x_1368_; 
v___x_1368_ = 0;
return v___x_1368_;
}
}
}
case 0:
{
lean_object* v_str_1369_; lean_object* v___x_1370_; uint8_t v___x_1371_; 
v_str_1369_ = lean_ctor_get(v_x_1344_, 1);
v___x_1370_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__6));
v___x_1371_ = lean_string_dec_eq(v_str_1369_, v___x_1370_);
if (v___x_1371_ == 0)
{
return v___x_1371_;
}
else
{
return v_suppressElabErrors_1343_;
}
}
default: 
{
uint8_t v___x_1372_; 
v___x_1372_ = 0;
return v___x_1372_;
}
}
}
else
{
uint8_t v___x_1373_; 
v___x_1373_ = 0;
return v___x_1373_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___boxed(lean_object* v_suppressElabErrors_1374_, lean_object* v_x_1375_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1376_; uint8_t v_res_1377_; lean_object* v_r_1378_; 
v_suppressElabErrors_boxed_1376_ = lean_unbox(v_suppressElabErrors_1374_);
v_res_1377_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0(v_suppressElabErrors_boxed_1376_, v_x_1375_);
lean_dec(v_x_1375_);
v_r_1378_ = lean_box(v_res_1377_);
return v_r_1378_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(lean_object* v_ref_1379_, lean_object* v_msgData_1380_, uint8_t v_severity_1381_, uint8_t v_isSilent_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_){
_start:
{
uint8_t v___y_1387_; lean_object* v___y_1388_; lean_object* v___y_1389_; lean_object* v___y_1390_; uint8_t v___y_1391_; lean_object* v___y_1392_; lean_object* v___y_1393_; lean_object* v_toCold_1394_; lean_object* v___y_1395_; lean_object* v___y_1424_; lean_object* v___y_1425_; lean_object* v___y_1426_; lean_object* v___y_1427_; uint8_t v___y_1428_; uint8_t v___y_1429_; uint8_t v___y_1430_; lean_object* v___y_1431_; lean_object* v___y_1451_; uint8_t v___y_1452_; lean_object* v___y_1453_; uint8_t v___y_1454_; lean_object* v___y_1455_; uint8_t v___y_1456_; lean_object* v___y_1457_; uint8_t v___y_1461_; uint8_t v___y_1462_; uint8_t v___x_1472_; uint8_t v___y_1474_; uint8_t v___x_1480_; 
v___x_1472_ = 2;
v___x_1480_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1381_, v___x_1472_);
if (v___x_1480_ == 0)
{
v___y_1474_ = v___x_1480_;
goto v___jp_1473_;
}
else
{
uint8_t v___x_1481_; 
lean_inc_ref(v_msgData_1380_);
v___x_1481_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1380_);
if (v___x_1481_ == 0)
{
v___y_1474_ = v___x_1481_;
goto v___jp_1473_;
}
else
{
lean_object* v___x_1482_; lean_object* v___x_1483_; 
lean_dec_ref(v_msgData_1380_);
v___x_1482_ = lean_box(0);
v___x_1483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1482_);
return v___x_1483_;
}
}
v___jp_1386_:
{
lean_object* v_currNamespace_1396_; lean_object* v_openDecls_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v_env_1402_; lean_object* v_nextMacroScope_1403_; lean_object* v_ngen_1404_; lean_object* v_auxDeclNGen_1405_; lean_object* v_traceState_1406_; lean_object* v_cache_1407_; lean_object* v_recordedDeps_1408_; lean_object* v_messages_1409_; lean_object* v_infoState_1410_; lean_object* v_snapshotTasks_1411_; lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1422_; 
v_currNamespace_1396_ = lean_ctor_get(v_toCold_1394_, 4);
v_openDecls_1397_ = lean_ctor_get(v_toCold_1394_, 5);
lean_inc(v_openDecls_1397_);
lean_inc(v_currNamespace_1396_);
v___x_1398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1398_, 0, v_currNamespace_1396_);
lean_ctor_set(v___x_1398_, 1, v_openDecls_1397_);
v___x_1399_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1399_, 0, v___x_1398_);
lean_ctor_set(v___x_1399_, 1, v___y_1388_);
lean_inc_ref(v___y_1390_);
lean_inc_ref(v___y_1392_);
v___x_1400_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1400_, 0, v___y_1392_);
lean_ctor_set(v___x_1400_, 1, v___y_1389_);
lean_ctor_set(v___x_1400_, 2, v___y_1393_);
lean_ctor_set(v___x_1400_, 3, v___y_1390_);
lean_ctor_set(v___x_1400_, 4, v___x_1399_);
lean_ctor_set_uint8(v___x_1400_, sizeof(void*)*5, v___y_1387_);
lean_ctor_set_uint8(v___x_1400_, sizeof(void*)*5 + 1, v___y_1391_);
lean_ctor_set_uint8(v___x_1400_, sizeof(void*)*5 + 2, v_isSilent_1382_);
v___x_1401_ = lean_st_ref_take(v___y_1395_);
v_env_1402_ = lean_ctor_get(v___x_1401_, 0);
v_nextMacroScope_1403_ = lean_ctor_get(v___x_1401_, 1);
v_ngen_1404_ = lean_ctor_get(v___x_1401_, 2);
v_auxDeclNGen_1405_ = lean_ctor_get(v___x_1401_, 3);
v_traceState_1406_ = lean_ctor_get(v___x_1401_, 4);
v_cache_1407_ = lean_ctor_get(v___x_1401_, 5);
v_recordedDeps_1408_ = lean_ctor_get(v___x_1401_, 6);
v_messages_1409_ = lean_ctor_get(v___x_1401_, 7);
v_infoState_1410_ = lean_ctor_get(v___x_1401_, 8);
v_snapshotTasks_1411_ = lean_ctor_get(v___x_1401_, 9);
v_isSharedCheck_1422_ = !lean_is_exclusive(v___x_1401_);
if (v_isSharedCheck_1422_ == 0)
{
v___x_1413_ = v___x_1401_;
v_isShared_1414_ = v_isSharedCheck_1422_;
goto v_resetjp_1412_;
}
else
{
lean_inc(v_snapshotTasks_1411_);
lean_inc(v_infoState_1410_);
lean_inc(v_messages_1409_);
lean_inc(v_recordedDeps_1408_);
lean_inc(v_cache_1407_);
lean_inc(v_traceState_1406_);
lean_inc(v_auxDeclNGen_1405_);
lean_inc(v_ngen_1404_);
lean_inc(v_nextMacroScope_1403_);
lean_inc(v_env_1402_);
lean_dec(v___x_1401_);
v___x_1413_ = lean_box(0);
v_isShared_1414_ = v_isSharedCheck_1422_;
goto v_resetjp_1412_;
}
v_resetjp_1412_:
{
lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1418_; 
v___x_1415_ = lean_box(0);
v___x_1416_ = l_Lean_MessageLog_add(v___x_1400_, v_messages_1409_);
if (v_isShared_1414_ == 0)
{
lean_ctor_set(v___x_1413_, 7, v___x_1416_);
v___x_1418_ = v___x_1413_;
goto v_reusejp_1417_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v_env_1402_);
lean_ctor_set(v_reuseFailAlloc_1421_, 1, v_nextMacroScope_1403_);
lean_ctor_set(v_reuseFailAlloc_1421_, 2, v_ngen_1404_);
lean_ctor_set(v_reuseFailAlloc_1421_, 3, v_auxDeclNGen_1405_);
lean_ctor_set(v_reuseFailAlloc_1421_, 4, v_traceState_1406_);
lean_ctor_set(v_reuseFailAlloc_1421_, 5, v_cache_1407_);
lean_ctor_set(v_reuseFailAlloc_1421_, 6, v_recordedDeps_1408_);
lean_ctor_set(v_reuseFailAlloc_1421_, 7, v___x_1416_);
lean_ctor_set(v_reuseFailAlloc_1421_, 8, v_infoState_1410_);
lean_ctor_set(v_reuseFailAlloc_1421_, 9, v_snapshotTasks_1411_);
v___x_1418_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1417_;
}
v_reusejp_1417_:
{
lean_object* v___x_1419_; lean_object* v___x_1420_; 
v___x_1419_ = lean_st_ref_put(v___y_1395_, v___x_1418_);
v___x_1420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1420_, 0, v___x_1415_);
return v___x_1420_;
}
}
}
v___jp_1423_:
{
lean_object* v_fileName_1432_; lean_object* v_fileMap_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v_a_1436_; lean_object* v___x_1438_; uint8_t v_isShared_1439_; uint8_t v_isSharedCheck_1449_; 
v_fileName_1432_ = lean_ctor_get(v___y_1427_, 0);
v_fileMap_1433_ = lean_ctor_get(v___y_1427_, 1);
v___x_1434_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1380_);
v___x_1435_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(v___x_1434_, v___y_1383_, v___y_1384_);
v_a_1436_ = lean_ctor_get(v___x_1435_, 0);
v_isSharedCheck_1449_ = !lean_is_exclusive(v___x_1435_);
if (v_isSharedCheck_1449_ == 0)
{
v___x_1438_ = v___x_1435_;
v_isShared_1439_ = v_isSharedCheck_1449_;
goto v_resetjp_1437_;
}
else
{
lean_inc(v_a_1436_);
lean_dec(v___x_1435_);
v___x_1438_ = lean_box(0);
v_isShared_1439_ = v_isSharedCheck_1449_;
goto v_resetjp_1437_;
}
v_resetjp_1437_:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; 
lean_inc_ref_n(v_fileMap_1433_, 2);
v___x_1440_ = l_Lean_FileMap_toPosition(v_fileMap_1433_, v___y_1426_);
lean_dec(v___y_1426_);
v___x_1441_ = l_Lean_FileMap_toPosition(v_fileMap_1433_, v___y_1431_);
lean_dec(v___y_1431_);
v___x_1442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1442_, 0, v___x_1441_);
v___x_1443_ = ((lean_object*)(l_Lean_instInhabitedAttributeImplCore_default___closed__3));
if (v___y_1429_ == 0)
{
lean_del_object(v___x_1438_);
lean_dec_ref(v___y_1425_);
v___y_1387_ = v___y_1428_;
v___y_1388_ = v_a_1436_;
v___y_1389_ = v___x_1440_;
v___y_1390_ = v___x_1443_;
v___y_1391_ = v___y_1430_;
v___y_1392_ = v_fileName_1432_;
v___y_1393_ = v___x_1442_;
v_toCold_1394_ = v___y_1424_;
v___y_1395_ = v___y_1384_;
goto v___jp_1386_;
}
else
{
uint8_t v___x_1444_; 
lean_inc(v_a_1436_);
v___x_1444_ = l_Lean_MessageData_hasTag(v___y_1425_, v_a_1436_);
if (v___x_1444_ == 0)
{
lean_object* v___x_1445_; lean_object* v___x_1447_; 
lean_dec_ref_known(v___x_1442_, 1);
lean_dec_ref(v___x_1440_);
lean_dec(v_a_1436_);
v___x_1445_ = lean_box(0);
if (v_isShared_1439_ == 0)
{
lean_ctor_set(v___x_1438_, 0, v___x_1445_);
v___x_1447_ = v___x_1438_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v___x_1445_);
v___x_1447_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
return v___x_1447_;
}
}
else
{
lean_del_object(v___x_1438_);
v___y_1387_ = v___y_1428_;
v___y_1388_ = v_a_1436_;
v___y_1389_ = v___x_1440_;
v___y_1390_ = v___x_1443_;
v___y_1391_ = v___y_1430_;
v___y_1392_ = v_fileName_1432_;
v___y_1393_ = v___x_1442_;
v_toCold_1394_ = v___y_1424_;
v___y_1395_ = v___y_1384_;
goto v___jp_1386_;
}
}
}
}
v___jp_1450_:
{
lean_object* v___x_1458_; 
v___x_1458_ = l_Lean_Syntax_getTailPos_x3f(v___y_1455_, v___y_1454_);
lean_dec(v___y_1455_);
if (!lean_is_scalar(v___x_1458_))
{
lean_object* v_val_1459_; 
v_val_1459_ = lean_ctor_get(v___x_1458_, 0);
lean_inc(v_val_1459_);
lean_dec_ref_known(v___x_1458_, 1);
v___y_1424_ = v___y_1451_;
v___y_1425_ = v___y_1453_;
v___y_1426_ = v___y_1457_;
v___y_1427_ = v___y_1451_;
v___y_1428_ = v___y_1454_;
v___y_1429_ = v___y_1452_;
v___y_1430_ = v___y_1456_;
v___y_1431_ = v_val_1459_;
goto v___jp_1423_;
}
else
{
lean_inc(v___y_1457_);
v___y_1424_ = v___y_1451_;
v___y_1425_ = v___y_1453_;
v___y_1426_ = v___y_1457_;
v___y_1427_ = v___y_1451_;
v___y_1428_ = v___y_1454_;
v___y_1429_ = v___y_1452_;
v___y_1430_ = v___y_1456_;
v___y_1431_ = v___y_1457_;
goto v___jp_1423_;
}
}
v___jp_1460_:
{
lean_object* v_toCold_1463_; lean_object* v_ref_1464_; uint8_t v_suppressElabErrors_1465_; lean_object* v___x_1466_; lean_object* v___f_1467_; lean_object* v_ref_1468_; lean_object* v___x_1469_; 
v_toCold_1463_ = lean_ctor_get(v___y_1383_, 0);
v_ref_1464_ = lean_ctor_get(v___y_1383_, 2);
v_suppressElabErrors_1465_ = lean_ctor_get_uint8(v___y_1383_, sizeof(void*)*3 + 2);
v___x_1466_ = lean_box(v_suppressElabErrors_1465_);
v___f_1467_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1467_, 0, v___x_1466_);
v_ref_1468_ = l_Lean_replaceRef(v_ref_1379_, v_ref_1464_);
v___x_1469_ = l_Lean_Syntax_getPos_x3f(v_ref_1468_, v___y_1461_);
if (!lean_is_scalar(v___x_1469_))
{
lean_object* v_val_1471_; 
v_val_1471_ = lean_ctor_get(v___x_1469_, 0);
lean_inc(v_val_1471_);
lean_dec_ref_known(v___x_1469_, 1);
v___y_1451_ = v_toCold_1463_;
v___y_1452_ = v_suppressElabErrors_1465_;
v___y_1453_ = v___f_1467_;
v___y_1454_ = v___y_1461_;
v___y_1455_ = v_ref_1468_;
v___y_1456_ = v___y_1462_;
v___y_1457_ = v_val_1471_;
goto v___jp_1450_;
}
else
{
lean_object* v___x_1470_; 
v___x_1470_ = lean_unsigned_to_nat(0u);
v___y_1451_ = v_toCold_1463_;
v___y_1452_ = v_suppressElabErrors_1465_;
v___y_1453_ = v___f_1467_;
v___y_1454_ = v___y_1461_;
v___y_1455_ = v_ref_1468_;
v___y_1456_ = v___y_1462_;
v___y_1457_ = v___x_1470_;
goto v___jp_1450_;
}
}
v___jp_1473_:
{
uint8_t v___x_1475_; uint8_t v___x_1476_; 
v___x_1475_ = 1;
v___x_1476_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1381_, v___x_1475_);
if (v___x_1476_ == 0)
{
v___y_1461_ = v___y_1474_;
v___y_1462_ = v_severity_1381_;
goto v___jp_1460_;
}
else
{
lean_object* v___x_1477_; lean_object* v___x_1478_; uint8_t v___x_1479_; 
v___x_1477_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1383_);
v___x_1478_ = l_Lean_warningAsError;
v___x_1479_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(v___x_1477_, v___x_1478_);
lean_dec_ref(v___x_1477_);
if (v___x_1479_ == 0)
{
v___y_1461_ = v___y_1474_;
v___y_1462_ = v_severity_1381_;
goto v___jp_1460_;
}
else
{
v___y_1461_ = v___y_1474_;
v___y_1462_ = v___x_1472_;
goto v___jp_1460_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___boxed(lean_object* v_ref_1484_, lean_object* v_msgData_1485_, lean_object* v_severity_1486_, lean_object* v_isSilent_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_){
_start:
{
uint8_t v_severity_boxed_1491_; uint8_t v_isSilent_boxed_1492_; lean_object* v_res_1493_; 
v_severity_boxed_1491_ = lean_unbox(v_severity_1486_);
v_isSilent_boxed_1492_ = lean_unbox(v_isSilent_1487_);
v_res_1493_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(v_ref_1484_, v_msgData_1485_, v_severity_boxed_1491_, v_isSilent_boxed_1492_, v___y_1488_, v___y_1489_);
lean_dec(v___y_1489_);
lean_dec_ref(v___y_1488_);
lean_dec(v_ref_1484_);
return v_res_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(lean_object* v_msgData_1494_, uint8_t v_severity_1495_, uint8_t v_isSilent_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
lean_object* v_ref_1500_; lean_object* v___x_1501_; 
v_ref_1500_ = lean_ctor_get(v___y_1497_, 2);
v___x_1501_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(v_ref_1500_, v_msgData_1494_, v_severity_1495_, v_isSilent_1496_, v___y_1497_, v___y_1498_);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5___boxed(lean_object* v_msgData_1502_, lean_object* v_severity_1503_, lean_object* v_isSilent_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
uint8_t v_severity_boxed_1508_; uint8_t v_isSilent_boxed_1509_; lean_object* v_res_1510_; 
v_severity_boxed_1508_ = lean_unbox(v_severity_1503_);
v_isSilent_boxed_1509_ = lean_unbox(v_isSilent_1504_);
v_res_1510_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(v_msgData_1502_, v_severity_boxed_1508_, v_isSilent_boxed_1509_, v___y_1505_, v___y_1506_);
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
return v_res_1510_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(lean_object* v_msgData_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
uint8_t v___x_1515_; uint8_t v___x_1516_; lean_object* v___x_1517_; 
v___x_1515_ = 1;
v___x_1516_ = 0;
v___x_1517_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(v_msgData_1511_, v___x_1515_, v___x_1516_, v___y_1512_, v___y_1513_);
return v___x_1517_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1___boxed(lean_object* v_msgData_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_){
_start:
{
lean_object* v_res_1522_; 
v_res_1522_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(v_msgData_1518_, v___y_1519_, v___y_1520_);
lean_dec(v___y_1520_);
lean_dec_ref(v___y_1519_);
return v_res_1522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(lean_object* v_opt_1523_, lean_object* v___y_1524_){
_start:
{
lean_object* v___x_1526_; uint8_t v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; 
v___x_1526_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1524_);
v___x_1527_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(v___x_1526_, v_opt_1523_);
lean_dec_ref(v___x_1526_);
v___x_1528_ = lean_box(v___x_1527_);
v___x_1529_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1528_);
return v___x_1529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg___boxed(lean_object* v_opt_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_){
_start:
{
lean_object* v_res_1533_; 
v_res_1533_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(v_opt_1530_, v___y_1531_);
lean_dec_ref(v___y_1531_);
lean_dec_ref(v_opt_1530_);
return v_res_1533_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1535_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__0));
v___x_1536_ = l_Lean_stringToMessageData(v___x_1535_);
return v___x_1536_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1538_; lean_object* v___x_1539_; 
v___x_1538_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__2));
v___x_1539_ = l_Lean_stringToMessageData(v___x_1538_);
return v___x_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(lean_object* v_id_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_){
_start:
{
lean_object* v___x_1544_; lean_object* v_env_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v_a_1548_; lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1567_; 
v___x_1544_ = lean_st_ref_get(v___y_1542_);
v_env_1545_ = lean_ctor_get(v___x_1544_, 0);
lean_inc_ref(v_env_1545_);
lean_dec(v___x_1544_);
v___x_1546_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1547_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(v___x_1546_, v___y_1541_);
v_a_1548_ = lean_ctor_get(v___x_1547_, 0);
v_isSharedCheck_1567_ = !lean_is_exclusive(v___x_1547_);
if (v_isSharedCheck_1567_ == 0)
{
v___x_1550_ = v___x_1547_;
v_isShared_1551_ = v_isSharedCheck_1567_;
goto v_resetjp_1549_;
}
else
{
lean_inc(v_a_1548_);
lean_dec(v___x_1547_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1567_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
uint8_t v_isExporting_1557_; 
v_isExporting_1557_ = lean_ctor_get_uint8(v_env_1545_, sizeof(void*)*13);
lean_dec_ref(v_env_1545_);
if (v_isExporting_1557_ == 0)
{
lean_dec(v_a_1548_);
lean_dec(v_id_1540_);
goto v___jp_1552_;
}
else
{
uint8_t v___x_1558_; 
v___x_1558_ = l_Lean_isPrivateName(v_id_1540_);
if (v___x_1558_ == 0)
{
lean_dec(v_a_1548_);
lean_dec(v_id_1540_);
goto v___jp_1552_;
}
else
{
uint8_t v___x_1559_; 
v___x_1559_ = lean_unbox(v_a_1548_);
lean_dec(v_a_1548_);
if (v___x_1559_ == 0)
{
lean_dec(v_id_1540_);
goto v___jp_1552_;
}
else
{
lean_object* v___x_1560_; uint8_t v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; 
lean_del_object(v___x_1550_);
v___x_1560_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1);
v___x_1561_ = 0;
v___x_1562_ = l_Lean_MessageData_ofConstName(v_id_1540_, v___x_1561_);
v___x_1563_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1560_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
v___x_1564_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3);
v___x_1565_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1565_, 0, v___x_1563_);
lean_ctor_set(v___x_1565_, 1, v___x_1564_);
v___x_1566_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(v___x_1565_, v___y_1541_, v___y_1542_);
return v___x_1566_;
}
}
}
v___jp_1552_:
{
lean_object* v___x_1553_; lean_object* v___x_1555_; 
v___x_1553_ = lean_box(0);
if (v_isShared_1551_ == 0)
{
lean_ctor_set(v___x_1550_, 0, v___x_1553_);
v___x_1555_ = v___x_1550_;
goto v_reusejp_1554_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v___x_1553_);
v___x_1555_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1554_;
}
v_reusejp_1554_:
{
return v___x_1555_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___boxed(lean_object* v_id_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_){
_start:
{
lean_object* v_res_1572_; 
v_res_1572_ = l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(v_id_1568_, v___y_1569_, v___y_1570_);
lean_dec(v___y_1570_);
lean_dec_ref(v___y_1569_);
return v_res_1572_;
}
}
static lean_object* _init_l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1574_ = ((lean_object*)(l_Lean_ensureAttrDeclIsPublic___lam__0___closed__0));
v___x_1575_ = l_Lean_stringToMessageData(v___x_1574_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0(lean_object* v_declName_1576_, uint8_t v_isModule_1577_, lean_object* v_attrName_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_){
_start:
{
lean_object* v___x_1582_; 
lean_inc(v_declName_1576_);
v___x_1582_ = l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(v_declName_1576_, v___y_1579_, v___y_1580_);
if (lean_ptr_tag(v___x_1582_) == 0)
{
lean_object* v___x_1583_; lean_object* v_a_1584_; lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1604_; 
lean_dec_ref_known(v___x_1582_, 1);
v___x_1583_ = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(v_declName_1576_, v_isModule_1577_, v___y_1580_);
v_a_1584_ = lean_ctor_get(v___x_1583_, 0);
v_isSharedCheck_1604_ = !lean_is_exclusive(v___x_1583_);
if (v_isSharedCheck_1604_ == 0)
{
v___x_1586_ = v___x_1583_;
v_isShared_1587_ = v_isSharedCheck_1604_;
goto v_resetjp_1585_;
}
else
{
lean_inc(v_a_1584_);
lean_dec(v___x_1583_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1604_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
uint8_t v___x_1588_; 
v___x_1588_ = lean_unbox(v_a_1584_);
if (v___x_1588_ == 0)
{
lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; 
lean_del_object(v___x_1586_);
v___x_1589_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1590_ = l_Lean_MessageData_ofName(v_attrName_1578_);
v___x_1591_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1591_, 0, v___x_1589_);
lean_ctor_set(v___x_1591_, 1, v___x_1590_);
v___x_1592_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1593_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1593_, 0, v___x_1591_);
lean_ctor_set(v___x_1593_, 1, v___x_1592_);
v___x_1594_ = lean_unbox(v_a_1584_);
lean_dec(v_a_1584_);
v___x_1595_ = l_Lean_MessageData_ofConstName(v_declName_1576_, v___x_1594_);
v___x_1596_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1596_, 0, v___x_1593_);
lean_ctor_set(v___x_1596_, 1, v___x_1595_);
v___x_1597_ = lean_obj_once(&l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1, &l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1_once, _init_l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1);
v___x_1598_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1598_, 0, v___x_1596_);
lean_ctor_set(v___x_1598_, 1, v___x_1597_);
v___x_1599_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1598_, v___y_1579_, v___y_1580_);
return v___x_1599_;
}
else
{
lean_object* v___x_1600_; lean_object* v___x_1602_; 
lean_dec(v_a_1584_);
lean_dec(v_attrName_1578_);
lean_dec(v_declName_1576_);
v___x_1600_ = lean_box(0);
if (v_isShared_1587_ == 0)
{
lean_ctor_set(v___x_1586_, 0, v___x_1600_);
v___x_1602_ = v___x_1586_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1603_; 
v_reuseFailAlloc_1603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1603_, 0, v___x_1600_);
v___x_1602_ = v_reuseFailAlloc_1603_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
return v___x_1602_;
}
}
}
}
else
{
lean_dec(v_attrName_1578_);
lean_dec(v_declName_1576_);
return v___x_1582_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0___boxed(lean_object* v_declName_1605_, lean_object* v_isModule_1606_, lean_object* v_attrName_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_){
_start:
{
uint8_t v_isModule_boxed_1611_; lean_object* v_res_1612_; 
v_isModule_boxed_1611_ = lean_unbox(v_isModule_1606_);
v_res_1612_ = l_Lean_ensureAttrDeclIsPublic___lam__0(v_declName_1605_, v_isModule_boxed_1611_, v_attrName_1607_, v___y_1608_, v___y_1609_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
return v_res_1612_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic(lean_object* v_attrName_1613_, lean_object* v_declName_1614_, uint8_t v_attrKind_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_){
_start:
{
lean_object* v___x_1619_; lean_object* v_env_1623_; lean_object* v___x_1624_; uint8_t v_isModule_1625_; 
v___x_1619_ = lean_st_ref_get(v_a_1617_);
v_env_1623_ = lean_ctor_get(v___x_1619_, 0);
lean_inc_ref(v_env_1623_);
lean_dec(v___x_1619_);
v___x_1624_ = l_Lean_Environment_header(v_env_1623_);
lean_dec_ref(v_env_1623_);
v_isModule_1625_ = lean_ctor_get_uint8(v___x_1624_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1624_);
if (v_isModule_1625_ == 0)
{
lean_dec(v_declName_1614_);
lean_dec(v_attrName_1613_);
goto v___jp_1620_;
}
else
{
uint8_t v___x_1626_; uint8_t v___x_1627_; 
v___x_1626_ = 1;
v___x_1627_ = l_Lean_instBEqAttributeKind_beq(v_attrKind_1615_, v___x_1626_);
if (v___x_1627_ == 0)
{
lean_object* v___x_1628_; lean_object* v___f_1629_; lean_object* v___x_1630_; 
v___x_1628_ = lean_box(v_isModule_1625_);
v___f_1629_ = lean_alloc_closure((void*)(l_Lean_ensureAttrDeclIsPublic___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1629_, 0, v_declName_1614_);
lean_closure_set(v___f_1629_, 1, v___x_1628_);
lean_closure_set(v___f_1629_, 2, v_attrName_1613_);
v___x_1630_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(v___f_1629_, v_isModule_1625_, v_a_1616_, v_a_1617_);
return v___x_1630_;
}
else
{
lean_dec(v_declName_1614_);
lean_dec(v_attrName_1613_);
goto v___jp_1620_;
}
}
v___jp_1620_:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; 
v___x_1621_ = lean_box(0);
v___x_1622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1622_, 0, v___x_1621_);
return v___x_1622_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___boxed(lean_object* v_attrName_1631_, lean_object* v_declName_1632_, lean_object* v_attrKind_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_){
_start:
{
uint8_t v_attrKind_boxed_1637_; lean_object* v_res_1638_; 
v_attrKind_boxed_1637_ = lean_unbox(v_attrKind_1633_);
v_res_1638_ = l_Lean_ensureAttrDeclIsPublic(v_attrName_1631_, v_declName_1632_, v_attrKind_boxed_1637_, v_a_1634_, v_a_1635_);
lean_dec(v_a_1635_);
lean_dec_ref(v_a_1634_);
return v_res_1638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0(lean_object* v_opt_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_){
_start:
{
lean_object* v___x_1643_; 
v___x_1643_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(v_opt_1639_, v___y_1640_);
return v___x_1643_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___boxed(lean_object* v_opt_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_){
_start:
{
lean_object* v_res_1648_; 
v_res_1648_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0(v_opt_1644_, v___y_1645_, v___y_1646_);
lean_dec(v___y_1646_);
lean_dec_ref(v___y_1645_);
lean_dec_ref(v_opt_1644_);
return v_res_1648_;
}
}
static lean_object* _init_l_Lean_ensureAttrDeclIsMeta___closed__1(void){
_start:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; 
v___x_1650_ = ((lean_object*)(l_Lean_ensureAttrDeclIsMeta___closed__0));
v___x_1651_ = l_Lean_stringToMessageData(v___x_1650_);
return v___x_1651_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsMeta(lean_object* v_attrName_1652_, lean_object* v_declName_1653_, uint8_t v_attrKind_1654_, lean_object* v_a_1655_, lean_object* v_a_1656_){
_start:
{
lean_object* v___x_1658_; lean_object* v_env_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; uint8_t v_isModule_1662_; 
v___x_1658_ = lean_st_ref_get(v_a_1656_);
v_env_1659_ = lean_ctor_get(v___x_1658_, 0);
lean_inc_ref(v_env_1659_);
lean_dec(v___x_1658_);
v___x_1660_ = lean_st_ref_get(v_a_1656_);
v___x_1661_ = l_Lean_Environment_header(v_env_1659_);
lean_dec_ref(v_env_1659_);
v_isModule_1662_ = lean_ctor_get_uint8(v___x_1661_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1661_);
if (v_isModule_1662_ == 0)
{
lean_object* v___x_1663_; 
lean_dec(v___x_1660_);
v___x_1663_ = l_Lean_ensureAttrDeclIsPublic(v_attrName_1652_, v_declName_1653_, v_attrKind_1654_, v_a_1655_, v_a_1656_);
return v___x_1663_;
}
else
{
lean_object* v_env_1664_; lean_object* v___x_1665_; uint8_t v___x_1666_; 
v_env_1664_ = lean_ctor_get(v___x_1660_, 0);
lean_inc_ref(v_env_1664_);
lean_dec(v___x_1660_);
v___x_1665_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1664_, v_declName_1653_);
lean_inc(v_declName_1653_);
v___x_1666_ = l_Lean_isMarkedMeta(v_env_1664_, v_declName_1653_, v___x_1665_);
lean_dec(v___x_1665_);
lean_dec_ref(v_env_1664_);
if (v___x_1666_ == 0)
{
lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; 
v___x_1667_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1668_ = l_Lean_MessageData_ofName(v_attrName_1652_);
v___x_1669_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1669_, 0, v___x_1667_);
lean_ctor_set(v___x_1669_, 1, v___x_1668_);
v___x_1670_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1671_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1669_);
lean_ctor_set(v___x_1671_, 1, v___x_1670_);
v___x_1672_ = l_Lean_MessageData_ofConstName(v_declName_1653_, v___x_1666_);
v___x_1673_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1673_, 0, v___x_1671_);
lean_ctor_set(v___x_1673_, 1, v___x_1672_);
v___x_1674_ = lean_obj_once(&l_Lean_ensureAttrDeclIsMeta___closed__1, &l_Lean_ensureAttrDeclIsMeta___closed__1_once, _init_l_Lean_ensureAttrDeclIsMeta___closed__1);
v___x_1675_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1675_, 0, v___x_1673_);
lean_ctor_set(v___x_1675_, 1, v___x_1674_);
v___x_1676_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1675_, v_a_1655_, v_a_1656_);
return v___x_1676_;
}
else
{
lean_object* v___x_1677_; 
v___x_1677_ = l_Lean_ensureAttrDeclIsPublic(v_attrName_1652_, v_declName_1653_, v_attrKind_1654_, v_a_1655_, v_a_1656_);
return v___x_1677_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsMeta___boxed(lean_object* v_attrName_1678_, lean_object* v_declName_1679_, lean_object* v_attrKind_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_){
_start:
{
uint8_t v_attrKind_boxed_1684_; lean_object* v_res_1685_; 
v_attrKind_boxed_1684_ = lean_unbox(v_attrKind_1680_);
v_res_1685_ = l_Lean_ensureAttrDeclIsMeta(v_attrName_1678_, v_declName_1679_, v_attrKind_boxed_1684_, v_a_1681_, v_a_1682_);
lean_dec(v_a_1682_);
lean_dec_ref(v_a_1681_);
return v_res_1685_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0(lean_object* v_x_1689_, lean_object* v___y_1690_){
_start:
{
lean_object* v___x_1692_; lean_object* v___x_1693_; 
v___x_1692_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_1693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1692_);
return v___x_1693_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0___boxed(lean_object* v_x_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
lean_object* v_res_1697_; 
v_res_1697_ = l_Lean_instInhabitedTagAttribute_default___lam__0(v_x_1694_, v___y_1695_);
lean_dec_ref(v___y_1695_);
lean_dec_ref(v_x_1694_);
return v_res_1697_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__1(lean_object* v_s_1698_, lean_object* v_x_1699_){
_start:
{
lean_inc(v_s_1698_);
return v_s_1698_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__1___boxed(lean_object* v_s_1700_, lean_object* v_x_1701_){
_start:
{
lean_object* v_res_1702_; 
v_res_1702_ = l_Lean_instInhabitedTagAttribute_default___lam__1(v_s_1700_, v_x_1701_);
lean_dec(v_x_1701_);
lean_dec(v_s_1700_);
return v_res_1702_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2(lean_object* v_x_1707_, lean_object* v_x_1708_){
_start:
{
lean_object* v___x_1709_; 
v___x_1709_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__1));
return v___x_1709_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2___boxed(lean_object* v_x_1710_, lean_object* v_x_1711_){
_start:
{
lean_object* v_res_1712_; 
v_res_1712_ = l_Lean_instInhabitedTagAttribute_default___lam__2(v_x_1710_, v_x_1711_);
lean_dec(v_x_1711_);
lean_dec_ref(v_x_1710_);
return v_res_1712_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__3(lean_object* v_x_1713_){
_start:
{
lean_object* v___x_1714_; 
v___x_1714_ = lean_box(0);
return v___x_1714_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__3___boxed(lean_object* v_x_1715_){
_start:
{
lean_object* v_res_1716_; 
v_res_1716_ = l_Lean_instInhabitedTagAttribute_default___lam__3(v_x_1715_);
lean_dec(v_x_1715_);
return v_res_1716_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__4(void){
_start:
{
lean_object* v___x_1721_; 
v___x_1721_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_1721_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__5(void){
_start:
{
lean_object* v___f_1722_; lean_object* v___f_1723_; lean_object* v___f_1724_; lean_object* v___f_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; 
v___f_1722_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__3));
v___f_1723_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__2));
v___f_1724_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__1));
v___f_1725_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__0));
v___x_1726_ = lean_box(0);
v___x_1727_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_1728_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1728_, 0, v___x_1727_);
lean_ctor_set(v___x_1728_, 1, v___x_1726_);
lean_ctor_set(v___x_1728_, 2, v___f_1725_);
lean_ctor_set(v___x_1728_, 3, v___f_1724_);
lean_ctor_set(v___x_1728_, 4, v___f_1723_);
lean_ctor_set(v___x_1728_, 5, v___f_1722_);
return v___x_1728_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__6(void){
_start:
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; 
v___x_1729_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__5, &l_Lean_instInhabitedTagAttribute_default___closed__5_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__5);
v___x_1730_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default));
v___x_1731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1730_);
lean_ctor_set(v___x_1731_, 1, v___x_1729_);
return v___x_1731_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default(void){
_start:
{
lean_object* v___x_1732_; 
v___x_1732_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__6, &l_Lean_instInhabitedTagAttribute_default___closed__6_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__6);
return v___x_1732_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute(void){
_start:
{
lean_object* v___x_1733_; 
v___x_1733_ = l_Lean_instInhabitedTagAttribute_default;
return v___x_1733_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___auto__1(void){
_start:
{
lean_object* v___x_1734_; 
v___x_1734_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_1734_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1(lean_object* v_x_1735_){
_start:
{
lean_object* v___x_1736_; 
v___x_1736_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0));
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1___boxed(lean_object* v_x_1737_){
_start:
{
lean_object* v_res_1738_; 
v_res_1738_ = l_Lean_registerTagAttribute___lam__1(v_x_1737_);
lean_dec(v_x_1737_);
return v_res_1738_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0(lean_object* v_newState_1739_, lean_object* v_x_1740_, lean_object* v_x_1741_){
_start:
{
if (!lean_is_scalar(v_x_1741_))
{
lean_object* v_head_1742_; lean_object* v_tail_1743_; uint8_t v___x_1744_; 
v_head_1742_ = lean_ctor_get(v_x_1741_, 0);
lean_inc(v_head_1742_);
v_tail_1743_ = lean_ctor_get(v_x_1741_, 1);
lean_inc(v_tail_1743_);
lean_dec_ref_known(v_x_1741_, 2);
v___x_1744_ = l_Lean_NameSet_contains(v_newState_1739_, v_head_1742_);
if (v___x_1744_ == 0)
{
lean_dec(v_head_1742_);
v_x_1741_ = v_tail_1743_;
goto _start;
}
else
{
lean_object* v___x_1746_; 
v___x_1746_ = l_Lean_NameSet_insert(v_x_1740_, v_head_1742_);
v_x_1740_ = v___x_1746_;
v_x_1741_ = v_tail_1743_;
goto _start;
}
}
else
{
return v_x_1740_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0___boxed(lean_object* v_newState_1748_, lean_object* v_x_1749_, lean_object* v_x_1750_){
_start:
{
lean_object* v_res_1751_; 
v_res_1751_ = l_List_foldl___at___00Lean_registerTagAttribute_spec__0(v_newState_1748_, v_x_1749_, v_x_1750_);
lean_dec(v_newState_1748_);
return v_res_1751_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0(lean_object* v_x_1752_, lean_object* v_newState_1753_, lean_object* v_newConsts_1754_, lean_object* v_s_1755_){
_start:
{
lean_object* v___x_1756_; 
v___x_1756_ = l_List_foldl___at___00Lean_registerTagAttribute_spec__0(v_newState_1753_, v_s_1755_, v_newConsts_1754_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0___boxed(lean_object* v_x_1757_, lean_object* v_newState_1758_, lean_object* v_newConsts_1759_, lean_object* v_s_1760_){
_start:
{
lean_object* v_res_1761_; 
v_res_1761_ = l_Lean_registerTagAttribute___lam__0(v_x_1757_, v_newState_1758_, v_newConsts_1759_, v_s_1760_);
lean_dec(v_newState_1758_);
lean_dec(v_x_1757_);
return v_res_1761_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__2(lean_object* v_s_1774_){
_start:
{
lean_object* v___x_1775_; lean_object* v___y_1777_; 
v___x_1775_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__2___closed__5));
if (!lean_is_scalar(v_s_1774_))
{
lean_object* v_size_1781_; 
v_size_1781_ = lean_ctor_get(v_s_1774_, 0);
v___y_1777_ = v_size_1781_;
goto v___jp_1776_;
}
else
{
lean_object* v___x_1782_; 
v___x_1782_ = lean_unsigned_to_nat(0u);
v___y_1777_ = v___x_1782_;
goto v___jp_1776_;
}
v___jp_1776_:
{
lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; 
v___x_1778_ = l_Nat_reprFast(v___y_1777_);
v___x_1779_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1779_, 0, v___x_1778_);
v___x_1780_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1780_, 0, v___x_1775_);
lean_ctor_set(v___x_1780_, 1, v___x_1779_);
return v___x_1780_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__2___boxed(lean_object* v_s_1783_){
_start:
{
lean_object* v_res_1784_; 
v_res_1784_ = l_Lean_registerTagAttribute___lam__2(v_s_1783_);
lean_dec(v_s_1783_);
return v_res_1784_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg(lean_object* v_as_1785_, size_t v_lo_1786_, size_t v_hi_1787_, size_t v_i_1788_, size_t v_k_1789_){
_start:
{
lean_object* v___y_1791_; uint8_t v___x_1803_; 
v___x_1803_ = lean_usize_dec_lt(v_k_1789_, v_hi_1787_);
if (v___x_1803_ == 0)
{
uint8_t v___x_1804_; 
v___x_1804_ = lean_usize_dec_eq(v_lo_1786_, v_hi_1787_);
if (v___x_1804_ == 0)
{
lean_object* v_as_1805_; uint8_t v___x_1806_; 
v_as_1805_ = lean_array_uswap(v_as_1785_, v_i_1788_, v_hi_1787_);
v___x_1806_ = lean_usize_dec_le(v_hi_1787_, v_i_1788_);
if (v___x_1806_ == 0)
{
lean_object* v___x_1807_; size_t v___x_1808_; size_t v___x_1809_; 
v___x_1807_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_as_1805_, v_lo_1786_, v_i_1788_, v_lo_1786_, v_lo_1786_);
v___x_1808_ = ((size_t)1ULL);
v___x_1809_ = lean_usize_add(v_i_1788_, v___x_1808_);
v_as_1785_ = v___x_1807_;
v_lo_1786_ = v___x_1809_;
v_i_1788_ = v___x_1809_;
v_k_1789_ = v___x_1809_;
goto _start;
}
else
{
return v_as_1805_;
}
}
else
{
return v_as_1785_;
}
}
else
{
uint8_t v___x_1811_; 
v___x_1811_ = lean_usize_dec_eq(v_k_1789_, v_lo_1786_);
if (v___x_1811_ == 0)
{
v___y_1791_ = v_as_1785_;
goto v___jp_1790_;
}
else
{
size_t v___x_1812_; size_t v___x_1813_; size_t v___x_1814_; size_t v_mid_1815_; lean_object* v___y_1817_; lean_object* v___y_1823_; lean_object* v___x_1828_; lean_object* v___x_1829_; uint8_t v___x_1830_; 
v___x_1812_ = lean_usize_sub(v_hi_1787_, v_lo_1786_);
v___x_1813_ = ((size_t)1ULL);
v___x_1814_ = lean_usize_shift_right(v___x_1812_, v___x_1813_);
v_mid_1815_ = lean_usize_add(v_lo_1786_, v___x_1814_);
v___x_1828_ = lean_array_uget_borrowed(v_as_1785_, v_mid_1815_);
v___x_1829_ = lean_array_uget_borrowed(v_as_1785_, v_lo_1786_);
v___x_1830_ = l_Lean_Name_quickLt(v___x_1828_, v___x_1829_);
if (v___x_1830_ == 0)
{
v___y_1823_ = v_as_1785_;
goto v___jp_1822_;
}
else
{
lean_object* v___x_1831_; 
v___x_1831_ = lean_array_uswap(v_as_1785_, v_lo_1786_, v_mid_1815_);
v___y_1823_ = v___x_1831_;
goto v___jp_1822_;
}
v___jp_1816_:
{
lean_object* v___x_1818_; lean_object* v___x_1819_; uint8_t v___x_1820_; 
v___x_1818_ = lean_array_uget_borrowed(v___y_1817_, v_mid_1815_);
v___x_1819_ = lean_array_uget_borrowed(v___y_1817_, v_hi_1787_);
v___x_1820_ = l_Lean_Name_quickLt(v___x_1818_, v___x_1819_);
if (v___x_1820_ == 0)
{
v___y_1791_ = v___y_1817_;
goto v___jp_1790_;
}
else
{
lean_object* v___x_1821_; 
v___x_1821_ = lean_array_uswap(v___y_1817_, v_mid_1815_, v_hi_1787_);
v___y_1791_ = v___x_1821_;
goto v___jp_1790_;
}
}
v___jp_1822_:
{
lean_object* v___x_1824_; lean_object* v___x_1825_; uint8_t v___x_1826_; 
v___x_1824_ = lean_array_uget_borrowed(v___y_1823_, v_hi_1787_);
v___x_1825_ = lean_array_uget_borrowed(v___y_1823_, v_lo_1786_);
v___x_1826_ = l_Lean_Name_quickLt(v___x_1824_, v___x_1825_);
if (v___x_1826_ == 0)
{
v___y_1817_ = v___y_1823_;
goto v___jp_1816_;
}
else
{
lean_object* v___x_1827_; 
v___x_1827_ = lean_array_uswap(v___y_1823_, v_lo_1786_, v_hi_1787_);
v___y_1817_ = v___x_1827_;
goto v___jp_1816_;
}
}
}
}
v___jp_1790_:
{
lean_object* v___x_1792_; lean_object* v___x_1793_; uint8_t v___x_1794_; 
v___x_1792_ = lean_array_uget_borrowed(v___y_1791_, v_k_1789_);
v___x_1793_ = lean_array_uget_borrowed(v___y_1791_, v_hi_1787_);
v___x_1794_ = l_Lean_Name_quickLt(v___x_1792_, v___x_1793_);
if (v___x_1794_ == 0)
{
size_t v___x_1795_; size_t v___x_1796_; 
v___x_1795_ = ((size_t)1ULL);
v___x_1796_ = lean_usize_add(v_k_1789_, v___x_1795_);
v_as_1785_ = v___y_1791_;
v_k_1789_ = v___x_1796_;
goto _start;
}
else
{
lean_object* v___x_1798_; size_t v___x_1799_; size_t v___x_1800_; size_t v___x_1801_; 
v___x_1798_ = lean_array_uswap(v___y_1791_, v_i_1788_, v_k_1789_);
v___x_1799_ = ((size_t)1ULL);
v___x_1800_ = lean_usize_add(v_i_1788_, v___x_1799_);
v___x_1801_ = lean_usize_add(v_k_1789_, v___x_1799_);
v_as_1785_ = v___x_1798_;
v_i_1788_ = v___x_1800_;
v_k_1789_ = v___x_1801_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg___boxed(lean_object* v_as_1832_, lean_object* v_lo_1833_, lean_object* v_hi_1834_, lean_object* v_i_1835_, lean_object* v_k_1836_){
_start:
{
size_t v_lo_boxed_1837_; size_t v_hi_boxed_1838_; size_t v_i_boxed_1839_; size_t v_k_boxed_1840_; lean_object* v_res_1841_; 
v_lo_boxed_1837_ = lean_unbox_usize(v_lo_1833_);
lean_dec(v_lo_1833_);
v_hi_boxed_1838_ = lean_unbox_usize(v_hi_1834_);
lean_dec(v_hi_1834_);
v_i_boxed_1839_ = lean_unbox_usize(v_i_1835_);
lean_dec(v_i_1835_);
v_k_boxed_1840_ = lean_unbox_usize(v_k_1836_);
lean_dec(v_k_1836_);
v_res_1841_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_as_1832_, v_lo_boxed_1837_, v_hi_boxed_1838_, v_i_boxed_1839_, v_k_boxed_1840_);
return v_res_1841_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(lean_object* v_env_1842_, lean_object* v_as_1843_, size_t v_i_1844_, size_t v_stop_1845_, lean_object* v_b_1846_){
_start:
{
lean_object* v___y_1848_; uint8_t v___x_1852_; 
v___x_1852_ = lean_usize_dec_eq(v_i_1844_, v_stop_1845_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1853_; uint8_t v___x_1854_; lean_object* v___x_1855_; uint8_t v___x_1856_; 
v___x_1853_ = lean_array_uget_borrowed(v_as_1843_, v_i_1844_);
v___x_1854_ = 1;
lean_inc_ref(v_env_1842_);
v___x_1855_ = l_Lean_Environment_setExporting(v_env_1842_, v___x_1854_);
v___x_1856_ = l_Lean_Environment_contains(v___x_1855_, v___x_1853_, v___x_1854_);
lean_dec_ref(v___x_1855_);
if (v___x_1856_ == 0)
{
v___y_1848_ = v_b_1846_;
goto v___jp_1847_;
}
else
{
lean_object* v___x_1857_; 
lean_inc(v___x_1853_);
v___x_1857_ = lean_array_push(v_b_1846_, v___x_1853_);
v___y_1848_ = v___x_1857_;
goto v___jp_1847_;
}
}
else
{
lean_dec_ref(v_env_1842_);
return v_b_1846_;
}
v___jp_1847_:
{
size_t v___x_1849_; size_t v___x_1850_; 
v___x_1849_ = ((size_t)1ULL);
v___x_1850_ = lean_usize_add(v_i_1844_, v___x_1849_);
v_i_1844_ = v___x_1850_;
v_b_1846_ = v___y_1848_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2___boxed(lean_object* v_env_1858_, lean_object* v_as_1859_, lean_object* v_i_1860_, lean_object* v_stop_1861_, lean_object* v_b_1862_){
_start:
{
size_t v_i_boxed_1863_; size_t v_stop_boxed_1864_; lean_object* v_res_1865_; 
v_i_boxed_1863_ = lean_unbox_usize(v_i_1860_);
lean_dec(v_i_1860_);
v_stop_boxed_1864_ = lean_unbox_usize(v_stop_1861_);
lean_dec(v_stop_1861_);
v_res_1865_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(v_env_1858_, v_as_1859_, v_i_boxed_1863_, v_stop_boxed_1864_, v_b_1862_);
lean_dec_ref(v_as_1859_);
return v_res_1865_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(lean_object* v_init_1866_, lean_object* v_x_1867_){
_start:
{
if (!lean_is_scalar(v_x_1867_))
{
lean_object* v_k_1868_; lean_object* v_l_1869_; lean_object* v_r_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; 
v_k_1868_ = lean_ctor_get(v_x_1867_, 1);
lean_inc(v_k_1868_);
v_l_1869_ = lean_ctor_get(v_x_1867_, 3);
lean_inc(v_l_1869_);
v_r_1870_ = lean_ctor_get(v_x_1867_, 4);
lean_inc(v_r_1870_);
lean_dec_ref_known(v_x_1867_, 5);
v___x_1871_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v_init_1866_, v_l_1869_);
v___x_1872_ = lean_array_push(v___x_1871_, v_k_1868_);
v_init_1866_ = v___x_1872_;
v_x_1867_ = v_r_1870_;
goto _start;
}
else
{
return v_init_1866_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__3(lean_object* v_env_1875_, lean_object* v_es_1876_){
_start:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___y_1880_; lean_object* v___x_1888_; lean_object* v___x_1889_; uint8_t v___x_1890_; 
v___x_1877_ = lean_unsigned_to_nat(0u);
v___x_1878_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0));
v___x_1888_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v___x_1878_, v_es_1876_);
v___x_1889_ = lean_array_get_size(v___x_1888_);
v___x_1890_ = lean_nat_dec_eq(v___x_1889_, v___x_1877_);
if (v___x_1890_ == 0)
{
lean_object* v___x_1891_; lean_object* v___y_1893_; lean_object* v___y_1894_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___y_1905_; uint8_t v___x_1907_; 
v___x_1891_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__3___closed__0));
v___x_1902_ = lean_unsigned_to_nat(1u);
v___x_1903_ = lean_nat_sub(v___x_1889_, v___x_1902_);
v___x_1907_ = lean_nat_dec_le(v___x_1877_, v___x_1903_);
if (v___x_1907_ == 0)
{
lean_inc(v___x_1903_);
v___y_1905_ = v___x_1903_;
goto v___jp_1904_;
}
else
{
v___y_1905_ = v___x_1877_;
goto v___jp_1904_;
}
v___jp_1892_:
{
size_t v___x_1895_; lean_object* v___x_1896_; uint8_t v___x_1897_; 
v___x_1895_ = lean_usize_of_nat(v___x_1889_);
v___x_1896_ = lean_usize_to_nat(v___x_1895_);
v___x_1897_ = lean_nat_dec_eq(v___x_1896_, v___x_1889_);
lean_dec(v___x_1896_);
if (v___x_1897_ == 0)
{
lean_object* v___x_1898_; 
v___x_1898_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_1891_, v___x_1889_, v___x_1888_, v___y_1893_, v___y_1894_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1894_);
v___y_1880_ = v___x_1898_;
goto v___jp_1879_;
}
else
{
size_t v_lo_1899_; size_t v_hi_1900_; lean_object* v___x_1901_; 
v_lo_1899_ = lean_usize_of_nat(v___y_1893_);
lean_dec(v___y_1893_);
v_hi_1900_ = lean_usize_of_nat(v___y_1894_);
lean_dec(v___y_1894_);
v___x_1901_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v___x_1888_, v_lo_1899_, v_hi_1900_, v_lo_1899_, v_lo_1899_);
v___y_1880_ = v___x_1901_;
goto v___jp_1879_;
}
}
v___jp_1904_:
{
uint8_t v___x_1906_; 
v___x_1906_ = lean_nat_dec_le(v___y_1905_, v___x_1903_);
if (v___x_1906_ == 0)
{
lean_dec(v___x_1903_);
lean_inc(v___y_1905_);
v___y_1893_ = v___y_1905_;
v___y_1894_ = v___y_1905_;
goto v___jp_1892_;
}
else
{
v___y_1893_ = v___y_1905_;
v___y_1894_ = v___x_1903_;
goto v___jp_1892_;
}
}
}
else
{
v___y_1880_ = v___x_1888_;
goto v___jp_1879_;
}
v___jp_1879_:
{
lean_object* v___x_1881_; uint8_t v___x_1882_; 
v___x_1881_ = lean_array_get_size(v___y_1880_);
v___x_1882_ = lean_nat_dec_lt(v___x_1877_, v___x_1881_);
if (v___x_1882_ == 0)
{
lean_object* v___x_1883_; 
lean_dec_ref(v_env_1875_);
v___x_1883_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1883_, 0, v___x_1878_);
lean_ctor_set(v___x_1883_, 1, v___x_1878_);
lean_ctor_set(v___x_1883_, 2, v___y_1880_);
return v___x_1883_;
}
else
{
size_t v___x_1884_; size_t v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; 
v___x_1884_ = ((size_t)0ULL);
v___x_1885_ = lean_usize_of_nat(v___x_1881_);
v___x_1886_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(v_env_1875_, v___y_1880_, v___x_1884_, v___x_1885_, v___x_1878_);
lean_inc_ref(v___x_1886_);
v___x_1887_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1887_, 0, v___x_1886_);
lean_ctor_set(v___x_1887_, 1, v___x_1886_);
lean_ctor_set(v___x_1887_, 2, v___y_1880_);
return v___x_1887_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4(lean_object* v_name_1908_, lean_object* v_decl_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_){
_start:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; 
v___x_1913_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_1914_ = l_Lean_MessageData_ofName(v_name_1908_);
v___x_1915_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1915_, 0, v___x_1913_);
lean_ctor_set(v___x_1915_, 1, v___x_1914_);
v___x_1916_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_1917_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1917_, 0, v___x_1915_);
lean_ctor_set(v___x_1917_, 1, v___x_1916_);
v___x_1918_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1917_, v___y_1910_, v___y_1911_);
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4___boxed(lean_object* v_name_1919_, lean_object* v_decl_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_){
_start:
{
lean_object* v_res_1924_; 
v_res_1924_ = l_Lean_registerTagAttribute___lam__4(v_name_1919_, v_decl_1920_, v___y_1921_, v___y_1922_);
lean_dec(v___y_1922_);
lean_dec_ref(v___y_1921_);
lean_dec(v_decl_1920_);
return v_res_1924_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5(lean_object* v___x_1925_, lean_object* v_x_1926_, lean_object* v_x_1927_){
_start:
{
lean_object* v___x_1929_; 
v___x_1929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1929_, 0, v___x_1925_);
return v___x_1929_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5___boxed(lean_object* v___x_1930_, lean_object* v_x_1931_, lean_object* v_x_1932_, lean_object* v___y_1933_){
_start:
{
lean_object* v_res_1934_; 
v_res_1934_ = l_Lean_registerTagAttribute___lam__5(v___x_1930_, v_x_1931_, v_x_1932_);
lean_dec_ref(v_x_1932_);
lean_dec_ref(v_x_1931_);
return v_res_1934_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6(lean_object* v___x_1935_){
_start:
{
lean_object* v___x_1937_; 
v___x_1937_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1937_, 0, v___x_1935_);
return v___x_1937_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6___boxed(lean_object* v___x_1938_, lean_object* v___y_1939_){
_start:
{
lean_object* v_res_1940_; 
v_res_1940_ = l_Lean_registerTagAttribute___lam__6(v___x_1938_);
return v_res_1940_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__7(lean_object* v_a_1941_, lean_object* v_decl_1942_, lean_object* v_s_1943_){
_start:
{
lean_object* v_addEntryFn_1944_; lean_object* v_importedEntries_1945_; lean_object* v_state_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1954_; 
v_addEntryFn_1944_ = lean_ctor_get(v_a_1941_, 3);
lean_inc(v_addEntryFn_1944_);
lean_dec_ref(v_a_1941_);
v_importedEntries_1945_ = lean_ctor_get(v_s_1943_, 0);
v_state_1946_ = lean_ctor_get(v_s_1943_, 1);
v_isSharedCheck_1954_ = !lean_is_exclusive(v_s_1943_);
if (v_isSharedCheck_1954_ == 0)
{
v___x_1948_ = v_s_1943_;
v_isShared_1949_ = v_isSharedCheck_1954_;
goto v_resetjp_1947_;
}
else
{
lean_inc(v_state_1946_);
lean_inc(v_importedEntries_1945_);
lean_dec(v_s_1943_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1954_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
lean_object* v_state_1950_; lean_object* v___x_1952_; 
v_state_1950_ = lean_apply_2(v_addEntryFn_1944_, v_state_1946_, v_decl_1942_);
if (v_isShared_1949_ == 0)
{
lean_ctor_set(v___x_1948_, 1, v_state_1950_);
v___x_1952_ = v___x_1948_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v_importedEntries_1945_);
lean_ctor_set(v_reuseFailAlloc_1953_, 1, v_state_1950_);
v___x_1952_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
return v___x_1952_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(lean_object* v_attrName_1955_, lean_object* v_declName_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_){
_start:
{
lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; uint8_t v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; 
v___x_1960_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1961_ = l_Lean_MessageData_ofName(v_attrName_1955_);
v___x_1962_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1962_, 0, v___x_1960_);
lean_ctor_set(v___x_1962_, 1, v___x_1961_);
v___x_1963_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1964_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1964_, 0, v___x_1962_);
lean_ctor_set(v___x_1964_, 1, v___x_1963_);
v___x_1965_ = 0;
v___x_1966_ = l_Lean_MessageData_ofConstName(v_declName_1956_, v___x_1965_);
v___x_1967_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1967_, 0, v___x_1964_);
lean_ctor_set(v___x_1967_, 1, v___x_1966_);
v___x_1968_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5);
v___x_1969_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1969_, 0, v___x_1967_);
lean_ctor_set(v___x_1969_, 1, v___x_1968_);
v___x_1970_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1969_, v___y_1957_, v___y_1958_);
return v___x_1970_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg___boxed(lean_object* v_attrName_1971_, lean_object* v_declName_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_){
_start:
{
lean_object* v_res_1976_; 
v_res_1976_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_attrName_1971_, v_declName_1972_, v___y_1973_, v___y_1974_);
lean_dec(v___y_1974_);
lean_dec_ref(v___y_1973_);
return v_res_1976_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(lean_object* v_attrName_1977_, lean_object* v_declName_1978_, lean_object* v_asyncPrefix_x3f_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_){
_start:
{
lean_object* v___y_1984_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_1979_))
{
lean_object* v_val_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; 
v_val_1998_ = lean_ctor_get(v_asyncPrefix_x3f_1979_, 0);
lean_inc(v_val_1998_);
lean_dec_ref_known(v_asyncPrefix_x3f_1979_, 1);
v___x_1999_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3);
v___x_2000_ = l_Lean_MessageData_ofName(v_val_1998_);
v___x_2001_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2001_, 0, v___x_1999_);
lean_ctor_set(v___x_2001_, 1, v___x_2000_);
v___x_2002_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_2003_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2003_, 0, v___x_2001_);
lean_ctor_set(v___x_2003_, 1, v___x_2002_);
v___y_1984_ = v___x_2003_;
goto v___jp_1983_;
}
else
{
lean_object* v___x_1997_; 
v___x_1997_ = l_Lean_MessageData_nil;
v___y_1984_ = v___x_1997_;
goto v___jp_1983_;
}
v___jp_1983_:
{
lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; uint8_t v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; 
v___x_1985_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1986_ = l_Lean_MessageData_ofName(v_attrName_1977_);
v___x_1987_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1987_, 0, v___x_1985_);
lean_ctor_set(v___x_1987_, 1, v___x_1986_);
v___x_1988_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1989_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1989_, 0, v___x_1987_);
lean_ctor_set(v___x_1989_, 1, v___x_1988_);
v___x_1990_ = 0;
v___x_1991_ = l_Lean_MessageData_ofConstName(v_declName_1978_, v___x_1990_);
v___x_1992_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1992_, 0, v___x_1989_);
lean_ctor_set(v___x_1992_, 1, v___x_1991_);
v___x_1993_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1);
v___x_1994_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1994_, 0, v___x_1992_);
lean_ctor_set(v___x_1994_, 1, v___x_1993_);
v___x_1995_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1995_, 0, v___x_1994_);
lean_ctor_set(v___x_1995_, 1, v___y_1984_);
v___x_1996_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1995_, v___y_1980_, v___y_1981_);
return v___x_1996_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg___boxed(lean_object* v_attrName_2004_, lean_object* v_declName_2005_, lean_object* v_asyncPrefix_x3f_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_){
_start:
{
lean_object* v_res_2010_; 
v_res_2010_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_attrName_2004_, v_declName_2005_, v_asyncPrefix_x3f_2006_, v___y_2007_, v___y_2008_);
lean_dec(v___y_2008_);
lean_dec_ref(v___y_2007_);
return v_res_2010_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(lean_object* v_name_2011_, uint8_t v_kind_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_){
_start:
{
lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___y_2022_; 
v___x_2016_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1);
v___x_2017_ = l_Lean_MessageData_ofName(v_name_2011_);
v___x_2018_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2018_, 0, v___x_2016_);
lean_ctor_set(v___x_2018_, 1, v___x_2017_);
v___x_2019_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3);
v___x_2020_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2020_, 0, v___x_2018_);
lean_ctor_set(v___x_2020_, 1, v___x_2019_);
switch(v_kind_2012_)
{
case 0:
{
lean_object* v___x_2029_; 
v___x_2029_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__0));
v___y_2022_ = v___x_2029_;
goto v___jp_2021_;
}
case 1:
{
lean_object* v___x_2030_; 
v___x_2030_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__1));
v___y_2022_ = v___x_2030_;
goto v___jp_2021_;
}
case 2:
{
lean_object* v___x_2031_; 
v___x_2031_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
v___y_2022_ = v___x_2031_;
goto v___jp_2021_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2021_:
{
lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; 
lean_inc_ref(v___y_2022_);
v___x_2023_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2023_, 0, v___y_2022_);
v___x_2024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2024_, 0, v___x_2023_);
v___x_2025_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2025_, 0, v___x_2020_);
lean_ctor_set(v___x_2025_, 1, v___x_2024_);
v___x_2026_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_2027_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2027_, 0, v___x_2025_);
lean_ctor_set(v___x_2027_, 1, v___x_2026_);
v___x_2028_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_2027_, v___y_2013_, v___y_2014_);
return v___x_2028_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg___boxed(lean_object* v_name_2032_, lean_object* v_kind_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_){
_start:
{
uint8_t v_kind_boxed_2037_; lean_object* v_res_2038_; 
v_kind_boxed_2037_ = lean_unbox(v_kind_2033_);
v_res_2038_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2032_, v_kind_boxed_2037_, v___y_2034_, v___y_2035_);
lean_dec(v___y_2035_);
lean_dec_ref(v___y_2034_);
return v_res_2038_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8(lean_object* v_a_2039_, lean_object* v_validate_2040_, lean_object* v_name_2041_, lean_object* v_decl_2042_, lean_object* v_stx_2043_, uint8_t v_kind_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_){
_start:
{
lean_object* v___y_2049_; lean_object* v_nextMacroScope_2050_; lean_object* v_ngen_2051_; lean_object* v_auxDeclNGen_2052_; lean_object* v_traceState_2053_; lean_object* v_recordedDeps_2054_; lean_object* v_messages_2055_; lean_object* v_infoState_2056_; lean_object* v_snapshotTasks_2057_; lean_object* v___y_2058_; lean_object* v___y_2059_; lean_object* v___f_2064_; lean_object* v___y_2066_; lean_object* v___y_2067_; lean_object* v___y_2088_; lean_object* v___y_2089_; lean_object* v___y_2090_; lean_object* v___x_2101_; 
lean_inc(v_decl_2042_);
lean_inc_ref(v_a_2039_);
v___f_2064_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__7), 3, 2);
lean_closure_set(v___f_2064_, 0, v_a_2039_);
lean_closure_set(v___f_2064_, 1, v_decl_2042_);
v___x_2101_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_2043_, v___y_2045_, v___y_2046_);
if (lean_ptr_tag(v___x_2101_) == 0)
{
uint8_t v___x_2102_; uint8_t v___x_2103_; 
lean_dec_ref_known(v___x_2101_, 1);
v___x_2102_ = 0;
v___x_2103_ = l_Lean_instBEqAttributeKind_beq(v_kind_2044_, v___x_2102_);
if (v___x_2103_ == 0)
{
lean_object* v___x_2104_; 
lean_dec_ref(v___f_2064_);
lean_dec(v_decl_2042_);
lean_dec_ref(v_validate_2040_);
lean_dec_ref(v_a_2039_);
v___x_2104_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2041_, v_kind_2044_, v___y_2045_, v___y_2046_);
return v___x_2104_;
}
else
{
goto v___jp_2096_;
}
}
else
{
lean_dec_ref(v___f_2064_);
lean_dec(v_decl_2042_);
lean_dec(v_name_2041_);
lean_dec_ref(v_validate_2040_);
lean_dec_ref(v_a_2039_);
return v___x_2101_;
}
v___jp_2048_:
{
lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2060_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_2061_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2061_, 0, v___y_2059_);
lean_ctor_set(v___x_2061_, 1, v_nextMacroScope_2050_);
lean_ctor_set(v___x_2061_, 2, v_ngen_2051_);
lean_ctor_set(v___x_2061_, 3, v_auxDeclNGen_2052_);
lean_ctor_set(v___x_2061_, 4, v_traceState_2053_);
lean_ctor_set(v___x_2061_, 5, v___x_2060_);
lean_ctor_set(v___x_2061_, 6, v_recordedDeps_2054_);
lean_ctor_set(v___x_2061_, 7, v_messages_2055_);
lean_ctor_set(v___x_2061_, 8, v_infoState_2056_);
lean_ctor_set(v___x_2061_, 9, v_snapshotTasks_2057_);
v___x_2062_ = lean_st_ref_put(v___y_2049_, v___x_2061_);
v___x_2063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2063_, 0, v___y_2058_);
return v___x_2063_;
}
v___jp_2065_:
{
lean_object* v___x_2068_; 
lean_inc(v___y_2067_);
lean_inc_ref(v___y_2066_);
lean_inc(v_decl_2042_);
v___x_2068_ = lean_apply_4(v_validate_2040_, v_decl_2042_, v___y_2066_, v___y_2067_, lean_box(0));
if (lean_ptr_tag(v___x_2068_) == 0)
{
lean_object* v___x_2069_; lean_object* v_toEnvExtension_2070_; lean_object* v_env_2071_; lean_object* v_nextMacroScope_2072_; lean_object* v_ngen_2073_; lean_object* v_auxDeclNGen_2074_; lean_object* v_traceState_2075_; lean_object* v_recordedDeps_2076_; lean_object* v_messages_2077_; lean_object* v_infoState_2078_; lean_object* v_snapshotTasks_2079_; lean_object* v_asyncMode_2080_; uint8_t v_logWrites_2081_; lean_object* v___x_2082_; uint8_t v___x_2083_; 
lean_dec_ref_known(v___x_2068_, 1);
v___x_2069_ = lean_st_ref_take(v___y_2067_);
v_toEnvExtension_2070_ = lean_ctor_get(v_a_2039_, 0);
lean_inc_ref(v_toEnvExtension_2070_);
lean_dec_ref(v_a_2039_);
v_env_2071_ = lean_ctor_get(v___x_2069_, 0);
lean_inc_ref(v_env_2071_);
v_nextMacroScope_2072_ = lean_ctor_get(v___x_2069_, 1);
lean_inc(v_nextMacroScope_2072_);
v_ngen_2073_ = lean_ctor_get(v___x_2069_, 2);
lean_inc_ref(v_ngen_2073_);
v_auxDeclNGen_2074_ = lean_ctor_get(v___x_2069_, 3);
lean_inc_ref(v_auxDeclNGen_2074_);
v_traceState_2075_ = lean_ctor_get(v___x_2069_, 4);
lean_inc_ref(v_traceState_2075_);
v_recordedDeps_2076_ = lean_ctor_get(v___x_2069_, 6);
lean_inc_ref(v_recordedDeps_2076_);
v_messages_2077_ = lean_ctor_get(v___x_2069_, 7);
lean_inc_ref(v_messages_2077_);
v_infoState_2078_ = lean_ctor_get(v___x_2069_, 8);
lean_inc_ref(v_infoState_2078_);
v_snapshotTasks_2079_ = lean_ctor_get(v___x_2069_, 9);
lean_inc_ref(v_snapshotTasks_2079_);
lean_dec(v___x_2069_);
v_asyncMode_2080_ = lean_ctor_get(v_toEnvExtension_2070_, 2);
lean_inc(v_asyncMode_2080_);
v_logWrites_2081_ = lean_ctor_get_uint8(v_toEnvExtension_2070_, sizeof(void*)*6);
v___x_2082_ = lean_box(0);
v___x_2083_ = 1;
if (v_logWrites_2081_ == 0)
{
lean_object* v___x_2084_; 
v___x_2084_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2070_, v_env_2071_, v___f_2064_, v_asyncMode_2080_, v_decl_2042_, v___x_2083_);
lean_dec(v_asyncMode_2080_);
v___y_2049_ = v___y_2067_;
v_nextMacroScope_2050_ = v_nextMacroScope_2072_;
v_ngen_2051_ = v_ngen_2073_;
v_auxDeclNGen_2052_ = v_auxDeclNGen_2074_;
v_traceState_2053_ = v_traceState_2075_;
v_recordedDeps_2054_ = v_recordedDeps_2076_;
v_messages_2055_ = v_messages_2077_;
v_infoState_2056_ = v_infoState_2078_;
v_snapshotTasks_2057_ = v_snapshotTasks_2079_;
v___y_2058_ = v___x_2082_;
v___y_2059_ = v___x_2084_;
goto v___jp_2048_;
}
else
{
lean_object* v___x_2085_; lean_object* v___x_2086_; 
lean_inc(v_decl_2042_);
v___x_2085_ = l_Lean_Environment_logDeclChange(v_env_2071_, v_decl_2042_);
v___x_2086_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2070_, v___x_2085_, v___f_2064_, v_asyncMode_2080_, v_decl_2042_, v___x_2083_);
lean_dec(v_asyncMode_2080_);
v___y_2049_ = v___y_2067_;
v_nextMacroScope_2050_ = v_nextMacroScope_2072_;
v_ngen_2051_ = v_ngen_2073_;
v_auxDeclNGen_2052_ = v_auxDeclNGen_2074_;
v_traceState_2053_ = v_traceState_2075_;
v_recordedDeps_2054_ = v_recordedDeps_2076_;
v_messages_2055_ = v_messages_2077_;
v_infoState_2056_ = v_infoState_2078_;
v_snapshotTasks_2057_ = v_snapshotTasks_2079_;
v___y_2058_ = v___x_2082_;
v___y_2059_ = v___x_2086_;
goto v___jp_2048_;
}
}
else
{
lean_dec_ref(v___f_2064_);
lean_dec(v_decl_2042_);
lean_dec_ref(v_a_2039_);
return v___x_2068_;
}
}
v___jp_2087_:
{
lean_object* v_toEnvExtension_2091_; lean_object* v_asyncMode_2092_; uint8_t v___x_2093_; 
v_toEnvExtension_2091_ = lean_ctor_get(v_a_2039_, 0);
v_asyncMode_2092_ = lean_ctor_get(v_toEnvExtension_2091_, 2);
lean_inc(v_decl_2042_);
lean_inc_ref(v___y_2088_);
v___x_2093_ = l_Lean_EnvExtension_asyncMayModify___redArg(v___y_2088_, v_decl_2042_, v_asyncMode_2092_);
if (v___x_2093_ == 0)
{
lean_object* v___x_2094_; lean_object* v___x_2095_; 
lean_dec_ref(v___f_2064_);
lean_dec_ref(v_validate_2040_);
lean_dec_ref(v_a_2039_);
v___x_2094_ = l_Lean_Environment_asyncPrefix_x3f(v___y_2088_);
v___x_2095_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_name_2041_, v_decl_2042_, v___x_2094_, v___y_2089_, v___y_2090_);
return v___x_2095_;
}
else
{
lean_dec_ref(v___y_2088_);
lean_dec(v_name_2041_);
v___y_2066_ = v___y_2089_;
v___y_2067_ = v___y_2090_;
goto v___jp_2065_;
}
}
v___jp_2096_:
{
lean_object* v___x_2097_; lean_object* v_env_2098_; lean_object* v___x_2099_; 
v___x_2097_ = lean_st_ref_get(v___y_2046_);
v_env_2098_ = lean_ctor_get(v___x_2097_, 0);
lean_inc_ref(v_env_2098_);
lean_dec(v___x_2097_);
v___x_2099_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2098_, v_decl_2042_);
if (!lean_is_scalar(v___x_2099_))
{
lean_object* v___x_2100_; 
lean_dec_ref_known(v___x_2099_, 1);
lean_dec_ref(v_env_2098_);
lean_dec_ref(v___f_2064_);
lean_dec_ref(v_validate_2040_);
lean_dec_ref(v_a_2039_);
v___x_2100_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_name_2041_, v_decl_2042_, v___y_2045_, v___y_2046_);
return v___x_2100_;
}
else
{
v___y_2088_ = v_env_2098_;
v___y_2089_ = v___y_2045_;
v___y_2090_ = v___y_2046_;
goto v___jp_2087_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8___boxed(lean_object* v_a_2105_, lean_object* v_validate_2106_, lean_object* v_name_2107_, lean_object* v_decl_2108_, lean_object* v_stx_2109_, lean_object* v_kind_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_){
_start:
{
uint8_t v_kind_boxed_2114_; lean_object* v_res_2115_; 
v_kind_boxed_2114_ = lean_unbox(v_kind_2110_);
v_res_2115_ = l_Lean_registerTagAttribute___lam__8(v_a_2105_, v_validate_2106_, v_name_2107_, v_decl_2108_, v_stx_2109_, v_kind_boxed_2114_, v___y_2111_, v___y_2112_);
lean_dec(v___y_2112_);
lean_dec_ref(v___y_2111_);
return v_res_2115_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___closed__5(void){
_start:
{
lean_object* v___x_2121_; lean_object* v___f_2122_; 
v___x_2121_ = l_Lean_NameSet_empty;
v___f_2122_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__5___boxed), 4, 1);
lean_closure_set(v___f_2122_, 0, v___x_2121_);
return v___f_2122_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___closed__6(void){
_start:
{
lean_object* v___x_2123_; lean_object* v___f_2124_; 
v___x_2123_ = l_Lean_NameSet_empty;
v___f_2124_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__6___boxed), 2, 1);
lean_closure_set(v___f_2124_, 0, v___x_2123_);
return v___f_2124_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute(lean_object* v_name_2127_, lean_object* v_descr_2128_, lean_object* v_validate_2129_, lean_object* v_ref_2130_, uint8_t v_applicationTime_2131_, lean_object* v_asyncMode_2132_, uint8_t v_logWrites_2133_){
_start:
{
lean_object* v___f_2135_; lean_object* v___f_2136_; lean_object* v___f_2137_; lean_object* v___f_2138_; lean_object* v___f_2139_; lean_object* v___f_2140_; lean_object* v___f_2141_; lean_object* v___f_2142_; lean_object* v___x_2143_; uint8_t v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; 
v___f_2135_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
v___f_2136_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__0));
v___f_2137_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__2));
v___f_2138_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__3));
v___f_2139_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__4));
lean_inc(v_name_2127_);
v___f_2140_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__4___boxed), 5, 1);
lean_closure_set(v___f_2140_, 0, v_name_2127_);
v___f_2141_ = lean_obj_once(&l_Lean_registerTagAttribute___closed__5, &l_Lean_registerTagAttribute___closed__5_once, _init_l_Lean_registerTagAttribute___closed__5);
v___f_2142_ = lean_obj_once(&l_Lean_registerTagAttribute___closed__6, &l_Lean_registerTagAttribute___closed__6_once, _init_l_Lean_registerTagAttribute___closed__6);
v___x_2143_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__7));
v___x_2144_ = 0;
lean_inc(v_ref_2130_);
v___x_2145_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_2145_, 0, v_ref_2130_);
lean_ctor_set(v___x_2145_, 1, v___f_2142_);
lean_ctor_set(v___x_2145_, 2, v___f_2141_);
lean_ctor_set(v___x_2145_, 3, v___f_2139_);
lean_ctor_set(v___x_2145_, 4, v___f_2138_);
lean_ctor_set(v___x_2145_, 5, v___f_2137_);
lean_ctor_set(v___x_2145_, 6, v_asyncMode_2132_);
lean_ctor_set(v___x_2145_, 7, v___x_2143_);
lean_ctor_set_uint8(v___x_2145_, sizeof(void*)*8, v___x_2144_);
lean_ctor_set_uint8(v___x_2145_, sizeof(void*)*8 + 1, v_logWrites_2133_);
v___x_2146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2146_, 0, v___x_2145_);
lean_ctor_set(v___x_2146_, 1, v___f_2136_);
v___x_2147_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2146_);
if (lean_ptr_tag(v___x_2147_) == 0)
{
lean_object* v_a_2148_; lean_object* v___f_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; 
v_a_2148_ = lean_ctor_get(v___x_2147_, 0);
lean_inc_n(v_a_2148_, 2);
lean_dec_ref_known(v___x_2147_, 1);
lean_inc(v_name_2127_);
v___f_2149_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__8___boxed), 9, 3);
lean_closure_set(v___f_2149_, 0, v_a_2148_);
lean_closure_set(v___f_2149_, 1, v_validate_2129_);
lean_closure_set(v___f_2149_, 2, v_name_2127_);
v___x_2150_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2150_, 0, v_ref_2130_);
lean_ctor_set(v___x_2150_, 1, v_name_2127_);
lean_ctor_set(v___x_2150_, 2, v_descr_2128_);
lean_ctor_set_uint8(v___x_2150_, sizeof(void*)*3, v_applicationTime_2131_);
v___x_2151_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2151_, 0, v___x_2150_);
lean_ctor_set(v___x_2151_, 1, v___f_2149_);
lean_ctor_set(v___x_2151_, 2, v___f_2140_);
lean_ctor_set(v___x_2151_, 3, v___f_2135_);
lean_inc_ref(v___x_2151_);
v___x_2152_ = l_Lean_registerBuiltinAttribute(v___x_2151_);
if (lean_ptr_tag(v___x_2152_) == 0)
{
lean_object* v___x_2154_; uint8_t v_isShared_2155_; uint8_t v_isSharedCheck_2160_; 
v_isSharedCheck_2160_ = !lean_is_exclusive(v___x_2152_);
if (v_isSharedCheck_2160_ == 0)
{
lean_object* v_unused_2161_; 
v_unused_2161_ = lean_ctor_get(v___x_2152_, 0);
lean_dec(v_unused_2161_);
v___x_2154_ = v___x_2152_;
v_isShared_2155_ = v_isSharedCheck_2160_;
goto v_resetjp_2153_;
}
else
{
lean_dec(v___x_2152_);
v___x_2154_ = lean_box(0);
v_isShared_2155_ = v_isSharedCheck_2160_;
goto v_resetjp_2153_;
}
v_resetjp_2153_:
{
lean_object* v___x_2156_; lean_object* v___x_2158_; 
v___x_2156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2151_);
lean_ctor_set(v___x_2156_, 1, v_a_2148_);
if (v_isShared_2155_ == 0)
{
lean_ctor_set(v___x_2154_, 0, v___x_2156_);
v___x_2158_ = v___x_2154_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___x_2156_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
else
{
lean_object* v_a_2162_; lean_object* v___x_2164_; uint8_t v_isShared_2165_; uint8_t v_isSharedCheck_2169_; 
lean_dec_ref_known(v___x_2151_, 4);
lean_dec(v_a_2148_);
v_a_2162_ = lean_ctor_get(v___x_2152_, 0);
v_isSharedCheck_2169_ = !lean_is_exclusive(v___x_2152_);
if (v_isSharedCheck_2169_ == 0)
{
v___x_2164_ = v___x_2152_;
v_isShared_2165_ = v_isSharedCheck_2169_;
goto v_resetjp_2163_;
}
else
{
lean_inc(v_a_2162_);
lean_dec(v___x_2152_);
v___x_2164_ = lean_box(0);
v_isShared_2165_ = v_isSharedCheck_2169_;
goto v_resetjp_2163_;
}
v_resetjp_2163_:
{
lean_object* v___x_2167_; 
if (v_isShared_2165_ == 0)
{
v___x_2167_ = v___x_2164_;
goto v_reusejp_2166_;
}
else
{
lean_object* v_reuseFailAlloc_2168_; 
v_reuseFailAlloc_2168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2168_, 0, v_a_2162_);
v___x_2167_ = v_reuseFailAlloc_2168_;
goto v_reusejp_2166_;
}
v_reusejp_2166_:
{
return v___x_2167_;
}
}
}
}
else
{
lean_object* v_a_2170_; lean_object* v___x_2172_; uint8_t v_isShared_2173_; uint8_t v_isSharedCheck_2177_; 
lean_dec_ref(v___f_2140_);
lean_dec(v_ref_2130_);
lean_dec_ref(v_validate_2129_);
lean_dec_ref(v_descr_2128_);
lean_dec(v_name_2127_);
v_a_2170_ = lean_ctor_get(v___x_2147_, 0);
v_isSharedCheck_2177_ = !lean_is_exclusive(v___x_2147_);
if (v_isSharedCheck_2177_ == 0)
{
v___x_2172_ = v___x_2147_;
v_isShared_2173_ = v_isSharedCheck_2177_;
goto v_resetjp_2171_;
}
else
{
lean_inc(v_a_2170_);
lean_dec(v___x_2147_);
v___x_2172_ = lean_box(0);
v_isShared_2173_ = v_isSharedCheck_2177_;
goto v_resetjp_2171_;
}
v_resetjp_2171_:
{
lean_object* v___x_2175_; 
if (v_isShared_2173_ == 0)
{
v___x_2175_ = v___x_2172_;
goto v_reusejp_2174_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v_a_2170_);
v___x_2175_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2174_;
}
v_reusejp_2174_:
{
return v___x_2175_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___boxed(lean_object* v_name_2178_, lean_object* v_descr_2179_, lean_object* v_validate_2180_, lean_object* v_ref_2181_, lean_object* v_applicationTime_2182_, lean_object* v_asyncMode_2183_, lean_object* v_logWrites_2184_, lean_object* v_a_2185_){
_start:
{
uint8_t v_applicationTime_boxed_2186_; uint8_t v_logWrites_boxed_2187_; lean_object* v_res_2188_; 
v_applicationTime_boxed_2186_ = lean_unbox(v_applicationTime_2182_);
v_logWrites_boxed_2187_ = lean_unbox(v_logWrites_2184_);
v_res_2188_ = l_Lean_registerTagAttribute(v_name_2178_, v_descr_2179_, v_validate_2180_, v_ref_2181_, v_applicationTime_boxed_2186_, v_asyncMode_2183_, v_logWrites_boxed_2187_);
return v_res_2188_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1(lean_object* v_init_2189_, lean_object* v_t_2190_){
_start:
{
lean_object* v___x_2191_; 
v___x_2191_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v_init_2189_, v_t_2190_);
return v___x_2191_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3(lean_object* v_n_2192_, lean_object* v_as_2193_, size_t v_lo_2194_, size_t v_hi_2195_, size_t v_i_2196_, size_t v_k_2197_, lean_object* v_hli_2198_, lean_object* v_hik_2199_, lean_object* v_hkh_2200_, lean_object* v_hhn_2201_){
_start:
{
lean_object* v___x_2202_; 
v___x_2202_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_as_2193_, v_lo_2194_, v_hi_2195_, v_i_2196_, v_k_2197_);
return v___x_2202_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3___boxed(lean_object* v_n_2203_, lean_object* v_as_2204_, lean_object* v_lo_2205_, lean_object* v_hi_2206_, lean_object* v_i_2207_, lean_object* v_k_2208_, lean_object* v_hli_2209_, lean_object* v_hik_2210_, lean_object* v_hkh_2211_, lean_object* v_hhn_2212_){
_start:
{
size_t v_lo_boxed_2213_; size_t v_hi_boxed_2214_; size_t v_i_boxed_2215_; size_t v_k_boxed_2216_; lean_object* v_res_2217_; 
v_lo_boxed_2213_ = lean_unbox_usize(v_lo_2205_);
lean_dec(v_lo_2205_);
v_hi_boxed_2214_ = lean_unbox_usize(v_hi_2206_);
lean_dec(v_hi_2206_);
v_i_boxed_2215_ = lean_unbox_usize(v_i_2207_);
lean_dec(v_i_2207_);
v_k_boxed_2216_ = lean_unbox_usize(v_k_2208_);
lean_dec(v_k_2208_);
v_res_2217_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerTagAttribute_spec__3(v_n_2203_, v_as_2204_, v_lo_boxed_2213_, v_hi_boxed_2214_, v_i_boxed_2215_, v_k_boxed_2216_, v_hli_2209_, v_hik_2210_, v_hkh_2211_, v_hhn_2212_);
lean_dec(v_n_2203_);
return v_res_2217_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(lean_object* v_00_u03b1_2218_, lean_object* v_attrName_2219_, lean_object* v_declName_2220_, lean_object* v_asyncPrefix_x3f_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_){
_start:
{
lean_object* v___x_2225_; 
v___x_2225_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_attrName_2219_, v_declName_2220_, v_asyncPrefix_x3f_2221_, v___y_2222_, v___y_2223_);
return v___x_2225_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___boxed(lean_object* v_00_u03b1_2226_, lean_object* v_attrName_2227_, lean_object* v_declName_2228_, lean_object* v_asyncPrefix_x3f_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_){
_start:
{
lean_object* v_res_2233_; 
v_res_2233_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(v_00_u03b1_2226_, v_attrName_2227_, v_declName_2228_, v_asyncPrefix_x3f_2229_, v___y_2230_, v___y_2231_);
lean_dec(v___y_2231_);
lean_dec_ref(v___y_2230_);
return v_res_2233_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(lean_object* v_00_u03b1_2234_, lean_object* v_attrName_2235_, lean_object* v_declName_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_){
_start:
{
lean_object* v___x_2240_; 
v___x_2240_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_attrName_2235_, v_declName_2236_, v___y_2237_, v___y_2238_);
return v___x_2240_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___boxed(lean_object* v_00_u03b1_2241_, lean_object* v_attrName_2242_, lean_object* v_declName_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_){
_start:
{
lean_object* v_res_2247_; 
v_res_2247_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(v_00_u03b1_2241_, v_attrName_2242_, v_declName_2243_, v___y_2244_, v___y_2245_);
lean_dec(v___y_2245_);
lean_dec_ref(v___y_2244_);
return v_res_2247_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(lean_object* v_00_u03b1_2248_, lean_object* v_name_2249_, uint8_t v_kind_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_){
_start:
{
lean_object* v___x_2254_; 
v___x_2254_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2249_, v_kind_2250_, v___y_2251_, v___y_2252_);
return v___x_2254_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___boxed(lean_object* v_00_u03b1_2255_, lean_object* v_name_2256_, lean_object* v_kind_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_){
_start:
{
uint8_t v_kind_boxed_2261_; lean_object* v_res_2262_; 
v_kind_boxed_2261_ = lean_unbox(v_kind_2257_);
v_res_2262_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(v_00_u03b1_2255_, v_name_2256_, v_kind_boxed_2261_, v___y_2258_, v___y_2259_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2258_);
return v_res_2262_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__0(lean_object* v_addEntryFn_2263_, lean_object* v_decl_2264_, lean_object* v_s_2265_){
_start:
{
lean_object* v_importedEntries_2266_; lean_object* v_state_2267_; lean_object* v___x_2269_; uint8_t v_isShared_2270_; uint8_t v_isSharedCheck_2275_; 
v_importedEntries_2266_ = lean_ctor_get(v_s_2265_, 0);
v_state_2267_ = lean_ctor_get(v_s_2265_, 1);
v_isSharedCheck_2275_ = !lean_is_exclusive(v_s_2265_);
if (v_isSharedCheck_2275_ == 0)
{
v___x_2269_ = v_s_2265_;
v_isShared_2270_ = v_isSharedCheck_2275_;
goto v_resetjp_2268_;
}
else
{
lean_inc(v_state_2267_);
lean_inc(v_importedEntries_2266_);
lean_dec(v_s_2265_);
v___x_2269_ = lean_box(0);
v_isShared_2270_ = v_isSharedCheck_2275_;
goto v_resetjp_2268_;
}
v_resetjp_2268_:
{
lean_object* v_state_2271_; lean_object* v___x_2273_; 
v_state_2271_ = lean_apply_2(v_addEntryFn_2263_, v_state_2267_, v_decl_2264_);
if (v_isShared_2270_ == 0)
{
lean_ctor_set(v___x_2269_, 1, v_state_2271_);
v___x_2273_ = v___x_2269_;
goto v_reusejp_2272_;
}
else
{
lean_object* v_reuseFailAlloc_2274_; 
v_reuseFailAlloc_2274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2274_, 0, v_importedEntries_2266_);
lean_ctor_set(v_reuseFailAlloc_2274_, 1, v_state_2271_);
v___x_2273_ = v_reuseFailAlloc_2274_;
goto v_reusejp_2272_;
}
v_reusejp_2272_:
{
return v___x_2273_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__1(lean_object* v_attr_2276_, lean_object* v_decl_2277_, lean_object* v_env_2278_){
_start:
{
lean_object* v_ext_2279_; lean_object* v_toEnvExtension_2280_; lean_object* v_addEntryFn_2281_; lean_object* v_asyncMode_2282_; uint8_t v_logWrites_2283_; lean_object* v___f_2284_; uint8_t v___x_2285_; 
v_ext_2279_ = lean_ctor_get(v_attr_2276_, 1);
lean_inc_ref(v_ext_2279_);
lean_dec_ref(v_attr_2276_);
v_toEnvExtension_2280_ = lean_ctor_get(v_ext_2279_, 0);
lean_inc_ref(v_toEnvExtension_2280_);
v_addEntryFn_2281_ = lean_ctor_get(v_ext_2279_, 3);
lean_inc(v_addEntryFn_2281_);
lean_dec_ref(v_ext_2279_);
v_asyncMode_2282_ = lean_ctor_get(v_toEnvExtension_2280_, 2);
lean_inc(v_asyncMode_2282_);
v_logWrites_2283_ = lean_ctor_get_uint8(v_toEnvExtension_2280_, sizeof(void*)*6);
lean_inc(v_decl_2277_);
v___f_2284_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2284_, 0, v_addEntryFn_2281_);
lean_closure_set(v___f_2284_, 1, v_decl_2277_);
v___x_2285_ = 1;
if (v_logWrites_2283_ == 0)
{
lean_object* v___x_2286_; 
v___x_2286_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2280_, v_env_2278_, v___f_2284_, v_asyncMode_2282_, v_decl_2277_, v___x_2285_);
lean_dec(v_asyncMode_2282_);
return v___x_2286_;
}
else
{
lean_object* v___x_2287_; lean_object* v___x_2288_; 
lean_inc_ref(v_toEnvExtension_2280_);
v___x_2287_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2280_, v_env_2278_);
lean_dec_ref(v_env_2278_);
v___x_2288_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2280_, v___x_2287_, v___f_2284_, v_asyncMode_2282_, v_decl_2277_, v___x_2285_);
lean_dec(v_asyncMode_2282_);
return v___x_2288_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__2(lean_object* v_modifyEnv_2289_, lean_object* v___f_2290_, lean_object* v_____r_2291_){
_start:
{
lean_object* v___x_2292_; 
v___x_2292_ = lean_apply_1(v_modifyEnv_2289_, v___f_2290_);
return v___x_2292_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__3(lean_object* v_attr_2293_, lean_object* v_env_2294_, lean_object* v_decl_2295_, lean_object* v_inst_2296_, lean_object* v_inst_2297_, lean_object* v_toBind_2298_, lean_object* v___f_2299_, lean_object* v_modifyEnv_2300_, lean_object* v___f_2301_, lean_object* v_____r_2302_){
_start:
{
lean_object* v_ext_2303_; lean_object* v_toEnvExtension_2304_; lean_object* v_attr_2305_; lean_object* v_asyncMode_2306_; uint8_t v___x_2307_; 
v_ext_2303_ = lean_ctor_get(v_attr_2293_, 1);
v_toEnvExtension_2304_ = lean_ctor_get(v_ext_2303_, 0);
lean_inc_ref(v_toEnvExtension_2304_);
v_attr_2305_ = lean_ctor_get(v_attr_2293_, 0);
lean_inc_ref(v_attr_2305_);
lean_dec_ref(v_attr_2293_);
v_asyncMode_2306_ = lean_ctor_get(v_toEnvExtension_2304_, 2);
lean_inc(v_asyncMode_2306_);
lean_dec_ref(v_toEnvExtension_2304_);
lean_inc(v_decl_2295_);
lean_inc_ref(v_env_2294_);
v___x_2307_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_2294_, v_decl_2295_, v_asyncMode_2306_);
lean_dec(v_asyncMode_2306_);
if (v___x_2307_ == 0)
{
lean_object* v_toAttributeImplCore_2308_; lean_object* v_name_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; 
lean_dec_ref(v___f_2301_);
lean_dec(v_modifyEnv_2300_);
v_toAttributeImplCore_2308_ = lean_ctor_get(v_attr_2305_, 0);
lean_inc_ref(v_toAttributeImplCore_2308_);
lean_dec_ref(v_attr_2305_);
v_name_2309_ = lean_ctor_get(v_toAttributeImplCore_2308_, 1);
lean_inc(v_name_2309_);
lean_dec_ref(v_toAttributeImplCore_2308_);
v___x_2310_ = l_Lean_Environment_asyncPrefix_x3f(v_env_2294_);
v___x_2311_ = l_Lean_throwAttrNotInAsyncCtx___redArg(v_inst_2296_, v_inst_2297_, v_name_2309_, v_decl_2295_, v___x_2310_);
v___x_2312_ = lean_apply_4(v_toBind_2298_, lean_box(0), lean_box(0), v___x_2311_, v___f_2299_);
return v___x_2312_;
}
else
{
lean_object* v___x_2313_; 
lean_dec_ref(v_attr_2305_);
lean_dec(v___f_2299_);
lean_dec(v_toBind_2298_);
lean_dec_ref(v_inst_2297_);
lean_dec_ref(v_inst_2296_);
lean_dec(v_decl_2295_);
lean_dec_ref(v_env_2294_);
v___x_2313_ = lean_apply_1(v_modifyEnv_2300_, v___f_2301_);
return v___x_2313_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__4(lean_object* v___f_2314_, lean_object* v_____r_2315_){
_start:
{
lean_object* v___x_2316_; 
v___x_2316_ = lean_apply_1(v___f_2314_, v_____r_2315_);
return v___x_2316_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__5(lean_object* v_attr_2317_, lean_object* v_decl_2318_, lean_object* v_inst_2319_, lean_object* v_inst_2320_, lean_object* v_toBind_2321_, lean_object* v___f_2322_, lean_object* v_modifyEnv_2323_, lean_object* v___f_2324_, lean_object* v_env_2325_){
_start:
{
lean_object* v___f_2326_; lean_object* v___x_2327_; 
lean_inc_ref(v___f_2324_);
lean_inc(v_modifyEnv_2323_);
lean_inc(v___f_2322_);
lean_inc(v_toBind_2321_);
lean_inc_ref(v_inst_2320_);
lean_inc_ref(v_inst_2319_);
lean_inc(v_decl_2318_);
lean_inc_ref(v_env_2325_);
lean_inc_ref(v_attr_2317_);
v___f_2326_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__3), 10, 9);
lean_closure_set(v___f_2326_, 0, v_attr_2317_);
lean_closure_set(v___f_2326_, 1, v_env_2325_);
lean_closure_set(v___f_2326_, 2, v_decl_2318_);
lean_closure_set(v___f_2326_, 3, v_inst_2319_);
lean_closure_set(v___f_2326_, 4, v_inst_2320_);
lean_closure_set(v___f_2326_, 5, v_toBind_2321_);
lean_closure_set(v___f_2326_, 6, v___f_2322_);
lean_closure_set(v___f_2326_, 7, v_modifyEnv_2323_);
lean_closure_set(v___f_2326_, 8, v___f_2324_);
v___x_2327_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2325_, v_decl_2318_);
if (!lean_is_scalar(v___x_2327_))
{
lean_object* v_attr_2330_; lean_object* v_toAttributeImplCore_2331_; lean_object* v_name_2332_; lean_object* v___f_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; 
lean_dec_ref_known(v___x_2327_, 1);
lean_dec_ref(v_env_2325_);
lean_dec_ref(v___f_2324_);
lean_dec(v_modifyEnv_2323_);
lean_dec(v___f_2322_);
v_attr_2330_ = lean_ctor_get(v_attr_2317_, 0);
lean_inc_ref(v_attr_2330_);
lean_dec_ref(v_attr_2317_);
v_toAttributeImplCore_2331_ = lean_ctor_get(v_attr_2330_, 0);
lean_inc_ref(v_toAttributeImplCore_2331_);
lean_dec_ref(v_attr_2330_);
v_name_2332_ = lean_ctor_get(v_toAttributeImplCore_2331_, 1);
lean_inc(v_name_2332_);
lean_dec_ref(v_toAttributeImplCore_2331_);
v___f_2333_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__4), 2, 1);
lean_closure_set(v___f_2333_, 0, v___f_2326_);
v___x_2334_ = l_Lean_throwAttrDeclInImportedModule___redArg(v_inst_2319_, v_inst_2320_, v_name_2332_, v_decl_2318_);
v___x_2335_ = lean_apply_4(v_toBind_2321_, lean_box(0), lean_box(0), v___x_2334_, v___f_2333_);
return v___x_2335_;
}
else
{
lean_object* v___x_2328_; lean_object* v___x_2329_; 
lean_dec_ref(v___f_2326_);
v___x_2328_ = lean_box(0);
v___x_2329_ = l_Lean_TagAttribute_setTag___redArg___lam__3(v_attr_2317_, v_env_2325_, v_decl_2318_, v_inst_2319_, v_inst_2320_, v_toBind_2321_, v___f_2322_, v_modifyEnv_2323_, v___f_2324_, v___x_2328_);
return v___x_2329_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg(lean_object* v_inst_2336_, lean_object* v_inst_2337_, lean_object* v_inst_2338_, lean_object* v_attr_2339_, lean_object* v_decl_2340_){
_start:
{
lean_object* v_toBind_2341_; lean_object* v_getEnv_2342_; lean_object* v_modifyEnv_2343_; lean_object* v___f_2344_; lean_object* v___f_2345_; lean_object* v___f_2346_; lean_object* v___x_2347_; 
v_toBind_2341_ = lean_ctor_get(v_inst_2336_, 1);
lean_inc_n(v_toBind_2341_, 2);
v_getEnv_2342_ = lean_ctor_get(v_inst_2338_, 0);
lean_inc(v_getEnv_2342_);
v_modifyEnv_2343_ = lean_ctor_get(v_inst_2338_, 1);
lean_inc_n(v_modifyEnv_2343_, 2);
lean_dec_ref(v_inst_2338_);
lean_inc(v_decl_2340_);
lean_inc_ref(v_attr_2339_);
v___f_2344_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2344_, 0, v_attr_2339_);
lean_closure_set(v___f_2344_, 1, v_decl_2340_);
lean_inc_ref(v___f_2344_);
v___f_2345_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2345_, 0, v_modifyEnv_2343_);
lean_closure_set(v___f_2345_, 1, v___f_2344_);
v___f_2346_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__5), 9, 8);
lean_closure_set(v___f_2346_, 0, v_attr_2339_);
lean_closure_set(v___f_2346_, 1, v_decl_2340_);
lean_closure_set(v___f_2346_, 2, v_inst_2336_);
lean_closure_set(v___f_2346_, 3, v_inst_2337_);
lean_closure_set(v___f_2346_, 4, v_toBind_2341_);
lean_closure_set(v___f_2346_, 5, v___f_2345_);
lean_closure_set(v___f_2346_, 6, v_modifyEnv_2343_);
lean_closure_set(v___f_2346_, 7, v___f_2344_);
v___x_2347_ = lean_apply_4(v_toBind_2341_, lean_box(0), lean_box(0), v_getEnv_2342_, v___f_2346_);
return v___x_2347_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag(lean_object* v_m_2348_, lean_object* v_inst_2349_, lean_object* v_inst_2350_, lean_object* v_inst_2351_, lean_object* v_attr_2352_, lean_object* v_decl_2353_){
_start:
{
lean_object* v___x_2354_; 
v___x_2354_ = l_Lean_TagAttribute_setTag___redArg(v_inst_2349_, v_inst_2350_, v_inst_2351_, v_attr_2352_, v_decl_2353_);
return v___x_2354_;
}
}
static lean_object* _init_l_Lean_TagAttribute_hasTag___closed__0(void){
_start:
{
lean_object* v___x_2355_; lean_object* v___x_2356_; 
v___x_2355_ = lean_box(1);
v___x_2356_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2355_);
return v___x_2356_;
}
}
LEAN_EXPORT uint8_t l_Lean_TagAttribute_hasTag(lean_object* v_attr_2357_, lean_object* v_env_2358_, lean_object* v_decl_2359_){
_start:
{
lean_object* v___x_2360_; lean_object* v___x_2361_; 
v___x_2360_ = lean_box(1);
v___x_2361_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2358_, v_decl_2359_);
if (!lean_is_scalar(v___x_2361_))
{
lean_object* v_val_2370_; lean_object* v_ext_2371_; uint8_t v___x_2372_; lean_object* v___x_2373_; uint8_t v___x_2374_; 
v_val_2370_ = lean_ctor_get(v___x_2361_, 0);
lean_inc(v_val_2370_);
lean_dec_ref_known(v___x_2361_, 1);
v_ext_2371_ = lean_ctor_get(v_attr_2357_, 1);
v___x_2372_ = 0;
v___x_2373_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2360_, v_ext_2371_, v_env_2358_, v_val_2370_, v___x_2372_);
lean_dec(v_val_2370_);
v___x_2374_ = l_Lean_containsSortedName(v___x_2373_, v_decl_2359_);
lean_dec(v_decl_2359_);
lean_dec_ref(v___x_2373_);
return v___x_2374_;
}
else
{
lean_object* v_ext_2362_; lean_object* v_toEnvExtension_2363_; lean_object* v_asyncMode_2364_; uint8_t v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v_state_2368_; uint8_t v___x_2369_; 
v_ext_2362_ = lean_ctor_get(v_attr_2357_, 1);
v_toEnvExtension_2363_ = lean_ctor_get(v_ext_2362_, 0);
v_asyncMode_2364_ = lean_ctor_get(v_toEnvExtension_2363_, 2);
v___x_2365_ = 0;
v___x_2366_ = lean_obj_once(&l_Lean_TagAttribute_hasTag___closed__0, &l_Lean_TagAttribute_hasTag___closed__0_once, _init_l_Lean_TagAttribute_hasTag___closed__0);
lean_inc(v_decl_2359_);
v___x_2367_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2366_, v_toEnvExtension_2363_, v_env_2358_, v_asyncMode_2364_, v_decl_2359_, v___x_2365_);
v_state_2368_ = lean_ctor_get(v___x_2367_, 1);
lean_inc(v_state_2368_);
lean_dec(v___x_2367_);
v___x_2369_ = l_Lean_NameSet_contains(v_state_2368_, v_decl_2359_);
lean_dec(v_decl_2359_);
lean_dec(v_state_2368_);
return v___x_2369_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_hasTag___boxed(lean_object* v_attr_2375_, lean_object* v_env_2376_, lean_object* v_decl_2377_){
_start:
{
uint8_t v_res_2378_; lean_object* v_r_2379_; 
v_res_2378_ = l_Lean_TagAttribute_hasTag(v_attr_2375_, v_env_2376_, v_decl_2377_);
lean_dec_ref(v_env_2376_);
lean_dec_ref(v_attr_2375_);
v_r_2379_ = lean_box(v_res_2378_);
return v_r_2379_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(lean_object* v_x_2380_, lean_object* v___y_2381_){
_start:
{
lean_object* v___x_2383_; lean_object* v___x_2384_; 
v___x_2383_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_2384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2384_, 0, v___x_2383_);
return v___x_2384_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0___boxed(lean_object* v_x_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_){
_start:
{
lean_object* v_res_2388_; 
v_res_2388_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(v_x_2385_, v___y_2386_);
lean_dec_ref(v___y_2386_);
lean_dec_ref(v_x_2385_);
return v_res_2388_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(lean_object* v_s_2389_, lean_object* v_x_2390_){
_start:
{
lean_inc_ref(v_s_2389_);
return v_s_2389_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1___boxed(lean_object* v_s_2391_, lean_object* v_x_2392_){
_start:
{
lean_object* v_res_2393_; 
v_res_2393_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(v_s_2391_, v_x_2392_);
lean_dec_ref(v_x_2392_);
lean_dec_ref(v_s_2391_);
return v_res_2393_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(lean_object* v_x_2398_, lean_object* v_x_2399_){
_start:
{
lean_object* v___x_2400_; 
v___x_2400_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1));
return v___x_2400_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___boxed(lean_object* v_x_2401_, lean_object* v_x_2402_){
_start:
{
lean_object* v_res_2403_; 
v_res_2403_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(v_x_2401_, v_x_2402_);
lean_dec_ref(v_x_2402_);
lean_dec_ref(v_x_2401_);
return v_res_2403_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(lean_object* v_x_2404_){
_start:
{
lean_object* v___x_2405_; 
v___x_2405_ = lean_box(0);
return v___x_2405_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3___boxed(lean_object* v_x_2406_){
_start:
{
lean_object* v_res_2407_; 
v_res_2407_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(v_x_2406_);
lean_dec_ref(v_x_2406_);
return v_res_2407_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4(void){
_start:
{
lean_object* v___f_2412_; lean_object* v___f_2413_; lean_object* v___f_2414_; lean_object* v___f_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
v___f_2412_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__3));
v___f_2413_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__2));
v___f_2414_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__1));
v___f_2415_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__0));
v___x_2416_ = lean_box(0);
v___x_2417_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_2418_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2418_, 0, v___x_2417_);
lean_ctor_set(v___x_2418_, 1, v___x_2416_);
lean_ctor_set(v___x_2418_, 2, v___f_2415_);
lean_ctor_set(v___x_2418_, 3, v___f_2414_);
lean_ctor_set(v___x_2418_, 4, v___f_2413_);
lean_ctor_set(v___x_2418_, 5, v___f_2412_);
return v___x_2418_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5(void){
_start:
{
uint8_t v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; 
v___x_2419_ = 0;
v___x_2420_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4, &l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4_once, _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4);
v___x_2421_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default));
v___x_2422_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2422_, 0, v___x_2421_);
lean_ctor_set(v___x_2422_, 1, v___x_2420_);
lean_ctor_set_uint8(v___x_2422_, sizeof(void*)*2, v___x_2419_);
return v___x_2422_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg(){
_start:
{
lean_object* v___x_2424_; 
v___x_2424_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5, &l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5_once, _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5);
return v___x_2424_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___boxed(lean_object* v___dummy_2425_){
_start:
{
lean_object* v_res_2426_; 
v_res_2426_ = l_Lean_instInhabitedParametricAttribute_default___redArg();
return v_res_2426_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___closed__0(void){
_start:
{
lean_object* v___x_2427_; 
v___x_2427_ = l_Lean_instInhabitedParametricAttribute_default___redArg();
return v___x_2427_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default(lean_object* v_00_u03b1_2428_){
_start:
{
lean_object* v___x_2429_; 
v___x_2429_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2429_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg(){
_start:
{
lean_object* v___x_2431_; 
v___x_2431_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2431_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg___boxed(lean_object* v___dummy_2432_){
_start:
{
lean_object* v_res_2433_; 
v_res_2433_ = l_Lean_instInhabitedParametricAttribute___redArg();
return v_res_2433_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute(lean_object* v_a_2434_){
_start:
{
lean_object* v___x_2435_; 
v___x_2435_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2435_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__0(lean_object* v_x_2436_, lean_object* v_p_2437_){
_start:
{
lean_object* v_fst_2438_; lean_object* v_snd_2439_; lean_object* v___x_2441_; uint8_t v_isShared_2442_; uint8_t v_isSharedCheck_2456_; 
v_fst_2438_ = lean_ctor_get(v_x_2436_, 0);
v_snd_2439_ = lean_ctor_get(v_x_2436_, 1);
v_isSharedCheck_2456_ = !lean_is_exclusive(v_x_2436_);
if (v_isSharedCheck_2456_ == 0)
{
v___x_2441_ = v_x_2436_;
v_isShared_2442_ = v_isSharedCheck_2456_;
goto v_resetjp_2440_;
}
else
{
lean_inc(v_snd_2439_);
lean_inc(v_fst_2438_);
lean_dec(v_x_2436_);
v___x_2441_ = lean_box(0);
v_isShared_2442_ = v_isSharedCheck_2456_;
goto v_resetjp_2440_;
}
v_resetjp_2440_:
{
lean_object* v_fst_2443_; lean_object* v_snd_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2455_; 
v_fst_2443_ = lean_ctor_get(v_p_2437_, 0);
v_snd_2444_ = lean_ctor_get(v_p_2437_, 1);
v_isSharedCheck_2455_ = !lean_is_exclusive(v_p_2437_);
if (v_isSharedCheck_2455_ == 0)
{
v___x_2446_ = v_p_2437_;
v_isShared_2447_ = v_isSharedCheck_2455_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_snd_2444_);
lean_inc(v_fst_2443_);
lean_dec(v_p_2437_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2455_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
lean_object* v___x_2449_; 
lean_inc(v_fst_2443_);
if (v_isShared_2442_ == 0)
{
lean_ctor_set_tag(v___x_2441_, 1);
lean_ctor_set(v___x_2441_, 1, v_fst_2438_);
lean_ctor_set(v___x_2441_, 0, v_fst_2443_);
v___x_2449_ = v___x_2441_;
goto v_reusejp_2448_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v_fst_2443_);
lean_ctor_set(v_reuseFailAlloc_2454_, 1, v_fst_2438_);
v___x_2449_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2448_;
}
v_reusejp_2448_:
{
lean_object* v___x_2450_; lean_object* v___x_2452_; 
v___x_2450_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_2443_, v_snd_2444_, v_snd_2439_);
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 1, v___x_2450_);
lean_ctor_set(v___x_2446_, 0, v___x_2449_);
v___x_2452_ = v___x_2446_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v___x_2449_);
lean_ctor_set(v_reuseFailAlloc_2453_, 1, v___x_2450_);
v___x_2452_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2451_;
}
v_reusejp_2451_:
{
return v___x_2452_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_registerParametricAttributeExt___redArg___lam__1(lean_object* v_a_2457_, lean_object* v_b_2458_){
_start:
{
lean_object* v_fst_2459_; lean_object* v_fst_2460_; uint8_t v___x_2461_; 
v_fst_2459_ = lean_ctor_get(v_a_2457_, 0);
v_fst_2460_ = lean_ctor_get(v_b_2458_, 0);
v___x_2461_ = l_Lean_Name_quickLt(v_fst_2459_, v_fst_2460_);
return v___x_2461_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed(lean_object* v_a_2462_, lean_object* v_b_2463_){
_start:
{
uint8_t v_res_2464_; lean_object* v_r_2465_; 
v_res_2464_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v_a_2462_, v_b_2463_);
lean_dec_ref(v_b_2463_);
lean_dec_ref(v_a_2462_);
v_r_2465_ = lean_box(v_res_2464_);
return v_r_2465_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(lean_object* v_init_2466_, lean_object* v_x_2467_){
_start:
{
if (!lean_is_scalar(v_x_2467_))
{
lean_object* v_k_2468_; lean_object* v_v_2469_; lean_object* v_l_2470_; lean_object* v_r_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; 
v_k_2468_ = lean_ctor_get(v_x_2467_, 1);
v_v_2469_ = lean_ctor_get(v_x_2467_, 2);
v_l_2470_ = lean_ctor_get(v_x_2467_, 3);
v_r_2471_ = lean_ctor_get(v_x_2467_, 4);
v___x_2472_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2466_, v_l_2470_);
lean_inc(v_v_2469_);
lean_inc(v_k_2468_);
v___x_2473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2473_, 0, v_k_2468_);
lean_ctor_set(v___x_2473_, 1, v_v_2469_);
v___x_2474_ = lean_array_push(v___x_2472_, v___x_2473_);
v_init_2466_ = v___x_2474_;
v_x_2467_ = v_r_2471_;
goto _start;
}
else
{
return v_init_2466_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg___boxed(lean_object* v_init_2476_, lean_object* v_x_2477_){
_start:
{
lean_object* v_res_2478_; 
v_res_2478_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2476_, v_x_2477_);
lean_dec(v_x_2477_);
return v_res_2478_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg(lean_object* v_snd_2479_, lean_object* v_as_2480_, size_t v_i_2481_, size_t v_stop_2482_, lean_object* v_b_2483_){
_start:
{
lean_object* v___y_2485_; uint8_t v___x_2489_; 
v___x_2489_ = lean_usize_dec_eq(v_i_2481_, v_stop_2482_);
if (v___x_2489_ == 0)
{
lean_object* v___x_2490_; lean_object* v___x_2491_; 
v___x_2490_ = lean_array_uget_borrowed(v_as_2480_, v_i_2481_);
v___x_2491_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_2479_, v___x_2490_);
if (!lean_is_scalar(v___x_2491_))
{
lean_object* v_val_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; 
v_val_2492_ = lean_ctor_get(v___x_2491_, 0);
lean_inc(v_val_2492_);
lean_dec_ref_known(v___x_2491_, 1);
lean_inc(v___x_2490_);
v___x_2493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2493_, 0, v___x_2490_);
lean_ctor_set(v___x_2493_, 1, v_val_2492_);
v___x_2494_ = lean_array_push(v_b_2483_, v___x_2493_);
v___y_2485_ = v___x_2494_;
goto v___jp_2484_;
}
else
{
v___y_2485_ = v_b_2483_;
goto v___jp_2484_;
}
}
else
{
return v_b_2483_;
}
v___jp_2484_:
{
size_t v___x_2486_; size_t v___x_2487_; 
v___x_2486_ = ((size_t)1ULL);
v___x_2487_ = lean_usize_add(v_i_2481_, v___x_2486_);
v_i_2481_ = v___x_2487_;
v_b_2483_ = v___y_2485_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg___boxed(lean_object* v_snd_2495_, lean_object* v_as_2496_, lean_object* v_i_2497_, lean_object* v_stop_2498_, lean_object* v_b_2499_){
_start:
{
size_t v_i_boxed_2500_; size_t v_stop_boxed_2501_; lean_object* v_res_2502_; 
v_i_boxed_2500_ = lean_unbox_usize(v_i_2497_);
lean_dec(v_i_2497_);
v_stop_boxed_2501_ = lean_unbox_usize(v_stop_2498_);
lean_dec(v_stop_2498_);
v_res_2502_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg(v_snd_2495_, v_as_2496_, v_i_boxed_2500_, v_stop_boxed_2501_, v_b_2499_);
lean_dec_ref(v_as_2496_);
lean_dec(v_snd_2495_);
return v_res_2502_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(lean_object* v_snd_2503_, lean_object* v_as_2504_, lean_object* v_start_2505_, lean_object* v_stop_2506_){
_start:
{
lean_object* v___x_2507_; uint8_t v___x_2508_; 
v___x_2507_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_2508_ = lean_nat_dec_lt(v_start_2505_, v_stop_2506_);
if (v___x_2508_ == 0)
{
return v___x_2507_;
}
else
{
lean_object* v___x_2509_; uint8_t v___x_2510_; 
v___x_2509_ = lean_array_get_size(v_as_2504_);
v___x_2510_ = lean_nat_dec_le(v_stop_2506_, v___x_2509_);
if (v___x_2510_ == 0)
{
uint8_t v___x_2511_; 
v___x_2511_ = lean_nat_dec_lt(v_start_2505_, v___x_2509_);
if (v___x_2511_ == 0)
{
return v___x_2507_;
}
else
{
size_t v___x_2512_; size_t v___x_2513_; lean_object* v___x_2514_; 
v___x_2512_ = lean_usize_of_nat(v_start_2505_);
v___x_2513_ = lean_usize_of_nat(v___x_2509_);
v___x_2514_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg(v_snd_2503_, v_as_2504_, v___x_2512_, v___x_2513_, v___x_2507_);
return v___x_2514_;
}
}
else
{
size_t v___x_2515_; size_t v___x_2516_; lean_object* v___x_2517_; 
v___x_2515_ = lean_usize_of_nat(v_start_2505_);
v___x_2516_ = lean_usize_of_nat(v_stop_2506_);
v___x_2517_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg(v_snd_2503_, v_as_2504_, v___x_2515_, v___x_2516_, v___x_2507_);
return v___x_2517_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg___boxed(lean_object* v_snd_2518_, lean_object* v_as_2519_, lean_object* v_start_2520_, lean_object* v_stop_2521_){
_start:
{
lean_object* v_res_2522_; 
v_res_2522_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2518_, v_as_2519_, v_start_2520_, v_stop_2521_);
lean_dec(v_stop_2521_);
lean_dec(v_start_2520_);
lean_dec_ref(v_as_2519_);
lean_dec(v_snd_2518_);
return v_res_2522_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(lean_object* v_as_2523_, size_t v_lo_2524_, size_t v_hi_2525_, size_t v_i_2526_, size_t v_k_2527_){
_start:
{
uint8_t v___x_2528_; 
v___x_2528_ = lean_usize_dec_lt(v_k_2527_, v_hi_2525_);
if (v___x_2528_ == 0)
{
uint8_t v___x_2529_; 
v___x_2529_ = lean_usize_dec_eq(v_lo_2524_, v_hi_2525_);
if (v___x_2529_ == 0)
{
lean_object* v_as_2530_; uint8_t v___x_2531_; 
v_as_2530_ = lean_array_uswap(v_as_2523_, v_i_2526_, v_hi_2525_);
v___x_2531_ = lean_usize_dec_le(v_hi_2525_, v_i_2526_);
if (v___x_2531_ == 0)
{
lean_object* v___x_2532_; size_t v___x_2533_; size_t v___x_2534_; 
v___x_2532_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_as_2530_, v_lo_2524_, v_i_2526_, v_lo_2524_, v_lo_2524_);
v___x_2533_ = ((size_t)1ULL);
v___x_2534_ = lean_usize_add(v_i_2526_, v___x_2533_);
v_as_2523_ = v___x_2532_;
v_lo_2524_ = v___x_2534_;
v_i_2526_ = v___x_2534_;
v_k_2527_ = v___x_2534_;
goto _start;
}
else
{
return v_as_2530_;
}
}
else
{
return v_as_2523_;
}
}
else
{
lean_object* v___y_2537_; uint8_t v___x_2549_; 
v___x_2549_ = lean_usize_dec_eq(v_k_2527_, v_lo_2524_);
if (v___x_2549_ == 0)
{
v___y_2537_ = v_as_2523_;
goto v___jp_2536_;
}
else
{
size_t v___x_2550_; size_t v___x_2551_; size_t v___x_2552_; size_t v_mid_2553_; lean_object* v___y_2555_; lean_object* v___y_2561_; lean_object* v___x_2566_; lean_object* v___x_2567_; uint8_t v___x_2568_; 
v___x_2550_ = lean_usize_sub(v_hi_2525_, v_lo_2524_);
v___x_2551_ = ((size_t)1ULL);
v___x_2552_ = lean_usize_shift_right(v___x_2550_, v___x_2551_);
v_mid_2553_ = lean_usize_add(v_lo_2524_, v___x_2552_);
v___x_2566_ = lean_array_uget_borrowed(v_as_2523_, v_mid_2553_);
v___x_2567_ = lean_array_uget_borrowed(v_as_2523_, v_lo_2524_);
v___x_2568_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v___x_2566_, v___x_2567_);
if (v___x_2568_ == 0)
{
v___y_2561_ = v_as_2523_;
goto v___jp_2560_;
}
else
{
lean_object* v___x_2569_; 
v___x_2569_ = lean_array_uswap(v_as_2523_, v_lo_2524_, v_mid_2553_);
v___y_2561_ = v___x_2569_;
goto v___jp_2560_;
}
v___jp_2554_:
{
lean_object* v___x_2556_; lean_object* v___x_2557_; uint8_t v___x_2558_; 
v___x_2556_ = lean_array_uget_borrowed(v___y_2555_, v_mid_2553_);
v___x_2557_ = lean_array_uget_borrowed(v___y_2555_, v_hi_2525_);
v___x_2558_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v___x_2556_, v___x_2557_);
if (v___x_2558_ == 0)
{
v___y_2537_ = v___y_2555_;
goto v___jp_2536_;
}
else
{
lean_object* v___x_2559_; 
v___x_2559_ = lean_array_uswap(v___y_2555_, v_mid_2553_, v_hi_2525_);
v___y_2537_ = v___x_2559_;
goto v___jp_2536_;
}
}
v___jp_2560_:
{
lean_object* v___x_2562_; lean_object* v___x_2563_; uint8_t v___x_2564_; 
v___x_2562_ = lean_array_uget_borrowed(v___y_2561_, v_hi_2525_);
v___x_2563_ = lean_array_uget_borrowed(v___y_2561_, v_lo_2524_);
v___x_2564_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v___x_2562_, v___x_2563_);
if (v___x_2564_ == 0)
{
v___y_2555_ = v___y_2561_;
goto v___jp_2554_;
}
else
{
lean_object* v___x_2565_; 
v___x_2565_ = lean_array_uswap(v___y_2561_, v_lo_2524_, v_hi_2525_);
v___y_2555_ = v___x_2565_;
goto v___jp_2554_;
}
}
}
v___jp_2536_:
{
lean_object* v___x_2538_; lean_object* v___x_2539_; uint8_t v___x_2540_; 
v___x_2538_ = lean_array_uget_borrowed(v___y_2537_, v_k_2527_);
v___x_2539_ = lean_array_uget_borrowed(v___y_2537_, v_hi_2525_);
v___x_2540_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v___x_2538_, v___x_2539_);
if (v___x_2540_ == 0)
{
size_t v___x_2541_; size_t v___x_2542_; 
v___x_2541_ = ((size_t)1ULL);
v___x_2542_ = lean_usize_add(v_k_2527_, v___x_2541_);
v_as_2523_ = v___y_2537_;
v_k_2527_ = v___x_2542_;
goto _start;
}
else
{
lean_object* v___x_2544_; size_t v___x_2545_; size_t v___x_2546_; size_t v___x_2547_; 
v___x_2544_ = lean_array_uswap(v___y_2537_, v_i_2526_, v_k_2527_);
v___x_2545_ = ((size_t)1ULL);
v___x_2546_ = lean_usize_add(v_i_2526_, v___x_2545_);
v___x_2547_ = lean_usize_add(v_k_2527_, v___x_2545_);
v_as_2523_ = v___x_2544_;
v_i_2526_ = v___x_2546_;
v_k_2527_ = v___x_2547_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___boxed(lean_object* v_as_2570_, lean_object* v_lo_2571_, lean_object* v_hi_2572_, lean_object* v_i_2573_, lean_object* v_k_2574_){
_start:
{
size_t v_lo_boxed_2575_; size_t v_hi_boxed_2576_; size_t v_i_boxed_2577_; size_t v_k_boxed_2578_; lean_object* v_res_2579_; 
v_lo_boxed_2575_ = lean_unbox_usize(v_lo_2571_);
lean_dec(v_lo_2571_);
v_hi_boxed_2576_ = lean_unbox_usize(v_hi_2572_);
lean_dec(v_hi_2572_);
v_i_boxed_2577_ = lean_unbox_usize(v_i_2573_);
lean_dec(v_i_2573_);
v_k_boxed_2578_ = lean_unbox_usize(v_k_2574_);
lean_dec(v_k_2574_);
v_res_2579_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_as_2570_, v_lo_boxed_2575_, v_hi_boxed_2576_, v_i_boxed_2577_, v_k_boxed_2578_);
return v_res_2579_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(lean_object* v_filterExport_2580_, lean_object* v_env_2581_, lean_object* v_as_2582_, size_t v_i_2583_, size_t v_stop_2584_, lean_object* v_b_2585_){
_start:
{
lean_object* v___y_2587_; uint8_t v___x_2591_; 
v___x_2591_ = lean_usize_dec_eq(v_i_2583_, v_stop_2584_);
if (v___x_2591_ == 0)
{
lean_object* v___x_2592_; lean_object* v_fst_2593_; lean_object* v_snd_2594_; lean_object* v___x_2595_; uint8_t v___x_2596_; 
v___x_2592_ = lean_array_uget_borrowed(v_as_2582_, v_i_2583_);
v_fst_2593_ = lean_ctor_get(v___x_2592_, 0);
v_snd_2594_ = lean_ctor_get(v___x_2592_, 1);
lean_inc_ref(v_filterExport_2580_);
lean_inc(v_snd_2594_);
lean_inc(v_fst_2593_);
lean_inc_ref(v_env_2581_);
v___x_2595_ = lean_apply_3(v_filterExport_2580_, v_env_2581_, v_fst_2593_, v_snd_2594_);
v___x_2596_ = lean_unbox(v___x_2595_);
if (v___x_2596_ == 0)
{
v___y_2587_ = v_b_2585_;
goto v___jp_2586_;
}
else
{
lean_object* v___x_2597_; 
lean_inc(v___x_2592_);
v___x_2597_ = lean_array_push(v_b_2585_, v___x_2592_);
v___y_2587_ = v___x_2597_;
goto v___jp_2586_;
}
}
else
{
lean_dec_ref(v_env_2581_);
lean_dec_ref(v_filterExport_2580_);
return v_b_2585_;
}
v___jp_2586_:
{
size_t v___x_2588_; size_t v___x_2589_; 
v___x_2588_ = ((size_t)1ULL);
v___x_2589_ = lean_usize_add(v_i_2583_, v___x_2588_);
v_i_2583_ = v___x_2589_;
v_b_2585_ = v___y_2587_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg___boxed(lean_object* v_filterExport_2598_, lean_object* v_env_2599_, lean_object* v_as_2600_, lean_object* v_i_2601_, lean_object* v_stop_2602_, lean_object* v_b_2603_){
_start:
{
size_t v_i_boxed_2604_; size_t v_stop_boxed_2605_; lean_object* v_res_2606_; 
v_i_boxed_2604_ = lean_unbox_usize(v_i_2601_);
lean_dec(v_i_2601_);
v_stop_boxed_2605_ = lean_unbox_usize(v_stop_2602_);
lean_dec(v_stop_2602_);
v_res_2606_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2598_, v_env_2599_, v_as_2600_, v_i_boxed_2604_, v_stop_boxed_2605_, v_b_2603_);
lean_dec_ref(v_as_2600_);
return v_res_2606_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2(lean_object* v_filterExport_2607_, uint8_t v_preserveOrder_2608_, lean_object* v___f_2609_, lean_object* v_env_2610_, lean_object* v_x_2611_){
_start:
{
lean_object* v___y_2613_; 
if (v_preserveOrder_2608_ == 0)
{
lean_object* v_snd_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v_r_2626_; lean_object* v___x_2627_; lean_object* v___y_2629_; lean_object* v___y_2630_; uint8_t v___x_2638_; 
v_snd_2623_ = lean_ctor_get(v_x_2611_, 1);
lean_inc(v_snd_2623_);
lean_dec_ref(v_x_2611_);
v___x_2624_ = lean_unsigned_to_nat(0u);
v___x_2625_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v_r_2626_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v___x_2625_, v_snd_2623_);
lean_dec(v_snd_2623_);
v___x_2627_ = lean_array_get_size(v_r_2626_);
v___x_2638_ = lean_nat_dec_eq(v___x_2627_, v___x_2624_);
if (v___x_2638_ == 0)
{
lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___y_2642_; uint8_t v___x_2644_; 
v___x_2639_ = lean_unsigned_to_nat(1u);
v___x_2640_ = lean_nat_sub(v___x_2627_, v___x_2639_);
v___x_2644_ = lean_nat_dec_le(v___x_2624_, v___x_2640_);
if (v___x_2644_ == 0)
{
lean_inc(v___x_2640_);
v___y_2642_ = v___x_2640_;
goto v___jp_2641_;
}
else
{
v___y_2642_ = v___x_2624_;
goto v___jp_2641_;
}
v___jp_2641_:
{
uint8_t v___x_2643_; 
v___x_2643_ = lean_nat_dec_le(v___y_2642_, v___x_2640_);
if (v___x_2643_ == 0)
{
lean_dec(v___x_2640_);
lean_inc(v___y_2642_);
v___y_2629_ = v___y_2642_;
v___y_2630_ = v___y_2642_;
goto v___jp_2628_;
}
else
{
v___y_2629_ = v___y_2642_;
v___y_2630_ = v___x_2640_;
goto v___jp_2628_;
}
}
}
else
{
lean_dec_ref(v___f_2609_);
v___y_2613_ = v_r_2626_;
goto v___jp_2612_;
}
v___jp_2628_:
{
size_t v___x_2631_; lean_object* v___x_2632_; uint8_t v___x_2633_; 
v___x_2631_ = lean_usize_of_nat(v___x_2627_);
v___x_2632_ = lean_usize_to_nat(v___x_2631_);
v___x_2633_ = lean_nat_dec_eq(v___x_2632_, v___x_2627_);
lean_dec(v___x_2632_);
if (v___x_2633_ == 0)
{
lean_object* v___x_2634_; 
v___x_2634_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2609_, v___x_2627_, v_r_2626_, v___y_2629_, v___y_2630_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2630_);
v___y_2613_ = v___x_2634_;
goto v___jp_2612_;
}
else
{
size_t v_lo_2635_; size_t v_hi_2636_; lean_object* v___x_2637_; 
lean_dec_ref(v___f_2609_);
v_lo_2635_ = lean_usize_of_nat(v___y_2629_);
lean_dec(v___y_2629_);
v_hi_2636_ = lean_usize_of_nat(v___y_2630_);
lean_dec(v___y_2630_);
v___x_2637_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_r_2626_, v_lo_2635_, v_hi_2636_, v_lo_2635_, v_lo_2635_);
v___y_2613_ = v___x_2637_;
goto v___jp_2612_;
}
}
}
else
{
lean_object* v_fst_2645_; lean_object* v_snd_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; 
lean_dec_ref(v___f_2609_);
v_fst_2645_ = lean_ctor_get(v_x_2611_, 0);
lean_inc(v_fst_2645_);
v_snd_2646_ = lean_ctor_get(v_x_2611_, 1);
lean_inc(v_snd_2646_);
lean_dec_ref(v_x_2611_);
v___x_2647_ = lean_array_mk(v_fst_2645_);
v___x_2648_ = l_Array_reverse___redArg(v___x_2647_);
v___x_2649_ = lean_unsigned_to_nat(0u);
v___x_2650_ = lean_array_get_size(v___x_2648_);
v___x_2651_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2646_, v___x_2648_, v___x_2649_, v___x_2650_);
lean_dec_ref(v___x_2648_);
lean_dec(v_snd_2646_);
v___y_2613_ = v___x_2651_;
goto v___jp_2612_;
}
v___jp_2612_:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; uint8_t v___x_2617_; 
v___x_2614_ = lean_unsigned_to_nat(0u);
v___x_2615_ = lean_array_get_size(v___y_2613_);
v___x_2616_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_2617_ = lean_nat_dec_lt(v___x_2614_, v___x_2615_);
if (v___x_2617_ == 0)
{
lean_object* v___x_2618_; 
lean_dec_ref(v_env_2610_);
lean_dec_ref(v_filterExport_2607_);
v___x_2618_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2618_, 0, v___x_2616_);
lean_ctor_set(v___x_2618_, 1, v___x_2616_);
lean_ctor_set(v___x_2618_, 2, v___y_2613_);
return v___x_2618_;
}
else
{
size_t v___x_2619_; size_t v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; 
v___x_2619_ = ((size_t)0ULL);
v___x_2620_ = lean_usize_of_nat(v___x_2615_);
v___x_2621_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2607_, v_env_2610_, v___y_2613_, v___x_2619_, v___x_2620_, v___x_2616_);
lean_inc_ref(v___x_2621_);
v___x_2622_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2622_, 0, v___x_2621_);
lean_ctor_set(v___x_2622_, 1, v___x_2621_);
lean_ctor_set(v___x_2622_, 2, v___y_2613_);
return v___x_2622_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2___boxed(lean_object* v_filterExport_2652_, lean_object* v_preserveOrder_2653_, lean_object* v___f_2654_, lean_object* v_env_2655_, lean_object* v_x_2656_){
_start:
{
uint8_t v_preserveOrder_boxed_2657_; lean_object* v_res_2658_; 
v_preserveOrder_boxed_2657_ = lean_unbox(v_preserveOrder_2653_);
v_res_2658_ = l_Lean_registerParametricAttributeExt___redArg___lam__2(v_filterExport_2652_, v_preserveOrder_boxed_2657_, v___f_2654_, v_env_2655_, v_x_2656_);
return v_res_2658_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3(lean_object* v_x_2668_){
_start:
{
lean_object* v_snd_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2683_; 
v_snd_2669_ = lean_ctor_get(v_x_2668_, 1);
v_isSharedCheck_2683_ = !lean_is_exclusive(v_x_2668_);
if (v_isSharedCheck_2683_ == 0)
{
lean_object* v_unused_2684_; 
v_unused_2684_ = lean_ctor_get(v_x_2668_, 0);
lean_dec(v_unused_2684_);
v___x_2671_ = v_x_2668_;
v_isShared_2672_ = v_isSharedCheck_2683_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_snd_2669_);
lean_dec(v_x_2668_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2683_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
lean_object* v___x_2673_; lean_object* v___y_2675_; 
v___x_2673_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___lam__3___closed__3));
if (!lean_is_scalar(v_snd_2669_))
{
lean_object* v_size_2681_; 
v_size_2681_ = lean_ctor_get(v_snd_2669_, 0);
lean_inc(v_size_2681_);
lean_dec_ref_known(v_snd_2669_, 5);
v___y_2675_ = v_size_2681_;
goto v___jp_2674_;
}
else
{
lean_object* v___x_2682_; 
v___x_2682_ = lean_unsigned_to_nat(0u);
v___y_2675_ = v___x_2682_;
goto v___jp_2674_;
}
v___jp_2674_:
{
lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2679_; 
v___x_2676_ = l_Nat_reprFast(v___y_2675_);
lean_dec(v___y_2675_);
v___x_2677_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2677_, 0, v___x_2676_);
if (v_isShared_2672_ == 0)
{
lean_ctor_set_tag(v___x_2671_, 5);
lean_ctor_set(v___x_2671_, 1, v___x_2677_);
lean_ctor_set(v___x_2671_, 0, v___x_2673_);
v___x_2679_ = v___x_2671_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2680_; 
v_reuseFailAlloc_2680_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2680_, 0, v___x_2673_);
lean_ctor_set(v_reuseFailAlloc_2680_, 1, v___x_2677_);
v___x_2679_ = v_reuseFailAlloc_2680_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
return v___x_2679_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4(lean_object* v_x_2685_){
_start:
{
lean_object* v___x_2686_; 
v___x_2686_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
return v___x_2686_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4___boxed(lean_object* v_x_2687_){
_start:
{
lean_object* v_res_2688_; 
v_res_2688_ = l_Lean_registerParametricAttributeExt___redArg___lam__4(v_x_2687_);
lean_dec_ref(v_x_2687_);
return v_res_2688_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5(lean_object* v___x_2689_){
_start:
{
lean_object* v___x_2691_; 
v___x_2691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2691_, 0, v___x_2689_);
return v___x_2691_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5___boxed(lean_object* v___x_2692_, lean_object* v___y_2693_){
_start:
{
lean_object* v_res_2694_; 
v_res_2694_ = l_Lean_registerParametricAttributeExt___redArg___lam__5(v___x_2692_);
return v_res_2694_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__6(lean_object* v___x_2695_, lean_object* v_x_2696_, lean_object* v___y_2697_){
_start:
{
lean_object* v___x_2699_; 
v___x_2699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2699_, 0, v___x_2695_);
return v___x_2699_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__6___boxed(lean_object* v___x_2700_, lean_object* v_x_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
lean_object* v_res_2704_; 
v_res_2704_ = l_Lean_registerParametricAttributeExt___redArg___lam__6(v___x_2700_, v_x_2701_, v___y_2702_);
lean_dec_ref(v___y_2702_);
lean_dec_ref(v_x_2701_);
return v_res_2704_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg(lean_object* v_ref_2716_, uint8_t v_preserveOrder_2717_, lean_object* v_filterExport_2718_, uint8_t v_logWrites_2719_){
_start:
{
lean_object* v___f_2721_; lean_object* v___f_2722_; lean_object* v___x_2723_; lean_object* v___f_2724_; lean_object* v___f_2725_; lean_object* v___f_2726_; lean_object* v___f_2727_; lean_object* v___f_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; uint8_t v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; 
v___f_2721_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__0));
v___f_2722_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__1));
v___x_2723_ = lean_box(v_preserveOrder_2717_);
v___f_2724_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeExt___redArg___lam__2___boxed), 5, 3);
lean_closure_set(v___f_2724_, 0, v_filterExport_2718_);
lean_closure_set(v___f_2724_, 1, v___x_2723_);
lean_closure_set(v___f_2724_, 2, v___f_2722_);
v___f_2725_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__2));
v___f_2726_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__3));
v___f_2727_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__5));
v___f_2728_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__6));
v___x_2729_ = lean_box(2);
v___x_2730_ = lean_box(0);
v___x_2731_ = 0;
v___x_2732_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_2732_, 0, v_ref_2716_);
lean_ctor_set(v___x_2732_, 1, v___f_2727_);
lean_ctor_set(v___x_2732_, 2, v___f_2728_);
lean_ctor_set(v___x_2732_, 3, v___f_2721_);
lean_ctor_set(v___x_2732_, 4, v___f_2724_);
lean_ctor_set(v___x_2732_, 5, v___f_2725_);
lean_ctor_set(v___x_2732_, 6, v___x_2729_);
lean_ctor_set(v___x_2732_, 7, v___x_2730_);
lean_ctor_set_uint8(v___x_2732_, sizeof(void*)*8, v___x_2731_);
lean_ctor_set_uint8(v___x_2732_, sizeof(void*)*8 + 1, v_logWrites_2719_);
v___x_2733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2733_, 0, v___x_2732_);
lean_ctor_set(v___x_2733_, 1, v___f_2726_);
v___x_2734_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2733_);
return v___x_2734_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___boxed(lean_object* v_ref_2735_, lean_object* v_preserveOrder_2736_, lean_object* v_filterExport_2737_, lean_object* v_logWrites_2738_, lean_object* v_a_2739_){
_start:
{
uint8_t v_preserveOrder_boxed_2740_; uint8_t v_logWrites_boxed_2741_; lean_object* v_res_2742_; 
v_preserveOrder_boxed_2740_ = lean_unbox(v_preserveOrder_2736_);
v_logWrites_boxed_2741_ = lean_unbox(v_logWrites_2738_);
v_res_2742_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_2735_, v_preserveOrder_boxed_2740_, v_filterExport_2737_, v_logWrites_boxed_2741_);
return v_res_2742_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt(lean_object* v_00_u03b1_2743_, lean_object* v_ref_2744_, uint8_t v_preserveOrder_2745_, lean_object* v_filterExport_2746_, uint8_t v_logWrites_2747_){
_start:
{
lean_object* v___x_2749_; 
v___x_2749_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_2744_, v_preserveOrder_2745_, v_filterExport_2746_, v_logWrites_2747_);
return v___x_2749_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___boxed(lean_object* v_00_u03b1_2750_, lean_object* v_ref_2751_, lean_object* v_preserveOrder_2752_, lean_object* v_filterExport_2753_, lean_object* v_logWrites_2754_, lean_object* v_a_2755_){
_start:
{
uint8_t v_preserveOrder_boxed_2756_; uint8_t v_logWrites_boxed_2757_; lean_object* v_res_2758_; 
v_preserveOrder_boxed_2756_ = lean_unbox(v_preserveOrder_2752_);
v_logWrites_boxed_2757_ = lean_unbox(v_logWrites_2754_);
v_res_2758_ = l_Lean_registerParametricAttributeExt(v_00_u03b1_2750_, v_ref_2751_, v_preserveOrder_boxed_2756_, v_filterExport_2753_, v_logWrites_boxed_2757_);
return v_res_2758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0(lean_object* v_00_u03b1_2759_, lean_object* v_filterExport_2760_, lean_object* v_env_2761_, lean_object* v_as_2762_, size_t v_i_2763_, size_t v_stop_2764_, lean_object* v_b_2765_){
_start:
{
lean_object* v___x_2766_; 
v___x_2766_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2760_, v_env_2761_, v_as_2762_, v_i_2763_, v_stop_2764_, v_b_2765_);
return v___x_2766_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___boxed(lean_object* v_00_u03b1_2767_, lean_object* v_filterExport_2768_, lean_object* v_env_2769_, lean_object* v_as_2770_, lean_object* v_i_2771_, lean_object* v_stop_2772_, lean_object* v_b_2773_){
_start:
{
size_t v_i_boxed_2774_; size_t v_stop_boxed_2775_; lean_object* v_res_2776_; 
v_i_boxed_2774_ = lean_unbox_usize(v_i_2771_);
lean_dec(v_i_2771_);
v_stop_boxed_2775_ = lean_unbox_usize(v_stop_2772_);
lean_dec(v_stop_2772_);
v_res_2776_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0(v_00_u03b1_2767_, v_filterExport_2768_, v_env_2769_, v_as_2770_, v_i_boxed_2774_, v_stop_boxed_2775_, v_b_2773_);
lean_dec_ref(v_as_2770_);
return v_res_2776_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg(lean_object* v_init_2777_, lean_object* v_t_2778_){
_start:
{
lean_object* v___x_2779_; 
v___x_2779_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2777_, v_t_2778_);
return v___x_2779_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg___boxed(lean_object* v_init_2780_, lean_object* v_t_2781_){
_start:
{
lean_object* v_res_2782_; 
v_res_2782_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg(v_init_2780_, v_t_2781_);
lean_dec(v_t_2781_);
return v_res_2782_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1(lean_object* v_00_u03b1_2783_, lean_object* v_init_2784_, lean_object* v_t_2785_){
_start:
{
lean_object* v___x_2786_; 
v___x_2786_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2784_, v_t_2785_);
return v___x_2786_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___boxed(lean_object* v_00_u03b1_2787_, lean_object* v_init_2788_, lean_object* v_t_2789_){
_start:
{
lean_object* v_res_2790_; 
v_res_2790_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1(v_00_u03b1_2787_, v_init_2788_, v_t_2789_);
lean_dec(v_t_2789_);
return v_res_2790_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2(lean_object* v_00_u03b1_2791_, lean_object* v_n_2792_, lean_object* v_as_2793_, size_t v_lo_2794_, size_t v_hi_2795_, size_t v_i_2796_, size_t v_k_2797_, lean_object* v_hli_2798_, lean_object* v_hik_2799_, lean_object* v_hkh_2800_, lean_object* v_hhn_2801_){
_start:
{
lean_object* v___x_2802_; 
v___x_2802_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_as_2793_, v_lo_2794_, v_hi_2795_, v_i_2796_, v_k_2797_);
return v___x_2802_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___boxed(lean_object* v_00_u03b1_2803_, lean_object* v_n_2804_, lean_object* v_as_2805_, lean_object* v_lo_2806_, lean_object* v_hi_2807_, lean_object* v_i_2808_, lean_object* v_k_2809_, lean_object* v_hli_2810_, lean_object* v_hik_2811_, lean_object* v_hkh_2812_, lean_object* v_hhn_2813_){
_start:
{
size_t v_lo_boxed_2814_; size_t v_hi_boxed_2815_; size_t v_i_boxed_2816_; size_t v_k_boxed_2817_; lean_object* v_res_2818_; 
v_lo_boxed_2814_ = lean_unbox_usize(v_lo_2806_);
lean_dec(v_lo_2806_);
v_hi_boxed_2815_ = lean_unbox_usize(v_hi_2807_);
lean_dec(v_hi_2807_);
v_i_boxed_2816_ = lean_unbox_usize(v_i_2808_);
lean_dec(v_i_2808_);
v_k_boxed_2817_ = lean_unbox_usize(v_k_2809_);
lean_dec(v_k_2809_);
v_res_2818_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2(v_00_u03b1_2803_, v_n_2804_, v_as_2805_, v_lo_boxed_2814_, v_hi_boxed_2815_, v_i_boxed_2816_, v_k_boxed_2817_, v_hli_2810_, v_hik_2811_, v_hkh_2812_, v_hhn_2813_);
lean_dec(v_n_2804_);
return v_res_2818_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(lean_object* v_00_u03b1_2819_, lean_object* v_snd_2820_, lean_object* v_as_2821_, lean_object* v_start_2822_, lean_object* v_stop_2823_){
_start:
{
lean_object* v___x_2824_; 
v___x_2824_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2820_, v_as_2821_, v_start_2822_, v_stop_2823_);
return v___x_2824_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___boxed(lean_object* v_00_u03b1_2825_, lean_object* v_snd_2826_, lean_object* v_as_2827_, lean_object* v_start_2828_, lean_object* v_stop_2829_){
_start:
{
lean_object* v_res_2830_; 
v_res_2830_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(v_00_u03b1_2825_, v_snd_2826_, v_as_2827_, v_start_2828_, v_stop_2829_);
lean_dec(v_stop_2829_);
lean_dec(v_start_2828_);
lean_dec_ref(v_as_2827_);
lean_dec(v_snd_2826_);
return v_res_2830_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(lean_object* v_00_u03b1_2831_, lean_object* v_init_2832_, lean_object* v_x_2833_){
_start:
{
lean_object* v___x_2834_; 
v___x_2834_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2832_, v_x_2833_);
return v___x_2834_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2835_, lean_object* v_init_2836_, lean_object* v_x_2837_){
_start:
{
lean_object* v_res_2838_; 
v_res_2838_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(v_00_u03b1_2835_, v_init_2836_, v_x_2837_);
lean_dec(v_x_2837_);
return v_res_2838_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4(lean_object* v_00_u03b1_2839_, lean_object* v_snd_2840_, lean_object* v_as_2841_, size_t v_i_2842_, size_t v_stop_2843_, lean_object* v_b_2844_){
_start:
{
lean_object* v___x_2845_; 
v___x_2845_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___redArg(v_snd_2840_, v_as_2841_, v_i_2842_, v_stop_2843_, v_b_2844_);
return v___x_2845_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4___boxed(lean_object* v_00_u03b1_2846_, lean_object* v_snd_2847_, lean_object* v_as_2848_, lean_object* v_i_2849_, lean_object* v_stop_2850_, lean_object* v_b_2851_){
_start:
{
size_t v_i_boxed_2852_; size_t v_stop_boxed_2853_; lean_object* v_res_2854_; 
v_i_boxed_2852_ = lean_unbox_usize(v_i_2849_);
lean_dec(v_i_2849_);
v_stop_boxed_2853_ = lean_unbox_usize(v_stop_2850_);
lean_dec(v_stop_2850_);
v_res_2854_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__4(v_00_u03b1_2846_, v_snd_2847_, v_as_2848_, v_i_boxed_2852_, v_stop_boxed_2853_, v_b_2851_);
lean_dec_ref(v_as_2848_);
lean_dec(v_snd_2847_);
return v_res_2854_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(lean_object* v_env_2855_, lean_object* v___y_2856_){
_start:
{
lean_object* v___x_2858_; lean_object* v_nextMacroScope_2859_; lean_object* v_ngen_2860_; lean_object* v_auxDeclNGen_2861_; lean_object* v_traceState_2862_; lean_object* v_recordedDeps_2863_; lean_object* v_messages_2864_; lean_object* v_infoState_2865_; lean_object* v_snapshotTasks_2866_; lean_object* v___x_2868_; uint8_t v_isShared_2869_; uint8_t v_isSharedCheck_2877_; 
v___x_2858_ = lean_st_ref_take(v___y_2856_);
v_nextMacroScope_2859_ = lean_ctor_get(v___x_2858_, 1);
v_ngen_2860_ = lean_ctor_get(v___x_2858_, 2);
v_auxDeclNGen_2861_ = lean_ctor_get(v___x_2858_, 3);
v_traceState_2862_ = lean_ctor_get(v___x_2858_, 4);
v_recordedDeps_2863_ = lean_ctor_get(v___x_2858_, 6);
v_messages_2864_ = lean_ctor_get(v___x_2858_, 7);
v_infoState_2865_ = lean_ctor_get(v___x_2858_, 8);
v_snapshotTasks_2866_ = lean_ctor_get(v___x_2858_, 9);
v_isSharedCheck_2877_ = !lean_is_exclusive(v___x_2858_);
if (v_isSharedCheck_2877_ == 0)
{
lean_object* v_unused_2878_; lean_object* v_unused_2879_; 
v_unused_2878_ = lean_ctor_get(v___x_2858_, 5);
lean_dec(v_unused_2878_);
v_unused_2879_ = lean_ctor_get(v___x_2858_, 0);
lean_dec(v_unused_2879_);
v___x_2868_ = v___x_2858_;
v_isShared_2869_ = v_isSharedCheck_2877_;
goto v_resetjp_2867_;
}
else
{
lean_inc(v_snapshotTasks_2866_);
lean_inc(v_infoState_2865_);
lean_inc(v_messages_2864_);
lean_inc(v_recordedDeps_2863_);
lean_inc(v_traceState_2862_);
lean_inc(v_auxDeclNGen_2861_);
lean_inc(v_ngen_2860_);
lean_inc(v_nextMacroScope_2859_);
lean_dec(v___x_2858_);
v___x_2868_ = lean_box(0);
v_isShared_2869_ = v_isSharedCheck_2877_;
goto v_resetjp_2867_;
}
v_resetjp_2867_:
{
lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2873_; 
v___x_2870_ = lean_box(0);
v___x_2871_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 5, v___x_2871_);
lean_ctor_set(v___x_2868_, 0, v_env_2855_);
v___x_2873_ = v___x_2868_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2876_; 
v_reuseFailAlloc_2876_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2876_, 0, v_env_2855_);
lean_ctor_set(v_reuseFailAlloc_2876_, 1, v_nextMacroScope_2859_);
lean_ctor_set(v_reuseFailAlloc_2876_, 2, v_ngen_2860_);
lean_ctor_set(v_reuseFailAlloc_2876_, 3, v_auxDeclNGen_2861_);
lean_ctor_set(v_reuseFailAlloc_2876_, 4, v_traceState_2862_);
lean_ctor_set(v_reuseFailAlloc_2876_, 5, v___x_2871_);
lean_ctor_set(v_reuseFailAlloc_2876_, 6, v_recordedDeps_2863_);
lean_ctor_set(v_reuseFailAlloc_2876_, 7, v_messages_2864_);
lean_ctor_set(v_reuseFailAlloc_2876_, 8, v_infoState_2865_);
lean_ctor_set(v_reuseFailAlloc_2876_, 9, v_snapshotTasks_2866_);
v___x_2873_ = v_reuseFailAlloc_2876_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
lean_object* v___x_2874_; lean_object* v___x_2875_; 
v___x_2874_ = lean_st_ref_put(v___y_2856_, v___x_2873_);
v___x_2875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2875_, 0, v___x_2870_);
return v___x_2875_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg___boxed(lean_object* v_env_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_){
_start:
{
lean_object* v_res_2883_; 
v_res_2883_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v_env_2880_, v___y_2881_);
lean_dec(v___y_2881_);
return v_res_2883_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(lean_object* v_env_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_){
_start:
{
lean_object* v___x_2888_; 
v___x_2888_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v_env_2884_, v___y_2886_);
return v___x_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___boxed(lean_object* v_env_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_){
_start:
{
lean_object* v_res_2893_; 
v_res_2893_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(v_env_2889_, v___y_2890_, v___y_2891_);
lean_dec(v___y_2891_);
lean_dec_ref(v___y_2890_);
return v_res_2893_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__1(lean_object* v_addEntryFn_2894_, lean_object* v___x_2895_, lean_object* v_s_2896_){
_start:
{
lean_object* v_importedEntries_2897_; lean_object* v_state_2898_; lean_object* v___x_2900_; uint8_t v_isShared_2901_; uint8_t v_isSharedCheck_2906_; 
v_importedEntries_2897_ = lean_ctor_get(v_s_2896_, 0);
v_state_2898_ = lean_ctor_get(v_s_2896_, 1);
v_isSharedCheck_2906_ = !lean_is_exclusive(v_s_2896_);
if (v_isSharedCheck_2906_ == 0)
{
v___x_2900_ = v_s_2896_;
v_isShared_2901_ = v_isSharedCheck_2906_;
goto v_resetjp_2899_;
}
else
{
lean_inc(v_state_2898_);
lean_inc(v_importedEntries_2897_);
lean_dec(v_s_2896_);
v___x_2900_ = lean_box(0);
v_isShared_2901_ = v_isSharedCheck_2906_;
goto v_resetjp_2899_;
}
v_resetjp_2899_:
{
lean_object* v_state_2902_; lean_object* v___x_2904_; 
v_state_2902_ = lean_apply_2(v_addEntryFn_2894_, v_state_2898_, v___x_2895_);
if (v_isShared_2901_ == 0)
{
lean_ctor_set(v___x_2900_, 1, v_state_2902_);
v___x_2904_ = v___x_2900_;
goto v_reusejp_2903_;
}
else
{
lean_object* v_reuseFailAlloc_2905_; 
v_reuseFailAlloc_2905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2905_, 0, v_importedEntries_2897_);
lean_ctor_set(v_reuseFailAlloc_2905_, 1, v_state_2902_);
v___x_2904_ = v_reuseFailAlloc_2905_;
goto v_reusejp_2903_;
}
v_reusejp_2903_:
{
return v___x_2904_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0(lean_object* v_afterSet_2907_, lean_object* v_getParam_2908_, lean_object* v_ext_2909_, lean_object* v_toAttributeImplCore_2910_, lean_object* v_decl_2911_, lean_object* v_stx_2912_, uint8_t v_kind_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_){
_start:
{
lean_object* v___y_2918_; lean_object* v___y_2919_; lean_object* v___y_2920_; lean_object* v___y_2921_; lean_object* v_nextMacroScope_2922_; lean_object* v_ngen_2923_; lean_object* v_auxDeclNGen_2924_; lean_object* v_traceState_2925_; lean_object* v_recordedDeps_2926_; lean_object* v_messages_2927_; lean_object* v_infoState_2928_; lean_object* v_snapshotTasks_2929_; lean_object* v___y_2930_; lean_object* v___y_2940_; lean_object* v___y_2941_; lean_object* v___y_2942_; uint8_t v___x_2979_; uint8_t v___x_2980_; 
v___x_2979_ = 0;
v___x_2980_ = l_Lean_instBEqAttributeKind_beq(v_kind_2913_, v___x_2979_);
if (v___x_2980_ == 0)
{
lean_object* v_name_2981_; lean_object* v___x_2982_; 
lean_dec(v_stx_2912_);
lean_dec(v_decl_2911_);
lean_dec_ref(v_ext_2909_);
lean_dec_ref(v_getParam_2908_);
lean_dec_ref(v_afterSet_2907_);
v_name_2981_ = lean_ctor_get(v_toAttributeImplCore_2910_, 1);
lean_inc(v_name_2981_);
lean_dec_ref(v_toAttributeImplCore_2910_);
v___x_2982_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2981_, v_kind_2913_, v___y_2914_, v___y_2915_);
return v___x_2982_;
}
else
{
goto v___jp_2973_;
}
v___jp_2917_:
{
lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; 
v___x_2931_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_2932_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2932_, 0, v___y_2930_);
lean_ctor_set(v___x_2932_, 1, v_nextMacroScope_2922_);
lean_ctor_set(v___x_2932_, 2, v_ngen_2923_);
lean_ctor_set(v___x_2932_, 3, v_auxDeclNGen_2924_);
lean_ctor_set(v___x_2932_, 4, v_traceState_2925_);
lean_ctor_set(v___x_2932_, 5, v___x_2931_);
lean_ctor_set(v___x_2932_, 6, v_recordedDeps_2926_);
lean_ctor_set(v___x_2932_, 7, v_messages_2927_);
lean_ctor_set(v___x_2932_, 8, v_infoState_2928_);
lean_ctor_set(v___x_2932_, 9, v_snapshotTasks_2929_);
v___x_2933_ = lean_st_ref_put(v___y_2919_, v___x_2932_);
lean_inc(v___y_2919_);
lean_inc_ref(v___y_2921_);
v___x_2934_ = lean_apply_5(v_afterSet_2907_, v_decl_2911_, v___y_2918_, v___y_2921_, v___y_2919_, lean_box(0));
if (lean_ptr_tag(v___x_2934_) == 0)
{
lean_dec_ref(v___y_2920_);
return v___x_2934_;
}
else
{
lean_object* v_a_2935_; uint8_t v___x_2936_; 
v_a_2935_ = lean_ctor_get(v___x_2934_, 0);
lean_inc(v_a_2935_);
v___x_2936_ = l_Lean_Exception_isInterrupt(v_a_2935_);
if (v___x_2936_ == 0)
{
uint8_t v___x_2937_; 
v___x_2937_ = l_Lean_Exception_isRuntime(v_a_2935_);
if (v___x_2937_ == 0)
{
lean_object* v___x_2938_; 
lean_dec_ref_known(v___x_2934_, 1);
v___x_2938_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v___y_2920_, v___y_2919_);
return v___x_2938_;
}
else
{
lean_dec_ref(v___y_2920_);
return v___x_2934_;
}
}
else
{
lean_dec(v_a_2935_);
lean_dec_ref(v___y_2920_);
return v___x_2934_;
}
}
}
v___jp_2939_:
{
lean_object* v___x_2943_; 
lean_inc(v___y_2942_);
lean_inc_ref(v___y_2941_);
lean_inc(v_decl_2911_);
v___x_2943_ = lean_apply_5(v_getParam_2908_, v_decl_2911_, v_stx_2912_, v___y_2941_, v___y_2942_, lean_box(0));
if (lean_ptr_tag(v___x_2943_) == 0)
{
lean_object* v_a_2944_; lean_object* v___x_2945_; lean_object* v_toEnvExtension_2946_; lean_object* v_env_2947_; lean_object* v_nextMacroScope_2948_; lean_object* v_ngen_2949_; lean_object* v_auxDeclNGen_2950_; lean_object* v_traceState_2951_; lean_object* v_recordedDeps_2952_; lean_object* v_messages_2953_; lean_object* v_infoState_2954_; lean_object* v_snapshotTasks_2955_; lean_object* v_addEntryFn_2956_; lean_object* v_asyncMode_2957_; uint8_t v_logWrites_2958_; lean_object* v___x_2959_; lean_object* v___f_2960_; uint8_t v___x_2961_; 
v_a_2944_ = lean_ctor_get(v___x_2943_, 0);
lean_inc_n(v_a_2944_, 2);
lean_dec_ref_known(v___x_2943_, 1);
v___x_2945_ = lean_st_ref_take(v___y_2942_);
v_toEnvExtension_2946_ = lean_ctor_get(v_ext_2909_, 0);
lean_inc_ref(v_toEnvExtension_2946_);
v_env_2947_ = lean_ctor_get(v___x_2945_, 0);
lean_inc_ref(v_env_2947_);
v_nextMacroScope_2948_ = lean_ctor_get(v___x_2945_, 1);
lean_inc(v_nextMacroScope_2948_);
v_ngen_2949_ = lean_ctor_get(v___x_2945_, 2);
lean_inc_ref(v_ngen_2949_);
v_auxDeclNGen_2950_ = lean_ctor_get(v___x_2945_, 3);
lean_inc_ref(v_auxDeclNGen_2950_);
v_traceState_2951_ = lean_ctor_get(v___x_2945_, 4);
lean_inc_ref(v_traceState_2951_);
v_recordedDeps_2952_ = lean_ctor_get(v___x_2945_, 6);
lean_inc_ref(v_recordedDeps_2952_);
v_messages_2953_ = lean_ctor_get(v___x_2945_, 7);
lean_inc_ref(v_messages_2953_);
v_infoState_2954_ = lean_ctor_get(v___x_2945_, 8);
lean_inc_ref(v_infoState_2954_);
v_snapshotTasks_2955_ = lean_ctor_get(v___x_2945_, 9);
lean_inc_ref(v_snapshotTasks_2955_);
lean_dec(v___x_2945_);
v_addEntryFn_2956_ = lean_ctor_get(v_ext_2909_, 3);
lean_inc(v_addEntryFn_2956_);
lean_dec_ref(v_ext_2909_);
v_asyncMode_2957_ = lean_ctor_get(v_toEnvExtension_2946_, 2);
lean_inc(v_asyncMode_2957_);
v_logWrites_2958_ = lean_ctor_get_uint8(v_toEnvExtension_2946_, sizeof(void*)*6);
lean_inc(v_decl_2911_);
v___x_2959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2959_, 0, v_decl_2911_);
lean_ctor_set(v___x_2959_, 1, v_a_2944_);
v___f_2960_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2960_, 0, v_addEntryFn_2956_);
lean_closure_set(v___f_2960_, 1, v___x_2959_);
v___x_2961_ = 1;
if (v_logWrites_2958_ == 0)
{
lean_object* v___x_2962_; 
lean_inc(v_decl_2911_);
v___x_2962_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2946_, v_env_2947_, v___f_2960_, v_asyncMode_2957_, v_decl_2911_, v___x_2961_);
lean_dec(v_asyncMode_2957_);
v___y_2918_ = v_a_2944_;
v___y_2919_ = v___y_2942_;
v___y_2920_ = v___y_2940_;
v___y_2921_ = v___y_2941_;
v_nextMacroScope_2922_ = v_nextMacroScope_2948_;
v_ngen_2923_ = v_ngen_2949_;
v_auxDeclNGen_2924_ = v_auxDeclNGen_2950_;
v_traceState_2925_ = v_traceState_2951_;
v_recordedDeps_2926_ = v_recordedDeps_2952_;
v_messages_2927_ = v_messages_2953_;
v_infoState_2928_ = v_infoState_2954_;
v_snapshotTasks_2929_ = v_snapshotTasks_2955_;
v___y_2930_ = v___x_2962_;
goto v___jp_2917_;
}
else
{
lean_object* v___x_2963_; lean_object* v___x_2964_; 
lean_inc_n(v_decl_2911_, 2);
v___x_2963_ = l_Lean_Environment_logDeclChange(v_env_2947_, v_decl_2911_);
v___x_2964_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2946_, v___x_2963_, v___f_2960_, v_asyncMode_2957_, v_decl_2911_, v___x_2961_);
lean_dec(v_asyncMode_2957_);
v___y_2918_ = v_a_2944_;
v___y_2919_ = v___y_2942_;
v___y_2920_ = v___y_2940_;
v___y_2921_ = v___y_2941_;
v_nextMacroScope_2922_ = v_nextMacroScope_2948_;
v_ngen_2923_ = v_ngen_2949_;
v_auxDeclNGen_2924_ = v_auxDeclNGen_2950_;
v_traceState_2925_ = v_traceState_2951_;
v_recordedDeps_2926_ = v_recordedDeps_2952_;
v_messages_2927_ = v_messages_2953_;
v_infoState_2928_ = v_infoState_2954_;
v_snapshotTasks_2929_ = v_snapshotTasks_2955_;
v___y_2930_ = v___x_2964_;
goto v___jp_2917_;
}
}
else
{
lean_object* v_a_2965_; lean_object* v___x_2967_; uint8_t v_isShared_2968_; uint8_t v_isSharedCheck_2972_; 
lean_dec_ref(v___y_2940_);
lean_dec(v_decl_2911_);
lean_dec_ref(v_ext_2909_);
lean_dec_ref(v_afterSet_2907_);
v_a_2965_ = lean_ctor_get(v___x_2943_, 0);
v_isSharedCheck_2972_ = !lean_is_exclusive(v___x_2943_);
if (v_isSharedCheck_2972_ == 0)
{
v___x_2967_ = v___x_2943_;
v_isShared_2968_ = v_isSharedCheck_2972_;
goto v_resetjp_2966_;
}
else
{
lean_inc(v_a_2965_);
lean_dec(v___x_2943_);
v___x_2967_ = lean_box(0);
v_isShared_2968_ = v_isSharedCheck_2972_;
goto v_resetjp_2966_;
}
v_resetjp_2966_:
{
lean_object* v___x_2970_; 
if (v_isShared_2968_ == 0)
{
v___x_2970_ = v___x_2967_;
goto v_reusejp_2969_;
}
else
{
lean_object* v_reuseFailAlloc_2971_; 
v_reuseFailAlloc_2971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2971_, 0, v_a_2965_);
v___x_2970_ = v_reuseFailAlloc_2971_;
goto v_reusejp_2969_;
}
v_reusejp_2969_:
{
return v___x_2970_;
}
}
}
}
v___jp_2973_:
{
lean_object* v___x_2974_; lean_object* v_env_2975_; lean_object* v___x_2976_; 
v___x_2974_ = lean_st_ref_get(v___y_2915_);
v_env_2975_ = lean_ctor_get(v___x_2974_, 0);
lean_inc_ref(v_env_2975_);
lean_dec(v___x_2974_);
v___x_2976_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2975_, v_decl_2911_);
if (!lean_is_scalar(v___x_2976_))
{
lean_object* v_name_2977_; lean_object* v___x_2978_; 
lean_dec_ref_known(v___x_2976_, 1);
lean_dec_ref(v_env_2975_);
lean_dec(v_stx_2912_);
lean_dec_ref(v_ext_2909_);
lean_dec_ref(v_getParam_2908_);
lean_dec_ref(v_afterSet_2907_);
v_name_2977_ = lean_ctor_get(v_toAttributeImplCore_2910_, 1);
lean_inc(v_name_2977_);
lean_dec_ref(v_toAttributeImplCore_2910_);
v___x_2978_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_name_2977_, v_decl_2911_, v___y_2914_, v___y_2915_);
return v___x_2978_;
}
else
{
lean_dec_ref(v_toAttributeImplCore_2910_);
v___y_2940_ = v_env_2975_;
v___y_2941_ = v___y_2914_;
v___y_2942_ = v___y_2915_;
goto v___jp_2939_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed(lean_object* v_afterSet_2983_, lean_object* v_getParam_2984_, lean_object* v_ext_2985_, lean_object* v_toAttributeImplCore_2986_, lean_object* v_decl_2987_, lean_object* v_stx_2988_, lean_object* v_kind_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_){
_start:
{
uint8_t v_kind_boxed_2993_; lean_object* v_res_2994_; 
v_kind_boxed_2993_ = lean_unbox(v_kind_2989_);
v_res_2994_ = l_Lean_registerParametricAttributeForExt___redArg___lam__0(v_afterSet_2983_, v_getParam_2984_, v_ext_2985_, v_toAttributeImplCore_2986_, v_decl_2987_, v_stx_2988_, v_kind_boxed_2993_, v___y_2990_, v___y_2991_);
lean_dec(v___y_2991_);
lean_dec_ref(v___y_2990_);
return v_res_2994_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2(lean_object* v_toAttributeImplCore_2995_, lean_object* v_decl_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_){
_start:
{
lean_object* v_name_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; 
v_name_3000_ = lean_ctor_get(v_toAttributeImplCore_2995_, 1);
lean_inc(v_name_3000_);
lean_dec_ref(v_toAttributeImplCore_2995_);
v___x_3001_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_3002_ = l_Lean_MessageData_ofName(v_name_3000_);
v___x_3003_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3003_, 0, v___x_3001_);
lean_ctor_set(v___x_3003_, 1, v___x_3002_);
v___x_3004_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_3005_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3005_, 0, v___x_3003_);
lean_ctor_set(v___x_3005_, 1, v___x_3004_);
v___x_3006_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_3005_, v___y_2997_, v___y_2998_);
return v___x_3006_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed(lean_object* v_toAttributeImplCore_3007_, lean_object* v_decl_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_){
_start:
{
lean_object* v_res_3012_; 
v_res_3012_ = l_Lean_registerParametricAttributeForExt___redArg___lam__2(v_toAttributeImplCore_3007_, v_decl_3008_, v___y_3009_, v___y_3010_);
lean_dec(v___y_3010_);
lean_dec_ref(v___y_3009_);
lean_dec(v_decl_3008_);
return v_res_3012_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg(lean_object* v_impl_3013_, lean_object* v_ext_3014_){
_start:
{
lean_object* v_toAttributeImplCore_3016_; lean_object* v_getParam_3017_; lean_object* v_afterSet_3018_; uint8_t v_preserveOrder_3019_; lean_object* v___f_3020_; lean_object* v___f_3021_; lean_object* v___f_3022_; lean_object* v_attrImpl_3023_; lean_object* v___x_3024_; 
v_toAttributeImplCore_3016_ = lean_ctor_get(v_impl_3013_, 0);
lean_inc_ref_n(v_toAttributeImplCore_3016_, 3);
v_getParam_3017_ = lean_ctor_get(v_impl_3013_, 1);
lean_inc_ref(v_getParam_3017_);
v_afterSet_3018_ = lean_ctor_get(v_impl_3013_, 2);
lean_inc_ref(v_afterSet_3018_);
v_preserveOrder_3019_ = lean_ctor_get_uint8(v_impl_3013_, sizeof(void*)*4);
lean_dec_ref(v_impl_3013_);
v___f_3020_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
lean_inc_ref(v_ext_3014_);
v___f_3021_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_3021_, 0, v_afterSet_3018_);
lean_closure_set(v___f_3021_, 1, v_getParam_3017_);
lean_closure_set(v___f_3021_, 2, v_ext_3014_);
lean_closure_set(v___f_3021_, 3, v_toAttributeImplCore_3016_);
v___f_3022_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed), 5, 1);
lean_closure_set(v___f_3022_, 0, v_toAttributeImplCore_3016_);
v_attrImpl_3023_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_attrImpl_3023_, 0, v_toAttributeImplCore_3016_);
lean_ctor_set(v_attrImpl_3023_, 1, v___f_3021_);
lean_ctor_set(v_attrImpl_3023_, 2, v___f_3022_);
lean_ctor_set(v_attrImpl_3023_, 3, v___f_3020_);
lean_inc_ref(v_attrImpl_3023_);
v___x_3024_ = l_Lean_registerBuiltinAttribute(v_attrImpl_3023_);
if (lean_ptr_tag(v___x_3024_) == 0)
{
lean_object* v___x_3026_; uint8_t v_isShared_3027_; uint8_t v_isSharedCheck_3032_; 
v_isSharedCheck_3032_ = !lean_is_exclusive(v___x_3024_);
if (v_isSharedCheck_3032_ == 0)
{
lean_object* v_unused_3033_; 
v_unused_3033_ = lean_ctor_get(v___x_3024_, 0);
lean_dec(v_unused_3033_);
v___x_3026_ = v___x_3024_;
v_isShared_3027_ = v_isSharedCheck_3032_;
goto v_resetjp_3025_;
}
else
{
lean_dec(v___x_3024_);
v___x_3026_ = lean_box(0);
v_isShared_3027_ = v_isSharedCheck_3032_;
goto v_resetjp_3025_;
}
v_resetjp_3025_:
{
lean_object* v___x_3028_; lean_object* v___x_3030_; 
v___x_3028_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3028_, 0, v_attrImpl_3023_);
lean_ctor_set(v___x_3028_, 1, v_ext_3014_);
lean_ctor_set_uint8(v___x_3028_, sizeof(void*)*2, v_preserveOrder_3019_);
if (v_isShared_3027_ == 0)
{
lean_ctor_set(v___x_3026_, 0, v___x_3028_);
v___x_3030_ = v___x_3026_;
goto v_reusejp_3029_;
}
else
{
lean_object* v_reuseFailAlloc_3031_; 
v_reuseFailAlloc_3031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3031_, 0, v___x_3028_);
v___x_3030_ = v_reuseFailAlloc_3031_;
goto v_reusejp_3029_;
}
v_reusejp_3029_:
{
return v___x_3030_;
}
}
}
else
{
lean_object* v_a_3034_; lean_object* v___x_3036_; uint8_t v_isShared_3037_; uint8_t v_isSharedCheck_3041_; 
lean_dec_ref_known(v_attrImpl_3023_, 4);
lean_dec_ref(v_ext_3014_);
v_a_3034_ = lean_ctor_get(v___x_3024_, 0);
v_isSharedCheck_3041_ = !lean_is_exclusive(v___x_3024_);
if (v_isSharedCheck_3041_ == 0)
{
v___x_3036_ = v___x_3024_;
v_isShared_3037_ = v_isSharedCheck_3041_;
goto v_resetjp_3035_;
}
else
{
lean_inc(v_a_3034_);
lean_dec(v___x_3024_);
v___x_3036_ = lean_box(0);
v_isShared_3037_ = v_isSharedCheck_3041_;
goto v_resetjp_3035_;
}
v_resetjp_3035_:
{
lean_object* v___x_3039_; 
if (v_isShared_3037_ == 0)
{
v___x_3039_ = v___x_3036_;
goto v_reusejp_3038_;
}
else
{
lean_object* v_reuseFailAlloc_3040_; 
v_reuseFailAlloc_3040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3040_, 0, v_a_3034_);
v___x_3039_ = v_reuseFailAlloc_3040_;
goto v_reusejp_3038_;
}
v_reusejp_3038_:
{
return v___x_3039_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___boxed(lean_object* v_impl_3042_, lean_object* v_ext_3043_, lean_object* v_a_3044_){
_start:
{
lean_object* v_res_3045_; 
v_res_3045_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3042_, v_ext_3043_);
return v_res_3045_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt(lean_object* v_00_u03b1_3046_, lean_object* v_impl_3047_, lean_object* v_ext_3048_){
_start:
{
lean_object* v___x_3050_; 
v___x_3050_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3047_, v_ext_3048_);
return v___x_3050_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___boxed(lean_object* v_00_u03b1_3051_, lean_object* v_impl_3052_, lean_object* v_ext_3053_, lean_object* v_a_3054_){
_start:
{
lean_object* v_res_3055_; 
v_res_3055_ = l_Lean_registerParametricAttributeForExt(v_00_u03b1_3051_, v_impl_3052_, v_ext_3053_);
return v_res_3055_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg(lean_object* v_impl_3056_){
_start:
{
lean_object* v_toAttributeImplCore_3058_; uint8_t v_preserveOrder_3059_; lean_object* v_filterExport_3060_; lean_object* v_ref_3061_; uint8_t v___x_3062_; lean_object* v___x_3063_; 
v_toAttributeImplCore_3058_ = lean_ctor_get(v_impl_3056_, 0);
v_preserveOrder_3059_ = lean_ctor_get_uint8(v_impl_3056_, sizeof(void*)*4);
v_filterExport_3060_ = lean_ctor_get(v_impl_3056_, 3);
v_ref_3061_ = lean_ctor_get(v_toAttributeImplCore_3058_, 0);
v___x_3062_ = 0;
lean_inc_ref(v_filterExport_3060_);
lean_inc(v_ref_3061_);
v___x_3063_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_3061_, v_preserveOrder_3059_, v_filterExport_3060_, v___x_3062_);
if (lean_ptr_tag(v___x_3063_) == 0)
{
lean_object* v_a_3064_; lean_object* v___x_3065_; 
v_a_3064_ = lean_ctor_get(v___x_3063_, 0);
lean_inc(v_a_3064_);
lean_dec_ref_known(v___x_3063_, 1);
v___x_3065_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3056_, v_a_3064_);
return v___x_3065_;
}
else
{
lean_object* v_a_3066_; lean_object* v___x_3068_; uint8_t v_isShared_3069_; uint8_t v_isSharedCheck_3073_; 
lean_dec_ref(v_impl_3056_);
v_a_3066_ = lean_ctor_get(v___x_3063_, 0);
v_isSharedCheck_3073_ = !lean_is_exclusive(v___x_3063_);
if (v_isSharedCheck_3073_ == 0)
{
v___x_3068_ = v___x_3063_;
v_isShared_3069_ = v_isSharedCheck_3073_;
goto v_resetjp_3067_;
}
else
{
lean_inc(v_a_3066_);
lean_dec(v___x_3063_);
v___x_3068_ = lean_box(0);
v_isShared_3069_ = v_isSharedCheck_3073_;
goto v_resetjp_3067_;
}
v_resetjp_3067_:
{
lean_object* v___x_3071_; 
if (v_isShared_3069_ == 0)
{
v___x_3071_ = v___x_3068_;
goto v_reusejp_3070_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v_a_3066_);
v___x_3071_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3070_;
}
v_reusejp_3070_:
{
return v___x_3071_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg___boxed(lean_object* v_impl_3074_, lean_object* v_a_3075_){
_start:
{
lean_object* v_res_3076_; 
v_res_3076_ = l_Lean_registerParametricAttribute___redArg(v_impl_3074_);
return v_res_3076_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute(lean_object* v_00_u03b1_3077_, lean_object* v_impl_3078_){
_start:
{
lean_object* v___x_3080_; 
v___x_3080_ = l_Lean_registerParametricAttribute___redArg(v_impl_3078_);
return v___x_3080_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___boxed(lean_object* v_00_u03b1_3081_, lean_object* v_impl_3082_, lean_object* v_a_3083_){
_start:
{
lean_object* v_res_3084_; 
v_res_3084_ = l_Lean_registerParametricAttribute(v_00_u03b1_3081_, v_impl_3082_);
return v_res_3084_;
}
}
static lean_object* _init_l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1(void){
_start:
{
lean_object* v___x_3088_; lean_object* v___x_3089_; 
v___x_3088_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0));
v___x_3089_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3088_);
return v___x_3089_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(lean_object* v_inst_3091_, lean_object* v_ext_3092_, uint8_t v_preserveOrder_3093_, lean_object* v_env_3094_, lean_object* v_decl_3095_, lean_object* v_modIdx_x3f_3096_){
_start:
{
lean_object* v___y_3098_; lean_object* v___x_3109_; 
v___x_3109_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0));
if (!lean_is_scalar(v_modIdx_x3f_3096_))
{
if (v_preserveOrder_3093_ == 0)
{
lean_object* v_val_3119_; uint8_t v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; uint8_t v___x_3124_; 
v_val_3119_ = lean_ctor_get(v_modIdx_x3f_3096_, 0);
v___x_3120_ = 0;
v___x_3121_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3109_, v_ext_3092_, v_env_3094_, v_val_3119_, v___x_3120_);
v___x_3122_ = lean_unsigned_to_nat(0u);
v___x_3123_ = lean_array_get_size(v___x_3121_);
v___x_3124_ = lean_nat_dec_lt(v___x_3122_, v___x_3123_);
if (v___x_3124_ == 0)
{
lean_object* v___x_3125_; 
lean_dec_ref(v___x_3121_);
lean_dec(v_decl_3095_);
lean_dec(v_inst_3091_);
v___x_3125_ = lean_box(0);
return v___x_3125_;
}
else
{
lean_object* v___x_3126_; lean_object* v___x_3127_; uint8_t v___x_3128_; 
v___x_3126_ = lean_unsigned_to_nat(1u);
v___x_3127_ = lean_nat_sub(v___x_3123_, v___x_3126_);
v___x_3128_ = lean_nat_dec_le(v___x_3122_, v___x_3127_);
if (v___x_3128_ == 0)
{
lean_object* v___x_3129_; 
lean_dec(v___x_3127_);
lean_dec_ref(v___x_3121_);
lean_dec(v_decl_3095_);
lean_dec(v_inst_3091_);
v___x_3129_ = lean_box(0);
return v___x_3129_;
}
else
{
lean_object* v___f_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; 
v___f_3130_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__1));
v___x_3131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3131_, 0, v_decl_3095_);
lean_ctor_set(v___x_3131_, 1, v_inst_3091_);
v___x_3132_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2));
v___x_3133_ = l_Array_binSearchAux___redArg(v___f_3130_, v___x_3132_, v___x_3121_, v___x_3131_, v___x_3122_, v___x_3127_);
lean_dec_ref(v___x_3121_);
v___y_3098_ = v___x_3133_;
goto v___jp_3097_;
}
}
}
else
{
lean_object* v_val_3134_; uint8_t v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; 
lean_dec(v_inst_3091_);
v_val_3134_ = lean_ctor_get(v_modIdx_x3f_3096_, 0);
v___x_3135_ = 0;
v___x_3136_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3109_, v_ext_3092_, v_env_3094_, v_val_3134_, v___x_3135_);
v___x_3137_ = l_Lean_findByName_x3f___redArg(v___x_3136_, v_decl_3095_);
lean_dec(v_decl_3095_);
lean_dec_ref(v___x_3136_);
v___y_3098_ = v___x_3137_;
goto v___jp_3097_;
}
}
else
{
lean_object* v_toEnvExtension_3110_; lean_object* v_asyncMode_3111_; lean_object* v___x_3112_; uint8_t v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v_state_3116_; lean_object* v_snd_3117_; lean_object* v___x_3118_; 
lean_dec(v_inst_3091_);
v_toEnvExtension_3110_ = lean_ctor_get(v_ext_3092_, 0);
v_asyncMode_3111_ = lean_ctor_get(v_toEnvExtension_3110_, 2);
v___x_3112_ = lean_box(0);
v___x_3113_ = 0;
v___x_3114_ = lean_obj_once(&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1, &l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1_once, _init_l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1);
v___x_3115_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3114_, v_toEnvExtension_3110_, v_env_3094_, v_asyncMode_3111_, v___x_3112_, v___x_3113_);
v_state_3116_ = lean_ctor_get(v___x_3115_, 1);
lean_inc(v_state_3116_);
lean_dec(v___x_3115_);
v_snd_3117_ = lean_ctor_get(v_state_3116_, 1);
lean_inc(v_snd_3117_);
lean_dec(v_state_3116_);
v___x_3118_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_3117_, v_decl_3095_);
lean_dec(v_decl_3095_);
lean_dec(v_snd_3117_);
return v___x_3118_;
}
v___jp_3097_:
{
if (!lean_is_scalar(v___y_3098_))
{
lean_object* v_val_3100_; lean_object* v___x_3102_; uint8_t v_isShared_3103_; uint8_t v_isSharedCheck_3108_; 
v_val_3100_ = lean_ctor_get(v___y_3098_, 0);
v_isSharedCheck_3108_ = !lean_is_exclusive(v___y_3098_);
if (v_isSharedCheck_3108_ == 0)
{
v___x_3102_ = v___y_3098_;
v_isShared_3103_ = v_isSharedCheck_3108_;
goto v_resetjp_3101_;
}
else
{
lean_inc(v_val_3100_);
lean_dec(v___y_3098_);
v___x_3102_ = lean_box(0);
v_isShared_3103_ = v_isSharedCheck_3108_;
goto v_resetjp_3101_;
}
v_resetjp_3101_:
{
lean_object* v_snd_3104_; lean_object* v___x_3106_; 
v_snd_3104_ = lean_ctor_get(v_val_3100_, 1);
lean_inc(v_snd_3104_);
lean_dec(v_val_3100_);
if (v_isShared_3103_ == 0)
{
lean_ctor_set(v___x_3102_, 0, v_snd_3104_);
v___x_3106_ = v___x_3102_;
goto v_reusejp_3105_;
}
else
{
lean_object* v_reuseFailAlloc_3107_; 
v_reuseFailAlloc_3107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3107_, 0, v_snd_3104_);
v___x_3106_ = v_reuseFailAlloc_3107_;
goto v_reusejp_3105_;
}
v_reusejp_3105_:
{
return v___x_3106_;
}
}
}
else
{
lean_object* v___x_3099_; 
v___x_3099_ = lean_box(0);
return v___x_3099_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___boxed(lean_object* v_inst_3138_, lean_object* v_ext_3139_, lean_object* v_preserveOrder_3140_, lean_object* v_env_3141_, lean_object* v_decl_3142_, lean_object* v_modIdx_x3f_3143_){
_start:
{
uint8_t v_preserveOrder_boxed_3144_; lean_object* v_res_3145_; 
v_preserveOrder_boxed_3144_ = lean_unbox(v_preserveOrder_3140_);
v_res_3145_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3138_, v_ext_3139_, v_preserveOrder_boxed_3144_, v_env_3141_, v_decl_3142_, v_modIdx_x3f_3143_);
lean_dec(v_modIdx_x3f_3143_);
lean_dec_ref(v_env_3141_);
lean_dec_ref(v_ext_3139_);
return v_res_3145_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f(lean_object* v_00_u03b1_3146_, lean_object* v_inst_3147_, lean_object* v_ext_3148_, uint8_t v_preserveOrder_3149_, lean_object* v_env_3150_, lean_object* v_decl_3151_, lean_object* v_modIdx_x3f_3152_){
_start:
{
lean_object* v___x_3153_; 
v___x_3153_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3147_, v_ext_3148_, v_preserveOrder_3149_, v_env_3150_, v_decl_3151_, v_modIdx_x3f_3152_);
return v___x_3153_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___boxed(lean_object* v_00_u03b1_3154_, lean_object* v_inst_3155_, lean_object* v_ext_3156_, lean_object* v_preserveOrder_3157_, lean_object* v_env_3158_, lean_object* v_decl_3159_, lean_object* v_modIdx_x3f_3160_){
_start:
{
uint8_t v_preserveOrder_boxed_3161_; lean_object* v_res_3162_; 
v_preserveOrder_boxed_3161_ = lean_unbox(v_preserveOrder_3157_);
v_res_3162_ = l_Lean_ParametricAttribute_getParamFromExt_x3f(v_00_u03b1_3154_, v_inst_3155_, v_ext_3156_, v_preserveOrder_boxed_3161_, v_env_3158_, v_decl_3159_, v_modIdx_x3f_3160_);
lean_dec(v_modIdx_x3f_3160_);
lean_dec_ref(v_env_3158_);
lean_dec_ref(v_ext_3156_);
return v_res_3162_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object* v_inst_3163_, lean_object* v_attr_3164_, lean_object* v_env_3165_, lean_object* v_decl_3166_, lean_object* v_modIdx_x3f_3167_){
_start:
{
lean_object* v_ext_3168_; uint8_t v_preserveOrder_3169_; lean_object* v___x_3170_; 
v_ext_3168_ = lean_ctor_get(v_attr_3164_, 1);
v_preserveOrder_3169_ = lean_ctor_get_uint8(v_attr_3164_, sizeof(void*)*2);
v___x_3170_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3163_, v_ext_3168_, v_preserveOrder_3169_, v_env_3165_, v_decl_3166_, v_modIdx_x3f_3167_);
return v___x_3170_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg___boxed(lean_object* v_inst_3171_, lean_object* v_attr_3172_, lean_object* v_env_3173_, lean_object* v_decl_3174_, lean_object* v_modIdx_x3f_3175_){
_start:
{
lean_object* v_res_3176_; 
v_res_3176_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v_inst_3171_, v_attr_3172_, v_env_3173_, v_decl_3174_, v_modIdx_x3f_3175_);
lean_dec(v_modIdx_x3f_3175_);
lean_dec_ref(v_env_3173_);
lean_dec_ref(v_attr_3172_);
return v_res_3176_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f(lean_object* v_00_u03b1_3177_, lean_object* v_inst_3178_, lean_object* v_attr_3179_, lean_object* v_env_3180_, lean_object* v_decl_3181_, lean_object* v_modIdx_x3f_3182_){
_start:
{
lean_object* v___x_3183_; 
v___x_3183_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v_inst_3178_, v_attr_3179_, v_env_3180_, v_decl_3181_, v_modIdx_x3f_3182_);
return v___x_3183_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___boxed(lean_object* v_00_u03b1_3184_, lean_object* v_inst_3185_, lean_object* v_attr_3186_, lean_object* v_env_3187_, lean_object* v_decl_3188_, lean_object* v_modIdx_x3f_3189_){
_start:
{
lean_object* v_res_3190_; 
v_res_3190_ = l_Lean_ParametricAttribute_getParam_x3f(v_00_u03b1_3184_, v_inst_3185_, v_attr_3186_, v_env_3187_, v_decl_3188_, v_modIdx_x3f_3189_);
lean_dec(v_modIdx_x3f_3189_);
lean_dec_ref(v_env_3187_);
lean_dec_ref(v_attr_3186_);
return v_res_3190_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt___redArg(lean_object* v_ext_3195_, lean_object* v_attr_3196_, lean_object* v_env_3197_, lean_object* v_decl_3198_, lean_object* v_param_3199_){
_start:
{
lean_object* v___x_3200_; 
v___x_3200_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3197_, v_decl_3198_);
if (!lean_is_scalar(v___x_3200_))
{
lean_object* v___x_3248_; uint8_t v_isShared_3249_; uint8_t v_isSharedCheck_3265_; 
lean_dec(v_param_3199_);
lean_dec_ref(v_env_3197_);
lean_dec_ref(v_ext_3195_);
v_isSharedCheck_3265_ = !lean_is_exclusive(v___x_3200_);
if (v_isSharedCheck_3265_ == 0)
{
lean_object* v_unused_3266_; 
v_unused_3266_ = lean_ctor_get(v___x_3200_, 0);
lean_dec(v_unused_3266_);
v___x_3248_ = v___x_3200_;
v_isShared_3249_ = v_isSharedCheck_3265_;
goto v_resetjp_3247_;
}
else
{
lean_dec(v___x_3200_);
v___x_3248_ = lean_box(0);
v_isShared_3249_ = v_isSharedCheck_3265_;
goto v_resetjp_3247_;
}
v_resetjp_3247_:
{
lean_object* v_toAttributeImplCore_3250_; lean_object* v_name_3251_; uint8_t v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3263_; 
v_toAttributeImplCore_3250_ = lean_ctor_get(v_attr_3196_, 0);
lean_inc_ref(v_toAttributeImplCore_3250_);
lean_dec_ref(v_attr_3196_);
v_name_3251_ = lean_ctor_get(v_toAttributeImplCore_3250_, 1);
lean_inc(v_name_3251_);
lean_dec_ref(v_toAttributeImplCore_3250_);
v___x_3252_ = 1;
v___x_3253_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0));
v___x_3254_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3251_, v___x_3252_);
v___x_3255_ = lean_string_append(v___x_3253_, v___x_3254_);
lean_dec_ref(v___x_3254_);
v___x_3256_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1));
v___x_3257_ = lean_string_append(v___x_3255_, v___x_3256_);
v___x_3258_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3198_, v___x_3252_);
v___x_3259_ = lean_string_append(v___x_3257_, v___x_3258_);
lean_dec_ref(v___x_3258_);
v___x_3260_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__3));
v___x_3261_ = lean_string_append(v___x_3259_, v___x_3260_);
if (v_isShared_3249_ == 0)
{
lean_ctor_set_tag(v___x_3248_, 0);
lean_ctor_set(v___x_3248_, 0, v___x_3261_);
v___x_3263_ = v___x_3248_;
goto v_reusejp_3262_;
}
else
{
lean_object* v_reuseFailAlloc_3264_; 
v_reuseFailAlloc_3264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3264_, 0, v___x_3261_);
v___x_3263_ = v_reuseFailAlloc_3264_;
goto v_reusejp_3262_;
}
v_reusejp_3262_:
{
return v___x_3263_;
}
}
}
else
{
lean_object* v_toEnvExtension_3201_; lean_object* v_addEntryFn_3202_; lean_object* v_asyncMode_3203_; uint8_t v_logWrites_3204_; uint8_t v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v_state_3209_; lean_object* v_snd_3210_; lean_object* v___x_3212_; uint8_t v_isShared_3213_; uint8_t v_isSharedCheck_3245_; 
v_toEnvExtension_3201_ = lean_ctor_get(v_ext_3195_, 0);
lean_inc_ref(v_toEnvExtension_3201_);
v_addEntryFn_3202_ = lean_ctor_get(v_ext_3195_, 3);
lean_inc(v_addEntryFn_3202_);
lean_dec_ref(v_ext_3195_);
v_asyncMode_3203_ = lean_ctor_get(v_toEnvExtension_3201_, 2);
lean_inc(v_asyncMode_3203_);
v_logWrites_3204_ = lean_ctor_get_uint8(v_toEnvExtension_3201_, sizeof(void*)*6);
v___x_3205_ = 0;
v___x_3206_ = lean_box(0);
v___x_3207_ = lean_obj_once(&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1, &l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1_once, _init_l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1);
v___x_3208_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3207_, v_toEnvExtension_3201_, v_env_3197_, v_asyncMode_3203_, v___x_3206_, v___x_3205_);
v_state_3209_ = lean_ctor_get(v___x_3208_, 1);
lean_inc(v_state_3209_);
lean_dec(v___x_3208_);
v_snd_3210_ = lean_ctor_get(v_state_3209_, 1);
v_isSharedCheck_3245_ = !lean_is_exclusive(v_state_3209_);
if (v_isSharedCheck_3245_ == 0)
{
lean_object* v_unused_3246_; 
v_unused_3246_ = lean_ctor_get(v_state_3209_, 0);
lean_dec(v_unused_3246_);
v___x_3212_ = v_state_3209_;
v_isShared_3213_ = v_isSharedCheck_3245_;
goto v_resetjp_3211_;
}
else
{
lean_inc(v_snd_3210_);
lean_dec(v_state_3209_);
v___x_3212_ = lean_box(0);
v_isShared_3213_ = v_isSharedCheck_3245_;
goto v_resetjp_3211_;
}
v_resetjp_3211_:
{
lean_object* v___x_3214_; 
v___x_3214_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_3210_, v_decl_3198_);
lean_dec(v_snd_3210_);
if (!lean_is_scalar(v___x_3214_))
{
lean_object* v___x_3226_; uint8_t v_isShared_3227_; uint8_t v_isSharedCheck_3243_; 
lean_del_object(v___x_3212_);
lean_dec(v_asyncMode_3203_);
lean_dec(v_addEntryFn_3202_);
lean_dec_ref(v_toEnvExtension_3201_);
lean_dec(v_param_3199_);
lean_dec_ref(v_env_3197_);
v_isSharedCheck_3243_ = !lean_is_exclusive(v___x_3214_);
if (v_isSharedCheck_3243_ == 0)
{
lean_object* v_unused_3244_; 
v_unused_3244_ = lean_ctor_get(v___x_3214_, 0);
lean_dec(v_unused_3244_);
v___x_3226_ = v___x_3214_;
v_isShared_3227_ = v_isSharedCheck_3243_;
goto v_resetjp_3225_;
}
else
{
lean_dec(v___x_3214_);
v___x_3226_ = lean_box(0);
v_isShared_3227_ = v_isSharedCheck_3243_;
goto v_resetjp_3225_;
}
v_resetjp_3225_:
{
lean_object* v_toAttributeImplCore_3228_; lean_object* v_name_3229_; uint8_t v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3241_; 
v_toAttributeImplCore_3228_ = lean_ctor_get(v_attr_3196_, 0);
lean_inc_ref(v_toAttributeImplCore_3228_);
lean_dec_ref(v_attr_3196_);
v_name_3229_ = lean_ctor_get(v_toAttributeImplCore_3228_, 1);
lean_inc(v_name_3229_);
lean_dec_ref(v_toAttributeImplCore_3228_);
v___x_3230_ = 1;
v___x_3231_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0));
v___x_3232_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3229_, v___x_3230_);
v___x_3233_ = lean_string_append(v___x_3231_, v___x_3232_);
lean_dec_ref(v___x_3232_);
v___x_3234_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1));
v___x_3235_ = lean_string_append(v___x_3233_, v___x_3234_);
v___x_3236_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3198_, v___x_3230_);
v___x_3237_ = lean_string_append(v___x_3235_, v___x_3236_);
lean_dec_ref(v___x_3236_);
v___x_3238_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__2));
v___x_3239_ = lean_string_append(v___x_3237_, v___x_3238_);
if (v_isShared_3227_ == 0)
{
lean_ctor_set_tag(v___x_3226_, 0);
lean_ctor_set(v___x_3226_, 0, v___x_3239_);
v___x_3241_ = v___x_3226_;
goto v_reusejp_3240_;
}
else
{
lean_object* v_reuseFailAlloc_3242_; 
v_reuseFailAlloc_3242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3242_, 0, v___x_3239_);
v___x_3241_ = v_reuseFailAlloc_3242_;
goto v_reusejp_3240_;
}
v_reusejp_3240_:
{
return v___x_3241_;
}
}
}
else
{
lean_object* v___x_3216_; 
lean_dec_ref(v_attr_3196_);
if (v_isShared_3213_ == 0)
{
lean_ctor_set(v___x_3212_, 1, v_param_3199_);
lean_ctor_set(v___x_3212_, 0, v_decl_3198_);
v___x_3216_ = v___x_3212_;
goto v_reusejp_3215_;
}
else
{
lean_object* v_reuseFailAlloc_3224_; 
v_reuseFailAlloc_3224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3224_, 0, v_decl_3198_);
lean_ctor_set(v_reuseFailAlloc_3224_, 1, v_param_3199_);
v___x_3216_ = v_reuseFailAlloc_3224_;
goto v_reusejp_3215_;
}
v_reusejp_3215_:
{
lean_object* v___f_3217_; uint8_t v___x_3218_; 
v___f_3217_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3217_, 0, v_addEntryFn_3202_);
lean_closure_set(v___f_3217_, 1, v___x_3216_);
v___x_3218_ = 1;
if (v_logWrites_3204_ == 0)
{
lean_object* v___x_3219_; lean_object* v___x_3220_; 
v___x_3219_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3201_, v_env_3197_, v___f_3217_, v_asyncMode_3203_, v___x_3206_, v___x_3218_);
lean_dec(v_asyncMode_3203_);
v___x_3220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3220_, 0, v___x_3219_);
return v___x_3220_;
}
else
{
lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; 
lean_inc_ref(v_toEnvExtension_3201_);
v___x_3221_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3201_, v_env_3197_);
lean_dec_ref(v_env_3197_);
v___x_3222_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3201_, v___x_3221_, v___f_3217_, v_asyncMode_3203_, v___x_3206_, v___x_3218_);
lean_dec(v_asyncMode_3203_);
v___x_3223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3223_, 0, v___x_3222_);
return v___x_3223_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt(lean_object* v_00_u03b1_3267_, lean_object* v_ext_3268_, lean_object* v_attr_3269_, lean_object* v_env_3270_, lean_object* v_decl_3271_, lean_object* v_param_3272_){
_start:
{
lean_object* v___x_3273_; 
v___x_3273_ = l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3268_, v_attr_3269_, v_env_3270_, v_decl_3271_, v_param_3272_);
return v___x_3273_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam___redArg(lean_object* v_attr_3274_, lean_object* v_env_3275_, lean_object* v_decl_3276_, lean_object* v_param_3277_){
_start:
{
lean_object* v_attr_3278_; lean_object* v_ext_3279_; lean_object* v___x_3280_; 
v_attr_3278_ = lean_ctor_get(v_attr_3274_, 0);
lean_inc_ref(v_attr_3278_);
v_ext_3279_ = lean_ctor_get(v_attr_3274_, 1);
lean_inc_ref(v_ext_3279_);
lean_dec_ref(v_attr_3274_);
v___x_3280_ = l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3279_, v_attr_3278_, v_env_3275_, v_decl_3276_, v_param_3277_);
return v___x_3280_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam(lean_object* v_00_u03b1_3281_, lean_object* v_attr_3282_, lean_object* v_env_3283_, lean_object* v_decl_3284_, lean_object* v_param_3285_){
_start:
{
lean_object* v___x_3286_; 
v___x_3286_ = l_Lean_ParametricAttribute_setParam___redArg(v_attr_3282_, v_env_3283_, v_decl_3284_, v_param_3285_);
return v___x_3286_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(lean_object* v_x_3287_, lean_object* v___y_3288_){
_start:
{
lean_object* v___x_3290_; lean_object* v___x_3291_; 
v___x_3290_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_3291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3291_, 0, v___x_3290_);
return v___x_3291_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0___boxed(lean_object* v_x_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_){
_start:
{
lean_object* v_res_3295_; 
v_res_3295_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(v_x_3292_, v___y_3293_);
lean_dec_ref(v___y_3293_);
lean_dec_ref(v_x_3292_);
return v_res_3295_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(lean_object* v_s_3296_, lean_object* v_x_3297_){
_start:
{
lean_inc(v_s_3296_);
return v_s_3296_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1___boxed(lean_object* v_s_3298_, lean_object* v_x_3299_){
_start:
{
lean_object* v_res_3300_; 
v_res_3300_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(v_s_3298_, v_x_3299_);
lean_dec_ref(v_x_3299_);
lean_dec(v_s_3298_);
return v_res_3300_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(lean_object* v_x_3301_, lean_object* v_x_3302_){
_start:
{
lean_object* v___x_3303_; 
v___x_3303_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1));
return v___x_3303_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2___boxed(lean_object* v_x_3304_, lean_object* v_x_3305_){
_start:
{
lean_object* v_res_3306_; 
v_res_3306_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(v_x_3304_, v_x_3305_);
lean_dec(v_x_3305_);
lean_dec_ref(v_x_3304_);
return v_res_3306_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3(void){
_start:
{
lean_object* v___f_3310_; lean_object* v___f_3311_; lean_object* v___f_3312_; lean_object* v___f_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; 
v___f_3310_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__3));
v___f_3311_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__2));
v___f_3312_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__1));
v___f_3313_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__0));
v___x_3314_ = lean_box(0);
v___x_3315_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_3316_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3316_, 0, v___x_3315_);
lean_ctor_set(v___x_3316_, 1, v___x_3314_);
lean_ctor_set(v___x_3316_, 2, v___f_3313_);
lean_ctor_set(v___x_3316_, 3, v___f_3312_);
lean_ctor_set(v___x_3316_, 4, v___f_3311_);
lean_ctor_set(v___x_3316_, 5, v___f_3310_);
return v___x_3316_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; 
v___x_3317_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3, &l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3_once, _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3);
v___x_3318_ = lean_box(0);
v___x_3319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3319_, 0, v___x_3318_);
lean_ctor_set(v___x_3319_, 1, v___x_3317_);
return v___x_3319_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg(){
_start:
{
lean_object* v___x_3321_; 
v___x_3321_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4, &l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4_once, _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4);
return v___x_3321_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___boxed(lean_object* v___dummy_3322_){
_start:
{
lean_object* v_res_3323_; 
v_res_3323_ = l_Lean_instInhabitedEnumAttributes_default___redArg();
return v_res_3323_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___closed__0(void){
_start:
{
lean_object* v___x_3324_; 
v___x_3324_ = l_Lean_instInhabitedEnumAttributes_default___redArg();
return v___x_3324_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default(lean_object* v_00_u03b1_3325_){
_start:
{
lean_object* v___x_3326_; 
v___x_3326_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3326_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg(){
_start:
{
lean_object* v___x_3328_; 
v___x_3328_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3328_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg___boxed(lean_object* v___dummy_3329_){
_start:
{
lean_object* v_res_3330_; 
v_res_3330_ = l_Lean_instInhabitedEnumAttributes___redArg();
return v_res_3330_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes(lean_object* v_a_3331_){
_start:
{
lean_object* v___x_3332_; 
v___x_3332_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3332_;
}
}
static lean_object* _init_l_Lean_registerEnumAttributes___auto__1(void){
_start:
{
lean_object* v___x_3333_; 
v___x_3333_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_3333_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0(lean_object* v_x_3334_){
_start:
{
lean_object* v___x_3335_; 
v___x_3335_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
return v___x_3335_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0___boxed(lean_object* v_x_3336_){
_start:
{
lean_object* v_res_3337_; 
v_res_3337_ = l_Lean_registerEnumAttributes___redArg___lam__0(v_x_3336_);
lean_dec(v_x_3336_);
return v_res_3337_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(lean_object* v_newState_3338_, lean_object* v_x_3339_, lean_object* v_x_3340_){
_start:
{
if (!lean_is_scalar(v_x_3340_))
{
lean_object* v_head_3341_; lean_object* v_tail_3342_; lean_object* v___x_3343_; 
v_head_3341_ = lean_ctor_get(v_x_3340_, 0);
lean_inc(v_head_3341_);
v_tail_3342_ = lean_ctor_get(v_x_3340_, 1);
lean_inc(v_tail_3342_);
lean_dec_ref_known(v_x_3340_, 2);
v___x_3343_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_newState_3338_, v_head_3341_);
if (lean_obj_tag(v___x_3343_) == 1)
{
lean_object* v_val_3344_; lean_object* v___x_3345_; 
v_val_3344_ = lean_ctor_get(v___x_3343_, 0);
lean_inc(v_val_3344_);
lean_dec_ref_known(v___x_3343_, 1);
v___x_3345_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_head_3341_, v_val_3344_, v_x_3339_);
v_x_3339_ = v___x_3345_;
v_x_3340_ = v_tail_3342_;
goto _start;
}
else
{
lean_dec(v___x_3343_);
lean_dec(v_head_3341_);
v_x_3340_ = v_tail_3342_;
goto _start;
}
}
else
{
return v_x_3339_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg___boxed(lean_object* v_newState_3348_, lean_object* v_x_3349_, lean_object* v_x_3350_){
_start:
{
lean_object* v_res_3351_; 
v_res_3351_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3348_, v_x_3349_, v_x_3350_);
lean_dec(v_newState_3348_);
return v_res_3351_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1(lean_object* v_x_3352_, lean_object* v_newState_3353_, lean_object* v_consts_3354_, lean_object* v_st_3355_){
_start:
{
lean_object* v___x_3356_; 
v___x_3356_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3353_, v_st_3355_, v_consts_3354_);
return v___x_3356_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1___boxed(lean_object* v_x_3357_, lean_object* v_newState_3358_, lean_object* v_consts_3359_, lean_object* v_st_3360_){
_start:
{
lean_object* v_res_3361_; 
v_res_3361_ = l_Lean_registerEnumAttributes___redArg___lam__1(v_x_3357_, v_newState_3358_, v_consts_3359_, v_st_3360_);
lean_dec(v_newState_3358_);
lean_dec(v_x_3357_);
return v_res_3361_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2(lean_object* v_s_3371_){
_start:
{
lean_object* v___x_3372_; lean_object* v___y_3374_; 
v___x_3372_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___lam__2___closed__3));
if (!lean_is_scalar(v_s_3371_))
{
lean_object* v_size_3378_; 
v_size_3378_ = lean_ctor_get(v_s_3371_, 0);
v___y_3374_ = v_size_3378_;
goto v___jp_3373_;
}
else
{
lean_object* v___x_3379_; 
v___x_3379_ = lean_unsigned_to_nat(0u);
v___y_3374_ = v___x_3379_;
goto v___jp_3373_;
}
v___jp_3373_:
{
lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; 
v___x_3375_ = l_Nat_reprFast(v___y_3374_);
v___x_3376_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3376_, 0, v___x_3375_);
v___x_3377_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3377_, 0, v___x_3372_);
lean_ctor_set(v___x_3377_, 1, v___x_3376_);
return v___x_3377_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2___boxed(lean_object* v_s_3380_){
_start:
{
lean_object* v_res_3381_; 
v_res_3381_ = l_Lean_registerEnumAttributes___redArg___lam__2(v_s_3380_);
lean_dec(v_s_3380_);
return v_res_3381_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(lean_object* v_env_3382_, lean_object* v_as_3383_, size_t v_i_3384_, size_t v_stop_3385_, lean_object* v_b_3386_){
_start:
{
lean_object* v___y_3388_; uint8_t v___x_3392_; 
v___x_3392_ = lean_usize_dec_eq(v_i_3384_, v_stop_3385_);
if (v___x_3392_ == 0)
{
lean_object* v___x_3393_; lean_object* v_fst_3394_; uint8_t v___x_3395_; lean_object* v___x_3396_; uint8_t v___x_3397_; 
v___x_3393_ = lean_array_uget_borrowed(v_as_3383_, v_i_3384_);
v_fst_3394_ = lean_ctor_get(v___x_3393_, 0);
v___x_3395_ = 1;
lean_inc_ref(v_env_3382_);
v___x_3396_ = l_Lean_Environment_setExporting(v_env_3382_, v___x_3395_);
v___x_3397_ = l_Lean_Environment_contains(v___x_3396_, v_fst_3394_, v___x_3395_);
lean_dec_ref(v___x_3396_);
if (v___x_3397_ == 0)
{
v___y_3388_ = v_b_3386_;
goto v___jp_3387_;
}
else
{
lean_object* v___x_3398_; 
lean_inc(v___x_3393_);
v___x_3398_ = lean_array_push(v_b_3386_, v___x_3393_);
v___y_3388_ = v___x_3398_;
goto v___jp_3387_;
}
}
else
{
lean_dec_ref(v_env_3382_);
return v_b_3386_;
}
v___jp_3387_:
{
size_t v___x_3389_; size_t v___x_3390_; 
v___x_3389_ = ((size_t)1ULL);
v___x_3390_ = lean_usize_add(v_i_3384_, v___x_3389_);
v_i_3384_ = v___x_3390_;
v_b_3386_ = v___y_3388_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg___boxed(lean_object* v_env_3399_, lean_object* v_as_3400_, lean_object* v_i_3401_, lean_object* v_stop_3402_, lean_object* v_b_3403_){
_start:
{
size_t v_i_boxed_3404_; size_t v_stop_boxed_3405_; lean_object* v_res_3406_; 
v_i_boxed_3404_ = lean_unbox_usize(v_i_3401_);
lean_dec(v_i_3401_);
v_stop_boxed_3405_ = lean_unbox_usize(v_stop_3402_);
lean_dec(v_stop_3402_);
v_res_3406_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3399_, v_as_3400_, v_i_boxed_3404_, v_stop_boxed_3405_, v_b_3403_);
lean_dec_ref(v_as_3400_);
return v_res_3406_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__4(lean_object* v___f_3407_, lean_object* v_env_3408_, lean_object* v_m_3409_){
_start:
{
lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___y_3413_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___y_3424_; lean_object* v___y_3425_; uint8_t v___x_3433_; 
v___x_3410_ = lean_unsigned_to_nat(0u);
v___x_3411_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_3421_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v___x_3411_, v_m_3409_);
v___x_3422_ = lean_array_get_size(v___x_3421_);
v___x_3433_ = lean_nat_dec_eq(v___x_3422_, v___x_3410_);
if (v___x_3433_ == 0)
{
lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___y_3437_; uint8_t v___x_3439_; 
v___x_3434_ = lean_unsigned_to_nat(1u);
v___x_3435_ = lean_nat_sub(v___x_3422_, v___x_3434_);
v___x_3439_ = lean_nat_dec_le(v___x_3410_, v___x_3435_);
if (v___x_3439_ == 0)
{
lean_inc(v___x_3435_);
v___y_3437_ = v___x_3435_;
goto v___jp_3436_;
}
else
{
v___y_3437_ = v___x_3410_;
goto v___jp_3436_;
}
v___jp_3436_:
{
uint8_t v___x_3438_; 
v___x_3438_ = lean_nat_dec_le(v___y_3437_, v___x_3435_);
if (v___x_3438_ == 0)
{
lean_dec(v___x_3435_);
lean_inc(v___y_3437_);
v___y_3424_ = v___y_3437_;
v___y_3425_ = v___y_3437_;
goto v___jp_3423_;
}
else
{
v___y_3424_ = v___y_3437_;
v___y_3425_ = v___x_3435_;
goto v___jp_3423_;
}
}
}
else
{
lean_dec_ref(v___f_3407_);
v___y_3413_ = v___x_3421_;
goto v___jp_3412_;
}
v___jp_3412_:
{
lean_object* v___x_3414_; uint8_t v___x_3415_; 
v___x_3414_ = lean_array_get_size(v___y_3413_);
v___x_3415_ = lean_nat_dec_lt(v___x_3410_, v___x_3414_);
if (v___x_3415_ == 0)
{
lean_object* v___x_3416_; 
lean_dec_ref(v_env_3408_);
v___x_3416_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3416_, 0, v___x_3411_);
lean_ctor_set(v___x_3416_, 1, v___x_3411_);
lean_ctor_set(v___x_3416_, 2, v___y_3413_);
return v___x_3416_;
}
else
{
size_t v___x_3417_; size_t v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; 
v___x_3417_ = ((size_t)0ULL);
v___x_3418_ = lean_usize_of_nat(v___x_3414_);
v___x_3419_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3408_, v___y_3413_, v___x_3417_, v___x_3418_, v___x_3411_);
lean_inc_ref(v___x_3419_);
v___x_3420_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3420_, 0, v___x_3419_);
lean_ctor_set(v___x_3420_, 1, v___x_3419_);
lean_ctor_set(v___x_3420_, 2, v___y_3413_);
return v___x_3420_;
}
}
v___jp_3423_:
{
size_t v___x_3426_; lean_object* v___x_3427_; uint8_t v___x_3428_; 
v___x_3426_ = lean_usize_of_nat(v___x_3422_);
v___x_3427_ = lean_usize_to_nat(v___x_3426_);
v___x_3428_ = lean_nat_dec_eq(v___x_3427_, v___x_3422_);
lean_dec(v___x_3427_);
if (v___x_3428_ == 0)
{
lean_object* v___x_3429_; 
v___x_3429_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3407_, v___x_3422_, v___x_3421_, v___y_3424_, v___y_3425_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3425_);
v___y_3413_ = v___x_3429_;
goto v___jp_3412_;
}
else
{
size_t v_lo_3430_; size_t v_hi_3431_; lean_object* v___x_3432_; 
lean_dec_ref(v___f_3407_);
v_lo_3430_ = lean_usize_of_nat(v___y_3424_);
lean_dec(v___y_3424_);
v_hi_3431_ = lean_usize_of_nat(v___y_3425_);
lean_dec(v___y_3425_);
v___x_3432_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v___x_3421_, v_lo_3430_, v_hi_3431_, v_lo_3430_, v_lo_3430_);
v___y_3413_ = v___x_3432_;
goto v___jp_3412_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__4___boxed(lean_object* v___f_3440_, lean_object* v_env_3441_, lean_object* v_m_3442_){
_start:
{
lean_object* v_res_3443_; 
v_res_3443_ = l_Lean_registerEnumAttributes___redArg___lam__4(v___f_3440_, v_env_3441_, v_m_3442_);
lean_dec(v_m_3442_);
return v_res_3443_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3(lean_object* v_s_3444_, lean_object* v_p_3445_){
_start:
{
lean_object* v_fst_3446_; lean_object* v_snd_3447_; lean_object* v___x_3448_; 
v_fst_3446_ = lean_ctor_get(v_p_3445_, 0);
lean_inc(v_fst_3446_);
v_snd_3447_ = lean_ctor_get(v_p_3445_, 1);
lean_inc(v_snd_3447_);
lean_dec_ref(v_p_3445_);
v___x_3448_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_3446_, v_snd_3447_, v_s_3444_);
return v___x_3448_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6(lean_object* v___x_3449_, lean_object* v_x_3450_, lean_object* v_x_3451_){
_start:
{
lean_object* v___x_3453_; 
v___x_3453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3453_, 0, v___x_3449_);
return v___x_3453_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6___boxed(lean_object* v___x_3454_, lean_object* v_x_3455_, lean_object* v_x_3456_, lean_object* v___y_3457_){
_start:
{
lean_object* v_res_3458_; 
v_res_3458_ = l_Lean_registerEnumAttributes___redArg___lam__6(v___x_3454_, v_x_3455_, v_x_3456_);
lean_dec_ref(v_x_3456_);
lean_dec_ref(v_x_3455_);
return v_res_3458_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3(lean_object* v_as_3459_){
_start:
{
if (!lean_is_scalar(v_as_3459_))
{
lean_object* v_head_3463_; lean_object* v_tail_3464_; lean_object* v___x_3465_; 
v_head_3463_ = lean_ctor_get(v_as_3459_, 0);
lean_inc(v_head_3463_);
v_tail_3464_ = lean_ctor_get(v_as_3459_, 1);
lean_inc(v_tail_3464_);
lean_dec_ref_known(v_as_3459_, 2);
v___x_3465_ = l_Lean_registerBuiltinAttribute(v_head_3463_);
if (lean_ptr_tag(v___x_3465_) == 0)
{
lean_dec_ref_known(v___x_3465_, 1);
v_as_3459_ = v_tail_3464_;
goto _start;
}
else
{
lean_dec(v_tail_3464_);
return v___x_3465_;
}
}
else
{
lean_object* v___x_3461_; lean_object* v___x_3462_; 
v___x_3461_ = lean_box(0);
v___x_3462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3462_, 0, v___x_3461_);
return v___x_3462_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3___boxed(lean_object* v_as_3467_, lean_object* v___y_3468_){
_start:
{
lean_object* v_res_3469_; 
v_res_3469_ = l_List_forM___at___00Lean_registerEnumAttributes_spec__3(v_as_3467_);
return v_res_3469_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0(lean_object* v_addEntryFn_3470_, lean_object* v___x_3471_, lean_object* v_s_3472_){
_start:
{
lean_object* v_importedEntries_3473_; lean_object* v_state_3474_; lean_object* v___x_3476_; uint8_t v_isShared_3477_; uint8_t v_isSharedCheck_3482_; 
v_importedEntries_3473_ = lean_ctor_get(v_s_3472_, 0);
v_state_3474_ = lean_ctor_get(v_s_3472_, 1);
v_isSharedCheck_3482_ = !lean_is_exclusive(v_s_3472_);
if (v_isSharedCheck_3482_ == 0)
{
v___x_3476_ = v_s_3472_;
v_isShared_3477_ = v_isSharedCheck_3482_;
goto v_resetjp_3475_;
}
else
{
lean_inc(v_state_3474_);
lean_inc(v_importedEntries_3473_);
lean_dec(v_s_3472_);
v___x_3476_ = lean_box(0);
v_isShared_3477_ = v_isSharedCheck_3482_;
goto v_resetjp_3475_;
}
v_resetjp_3475_:
{
lean_object* v_state_3478_; lean_object* v___x_3480_; 
v_state_3478_ = lean_apply_2(v_addEntryFn_3470_, v_state_3474_, v___x_3471_);
if (v_isShared_3477_ == 0)
{
lean_ctor_set(v___x_3476_, 1, v_state_3478_);
v___x_3480_ = v___x_3476_;
goto v_reusejp_3479_;
}
else
{
lean_object* v_reuseFailAlloc_3481_; 
v_reuseFailAlloc_3481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3481_, 0, v_importedEntries_3473_);
lean_ctor_set(v_reuseFailAlloc_3481_, 1, v_state_3478_);
v___x_3480_ = v_reuseFailAlloc_3481_;
goto v_reusejp_3479_;
}
v_reusejp_3479_:
{
return v___x_3480_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(lean_object* v_validate_3483_, lean_object* v_snd_3484_, lean_object* v_a_3485_, lean_object* v_fst_3486_, lean_object* v_decl_3487_, lean_object* v_stx_3488_, uint8_t v_kind_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_){
_start:
{
lean_object* v___y_3494_; lean_object* v_nextMacroScope_3495_; lean_object* v_ngen_3496_; lean_object* v_auxDeclNGen_3497_; lean_object* v_traceState_3498_; lean_object* v_recordedDeps_3499_; lean_object* v_messages_3500_; lean_object* v_infoState_3501_; lean_object* v_snapshotTasks_3502_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3510_; lean_object* v___y_3511_; lean_object* v___x_3539_; 
v___x_3539_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_3488_, v___y_3490_, v___y_3491_);
if (lean_ptr_tag(v___x_3539_) == 0)
{
uint8_t v___x_3540_; uint8_t v___x_3541_; 
lean_dec_ref_known(v___x_3539_, 1);
v___x_3540_ = 0;
v___x_3541_ = l_Lean_instBEqAttributeKind_beq(v_kind_3489_, v___x_3540_);
if (v___x_3541_ == 0)
{
lean_object* v___x_3542_; 
lean_dec(v_decl_3487_);
lean_dec_ref(v_a_3485_);
lean_dec(v_snd_3484_);
lean_dec_ref(v_validate_3483_);
v___x_3542_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_fst_3486_, v_kind_3489_, v___y_3490_, v___y_3491_);
return v___x_3542_;
}
else
{
goto v___jp_3534_;
}
}
else
{
lean_dec(v_decl_3487_);
lean_dec(v_fst_3486_);
lean_dec_ref(v_a_3485_);
lean_dec(v_snd_3484_);
lean_dec_ref(v_validate_3483_);
return v___x_3539_;
}
v___jp_3493_:
{
lean_object* v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; 
v___x_3505_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_3506_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3506_, 0, v___y_3504_);
lean_ctor_set(v___x_3506_, 1, v_nextMacroScope_3495_);
lean_ctor_set(v___x_3506_, 2, v_ngen_3496_);
lean_ctor_set(v___x_3506_, 3, v_auxDeclNGen_3497_);
lean_ctor_set(v___x_3506_, 4, v_traceState_3498_);
lean_ctor_set(v___x_3506_, 5, v___x_3505_);
lean_ctor_set(v___x_3506_, 6, v_recordedDeps_3499_);
lean_ctor_set(v___x_3506_, 7, v_messages_3500_);
lean_ctor_set(v___x_3506_, 8, v_infoState_3501_);
lean_ctor_set(v___x_3506_, 9, v_snapshotTasks_3502_);
v___x_3507_ = lean_st_ref_put(v___y_3503_, v___x_3506_);
v___x_3508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3508_, 0, v___y_3494_);
return v___x_3508_;
}
v___jp_3509_:
{
lean_object* v___x_3512_; 
lean_inc(v___y_3511_);
lean_inc_ref(v___y_3510_);
lean_inc(v_snd_3484_);
lean_inc(v_decl_3487_);
v___x_3512_ = lean_apply_5(v_validate_3483_, v_decl_3487_, v_snd_3484_, v___y_3510_, v___y_3511_, lean_box(0));
if (lean_ptr_tag(v___x_3512_) == 0)
{
lean_object* v___x_3513_; lean_object* v_toEnvExtension_3514_; lean_object* v_env_3515_; lean_object* v_nextMacroScope_3516_; lean_object* v_ngen_3517_; lean_object* v_auxDeclNGen_3518_; lean_object* v_traceState_3519_; lean_object* v_recordedDeps_3520_; lean_object* v_messages_3521_; lean_object* v_infoState_3522_; lean_object* v_snapshotTasks_3523_; lean_object* v_addEntryFn_3524_; lean_object* v_asyncMode_3525_; uint8_t v_logWrites_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___f_3529_; uint8_t v___x_3530_; 
lean_dec_ref_known(v___x_3512_, 1);
v___x_3513_ = lean_st_ref_take(v___y_3511_);
v_toEnvExtension_3514_ = lean_ctor_get(v_a_3485_, 0);
lean_inc_ref(v_toEnvExtension_3514_);
v_env_3515_ = lean_ctor_get(v___x_3513_, 0);
lean_inc_ref(v_env_3515_);
v_nextMacroScope_3516_ = lean_ctor_get(v___x_3513_, 1);
lean_inc(v_nextMacroScope_3516_);
v_ngen_3517_ = lean_ctor_get(v___x_3513_, 2);
lean_inc_ref(v_ngen_3517_);
v_auxDeclNGen_3518_ = lean_ctor_get(v___x_3513_, 3);
lean_inc_ref(v_auxDeclNGen_3518_);
v_traceState_3519_ = lean_ctor_get(v___x_3513_, 4);
lean_inc_ref(v_traceState_3519_);
v_recordedDeps_3520_ = lean_ctor_get(v___x_3513_, 6);
lean_inc_ref(v_recordedDeps_3520_);
v_messages_3521_ = lean_ctor_get(v___x_3513_, 7);
lean_inc_ref(v_messages_3521_);
v_infoState_3522_ = lean_ctor_get(v___x_3513_, 8);
lean_inc_ref(v_infoState_3522_);
v_snapshotTasks_3523_ = lean_ctor_get(v___x_3513_, 9);
lean_inc_ref(v_snapshotTasks_3523_);
lean_dec(v___x_3513_);
v_addEntryFn_3524_ = lean_ctor_get(v_a_3485_, 3);
lean_inc(v_addEntryFn_3524_);
lean_dec_ref(v_a_3485_);
v_asyncMode_3525_ = lean_ctor_get(v_toEnvExtension_3514_, 2);
lean_inc(v_asyncMode_3525_);
v_logWrites_3526_ = lean_ctor_get_uint8(v_toEnvExtension_3514_, sizeof(void*)*6);
v___x_3527_ = lean_box(0);
lean_inc(v_decl_3487_);
v___x_3528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3528_, 0, v_decl_3487_);
lean_ctor_set(v___x_3528_, 1, v_snd_3484_);
v___f_3529_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3529_, 0, v_addEntryFn_3524_);
lean_closure_set(v___f_3529_, 1, v___x_3528_);
v___x_3530_ = 1;
if (v_logWrites_3526_ == 0)
{
lean_object* v___x_3531_; 
v___x_3531_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3514_, v_env_3515_, v___f_3529_, v_asyncMode_3525_, v_decl_3487_, v___x_3530_);
lean_dec(v_asyncMode_3525_);
v___y_3494_ = v___x_3527_;
v_nextMacroScope_3495_ = v_nextMacroScope_3516_;
v_ngen_3496_ = v_ngen_3517_;
v_auxDeclNGen_3497_ = v_auxDeclNGen_3518_;
v_traceState_3498_ = v_traceState_3519_;
v_recordedDeps_3499_ = v_recordedDeps_3520_;
v_messages_3500_ = v_messages_3521_;
v_infoState_3501_ = v_infoState_3522_;
v_snapshotTasks_3502_ = v_snapshotTasks_3523_;
v___y_3503_ = v___y_3511_;
v___y_3504_ = v___x_3531_;
goto v___jp_3493_;
}
else
{
lean_object* v___x_3532_; lean_object* v___x_3533_; 
lean_inc_ref(v_toEnvExtension_3514_);
v___x_3532_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3514_, v_env_3515_);
lean_dec_ref(v_env_3515_);
v___x_3533_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3514_, v___x_3532_, v___f_3529_, v_asyncMode_3525_, v_decl_3487_, v___x_3530_);
lean_dec(v_asyncMode_3525_);
v___y_3494_ = v___x_3527_;
v_nextMacroScope_3495_ = v_nextMacroScope_3516_;
v_ngen_3496_ = v_ngen_3517_;
v_auxDeclNGen_3497_ = v_auxDeclNGen_3518_;
v_traceState_3498_ = v_traceState_3519_;
v_recordedDeps_3499_ = v_recordedDeps_3520_;
v_messages_3500_ = v_messages_3521_;
v_infoState_3501_ = v_infoState_3522_;
v_snapshotTasks_3502_ = v_snapshotTasks_3523_;
v___y_3503_ = v___y_3511_;
v___y_3504_ = v___x_3533_;
goto v___jp_3493_;
}
}
else
{
lean_dec(v_decl_3487_);
lean_dec_ref(v_a_3485_);
lean_dec(v_snd_3484_);
return v___x_3512_;
}
}
v___jp_3534_:
{
lean_object* v___x_3535_; lean_object* v_env_3536_; lean_object* v___x_3537_; 
v___x_3535_ = lean_st_ref_get(v___y_3491_);
v_env_3536_ = lean_ctor_get(v___x_3535_, 0);
lean_inc_ref(v_env_3536_);
lean_dec(v___x_3535_);
v___x_3537_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3536_, v_decl_3487_);
lean_dec_ref(v_env_3536_);
if (!lean_is_scalar(v___x_3537_))
{
lean_object* v___x_3538_; 
lean_dec_ref_known(v___x_3537_, 1);
lean_dec_ref(v_a_3485_);
lean_dec(v_snd_3484_);
lean_dec_ref(v_validate_3483_);
v___x_3538_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_fst_3486_, v_decl_3487_, v___y_3490_, v___y_3491_);
return v___x_3538_;
}
else
{
lean_dec(v_fst_3486_);
v___y_3510_ = v___y_3490_;
v___y_3511_ = v___y_3491_;
goto v___jp_3509_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed(lean_object* v_validate_3543_, lean_object* v_snd_3544_, lean_object* v_a_3545_, lean_object* v_fst_3546_, lean_object* v_decl_3547_, lean_object* v_stx_3548_, lean_object* v_kind_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_){
_start:
{
uint8_t v_kind_boxed_3553_; lean_object* v_res_3554_; 
v_kind_boxed_3553_ = lean_unbox(v_kind_3549_);
v_res_3554_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(v_validate_3543_, v_snd_3544_, v_a_3545_, v_fst_3546_, v_decl_3547_, v_stx_3548_, v_kind_boxed_3553_, v___y_3550_, v___y_3551_);
lean_dec(v___y_3551_);
lean_dec_ref(v___y_3550_);
return v_res_3554_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(lean_object* v_fst_3555_, lean_object* v_decl_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_){
_start:
{
lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; 
v___x_3560_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_3561_ = l_Lean_MessageData_ofName(v_fst_3555_);
v___x_3562_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3562_, 0, v___x_3560_);
lean_ctor_set(v___x_3562_, 1, v___x_3561_);
v___x_3563_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_3564_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3564_, 0, v___x_3562_);
lean_ctor_set(v___x_3564_, 1, v___x_3563_);
v___x_3565_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_3564_, v___y_3557_, v___y_3558_);
return v___x_3565_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1___boxed(lean_object* v_fst_3566_, lean_object* v_decl_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_){
_start:
{
lean_object* v_res_3571_; 
v_res_3571_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(v_fst_3566_, v_decl_3567_, v___y_3568_, v___y_3569_);
lean_dec(v___y_3569_);
lean_dec_ref(v___y_3568_);
lean_dec(v_decl_3567_);
return v_res_3571_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(lean_object* v_validate_3572_, lean_object* v_a_3573_, lean_object* v_ref_3574_, uint8_t v_applicationTime_3575_, lean_object* v_a_3576_, lean_object* v_a_3577_){
_start:
{
if (!lean_is_scalar(v_a_3576_))
{
lean_object* v_head_3579_; lean_object* v_snd_3580_; lean_object* v_tail_3581_; lean_object* v___x_3583_; uint8_t v_isShared_3584_; uint8_t v_isSharedCheck_3597_; 
v_head_3579_ = lean_ctor_get(v_a_3576_, 0);
lean_inc(v_head_3579_);
v_snd_3580_ = lean_ctor_get(v_head_3579_, 1);
lean_inc(v_snd_3580_);
v_tail_3581_ = lean_ctor_get(v_a_3576_, 1);
v_isSharedCheck_3597_ = !lean_is_exclusive(v_a_3576_);
if (v_isSharedCheck_3597_ == 0)
{
lean_object* v_unused_3598_; 
v_unused_3598_ = lean_ctor_get(v_a_3576_, 0);
lean_dec(v_unused_3598_);
v___x_3583_ = v_a_3576_;
v_isShared_3584_ = v_isSharedCheck_3597_;
goto v_resetjp_3582_;
}
else
{
lean_inc(v_tail_3581_);
lean_dec(v_a_3576_);
v___x_3583_ = lean_box(0);
v_isShared_3584_ = v_isSharedCheck_3597_;
goto v_resetjp_3582_;
}
v_resetjp_3582_:
{
lean_object* v_fst_3585_; lean_object* v_fst_3586_; lean_object* v_snd_3587_; lean_object* v___f_3588_; lean_object* v___f_3589_; lean_object* v___f_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3594_; 
v_fst_3585_ = lean_ctor_get(v_head_3579_, 0);
lean_inc_n(v_fst_3585_, 3);
lean_dec(v_head_3579_);
v_fst_3586_ = lean_ctor_get(v_snd_3580_, 0);
lean_inc(v_fst_3586_);
v_snd_3587_ = lean_ctor_get(v_snd_3580_, 1);
lean_inc(v_snd_3587_);
lean_dec(v_snd_3580_);
v___f_3588_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
v___f_3589_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_3589_, 0, v_fst_3585_);
lean_inc_ref(v_a_3573_);
lean_inc_ref(v_validate_3572_);
v___f_3590_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed), 10, 4);
lean_closure_set(v___f_3590_, 0, v_validate_3572_);
lean_closure_set(v___f_3590_, 1, v_snd_3587_);
lean_closure_set(v___f_3590_, 2, v_a_3573_);
lean_closure_set(v___f_3590_, 3, v_fst_3585_);
lean_inc(v_ref_3574_);
v___x_3591_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3591_, 0, v_ref_3574_);
lean_ctor_set(v___x_3591_, 1, v_fst_3585_);
lean_ctor_set(v___x_3591_, 2, v_fst_3586_);
lean_ctor_set_uint8(v___x_3591_, sizeof(void*)*3, v_applicationTime_3575_);
v___x_3592_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3592_, 0, v___x_3591_);
lean_ctor_set(v___x_3592_, 1, v___f_3590_);
lean_ctor_set(v___x_3592_, 2, v___f_3589_);
lean_ctor_set(v___x_3592_, 3, v___f_3588_);
if (v_isShared_3584_ == 0)
{
lean_ctor_set(v___x_3583_, 1, v_a_3577_);
lean_ctor_set(v___x_3583_, 0, v___x_3592_);
v___x_3594_ = v___x_3583_;
goto v_reusejp_3593_;
}
else
{
lean_object* v_reuseFailAlloc_3596_; 
v_reuseFailAlloc_3596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3596_, 0, v___x_3592_);
lean_ctor_set(v_reuseFailAlloc_3596_, 1, v_a_3577_);
v___x_3594_ = v_reuseFailAlloc_3596_;
goto v_reusejp_3593_;
}
v_reusejp_3593_:
{
v_a_3576_ = v_tail_3581_;
v_a_3577_ = v___x_3594_;
goto _start;
}
}
}
else
{
lean_object* v___x_3578_; 
lean_dec(v_ref_3574_);
lean_dec_ref(v_a_3573_);
lean_dec_ref(v_validate_3572_);
v___x_3578_ = l_List_reverse___redArg(v_a_3577_);
return v___x_3578_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___boxed(lean_object* v_validate_3599_, lean_object* v_a_3600_, lean_object* v_ref_3601_, lean_object* v_applicationTime_3602_, lean_object* v_a_3603_, lean_object* v_a_3604_){
_start:
{
uint8_t v_applicationTime_boxed_3605_; lean_object* v_res_3606_; 
v_applicationTime_boxed_3605_ = lean_unbox(v_applicationTime_3602_);
v_res_3606_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3599_, v_a_3600_, v_ref_3601_, v_applicationTime_boxed_3605_, v_a_3603_, v_a_3604_);
return v_res_3606_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg(lean_object* v_attrDescrs_3621_, lean_object* v_validate_3622_, uint8_t v_applicationTime_3623_, lean_object* v_ref_3624_){
_start:
{
lean_object* v___f_3626_; lean_object* v___f_3627_; lean_object* v___f_3628_; lean_object* v___f_3629_; lean_object* v___f_3630_; lean_object* v___f_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; uint8_t v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; 
v___f_3626_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__0));
v___f_3627_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__2));
v___f_3628_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__3));
v___f_3629_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__4));
v___f_3630_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__5));
v___f_3631_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__6));
v___x_3632_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__7));
v___x_3633_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__8));
v___x_3634_ = 0;
lean_inc(v_ref_3624_);
v___x_3635_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_3635_, 0, v_ref_3624_);
lean_ctor_set(v___x_3635_, 1, v___f_3630_);
lean_ctor_set(v___x_3635_, 2, v___f_3631_);
lean_ctor_set(v___x_3635_, 3, v___f_3629_);
lean_ctor_set(v___x_3635_, 4, v___f_3628_);
lean_ctor_set(v___x_3635_, 5, v___f_3627_);
lean_ctor_set(v___x_3635_, 6, v___x_3632_);
lean_ctor_set(v___x_3635_, 7, v___x_3633_);
lean_ctor_set_uint8(v___x_3635_, sizeof(void*)*8, v___x_3634_);
lean_ctor_set_uint8(v___x_3635_, sizeof(void*)*8 + 1, v___x_3634_);
v___x_3636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3636_, 0, v___x_3635_);
lean_ctor_set(v___x_3636_, 1, v___f_3626_);
v___x_3637_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_3636_);
if (lean_ptr_tag(v___x_3637_) == 0)
{
lean_object* v_a_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; 
v_a_3638_ = lean_ctor_get(v___x_3637_, 0);
lean_inc_n(v_a_3638_, 2);
lean_dec_ref_known(v___x_3637_, 1);
v___x_3639_ = lean_box(0);
v___x_3640_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3622_, v_a_3638_, v_ref_3624_, v_applicationTime_3623_, v_attrDescrs_3621_, v___x_3639_);
lean_inc(v___x_3640_);
v___x_3641_ = l_List_forM___at___00Lean_registerEnumAttributes_spec__3(v___x_3640_);
if (lean_ptr_tag(v___x_3641_) == 0)
{
lean_object* v___x_3643_; uint8_t v_isShared_3644_; uint8_t v_isSharedCheck_3649_; 
v_isSharedCheck_3649_ = !lean_is_exclusive(v___x_3641_);
if (v_isSharedCheck_3649_ == 0)
{
lean_object* v_unused_3650_; 
v_unused_3650_ = lean_ctor_get(v___x_3641_, 0);
lean_dec(v_unused_3650_);
v___x_3643_ = v___x_3641_;
v_isShared_3644_ = v_isSharedCheck_3649_;
goto v_resetjp_3642_;
}
else
{
lean_dec(v___x_3641_);
v___x_3643_ = lean_box(0);
v_isShared_3644_ = v_isSharedCheck_3649_;
goto v_resetjp_3642_;
}
v_resetjp_3642_:
{
lean_object* v___x_3645_; lean_object* v___x_3647_; 
v___x_3645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3645_, 0, v___x_3640_);
lean_ctor_set(v___x_3645_, 1, v_a_3638_);
if (v_isShared_3644_ == 0)
{
lean_ctor_set(v___x_3643_, 0, v___x_3645_);
v___x_3647_ = v___x_3643_;
goto v_reusejp_3646_;
}
else
{
lean_object* v_reuseFailAlloc_3648_; 
v_reuseFailAlloc_3648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3648_, 0, v___x_3645_);
v___x_3647_ = v_reuseFailAlloc_3648_;
goto v_reusejp_3646_;
}
v_reusejp_3646_:
{
return v___x_3647_;
}
}
}
else
{
lean_object* v_a_3651_; lean_object* v___x_3653_; uint8_t v_isShared_3654_; uint8_t v_isSharedCheck_3658_; 
lean_dec(v___x_3640_);
lean_dec(v_a_3638_);
v_a_3651_ = lean_ctor_get(v___x_3641_, 0);
v_isSharedCheck_3658_ = !lean_is_exclusive(v___x_3641_);
if (v_isSharedCheck_3658_ == 0)
{
v___x_3653_ = v___x_3641_;
v_isShared_3654_ = v_isSharedCheck_3658_;
goto v_resetjp_3652_;
}
else
{
lean_inc(v_a_3651_);
lean_dec(v___x_3641_);
v___x_3653_ = lean_box(0);
v_isShared_3654_ = v_isSharedCheck_3658_;
goto v_resetjp_3652_;
}
v_resetjp_3652_:
{
lean_object* v___x_3656_; 
if (v_isShared_3654_ == 0)
{
v___x_3656_ = v___x_3653_;
goto v_reusejp_3655_;
}
else
{
lean_object* v_reuseFailAlloc_3657_; 
v_reuseFailAlloc_3657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3657_, 0, v_a_3651_);
v___x_3656_ = v_reuseFailAlloc_3657_;
goto v_reusejp_3655_;
}
v_reusejp_3655_:
{
return v___x_3656_;
}
}
}
}
else
{
lean_object* v_a_3659_; lean_object* v___x_3661_; uint8_t v_isShared_3662_; uint8_t v_isSharedCheck_3666_; 
lean_dec(v_ref_3624_);
lean_dec_ref(v_validate_3622_);
lean_dec(v_attrDescrs_3621_);
v_a_3659_ = lean_ctor_get(v___x_3637_, 0);
v_isSharedCheck_3666_ = !lean_is_exclusive(v___x_3637_);
if (v_isSharedCheck_3666_ == 0)
{
v___x_3661_ = v___x_3637_;
v_isShared_3662_ = v_isSharedCheck_3666_;
goto v_resetjp_3660_;
}
else
{
lean_inc(v_a_3659_);
lean_dec(v___x_3637_);
v___x_3661_ = lean_box(0);
v_isShared_3662_ = v_isSharedCheck_3666_;
goto v_resetjp_3660_;
}
v_resetjp_3660_:
{
lean_object* v___x_3664_; 
if (v_isShared_3662_ == 0)
{
v___x_3664_ = v___x_3661_;
goto v_reusejp_3663_;
}
else
{
lean_object* v_reuseFailAlloc_3665_; 
v_reuseFailAlloc_3665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3665_, 0, v_a_3659_);
v___x_3664_ = v_reuseFailAlloc_3665_;
goto v_reusejp_3663_;
}
v_reusejp_3663_:
{
return v___x_3664_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___boxed(lean_object* v_attrDescrs_3667_, lean_object* v_validate_3668_, lean_object* v_applicationTime_3669_, lean_object* v_ref_3670_, lean_object* v_a_3671_){
_start:
{
uint8_t v_applicationTime_boxed_3672_; lean_object* v_res_3673_; 
v_applicationTime_boxed_3672_ = lean_unbox(v_applicationTime_3669_);
v_res_3673_ = l_Lean_registerEnumAttributes___redArg(v_attrDescrs_3667_, v_validate_3668_, v_applicationTime_boxed_3672_, v_ref_3670_);
return v_res_3673_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes(lean_object* v_00_u03b1_3674_, lean_object* v_attrDescrs_3675_, lean_object* v_validate_3676_, uint8_t v_applicationTime_3677_, lean_object* v_ref_3678_){
_start:
{
lean_object* v___x_3680_; 
v___x_3680_ = l_Lean_registerEnumAttributes___redArg(v_attrDescrs_3675_, v_validate_3676_, v_applicationTime_3677_, v_ref_3678_);
return v___x_3680_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___boxed(lean_object* v_00_u03b1_3681_, lean_object* v_attrDescrs_3682_, lean_object* v_validate_3683_, lean_object* v_applicationTime_3684_, lean_object* v_ref_3685_, lean_object* v_a_3686_){
_start:
{
uint8_t v_applicationTime_boxed_3687_; lean_object* v_res_3688_; 
v_applicationTime_boxed_3687_ = lean_unbox(v_applicationTime_3684_);
v_res_3688_ = l_Lean_registerEnumAttributes(v_00_u03b1_3681_, v_attrDescrs_3682_, v_validate_3683_, v_applicationTime_boxed_3687_, v_ref_3685_);
return v_res_3688_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(lean_object* v_00_u03b1_3689_, lean_object* v_env_3690_, lean_object* v_as_3691_, size_t v_i_3692_, size_t v_stop_3693_, lean_object* v_b_3694_){
_start:
{
lean_object* v___x_3695_; 
v___x_3695_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3690_, v_as_3691_, v_i_3692_, v_stop_3693_, v_b_3694_);
return v___x_3695_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___boxed(lean_object* v_00_u03b1_3696_, lean_object* v_env_3697_, lean_object* v_as_3698_, lean_object* v_i_3699_, lean_object* v_stop_3700_, lean_object* v_b_3701_){
_start:
{
size_t v_i_boxed_3702_; size_t v_stop_boxed_3703_; lean_object* v_res_3704_; 
v_i_boxed_3702_ = lean_unbox_usize(v_i_3699_);
lean_dec(v_i_3699_);
v_stop_boxed_3703_ = lean_unbox_usize(v_stop_3700_);
lean_dec(v_stop_3700_);
v_res_3704_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(v_00_u03b1_3696_, v_env_3697_, v_as_3698_, v_i_boxed_3702_, v_stop_boxed_3703_, v_b_3701_);
lean_dec_ref(v_as_3698_);
return v_res_3704_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(lean_object* v_00_u03b1_3705_, lean_object* v_newState_3706_, lean_object* v_x_3707_, lean_object* v_x_3708_){
_start:
{
lean_object* v___x_3709_; 
v___x_3709_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3706_, v_x_3707_, v_x_3708_);
return v___x_3709_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___boxed(lean_object* v_00_u03b1_3710_, lean_object* v_newState_3711_, lean_object* v_x_3712_, lean_object* v_x_3713_){
_start:
{
lean_object* v_res_3714_; 
v_res_3714_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(v_00_u03b1_3710_, v_newState_3711_, v_x_3712_, v_x_3713_);
lean_dec(v_newState_3711_);
return v_res_3714_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(lean_object* v_00_u03b1_3715_, lean_object* v_validate_3716_, lean_object* v_a_3717_, lean_object* v_ref_3718_, uint8_t v_applicationTime_3719_, lean_object* v_a_3720_, lean_object* v_a_3721_){
_start:
{
lean_object* v___x_3722_; 
v___x_3722_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3716_, v_a_3717_, v_ref_3718_, v_applicationTime_3719_, v_a_3720_, v_a_3721_);
return v___x_3722_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___boxed(lean_object* v_00_u03b1_3723_, lean_object* v_validate_3724_, lean_object* v_a_3725_, lean_object* v_ref_3726_, lean_object* v_applicationTime_3727_, lean_object* v_a_3728_, lean_object* v_a_3729_){
_start:
{
uint8_t v_applicationTime_boxed_3730_; lean_object* v_res_3731_; 
v_applicationTime_boxed_3730_ = lean_unbox(v_applicationTime_3727_);
v_res_3731_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(v_00_u03b1_3723_, v_validate_3724_, v_a_3725_, v_ref_3726_, v_applicationTime_boxed_3730_, v_a_3728_, v_a_3729_);
return v_res_3731_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___redArg(lean_object* v_inst_3732_, lean_object* v_attr_3733_, lean_object* v_env_3734_, lean_object* v_decl_3735_){
_start:
{
lean_object* v___x_3736_; lean_object* v___x_3737_; 
v___x_3736_ = lean_box(1);
v___x_3737_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3734_, v_decl_3735_);
if (!lean_is_scalar(v___x_3737_))
{
lean_object* v_val_3746_; lean_object* v_ext_3747_; lean_object* v___x_3749_; uint8_t v_isShared_3750_; uint8_t v_isSharedCheck_3777_; 
v_val_3746_ = lean_ctor_get(v___x_3737_, 0);
lean_inc(v_val_3746_);
lean_dec_ref_known(v___x_3737_, 1);
v_ext_3747_ = lean_ctor_get(v_attr_3733_, 1);
v_isSharedCheck_3777_ = !lean_is_exclusive(v_attr_3733_);
if (v_isSharedCheck_3777_ == 0)
{
lean_object* v_unused_3778_; 
v_unused_3778_ = lean_ctor_get(v_attr_3733_, 0);
lean_dec(v_unused_3778_);
v___x_3749_ = v_attr_3733_;
v_isShared_3750_ = v_isSharedCheck_3777_;
goto v_resetjp_3748_;
}
else
{
lean_inc(v_ext_3747_);
lean_dec(v_attr_3733_);
v___x_3749_ = lean_box(0);
v_isShared_3750_ = v_isSharedCheck_3777_;
goto v_resetjp_3748_;
}
v_resetjp_3748_:
{
uint8_t v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; uint8_t v___x_3755_; 
v___x_3751_ = 0;
v___x_3752_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3736_, v_ext_3747_, v_env_3734_, v_val_3746_, v___x_3751_);
lean_dec(v_val_3746_);
lean_dec_ref(v_ext_3747_);
v___x_3753_ = lean_unsigned_to_nat(0u);
v___x_3754_ = lean_array_get_size(v___x_3752_);
v___x_3755_ = lean_nat_dec_lt(v___x_3753_, v___x_3754_);
if (v___x_3755_ == 0)
{
lean_object* v___x_3756_; 
lean_dec_ref(v___x_3752_);
lean_del_object(v___x_3749_);
lean_dec(v_decl_3735_);
lean_dec(v_inst_3732_);
v___x_3756_ = lean_box(0);
return v___x_3756_;
}
else
{
lean_object* v___x_3757_; lean_object* v___x_3758_; uint8_t v___x_3759_; 
v___x_3757_ = lean_unsigned_to_nat(1u);
v___x_3758_ = lean_nat_sub(v___x_3754_, v___x_3757_);
v___x_3759_ = lean_nat_dec_le(v___x_3753_, v___x_3758_);
if (v___x_3759_ == 0)
{
lean_object* v___x_3760_; 
lean_dec(v___x_3758_);
lean_dec_ref(v___x_3752_);
lean_del_object(v___x_3749_);
lean_dec(v_decl_3735_);
lean_dec(v_inst_3732_);
v___x_3760_ = lean_box(0);
return v___x_3760_;
}
else
{
lean_object* v___f_3761_; lean_object* v___x_3763_; 
v___f_3761_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__1));
if (v_isShared_3750_ == 0)
{
lean_ctor_set(v___x_3749_, 1, v_inst_3732_);
lean_ctor_set(v___x_3749_, 0, v_decl_3735_);
v___x_3763_ = v___x_3749_;
goto v_reusejp_3762_;
}
else
{
lean_object* v_reuseFailAlloc_3776_; 
v_reuseFailAlloc_3776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3776_, 0, v_decl_3735_);
lean_ctor_set(v_reuseFailAlloc_3776_, 1, v_inst_3732_);
v___x_3763_ = v_reuseFailAlloc_3776_;
goto v_reusejp_3762_;
}
v_reusejp_3762_:
{
lean_object* v___x_3764_; lean_object* v___x_3765_; 
v___x_3764_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2));
v___x_3765_ = l_Array_binSearchAux___redArg(v___f_3761_, v___x_3764_, v___x_3752_, v___x_3763_, v___x_3753_, v___x_3758_);
lean_dec_ref(v___x_3752_);
if (!lean_is_scalar(v___x_3765_))
{
lean_object* v_val_3767_; lean_object* v___x_3769_; uint8_t v_isShared_3770_; uint8_t v_isSharedCheck_3775_; 
v_val_3767_ = lean_ctor_get(v___x_3765_, 0);
v_isSharedCheck_3775_ = !lean_is_exclusive(v___x_3765_);
if (v_isSharedCheck_3775_ == 0)
{
v___x_3769_ = v___x_3765_;
v_isShared_3770_ = v_isSharedCheck_3775_;
goto v_resetjp_3768_;
}
else
{
lean_inc(v_val_3767_);
lean_dec(v___x_3765_);
v___x_3769_ = lean_box(0);
v_isShared_3770_ = v_isSharedCheck_3775_;
goto v_resetjp_3768_;
}
v_resetjp_3768_:
{
lean_object* v_snd_3771_; lean_object* v___x_3773_; 
v_snd_3771_ = lean_ctor_get(v_val_3767_, 1);
lean_inc(v_snd_3771_);
lean_dec(v_val_3767_);
if (v_isShared_3770_ == 0)
{
lean_ctor_set(v___x_3769_, 0, v_snd_3771_);
v___x_3773_ = v___x_3769_;
goto v_reusejp_3772_;
}
else
{
lean_object* v_reuseFailAlloc_3774_; 
v_reuseFailAlloc_3774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3774_, 0, v_snd_3771_);
v___x_3773_ = v_reuseFailAlloc_3774_;
goto v_reusejp_3772_;
}
v_reusejp_3772_:
{
return v___x_3773_;
}
}
}
else
{
lean_object* v___x_3766_; 
v___x_3766_ = lean_box(0);
return v___x_3766_;
}
}
}
}
}
}
else
{
lean_object* v_ext_3738_; lean_object* v_toEnvExtension_3739_; lean_object* v_asyncMode_3740_; uint8_t v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v_state_3744_; lean_object* v___x_3745_; 
lean_dec(v_inst_3732_);
v_ext_3738_ = lean_ctor_get(v_attr_3733_, 1);
lean_inc_ref(v_ext_3738_);
lean_dec_ref(v_attr_3733_);
v_toEnvExtension_3739_ = lean_ctor_get(v_ext_3738_, 0);
lean_inc_ref(v_toEnvExtension_3739_);
lean_dec_ref(v_ext_3738_);
v_asyncMode_3740_ = lean_ctor_get(v_toEnvExtension_3739_, 2);
lean_inc(v_asyncMode_3740_);
v___x_3741_ = 0;
v___x_3742_ = lean_obj_once(&l_Lean_TagAttribute_hasTag___closed__0, &l_Lean_TagAttribute_hasTag___closed__0_once, _init_l_Lean_TagAttribute_hasTag___closed__0);
lean_inc(v_decl_3735_);
v___x_3743_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3742_, v_toEnvExtension_3739_, v_env_3734_, v_asyncMode_3740_, v_decl_3735_, v___x_3741_);
lean_dec(v_asyncMode_3740_);
lean_dec_ref(v_toEnvExtension_3739_);
v_state_3744_ = lean_ctor_get(v___x_3743_, 1);
lean_inc(v_state_3744_);
lean_dec(v___x_3743_);
v___x_3745_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_state_3744_, v_decl_3735_);
lean_dec(v_decl_3735_);
lean_dec(v_state_3744_);
return v___x_3745_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___redArg___boxed(lean_object* v_inst_3779_, lean_object* v_attr_3780_, lean_object* v_env_3781_, lean_object* v_decl_3782_){
_start:
{
lean_object* v_res_3783_; 
v_res_3783_ = l_Lean_EnumAttributes_getValue___redArg(v_inst_3779_, v_attr_3780_, v_env_3781_, v_decl_3782_);
lean_dec_ref(v_env_3781_);
return v_res_3783_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue(lean_object* v_00_u03b1_3784_, lean_object* v_inst_3785_, lean_object* v_attr_3786_, lean_object* v_env_3787_, lean_object* v_decl_3788_){
_start:
{
lean_object* v___x_3789_; 
v___x_3789_ = l_Lean_EnumAttributes_getValue___redArg(v_inst_3785_, v_attr_3786_, v_env_3787_, v_decl_3788_);
return v___x_3789_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___boxed(lean_object* v_00_u03b1_3790_, lean_object* v_inst_3791_, lean_object* v_attr_3792_, lean_object* v_env_3793_, lean_object* v_decl_3794_){
_start:
{
lean_object* v_res_3795_; 
v_res_3795_ = l_Lean_EnumAttributes_getValue(v_00_u03b1_3790_, v_inst_3791_, v_attr_3792_, v_env_3793_, v_decl_3794_);
lean_dec_ref(v_env_3793_);
return v_res_3795_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue___redArg(lean_object* v_attrs_3804_, lean_object* v_env_3805_, lean_object* v_decl_3806_, lean_object* v_val_3807_){
_start:
{
lean_object* v_ext_3808_; lean_object* v_toEnvExtension_3809_; lean_object* v_name_3810_; lean_object* v_addEntryFn_3811_; lean_object* v___x_3812_; uint8_t v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v_pfx_3821_; lean_object* v___x_3822_; 
v_ext_3808_ = lean_ctor_get(v_attrs_3804_, 1);
lean_inc_ref(v_ext_3808_);
lean_dec_ref(v_attrs_3804_);
v_toEnvExtension_3809_ = lean_ctor_get(v_ext_3808_, 0);
lean_inc_ref(v_toEnvExtension_3809_);
v_name_3810_ = lean_ctor_get(v_ext_3808_, 1);
lean_inc(v_name_3810_);
v_addEntryFn_3811_ = lean_ctor_get(v_ext_3808_, 3);
lean_inc(v_addEntryFn_3811_);
lean_dec_ref(v_ext_3808_);
v___x_3812_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__0));
v___x_3813_ = 1;
v___x_3814_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3810_, v___x_3813_);
v___x_3815_ = lean_string_append(v___x_3812_, v___x_3814_);
lean_dec_ref(v___x_3814_);
v___x_3816_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__1));
v___x_3817_ = lean_string_append(v___x_3815_, v___x_3816_);
lean_inc(v_decl_3806_);
v___x_3818_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3806_, v___x_3813_);
v___x_3819_ = lean_string_append(v___x_3817_, v___x_3818_);
lean_dec_ref(v___x_3818_);
v___x_3820_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v_pfx_3821_ = lean_string_append(v___x_3819_, v___x_3820_);
v___x_3822_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3805_, v_decl_3806_);
if (!lean_is_scalar(v___x_3822_))
{
lean_object* v___x_3872_; uint8_t v_isShared_3873_; uint8_t v_isSharedCheck_3879_; 
lean_dec(v_addEntryFn_3811_);
lean_dec_ref(v_toEnvExtension_3809_);
lean_dec(v_val_3807_);
lean_dec(v_decl_3806_);
lean_dec_ref(v_env_3805_);
v_isSharedCheck_3879_ = !lean_is_exclusive(v___x_3822_);
if (v_isSharedCheck_3879_ == 0)
{
lean_object* v_unused_3880_; 
v_unused_3880_ = lean_ctor_get(v___x_3822_, 0);
lean_dec(v_unused_3880_);
v___x_3872_ = v___x_3822_;
v_isShared_3873_ = v_isSharedCheck_3879_;
goto v_resetjp_3871_;
}
else
{
lean_dec(v___x_3822_);
v___x_3872_ = lean_box(0);
v_isShared_3873_ = v_isSharedCheck_3879_;
goto v_resetjp_3871_;
}
v_resetjp_3871_:
{
lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3877_; 
v___x_3874_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__7));
v___x_3875_ = lean_string_append(v_pfx_3821_, v___x_3874_);
if (v_isShared_3873_ == 0)
{
lean_ctor_set_tag(v___x_3872_, 0);
lean_ctor_set(v___x_3872_, 0, v___x_3875_);
v___x_3877_ = v___x_3872_;
goto v_reusejp_3876_;
}
else
{
lean_object* v_reuseFailAlloc_3878_; 
v_reuseFailAlloc_3878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3878_, 0, v___x_3875_);
v___x_3877_ = v_reuseFailAlloc_3878_;
goto v_reusejp_3876_;
}
v_reusejp_3876_:
{
return v___x_3877_;
}
}
}
else
{
lean_object* v_asyncMode_3823_; uint8_t v_logWrites_3824_; uint8_t v___x_3825_; 
v_asyncMode_3823_ = lean_ctor_get(v_toEnvExtension_3809_, 2);
lean_inc(v_asyncMode_3823_);
v_logWrites_3824_ = lean_ctor_get_uint8(v_toEnvExtension_3809_, sizeof(void*)*6);
lean_inc(v_decl_3806_);
lean_inc_ref(v_env_3805_);
v___x_3825_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_3805_, v_decl_3806_, v_asyncMode_3823_);
if (v___x_3825_ == 0)
{
lean_object* v___x_3826_; lean_object* v___x_3827_; lean_object* v___y_3829_; lean_object* v___x_3833_; 
lean_dec(v_asyncMode_3823_);
lean_dec(v_addEntryFn_3811_);
lean_dec_ref(v_toEnvExtension_3809_);
lean_dec(v_val_3807_);
lean_dec(v_decl_3806_);
v___x_3826_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__2));
v___x_3827_ = lean_string_append(v_pfx_3821_, v___x_3826_);
v___x_3833_ = l_Lean_Environment_asyncPrefix_x3f(v_env_3805_);
if (!lean_is_scalar(v___x_3833_))
{
lean_object* v_val_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; 
v_val_3835_ = lean_ctor_get(v___x_3833_, 0);
lean_inc(v_val_3835_);
lean_dec_ref_known(v___x_3833_, 1);
v___x_3836_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__4));
v___x_3837_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_3835_, v___x_3813_);
v___x_3838_ = l_addParenHeuristic(v___x_3837_);
v___x_3839_ = lean_string_append(v___x_3836_, v___x_3838_);
lean_dec_ref(v___x_3838_);
v___x_3840_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__5));
v___x_3841_ = lean_string_append(v___x_3839_, v___x_3840_);
v___y_3829_ = v___x_3841_;
goto v___jp_3828_;
}
else
{
lean_object* v___x_3834_; 
v___x_3834_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__3));
v___y_3829_ = v___x_3834_;
goto v___jp_3828_;
}
v___jp_3828_:
{
lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; 
v___x_3830_ = lean_string_append(v___x_3827_, v___y_3829_);
lean_dec_ref(v___y_3829_);
v___x_3831_ = lean_string_append(v___x_3830_, v___x_3820_);
v___x_3832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3832_, 0, v___x_3831_);
return v___x_3832_;
}
}
else
{
uint8_t v___x_3842_; lean_object* v___x_3843_; lean_object* v___x_3844_; lean_object* v_state_3845_; lean_object* v___x_3847_; uint8_t v_isShared_3848_; uint8_t v_isSharedCheck_3869_; 
v___x_3842_ = 0;
v___x_3843_ = lean_obj_once(&l_Lean_TagAttribute_hasTag___closed__0, &l_Lean_TagAttribute_hasTag___closed__0_once, _init_l_Lean_TagAttribute_hasTag___closed__0);
lean_inc(v_decl_3806_);
v___x_3844_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3843_, v_toEnvExtension_3809_, v_env_3805_, v_asyncMode_3823_, v_decl_3806_, v___x_3842_);
v_state_3845_ = lean_ctor_get(v___x_3844_, 1);
v_isSharedCheck_3869_ = !lean_is_exclusive(v___x_3844_);
if (v_isSharedCheck_3869_ == 0)
{
lean_object* v_unused_3870_; 
v_unused_3870_ = lean_ctor_get(v___x_3844_, 0);
lean_dec(v_unused_3870_);
v___x_3847_ = v___x_3844_;
v_isShared_3848_ = v_isSharedCheck_3869_;
goto v_resetjp_3846_;
}
else
{
lean_inc(v_state_3845_);
lean_dec(v___x_3844_);
v___x_3847_ = lean_box(0);
v_isShared_3848_ = v_isSharedCheck_3869_;
goto v_resetjp_3846_;
}
v_resetjp_3846_:
{
lean_object* v___x_3849_; 
v___x_3849_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_state_3845_, v_decl_3806_);
lean_dec(v_state_3845_);
if (!lean_is_scalar(v___x_3849_))
{
lean_object* v___x_3860_; uint8_t v_isShared_3861_; uint8_t v_isSharedCheck_3867_; 
lean_del_object(v___x_3847_);
lean_dec(v_asyncMode_3823_);
lean_dec(v_addEntryFn_3811_);
lean_dec_ref(v_toEnvExtension_3809_);
lean_dec(v_val_3807_);
lean_dec(v_decl_3806_);
lean_dec_ref(v_env_3805_);
v_isSharedCheck_3867_ = !lean_is_exclusive(v___x_3849_);
if (v_isSharedCheck_3867_ == 0)
{
lean_object* v_unused_3868_; 
v_unused_3868_ = lean_ctor_get(v___x_3849_, 0);
lean_dec(v_unused_3868_);
v___x_3860_ = v___x_3849_;
v_isShared_3861_ = v_isSharedCheck_3867_;
goto v_resetjp_3859_;
}
else
{
lean_dec(v___x_3849_);
v___x_3860_ = lean_box(0);
v_isShared_3861_ = v_isSharedCheck_3867_;
goto v_resetjp_3859_;
}
v_resetjp_3859_:
{
lean_object* v___x_3862_; lean_object* v___x_3863_; lean_object* v___x_3865_; 
v___x_3862_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__6));
v___x_3863_ = lean_string_append(v_pfx_3821_, v___x_3862_);
if (v_isShared_3861_ == 0)
{
lean_ctor_set_tag(v___x_3860_, 0);
lean_ctor_set(v___x_3860_, 0, v___x_3863_);
v___x_3865_ = v___x_3860_;
goto v_reusejp_3864_;
}
else
{
lean_object* v_reuseFailAlloc_3866_; 
v_reuseFailAlloc_3866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3866_, 0, v___x_3863_);
v___x_3865_ = v_reuseFailAlloc_3866_;
goto v_reusejp_3864_;
}
v_reusejp_3864_:
{
return v___x_3865_;
}
}
}
else
{
lean_object* v___x_3851_; 
lean_dec_ref(v_pfx_3821_);
lean_inc(v_decl_3806_);
if (v_isShared_3848_ == 0)
{
lean_ctor_set(v___x_3847_, 1, v_val_3807_);
lean_ctor_set(v___x_3847_, 0, v_decl_3806_);
v___x_3851_ = v___x_3847_;
goto v_reusejp_3850_;
}
else
{
lean_object* v_reuseFailAlloc_3858_; 
v_reuseFailAlloc_3858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3858_, 0, v_decl_3806_);
lean_ctor_set(v_reuseFailAlloc_3858_, 1, v_val_3807_);
v___x_3851_ = v_reuseFailAlloc_3858_;
goto v_reusejp_3850_;
}
v_reusejp_3850_:
{
lean_object* v___f_3852_; 
v___f_3852_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3852_, 0, v_addEntryFn_3811_);
lean_closure_set(v___f_3852_, 1, v___x_3851_);
if (v_logWrites_3824_ == 0)
{
lean_object* v___x_3853_; lean_object* v___x_3854_; 
v___x_3853_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3809_, v_env_3805_, v___f_3852_, v_asyncMode_3823_, v_decl_3806_, v___x_3825_);
lean_dec(v_asyncMode_3823_);
v___x_3854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3854_, 0, v___x_3853_);
return v___x_3854_;
}
else
{
lean_object* v___x_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; 
lean_inc_ref(v_toEnvExtension_3809_);
v___x_3855_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3809_, v_env_3805_);
lean_dec_ref(v_env_3805_);
v___x_3856_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3809_, v___x_3855_, v___f_3852_, v_asyncMode_3823_, v_decl_3806_, v___x_3825_);
lean_dec(v_asyncMode_3823_);
v___x_3857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3857_, 0, v___x_3856_);
return v___x_3857_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue(lean_object* v_00_u03b1_3881_, lean_object* v_attrs_3882_, lean_object* v_env_3883_, lean_object* v_decl_3884_, lean_object* v_val_3885_){
_start:
{
lean_object* v___x_3886_; 
v___x_3886_ = l_Lean_EnumAttributes_setValue___redArg(v_attrs_3882_, v_env_3883_, v_decl_3884_, v_val_3885_);
return v___x_3886_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; 
v___x_3888_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_3889_ = lean_st_mk_ref(v___x_3888_);
v___x_3890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3890_, 0, v___x_3889_);
return v___x_3890_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2____boxed(lean_object* v_a_3891_){
_start:
{
lean_object* v_res_3892_; 
v_res_3892_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_();
return v_res_3892_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder(lean_object* v_builderId_3895_, lean_object* v_builder_3896_){
_start:
{
lean_object* v___x_3898_; lean_object* v___x_3899_; uint8_t v___x_3900_; 
v___x_3898_ = l_Lean_attributeImplBuilderTableRef;
v___x_3899_ = lean_st_ref_get(v___x_3898_);
v___x_3900_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_3899_, v_builderId_3895_);
lean_dec(v___x_3899_);
if (v___x_3900_ == 0)
{
lean_object* v___x_3901_; lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; 
v___x_3901_ = lean_st_ref_take(v___x_3898_);
v___x_3902_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v___x_3901_, v_builderId_3895_, v_builder_3896_);
v___x_3903_ = lean_st_ref_put(v___x_3898_, v___x_3902_);
v___x_3904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3904_, 0, v___x_3903_);
return v___x_3904_;
}
else
{
lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; 
lean_dec_ref(v_builder_3896_);
v___x_3905_ = ((lean_object*)(l_Lean_registerAttributeImplBuilder___closed__0));
v___x_3906_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_builderId_3895_, v___x_3900_);
v___x_3907_ = lean_string_append(v___x_3905_, v___x_3906_);
lean_dec_ref(v___x_3906_);
v___x_3908_ = ((lean_object*)(l_Lean_registerAttributeImplBuilder___closed__1));
v___x_3909_ = lean_string_append(v___x_3907_, v___x_3908_);
v___x_3910_ = lean_mk_io_user_error(v___x_3909_);
v___x_3911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3911_, 0, v___x_3910_);
return v___x_3911_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder___boxed(lean_object* v_builderId_3912_, lean_object* v_builder_3913_, lean_object* v_a_3914_){
_start:
{
lean_object* v_res_3915_; 
v_res_3915_ = l_Lean_registerAttributeImplBuilder(v_builderId_3912_, v_builder_3913_);
return v_res_3915_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(lean_object* v_e_3916_){
_start:
{
if (lean_ptr_tag(v_e_3916_) == 0)
{
lean_object* v_a_3918_; lean_object* v___x_3920_; uint8_t v_isShared_3921_; uint8_t v_isSharedCheck_3926_; 
v_a_3918_ = lean_ctor_get(v_e_3916_, 0);
v_isSharedCheck_3926_ = !lean_is_exclusive(v_e_3916_);
if (v_isSharedCheck_3926_ == 0)
{
v___x_3920_ = v_e_3916_;
v_isShared_3921_ = v_isSharedCheck_3926_;
goto v_resetjp_3919_;
}
else
{
lean_inc(v_a_3918_);
lean_dec(v_e_3916_);
v___x_3920_ = lean_box(0);
v_isShared_3921_ = v_isSharedCheck_3926_;
goto v_resetjp_3919_;
}
v_resetjp_3919_:
{
lean_object* v___x_3922_; lean_object* v___x_3924_; 
v___x_3922_ = lean_mk_io_user_error(v_a_3918_);
if (v_isShared_3921_ == 0)
{
lean_ctor_set_tag(v___x_3920_, 1);
lean_ctor_set(v___x_3920_, 0, v___x_3922_);
v___x_3924_ = v___x_3920_;
goto v_reusejp_3923_;
}
else
{
lean_object* v_reuseFailAlloc_3925_; 
v_reuseFailAlloc_3925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3925_, 0, v___x_3922_);
v___x_3924_ = v_reuseFailAlloc_3925_;
goto v_reusejp_3923_;
}
v_reusejp_3923_:
{
return v___x_3924_;
}
}
}
else
{
lean_object* v_a_3927_; lean_object* v___x_3929_; uint8_t v_isShared_3930_; uint8_t v_isSharedCheck_3934_; 
v_a_3927_ = lean_ctor_get(v_e_3916_, 0);
v_isSharedCheck_3934_ = !lean_is_exclusive(v_e_3916_);
if (v_isSharedCheck_3934_ == 0)
{
v___x_3929_ = v_e_3916_;
v_isShared_3930_ = v_isSharedCheck_3934_;
goto v_resetjp_3928_;
}
else
{
lean_inc(v_a_3927_);
lean_dec(v_e_3916_);
v___x_3929_ = lean_box(0);
v_isShared_3930_ = v_isSharedCheck_3934_;
goto v_resetjp_3928_;
}
v_resetjp_3928_:
{
lean_object* v___x_3932_; 
if (v_isShared_3930_ == 0)
{
lean_ctor_set_tag(v___x_3929_, 0);
v___x_3932_ = v___x_3929_;
goto v_reusejp_3931_;
}
else
{
lean_object* v_reuseFailAlloc_3933_; 
v_reuseFailAlloc_3933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3933_, 0, v_a_3927_);
v___x_3932_ = v_reuseFailAlloc_3933_;
goto v_reusejp_3931_;
}
v_reusejp_3931_:
{
return v___x_3932_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg___boxed(lean_object* v_e_3935_, lean_object* v_a_3936_){
_start:
{
lean_object* v_res_3937_; 
v_res_3937_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v_e_3935_);
return v_res_3937_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(lean_object* v_00_u03b1_3938_, lean_object* v_e_3939_){
_start:
{
lean_object* v___x_3941_; 
v___x_3941_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v_e_3939_);
return v___x_3941_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___boxed(lean_object* v_00_u03b1_3942_, lean_object* v_e_3943_, lean_object* v_a_3944_){
_start:
{
lean_object* v_res_3945_; 
v_res_3945_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(v_00_u03b1_3942_, v_e_3943_);
return v_res_3945_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(lean_object* v_a_3946_, lean_object* v_x_3947_){
_start:
{
if (!lean_is_scalar(v_x_3947_))
{
lean_object* v_key_3949_; lean_object* v_value_3950_; lean_object* v_tail_3951_; uint8_t v___x_3952_; 
v_key_3949_ = lean_ctor_get(v_x_3947_, 0);
v_value_3950_ = lean_ctor_get(v_x_3947_, 1);
v_tail_3951_ = lean_ctor_get(v_x_3947_, 2);
v___x_3952_ = lean_name_eq(v_key_3949_, v_a_3946_);
if (v___x_3952_ == 0)
{
v_x_3947_ = v_tail_3951_;
goto _start;
}
else
{
lean_object* v___x_3954_; 
lean_inc(v_value_3950_);
v___x_3954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3954_, 0, v_value_3950_);
return v___x_3954_;
}
}
else
{
lean_object* v___x_3948_; 
v___x_3948_ = lean_box(0);
return v___x_3948_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg___boxed(lean_object* v_a_3955_, lean_object* v_x_3956_){
_start:
{
lean_object* v_res_3957_; 
v_res_3957_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3955_, v_x_3956_);
lean_dec(v_x_3956_);
lean_dec(v_a_3955_);
return v_res_3957_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(lean_object* v_m_3958_, lean_object* v_a_3959_){
_start:
{
lean_object* v_buckets_3960_; lean_object* v___x_3961_; uint64_t v___y_3963_; 
v_buckets_3960_ = lean_ctor_get(v_m_3958_, 1);
v___x_3961_ = lean_array_get_size(v_buckets_3960_);
if (lean_obj_tag(v_a_3959_) == 0)
{
uint64_t v___x_3977_; 
v___x_3977_ = 1723ULL;
v___y_3963_ = v___x_3977_;
goto v___jp_3962_;
}
else
{
uint64_t v_hash_3978_; 
v_hash_3978_ = lean_ctor_get_uint64(v_a_3959_, sizeof(void*)*2);
v___y_3963_ = v_hash_3978_;
goto v___jp_3962_;
}
v___jp_3962_:
{
uint64_t v___x_3964_; uint64_t v___x_3965_; uint64_t v_fold_3966_; uint64_t v___x_3967_; uint64_t v___x_3968_; uint64_t v___x_3969_; size_t v___x_3970_; size_t v___x_3971_; size_t v___x_3972_; size_t v___x_3973_; size_t v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; 
v___x_3964_ = 32ULL;
v___x_3965_ = lean_uint64_shift_right(v___y_3963_, v___x_3964_);
v_fold_3966_ = lean_uint64_xor(v___y_3963_, v___x_3965_);
v___x_3967_ = 16ULL;
v___x_3968_ = lean_uint64_shift_right(v_fold_3966_, v___x_3967_);
v___x_3969_ = lean_uint64_xor(v_fold_3966_, v___x_3968_);
v___x_3970_ = lean_uint64_to_usize(v___x_3969_);
v___x_3971_ = lean_usize_of_nat(v___x_3961_);
v___x_3972_ = ((size_t)1ULL);
v___x_3973_ = lean_usize_sub(v___x_3971_, v___x_3972_);
v___x_3974_ = lean_usize_land(v___x_3970_, v___x_3973_);
v___x_3975_ = lean_array_uget_borrowed(v_buckets_3960_, v___x_3974_);
v___x_3976_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3959_, v___x_3975_);
return v___x_3976_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg___boxed(lean_object* v_m_3979_, lean_object* v_a_3980_){
_start:
{
lean_object* v_res_3981_; 
v_res_3981_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_m_3979_, v_a_3980_);
lean_dec(v_a_3980_);
lean_dec_ref(v_m_3979_);
return v_res_3981_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry(lean_object* v_e_3983_){
_start:
{
lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v_builderId_3987_; lean_object* v_ref_3988_; lean_object* v_args_3989_; lean_object* v___x_3990_; 
v___x_3985_ = l_Lean_attributeImplBuilderTableRef;
v___x_3986_ = lean_st_ref_get(v___x_3985_);
v_builderId_3987_ = lean_ctor_get(v_e_3983_, 0);
lean_inc(v_builderId_3987_);
v_ref_3988_ = lean_ctor_get(v_e_3983_, 1);
lean_inc(v_ref_3988_);
v_args_3989_ = lean_ctor_get(v_e_3983_, 2);
lean_inc(v_args_3989_);
lean_dec_ref(v_e_3983_);
v___x_3990_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v___x_3986_, v_builderId_3987_);
lean_dec(v___x_3986_);
if (!lean_is_scalar(v___x_3990_))
{
lean_object* v_val_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; 
lean_dec(v_builderId_3987_);
v_val_3999_ = lean_ctor_get(v___x_3990_, 0);
lean_inc(v_val_3999_);
lean_dec_ref_known(v___x_3990_, 1);
v___x_4000_ = lean_apply_2(v_val_3999_, v_ref_3988_, v_args_3989_);
v___x_4001_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v___x_4000_);
return v___x_4001_;
}
else
{
lean_object* v___x_3991_; uint8_t v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; 
lean_dec(v_args_3989_);
lean_dec(v_ref_3988_);
v___x_3991_ = ((lean_object*)(l_Lean_mkAttributeImplOfEntry___closed__0));
v___x_3992_ = 1;
v___x_3993_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_builderId_3987_, v___x_3992_);
v___x_3994_ = lean_string_append(v___x_3991_, v___x_3993_);
lean_dec_ref(v___x_3993_);
v___x_3995_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_3996_ = lean_string_append(v___x_3994_, v___x_3995_);
v___x_3997_ = lean_mk_io_user_error(v___x_3996_);
v___x_3998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3998_, 0, v___x_3997_);
return v___x_3998_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry___boxed(lean_object* v_e_4002_, lean_object* v_a_4003_){
_start:
{
lean_object* v_res_4004_; 
v_res_4004_ = l_Lean_mkAttributeImplOfEntry(v_e_4002_);
return v_res_4004_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(lean_object* v_00_u03b2_4005_, lean_object* v_m_4006_, lean_object* v_a_4007_){
_start:
{
lean_object* v___x_4008_; 
v___x_4008_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_m_4006_, v_a_4007_);
return v___x_4008_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___boxed(lean_object* v_00_u03b2_4009_, lean_object* v_m_4010_, lean_object* v_a_4011_){
_start:
{
lean_object* v_res_4012_; 
v_res_4012_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(v_00_u03b2_4009_, v_m_4010_, v_a_4011_);
lean_dec(v_a_4011_);
lean_dec_ref(v_m_4010_);
return v_res_4012_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(lean_object* v_00_u03b2_4013_, lean_object* v_a_4014_, lean_object* v_x_4015_){
_start:
{
lean_object* v___x_4016_; 
v___x_4016_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_4014_, v_x_4015_);
return v___x_4016_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4017_, lean_object* v_a_4018_, lean_object* v_x_4019_){
_start:
{
lean_object* v_res_4020_; 
v_res_4020_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(v_00_u03b2_4017_, v_a_4018_, v_x_4019_);
lean_dec(v_x_4019_);
lean_dec(v_a_4018_);
return v_res_4020_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState_default___closed__0(void){
_start:
{
lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; 
v___x_4021_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_4022_ = lean_box(0);
v___x_4023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4023_, 0, v___x_4022_);
lean_ctor_set(v___x_4023_, 1, v___x_4021_);
return v___x_4023_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState_default(void){
_start:
{
lean_object* v___x_4024_; 
v___x_4024_ = lean_obj_once(&l_Lean_instInhabitedAttributeExtensionState_default___closed__0, &l_Lean_instInhabitedAttributeExtensionState_default___closed__0_once, _init_l_Lean_instInhabitedAttributeExtensionState_default___closed__0);
return v___x_4024_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState(void){
_start:
{
lean_object* v___x_4025_; 
v___x_4025_ = l_Lean_instInhabitedAttributeExtensionState_default;
return v___x_4025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial(){
_start:
{
lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; 
v___x_4027_ = l_Lean_attributeMapRef;
v___x_4028_ = lean_st_ref_get(v___x_4027_);
v___x_4029_ = lean_box(0);
v___x_4030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4030_, 0, v___x_4029_);
lean_ctor_set(v___x_4030_, 1, v___x_4028_);
v___x_4031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4031_, 0, v___x_4030_);
return v___x_4031_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed(lean_object* v_a_4032_){
_start:
{
lean_object* v_res_4033_; 
v_res_4033_ = l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial();
return v_res_4033_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe(lean_object* v_env_4039_, lean_object* v_opts_4040_, lean_object* v_declName_4041_){
_start:
{
uint8_t v___x_4044_; lean_object* v___x_4045_; 
v___x_4044_ = 0;
v___x_4045_ = l_Lean_Environment_find_x3f(v_env_4039_, v_declName_4041_, v___x_4044_);
if (!lean_is_scalar(v___x_4045_))
{
lean_object* v_val_4053_; lean_object* v___x_4054_; 
v_val_4053_ = lean_ctor_get(v___x_4045_, 0);
lean_inc(v_val_4053_);
lean_dec_ref_known(v___x_4045_, 1);
v___x_4054_ = l_Lean_ConstantInfo_type(v_val_4053_);
lean_dec(v_val_4053_);
if (lean_ptr_tag(v___x_4054_) == 4)
{
lean_object* v_declName_4055_; 
v_declName_4055_ = lean_ctor_get(v___x_4054_, 0);
lean_inc(v_declName_4055_);
lean_dec_ref_known(v___x_4054_, 2);
if (lean_obj_tag(v_declName_4055_) == 1)
{
lean_object* v_pre_4056_; 
v_pre_4056_ = lean_ctor_get(v_declName_4055_, 0);
lean_inc(v_pre_4056_);
if (lean_obj_tag(v_pre_4056_) == 1)
{
lean_object* v_pre_4057_; 
v_pre_4057_ = lean_ctor_get(v_pre_4056_, 0);
if (lean_obj_tag(v_pre_4057_) == 0)
{
lean_object* v_str_4058_; lean_object* v_str_4059_; lean_object* v___x_4060_; uint8_t v___x_4061_; 
v_str_4058_ = lean_ctor_get(v_declName_4055_, 1);
lean_inc_ref(v_str_4058_);
lean_dec_ref_known(v_declName_4055_, 2);
v_str_4059_ = lean_ctor_get(v_pre_4056_, 1);
lean_inc_ref(v_str_4059_);
lean_dec_ref_known(v_pre_4056_, 2);
v___x_4060_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__0));
v___x_4061_ = lean_string_dec_eq(v_str_4059_, v___x_4060_);
lean_dec_ref(v_str_4059_);
if (v___x_4061_ == 0)
{
lean_dec_ref(v_str_4058_);
lean_dec(v_declName_4041_);
goto v___jp_4042_;
}
else
{
lean_object* v___x_4062_; uint8_t v___x_4063_; 
v___x_4062_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__3));
v___x_4063_ = lean_string_dec_eq(v_str_4058_, v___x_4062_);
lean_dec_ref(v_str_4058_);
if (v___x_4063_ == 0)
{
lean_dec(v_declName_4041_);
goto v___jp_4042_;
}
else
{
lean_object* v___x_4064_; 
v___x_4064_ = l_Lean_Environment_evalConst___redArg(v_env_4039_, v_opts_4040_, v_declName_4041_, v___x_4063_);
lean_dec(v_declName_4041_);
return v___x_4064_;
}
}
}
else
{
lean_dec_ref_known(v_pre_4056_, 2);
lean_dec_ref_known(v_declName_4055_, 2);
lean_dec(v_declName_4041_);
goto v___jp_4042_;
}
}
else
{
lean_dec(v_pre_4056_);
lean_dec_ref_known(v_declName_4055_, 2);
lean_dec(v_declName_4041_);
goto v___jp_4042_;
}
}
else
{
lean_dec(v_declName_4055_);
lean_dec(v_declName_4041_);
goto v___jp_4042_;
}
}
else
{
lean_dec_ref(v___x_4054_);
lean_dec(v_declName_4041_);
goto v___jp_4042_;
}
}
else
{
lean_object* v___x_4046_; uint8_t v___x_4047_; lean_object* v___x_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___x_4051_; lean_object* v___x_4052_; 
v___x_4046_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__2));
v___x_4047_ = 1;
v___x_4048_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_4041_, v___x_4047_);
v___x_4049_ = lean_string_append(v___x_4046_, v___x_4048_);
lean_dec_ref(v___x_4048_);
v___x_4050_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4051_ = lean_string_append(v___x_4049_, v___x_4050_);
v___x_4052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4052_, 0, v___x_4051_);
return v___x_4052_;
}
v___jp_4042_:
{
lean_object* v___x_4043_; 
v___x_4043_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__1));
return v___x_4043_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___boxed(lean_object* v_env_4065_, lean_object* v_opts_4066_, lean_object* v_declName_4067_){
_start:
{
lean_object* v_res_4068_; 
v_res_4068_ = l_Lean_mkAttributeImplOfConstantUnsafe(v_env_4065_, v_opts_4066_, v_declName_4067_);
lean_dec_ref(v_opts_4066_);
lean_dec_ref(v_env_4065_);
return v_res_4068_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(lean_object* v_as_4069_, size_t v_i_4070_, size_t v_stop_4071_, lean_object* v_b_4072_){
_start:
{
uint8_t v___x_4074_; 
v___x_4074_ = lean_usize_dec_eq(v_i_4070_, v_stop_4071_);
if (v___x_4074_ == 0)
{
lean_object* v___x_4075_; lean_object* v___x_4076_; 
v___x_4075_ = lean_array_uget_borrowed(v_as_4069_, v_i_4070_);
lean_inc(v___x_4075_);
v___x_4076_ = l_Lean_mkAttributeImplOfEntry(v___x_4075_);
if (lean_ptr_tag(v___x_4076_) == 0)
{
lean_object* v_a_4077_; lean_object* v_toAttributeImplCore_4078_; lean_object* v_name_4079_; lean_object* v___x_4080_; size_t v___x_4081_; size_t v___x_4082_; 
v_a_4077_ = lean_ctor_get(v___x_4076_, 0);
lean_inc(v_a_4077_);
lean_dec_ref_known(v___x_4076_, 1);
v_toAttributeImplCore_4078_ = lean_ctor_get(v_a_4077_, 0);
v_name_4079_ = lean_ctor_get(v_toAttributeImplCore_4078_, 1);
lean_inc(v_name_4079_);
v___x_4080_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_b_4072_, v_name_4079_, v_a_4077_);
v___x_4081_ = ((size_t)1ULL);
v___x_4082_ = lean_usize_add(v_i_4070_, v___x_4081_);
v_i_4070_ = v___x_4082_;
v_b_4072_ = v___x_4080_;
goto _start;
}
else
{
lean_object* v_a_4084_; lean_object* v___x_4086_; uint8_t v_isShared_4087_; uint8_t v_isSharedCheck_4091_; 
lean_dec_ref(v_b_4072_);
v_a_4084_ = lean_ctor_get(v___x_4076_, 0);
v_isSharedCheck_4091_ = !lean_is_exclusive(v___x_4076_);
if (v_isSharedCheck_4091_ == 0)
{
v___x_4086_ = v___x_4076_;
v_isShared_4087_ = v_isSharedCheck_4091_;
goto v_resetjp_4085_;
}
else
{
lean_inc(v_a_4084_);
lean_dec(v___x_4076_);
v___x_4086_ = lean_box(0);
v_isShared_4087_ = v_isSharedCheck_4091_;
goto v_resetjp_4085_;
}
v_resetjp_4085_:
{
lean_object* v___x_4089_; 
if (v_isShared_4087_ == 0)
{
v___x_4089_ = v___x_4086_;
goto v_reusejp_4088_;
}
else
{
lean_object* v_reuseFailAlloc_4090_; 
v_reuseFailAlloc_4090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4090_, 0, v_a_4084_);
v___x_4089_ = v_reuseFailAlloc_4090_;
goto v_reusejp_4088_;
}
v_reusejp_4088_:
{
return v___x_4089_;
}
}
}
}
else
{
lean_object* v___x_4092_; 
v___x_4092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4092_, 0, v_b_4072_);
return v___x_4092_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg___boxed(lean_object* v_as_4093_, lean_object* v_i_4094_, lean_object* v_stop_4095_, lean_object* v_b_4096_, lean_object* v___y_4097_){
_start:
{
size_t v_i_boxed_4098_; size_t v_stop_boxed_4099_; lean_object* v_res_4100_; 
v_i_boxed_4098_ = lean_unbox_usize(v_i_4094_);
lean_dec(v_i_4094_);
v_stop_boxed_4099_ = lean_unbox_usize(v_stop_4095_);
lean_dec(v_stop_4095_);
v_res_4100_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v_as_4093_, v_i_boxed_4098_, v_stop_boxed_4099_, v_b_4096_);
lean_dec_ref(v_as_4093_);
return v_res_4100_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(lean_object* v_as_4101_, size_t v_i_4102_, size_t v_stop_4103_, lean_object* v_b_4104_, lean_object* v___y_4105_){
_start:
{
lean_object* v_a_4108_; uint8_t v___x_4112_; 
v___x_4112_ = lean_usize_dec_eq(v_i_4102_, v_stop_4103_);
if (v___x_4112_ == 0)
{
lean_object* v___x_4113_; lean_object* v___x_4114_; lean_object* v___x_4115_; uint8_t v___x_4116_; 
v___x_4113_ = lean_array_uget_borrowed(v_as_4101_, v_i_4102_);
v___x_4114_ = lean_unsigned_to_nat(0u);
v___x_4115_ = lean_array_get_size(v___x_4113_);
v___x_4116_ = lean_nat_dec_lt(v___x_4114_, v___x_4115_);
if (v___x_4116_ == 0)
{
v_a_4108_ = v_b_4104_;
goto v___jp_4107_;
}
else
{
size_t v___x_4117_; size_t v___x_4118_; lean_object* v___x_4119_; 
v___x_4117_ = ((size_t)0ULL);
v___x_4118_ = lean_usize_of_nat(v___x_4115_);
v___x_4119_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v___x_4113_, v___x_4117_, v___x_4118_, v_b_4104_);
if (lean_ptr_tag(v___x_4119_) == 0)
{
lean_object* v_a_4120_; 
v_a_4120_ = lean_ctor_get(v___x_4119_, 0);
lean_inc(v_a_4120_);
lean_dec_ref_known(v___x_4119_, 1);
v_a_4108_ = v_a_4120_;
goto v___jp_4107_;
}
else
{
return v___x_4119_;
}
}
}
else
{
lean_object* v___x_4121_; 
v___x_4121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4121_, 0, v_b_4104_);
return v___x_4121_;
}
v___jp_4107_:
{
size_t v___x_4109_; size_t v___x_4110_; 
v___x_4109_ = ((size_t)1ULL);
v___x_4110_ = lean_usize_add(v_i_4102_, v___x_4109_);
v_i_4102_ = v___x_4110_;
v_b_4104_ = v_a_4108_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1___boxed(lean_object* v_as_4122_, lean_object* v_i_4123_, lean_object* v_stop_4124_, lean_object* v_b_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_){
_start:
{
size_t v_i_boxed_4128_; size_t v_stop_boxed_4129_; lean_object* v_res_4130_; 
v_i_boxed_4128_ = lean_unbox_usize(v_i_4123_);
lean_dec(v_i_4123_);
v_stop_boxed_4129_ = lean_unbox_usize(v_stop_4124_);
lean_dec(v_stop_4124_);
v_res_4130_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(v_as_4122_, v_i_boxed_4128_, v_stop_boxed_4129_, v_b_4125_, v___y_4126_);
lean_dec_ref(v___y_4126_);
lean_dec_ref(v_as_4122_);
return v_res_4130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(lean_object* v_es_4131_, lean_object* v_a_4132_){
_start:
{
lean_object* v_a_4135_; lean_object* v___x_4139_; lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; uint8_t v___x_4143_; 
v___x_4139_ = l_Lean_attributeMapRef;
v___x_4140_ = lean_st_ref_get(v___x_4139_);
v___x_4141_ = lean_unsigned_to_nat(0u);
v___x_4142_ = lean_array_get_size(v_es_4131_);
v___x_4143_ = lean_nat_dec_lt(v___x_4141_, v___x_4142_);
if (v___x_4143_ == 0)
{
v_a_4135_ = v___x_4140_;
goto v___jp_4134_;
}
else
{
size_t v___x_4144_; size_t v___x_4145_; lean_object* v___x_4146_; 
v___x_4144_ = ((size_t)0ULL);
v___x_4145_ = lean_usize_of_nat(v___x_4142_);
v___x_4146_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(v_es_4131_, v___x_4144_, v___x_4145_, v___x_4140_, v_a_4132_);
if (lean_ptr_tag(v___x_4146_) == 0)
{
lean_object* v_a_4147_; 
v_a_4147_ = lean_ctor_get(v___x_4146_, 0);
lean_inc(v_a_4147_);
lean_dec_ref_known(v___x_4146_, 1);
v_a_4135_ = v_a_4147_;
goto v___jp_4134_;
}
else
{
lean_object* v_a_4148_; lean_object* v___x_4150_; uint8_t v_isShared_4151_; uint8_t v_isSharedCheck_4155_; 
v_a_4148_ = lean_ctor_get(v___x_4146_, 0);
v_isSharedCheck_4155_ = !lean_is_exclusive(v___x_4146_);
if (v_isSharedCheck_4155_ == 0)
{
v___x_4150_ = v___x_4146_;
v_isShared_4151_ = v_isSharedCheck_4155_;
goto v_resetjp_4149_;
}
else
{
lean_inc(v_a_4148_);
lean_dec(v___x_4146_);
v___x_4150_ = lean_box(0);
v_isShared_4151_ = v_isSharedCheck_4155_;
goto v_resetjp_4149_;
}
v_resetjp_4149_:
{
lean_object* v___x_4153_; 
if (v_isShared_4151_ == 0)
{
v___x_4153_ = v___x_4150_;
goto v_reusejp_4152_;
}
else
{
lean_object* v_reuseFailAlloc_4154_; 
v_reuseFailAlloc_4154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4154_, 0, v_a_4148_);
v___x_4153_ = v_reuseFailAlloc_4154_;
goto v_reusejp_4152_;
}
v_reusejp_4152_:
{
return v___x_4153_;
}
}
}
}
v___jp_4134_:
{
lean_object* v___x_4136_; lean_object* v___x_4137_; lean_object* v___x_4138_; 
v___x_4136_ = lean_box(0);
v___x_4137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4137_, 0, v___x_4136_);
lean_ctor_set(v___x_4137_, 1, v_a_4135_);
v___x_4138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4138_, 0, v___x_4137_);
return v___x_4138_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported___boxed(lean_object* v_es_4156_, lean_object* v_a_4157_, lean_object* v_a_4158_){
_start:
{
lean_object* v_res_4159_; 
v_res_4159_ = l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(v_es_4156_, v_a_4157_);
lean_dec_ref(v_a_4157_);
lean_dec_ref(v_es_4156_);
return v_res_4159_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(lean_object* v_as_4160_, size_t v_i_4161_, size_t v_stop_4162_, lean_object* v_b_4163_, lean_object* v___y_4164_){
_start:
{
lean_object* v___x_4166_; 
v___x_4166_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v_as_4160_, v_i_4161_, v_stop_4162_, v_b_4163_);
return v___x_4166_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___boxed(lean_object* v_as_4167_, lean_object* v_i_4168_, lean_object* v_stop_4169_, lean_object* v_b_4170_, lean_object* v___y_4171_, lean_object* v___y_4172_){
_start:
{
size_t v_i_boxed_4173_; size_t v_stop_boxed_4174_; lean_object* v_res_4175_; 
v_i_boxed_4173_ = lean_unbox_usize(v_i_4168_);
lean_dec(v_i_4168_);
v_stop_boxed_4174_ = lean_unbox_usize(v_stop_4169_);
lean_dec(v_stop_4169_);
v_res_4175_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(v_as_4167_, v_i_boxed_4173_, v_stop_boxed_4174_, v_b_4170_, v___y_4171_);
lean_dec_ref(v___y_4171_);
lean_dec_ref(v_as_4167_);
return v_res_4175_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_addAttrEntry(lean_object* v_s_4176_, lean_object* v_e_4177_){
_start:
{
lean_object* v_snd_4178_; lean_object* v_toAttributeImplCore_4179_; lean_object* v_fst_4180_; lean_object* v___x_4182_; uint8_t v_isShared_4183_; uint8_t v_isSharedCheck_4198_; 
v_snd_4178_ = lean_ctor_get(v_e_4177_, 1);
lean_inc(v_snd_4178_);
v_toAttributeImplCore_4179_ = lean_ctor_get(v_snd_4178_, 0);
v_fst_4180_ = lean_ctor_get(v_e_4177_, 0);
v_isSharedCheck_4198_ = !lean_is_exclusive(v_e_4177_);
if (v_isSharedCheck_4198_ == 0)
{
lean_object* v_unused_4199_; 
v_unused_4199_ = lean_ctor_get(v_e_4177_, 1);
lean_dec(v_unused_4199_);
v___x_4182_ = v_e_4177_;
v_isShared_4183_ = v_isSharedCheck_4198_;
goto v_resetjp_4181_;
}
else
{
lean_inc(v_fst_4180_);
lean_dec(v_e_4177_);
v___x_4182_ = lean_box(0);
v_isShared_4183_ = v_isSharedCheck_4198_;
goto v_resetjp_4181_;
}
v_resetjp_4181_:
{
lean_object* v_newEntries_4184_; lean_object* v_map_4185_; lean_object* v___x_4187_; uint8_t v_isShared_4188_; uint8_t v_isSharedCheck_4197_; 
v_newEntries_4184_ = lean_ctor_get(v_s_4176_, 0);
v_map_4185_ = lean_ctor_get(v_s_4176_, 1);
v_isSharedCheck_4197_ = !lean_is_exclusive(v_s_4176_);
if (v_isSharedCheck_4197_ == 0)
{
v___x_4187_ = v_s_4176_;
v_isShared_4188_ = v_isSharedCheck_4197_;
goto v_resetjp_4186_;
}
else
{
lean_inc(v_map_4185_);
lean_inc(v_newEntries_4184_);
lean_dec(v_s_4176_);
v___x_4187_ = lean_box(0);
v_isShared_4188_ = v_isSharedCheck_4197_;
goto v_resetjp_4186_;
}
v_resetjp_4186_:
{
lean_object* v_name_4189_; lean_object* v___x_4191_; 
v_name_4189_ = lean_ctor_get(v_toAttributeImplCore_4179_, 1);
lean_inc(v_name_4189_);
if (v_isShared_4183_ == 0)
{
lean_ctor_set_tag(v___x_4182_, 1);
lean_ctor_set(v___x_4182_, 1, v_newEntries_4184_);
v___x_4191_ = v___x_4182_;
goto v_reusejp_4190_;
}
else
{
lean_object* v_reuseFailAlloc_4196_; 
v_reuseFailAlloc_4196_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4196_, 0, v_fst_4180_);
lean_ctor_set(v_reuseFailAlloc_4196_, 1, v_newEntries_4184_);
v___x_4191_ = v_reuseFailAlloc_4196_;
goto v_reusejp_4190_;
}
v_reusejp_4190_:
{
lean_object* v___x_4192_; lean_object* v___x_4194_; 
v___x_4192_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_map_4185_, v_name_4189_, v_snd_4178_);
if (v_isShared_4188_ == 0)
{
lean_ctor_set(v___x_4187_, 1, v___x_4192_);
lean_ctor_set(v___x_4187_, 0, v___x_4191_);
v___x_4194_ = v___x_4187_;
goto v_reusejp_4193_;
}
else
{
lean_object* v_reuseFailAlloc_4195_; 
v_reuseFailAlloc_4195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4195_, 0, v___x_4191_);
lean_ctor_set(v_reuseFailAlloc_4195_, 1, v___x_4192_);
v___x_4194_ = v_reuseFailAlloc_4195_;
goto v_reusejp_4193_;
}
v_reusejp_4193_:
{
return v___x_4194_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_x_4200_, lean_object* v_s_4201_){
_start:
{
lean_object* v_newEntries_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; 
v_newEntries_4202_ = lean_ctor_get(v_s_4201_, 0);
lean_inc(v_newEntries_4202_);
lean_dec_ref(v_s_4201_);
v___x_4203_ = l_List_reverse___redArg(v_newEntries_4202_);
v___x_4204_ = lean_array_mk(v___x_4203_);
lean_inc_ref_n(v___x_4204_, 2);
v___x_4205_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4205_, 0, v___x_4204_);
lean_ctor_set(v___x_4205_, 1, v___x_4204_);
lean_ctor_set(v___x_4205_, 2, v___x_4204_);
return v___x_4205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object* v_x_4206_, lean_object* v_s_4207_){
_start:
{
lean_object* v_res_4208_; 
v_res_4208_ = l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(v_x_4206_, v_s_4207_);
lean_dec_ref(v_x_4206_);
return v_res_4208_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_s_4209_){
_start:
{
lean_object* v_newEntries_4210_; lean_object* v___x_4212_; uint8_t v_isShared_4213_; uint8_t v_isSharedCheck_4221_; 
v_newEntries_4210_ = lean_ctor_get(v_s_4209_, 0);
v_isSharedCheck_4221_ = !lean_is_exclusive(v_s_4209_);
if (v_isSharedCheck_4221_ == 0)
{
lean_object* v_unused_4222_; 
v_unused_4222_ = lean_ctor_get(v_s_4209_, 1);
lean_dec(v_unused_4222_);
v___x_4212_ = v_s_4209_;
v_isShared_4213_ = v_isSharedCheck_4221_;
goto v_resetjp_4211_;
}
else
{
lean_inc(v_newEntries_4210_);
lean_dec(v_s_4209_);
v___x_4212_ = lean_box(0);
v_isShared_4213_ = v_isSharedCheck_4221_;
goto v_resetjp_4211_;
}
v_resetjp_4211_:
{
lean_object* v___x_4214_; lean_object* v___x_4215_; lean_object* v___x_4216_; lean_object* v___x_4217_; lean_object* v___x_4219_; 
v___x_4214_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__2___closed__4));
v___x_4215_ = l_List_lengthTR___redArg(v_newEntries_4210_);
lean_dec(v_newEntries_4210_);
v___x_4216_ = l_Nat_reprFast(v___x_4215_);
lean_dec(v___x_4215_);
v___x_4217_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4217_, 0, v___x_4216_);
if (v_isShared_4213_ == 0)
{
lean_ctor_set_tag(v___x_4212_, 5);
lean_ctor_set(v___x_4212_, 1, v___x_4217_);
lean_ctor_set(v___x_4212_, 0, v___x_4214_);
v___x_4219_ = v___x_4212_;
goto v_reusejp_4218_;
}
else
{
lean_object* v_reuseFailAlloc_4220_; 
v_reuseFailAlloc_4220_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4220_, 0, v___x_4214_);
lean_ctor_set(v_reuseFailAlloc_4220_, 1, v___x_4217_);
v___x_4219_ = v_reuseFailAlloc_4220_;
goto v_reusejp_4218_;
}
v_reusejp_4218_:
{
return v___x_4219_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_s_4223_){
_start:
{
lean_object* v_newEntries_4224_; lean_object* v___x_4225_; lean_object* v___x_4226_; 
v_newEntries_4224_ = lean_ctor_get(v_s_4223_, 0);
lean_inc(v_newEntries_4224_);
lean_dec_ref(v_s_4223_);
v___x_4225_ = l_List_reverse___redArg(v_newEntries_4224_);
v___x_4226_ = lean_array_mk(v___x_4225_);
return v___x_4226_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; lean_object* v___f_4239_; lean_object* v___f_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; 
v___x_4236_ = 0;
v___x_4237_ = lean_box(0);
v___x_4238_ = lean_box(2);
v___f_4239_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___f_4240_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4241_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__6_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4242_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__5_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4243_ = lean_alloc_closure((void*)(l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed), 1, 0);
v___x_4244_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__4_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4245_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_4245_, 0, v___x_4244_);
lean_ctor_set(v___x_4245_, 1, v___x_4243_);
lean_ctor_set(v___x_4245_, 2, v___x_4242_);
lean_ctor_set(v___x_4245_, 3, v___x_4241_);
lean_ctor_set(v___x_4245_, 4, v___f_4240_);
lean_ctor_set(v___x_4245_, 5, v___f_4239_);
lean_ctor_set(v___x_4245_, 6, v___x_4238_);
lean_ctor_set(v___x_4245_, 7, v___x_4237_);
lean_ctor_set_uint8(v___x_4245_, sizeof(void*)*8, v___x_4236_);
lean_ctor_set_uint8(v___x_4245_, sizeof(void*)*8 + 1, v___x_4236_);
return v___x_4245_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; 
v___f_4246_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4247_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_);
v___x_4248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4248_, 0, v___x_4247_);
lean_ctor_set(v___x_4248_, 1, v___f_4246_);
return v___x_4248_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4250_; lean_object* v___x_4251_; 
v___x_4250_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_);
v___x_4251_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_4250_);
return v___x_4251_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object* v_a_4252_){
_start:
{
lean_object* v_res_4253_; 
v_res_4253_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_();
return v_res_4253_;
}
}
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute(lean_object* v_n_4254_){
_start:
{
lean_object* v___x_4256_; lean_object* v___x_4257_; uint8_t v___x_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; 
v___x_4256_ = l_Lean_attributeMapRef;
v___x_4257_ = lean_st_ref_get(v___x_4256_);
v___x_4258_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_4257_, v_n_4254_);
lean_dec(v___x_4257_);
v___x_4259_ = lean_box(v___x_4258_);
v___x_4260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4260_, 0, v___x_4259_);
return v___x_4260_;
}
}
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute___boxed(lean_object* v_n_4261_, lean_object* v_a_4262_){
_start:
{
lean_object* v_res_4263_; 
v_res_4263_ = l_Lean_isBuiltinAttribute(v_n_4261_);
lean_dec(v_n_4261_);
return v_res_4263_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(lean_object* v_x_4264_, lean_object* v_x_4265_){
_start:
{
if (!lean_is_scalar(v_x_4265_))
{
lean_object* v_key_4266_; lean_object* v_tail_4267_; lean_object* v___x_4268_; 
v_key_4266_ = lean_ctor_get(v_x_4265_, 0);
v_tail_4267_ = lean_ctor_get(v_x_4265_, 2);
lean_inc(v_key_4266_);
v___x_4268_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4268_, 0, v_key_4266_);
lean_ctor_set(v___x_4268_, 1, v_x_4264_);
v_x_4264_ = v___x_4268_;
v_x_4265_ = v_tail_4267_;
goto _start;
}
else
{
return v_x_4264_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0___boxed(lean_object* v_x_4270_, lean_object* v_x_4271_){
_start:
{
lean_object* v_res_4272_; 
v_res_4272_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(v_x_4270_, v_x_4271_);
lean_dec(v_x_4271_);
return v_res_4272_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(lean_object* v_as_4273_, size_t v_i_4274_, size_t v_stop_4275_, lean_object* v_b_4276_){
_start:
{
uint8_t v___x_4277_; 
v___x_4277_ = lean_usize_dec_eq(v_i_4274_, v_stop_4275_);
if (v___x_4277_ == 0)
{
lean_object* v___x_4278_; lean_object* v___x_4279_; size_t v___x_4280_; size_t v___x_4281_; 
v___x_4278_ = lean_array_uget_borrowed(v_as_4273_, v_i_4274_);
v___x_4279_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(v_b_4276_, v___x_4278_);
v___x_4280_ = ((size_t)1ULL);
v___x_4281_ = lean_usize_add(v_i_4274_, v___x_4280_);
v_i_4274_ = v___x_4281_;
v_b_4276_ = v___x_4279_;
goto _start;
}
else
{
return v_b_4276_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1___boxed(lean_object* v_as_4283_, lean_object* v_i_4284_, lean_object* v_stop_4285_, lean_object* v_b_4286_){
_start:
{
size_t v_i_boxed_4287_; size_t v_stop_boxed_4288_; lean_object* v_res_4289_; 
v_i_boxed_4287_ = lean_unbox_usize(v_i_4284_);
lean_dec(v_i_4284_);
v_stop_boxed_4288_ = lean_unbox_usize(v_stop_4285_);
lean_dec(v_stop_4285_);
v_res_4289_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_as_4283_, v_i_boxed_4287_, v_stop_boxed_4288_, v_b_4286_);
lean_dec_ref(v_as_4283_);
return v_res_4289_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames(){
_start:
{
lean_object* v___x_4291_; lean_object* v___x_4292_; lean_object* v_buckets_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; uint8_t v___x_4297_; 
v___x_4291_ = l_Lean_attributeMapRef;
v___x_4292_ = lean_st_ref_get(v___x_4291_);
v_buckets_4293_ = lean_ctor_get(v___x_4292_, 1);
lean_inc_ref(v_buckets_4293_);
lean_dec(v___x_4292_);
v___x_4294_ = lean_box(0);
v___x_4295_ = lean_unsigned_to_nat(0u);
v___x_4296_ = lean_array_get_size(v_buckets_4293_);
v___x_4297_ = lean_nat_dec_lt(v___x_4295_, v___x_4296_);
if (v___x_4297_ == 0)
{
lean_object* v___x_4298_; 
lean_dec_ref(v_buckets_4293_);
v___x_4298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4298_, 0, v___x_4294_);
return v___x_4298_;
}
else
{
size_t v___x_4299_; size_t v___x_4300_; lean_object* v___x_4301_; lean_object* v___x_4302_; 
v___x_4299_ = ((size_t)0ULL);
v___x_4300_ = lean_usize_of_nat(v___x_4296_);
v___x_4301_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_buckets_4293_, v___x_4299_, v___x_4300_, v___x_4294_);
lean_dec_ref(v_buckets_4293_);
v___x_4302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4302_, 0, v___x_4301_);
return v___x_4302_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames___boxed(lean_object* v_a_4303_){
_start:
{
lean_object* v_res_4304_; 
v_res_4304_ = l_Lean_getBuiltinAttributeNames();
return v_res_4304_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl(lean_object* v_attrName_4306_){
_start:
{
lean_object* v___x_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; 
v___x_4308_ = l_Lean_attributeMapRef;
v___x_4309_ = lean_st_ref_get(v___x_4308_);
v___x_4310_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v___x_4309_, v_attrName_4306_);
lean_dec(v___x_4309_);
if (!lean_is_scalar(v___x_4310_))
{
lean_object* v_val_4319_; lean_object* v___x_4321_; uint8_t v_isShared_4322_; uint8_t v_isSharedCheck_4326_; 
lean_dec(v_attrName_4306_);
v_val_4319_ = lean_ctor_get(v___x_4310_, 0);
v_isSharedCheck_4326_ = !lean_is_exclusive(v___x_4310_);
if (v_isSharedCheck_4326_ == 0)
{
v___x_4321_ = v___x_4310_;
v_isShared_4322_ = v_isSharedCheck_4326_;
goto v_resetjp_4320_;
}
else
{
lean_inc(v_val_4319_);
lean_dec(v___x_4310_);
v___x_4321_ = lean_box(0);
v_isShared_4322_ = v_isSharedCheck_4326_;
goto v_resetjp_4320_;
}
v_resetjp_4320_:
{
lean_object* v___x_4324_; 
if (v_isShared_4322_ == 0)
{
lean_ctor_set_tag(v___x_4321_, 0);
v___x_4324_ = v___x_4321_;
goto v_reusejp_4323_;
}
else
{
lean_object* v_reuseFailAlloc_4325_; 
v_reuseFailAlloc_4325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4325_, 0, v_val_4319_);
v___x_4324_ = v_reuseFailAlloc_4325_;
goto v_reusejp_4323_;
}
v_reusejp_4323_:
{
return v___x_4324_;
}
}
}
else
{
lean_object* v___x_4311_; uint8_t v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; 
v___x_4311_ = ((lean_object*)(l_Lean_getBuiltinAttributeImpl___closed__0));
v___x_4312_ = 1;
v___x_4313_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4306_, v___x_4312_);
v___x_4314_ = lean_string_append(v___x_4311_, v___x_4313_);
lean_dec_ref(v___x_4313_);
v___x_4315_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4316_ = lean_string_append(v___x_4314_, v___x_4315_);
v___x_4317_ = lean_mk_io_user_error(v___x_4316_);
v___x_4318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4318_, 0, v___x_4317_);
return v___x_4318_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl___boxed(lean_object* v_attrName_4327_, lean_object* v_a_4328_){
_start:
{
lean_object* v_res_4329_; 
v_res_4329_ = l_Lean_getBuiltinAttributeImpl(v_attrName_4327_);
return v_res_4329_;
}
}
static lean_object* _init_l_Lean_isAttribute___closed__0(void){
_start:
{
lean_object* v___x_4330_; lean_object* v___x_4331_; 
v___x_4330_ = l_Lean_instInhabitedAttributeExtensionState_default;
v___x_4331_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_4330_);
return v___x_4331_;
}
}
LEAN_EXPORT uint8_t l_Lean_isAttribute(lean_object* v_env_4332_, lean_object* v_attrName_4333_){
_start:
{
lean_object* v___x_4334_; lean_object* v_toEnvExtension_4335_; lean_object* v_asyncMode_4336_; lean_object* v___x_4337_; uint8_t v___x_4338_; lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v_state_4341_; lean_object* v_map_4342_; uint8_t v___x_4343_; 
v___x_4334_ = l_Lean_attributeExtension;
v_toEnvExtension_4335_ = lean_ctor_get(v___x_4334_, 0);
v_asyncMode_4336_ = lean_ctor_get(v_toEnvExtension_4335_, 2);
v___x_4337_ = lean_box(0);
v___x_4338_ = 0;
v___x_4339_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4340_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4339_, v_toEnvExtension_4335_, v_env_4332_, v_asyncMode_4336_, v___x_4337_, v___x_4338_);
v_state_4341_ = lean_ctor_get(v___x_4340_, 1);
lean_inc(v_state_4341_);
lean_dec(v___x_4340_);
v_map_4342_ = lean_ctor_get(v_state_4341_, 1);
lean_inc_ref(v_map_4342_);
lean_dec(v_state_4341_);
v___x_4343_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_map_4342_, v_attrName_4333_);
lean_dec_ref(v_map_4342_);
return v___x_4343_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAttribute___boxed(lean_object* v_env_4344_, lean_object* v_attrName_4345_){
_start:
{
uint8_t v_res_4346_; lean_object* v_r_4347_; 
v_res_4346_ = l_Lean_isAttribute(v_env_4344_, v_attrName_4345_);
lean_dec(v_attrName_4345_);
lean_dec_ref(v_env_4344_);
v_r_4347_ = lean_box(v_res_4346_);
return v_r_4347_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeNames(lean_object* v_env_4348_){
_start:
{
lean_object* v___x_4349_; lean_object* v_toEnvExtension_4350_; lean_object* v_asyncMode_4351_; lean_object* v___x_4352_; uint8_t v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v_state_4356_; lean_object* v_map_4357_; lean_object* v_buckets_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; uint8_t v___x_4362_; 
v___x_4349_ = l_Lean_attributeExtension;
v_toEnvExtension_4350_ = lean_ctor_get(v___x_4349_, 0);
v_asyncMode_4351_ = lean_ctor_get(v_toEnvExtension_4350_, 2);
v___x_4352_ = lean_box(0);
v___x_4353_ = 0;
v___x_4354_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4355_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4354_, v_toEnvExtension_4350_, v_env_4348_, v_asyncMode_4351_, v___x_4352_, v___x_4353_);
v_state_4356_ = lean_ctor_get(v___x_4355_, 1);
lean_inc(v_state_4356_);
lean_dec(v___x_4355_);
v_map_4357_ = lean_ctor_get(v_state_4356_, 1);
lean_inc_ref(v_map_4357_);
lean_dec(v_state_4356_);
v_buckets_4358_ = lean_ctor_get(v_map_4357_, 1);
lean_inc_ref(v_buckets_4358_);
lean_dec_ref(v_map_4357_);
v___x_4359_ = lean_box(0);
v___x_4360_ = lean_unsigned_to_nat(0u);
v___x_4361_ = lean_array_get_size(v_buckets_4358_);
v___x_4362_ = lean_nat_dec_lt(v___x_4360_, v___x_4361_);
if (v___x_4362_ == 0)
{
lean_dec_ref(v_buckets_4358_);
return v___x_4359_;
}
else
{
size_t v___x_4363_; size_t v___x_4364_; lean_object* v___x_4365_; 
v___x_4363_ = ((size_t)0ULL);
v___x_4364_ = lean_usize_of_nat(v___x_4361_);
v___x_4365_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_buckets_4358_, v___x_4363_, v___x_4364_, v___x_4359_);
lean_dec_ref(v_buckets_4358_);
return v___x_4365_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeNames___boxed(lean_object* v_env_4366_){
_start:
{
lean_object* v_res_4367_; 
v_res_4367_ = l_Lean_getAttributeNames(v_env_4366_);
lean_dec_ref(v_env_4366_);
return v_res_4367_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl(lean_object* v_env_4368_, lean_object* v_attrName_4369_){
_start:
{
lean_object* v___x_4370_; lean_object* v_toEnvExtension_4371_; lean_object* v_asyncMode_4372_; lean_object* v___x_4373_; uint8_t v___x_4374_; lean_object* v___x_4375_; lean_object* v___x_4376_; lean_object* v_state_4377_; lean_object* v_map_4378_; lean_object* v___x_4379_; 
v___x_4370_ = l_Lean_attributeExtension;
v_toEnvExtension_4371_ = lean_ctor_get(v___x_4370_, 0);
v_asyncMode_4372_ = lean_ctor_get(v_toEnvExtension_4371_, 2);
v___x_4373_ = lean_box(0);
v___x_4374_ = 0;
v___x_4375_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4376_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4375_, v_toEnvExtension_4371_, v_env_4368_, v_asyncMode_4372_, v___x_4373_, v___x_4374_);
v_state_4377_ = lean_ctor_get(v___x_4376_, 1);
lean_inc(v_state_4377_);
lean_dec(v___x_4376_);
v_map_4378_ = lean_ctor_get(v_state_4377_, 1);
lean_inc_ref(v_map_4378_);
lean_dec(v_state_4377_);
v___x_4379_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_map_4378_, v_attrName_4369_);
lean_dec_ref(v_map_4378_);
if (!lean_is_scalar(v___x_4379_))
{
lean_object* v_val_4387_; lean_object* v___x_4389_; uint8_t v_isShared_4390_; uint8_t v_isSharedCheck_4394_; 
lean_dec(v_attrName_4369_);
v_val_4387_ = lean_ctor_get(v___x_4379_, 0);
v_isSharedCheck_4394_ = !lean_is_exclusive(v___x_4379_);
if (v_isSharedCheck_4394_ == 0)
{
v___x_4389_ = v___x_4379_;
v_isShared_4390_ = v_isSharedCheck_4394_;
goto v_resetjp_4388_;
}
else
{
lean_inc(v_val_4387_);
lean_dec(v___x_4379_);
v___x_4389_ = lean_box(0);
v_isShared_4390_ = v_isSharedCheck_4394_;
goto v_resetjp_4388_;
}
v_resetjp_4388_:
{
lean_object* v___x_4392_; 
if (v_isShared_4390_ == 0)
{
v___x_4392_ = v___x_4389_;
goto v_reusejp_4391_;
}
else
{
lean_object* v_reuseFailAlloc_4393_; 
v_reuseFailAlloc_4393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4393_, 0, v_val_4387_);
v___x_4392_ = v_reuseFailAlloc_4393_;
goto v_reusejp_4391_;
}
v_reusejp_4391_:
{
return v___x_4392_;
}
}
}
else
{
lean_object* v___x_4380_; uint8_t v___x_4381_; lean_object* v___x_4382_; lean_object* v___x_4383_; lean_object* v___x_4384_; lean_object* v___x_4385_; lean_object* v___x_4386_; 
v___x_4380_ = ((lean_object*)(l_Lean_getBuiltinAttributeImpl___closed__0));
v___x_4381_ = 1;
v___x_4382_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4369_, v___x_4381_);
v___x_4383_ = lean_string_append(v___x_4380_, v___x_4382_);
lean_dec_ref(v___x_4382_);
v___x_4384_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4385_ = lean_string_append(v___x_4383_, v___x_4384_);
v___x_4386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4386_, 0, v___x_4385_);
return v___x_4386_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl___boxed(lean_object* v_env_4395_, lean_object* v_attrName_4396_){
_start:
{
lean_object* v_res_4397_; 
v_res_4397_ = l_Lean_getAttributeImpl(v_env_4395_, v_attrName_4396_);
lean_dec_ref(v_env_4395_);
return v_res_4397_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___lam__0(lean_object* v_addEntryFn_4398_, lean_object* v___x_4399_, lean_object* v_s_4400_){
_start:
{
lean_object* v_importedEntries_4401_; lean_object* v_state_4402_; lean_object* v___x_4404_; uint8_t v_isShared_4405_; uint8_t v_isSharedCheck_4410_; 
v_importedEntries_4401_ = lean_ctor_get(v_s_4400_, 0);
v_state_4402_ = lean_ctor_get(v_s_4400_, 1);
v_isSharedCheck_4410_ = !lean_is_exclusive(v_s_4400_);
if (v_isSharedCheck_4410_ == 0)
{
v___x_4404_ = v_s_4400_;
v_isShared_4405_ = v_isSharedCheck_4410_;
goto v_resetjp_4403_;
}
else
{
lean_inc(v_state_4402_);
lean_inc(v_importedEntries_4401_);
lean_dec(v_s_4400_);
v___x_4404_ = lean_box(0);
v_isShared_4405_ = v_isSharedCheck_4410_;
goto v_resetjp_4403_;
}
v_resetjp_4403_:
{
lean_object* v_state_4406_; lean_object* v___x_4408_; 
v_state_4406_ = lean_apply_2(v_addEntryFn_4398_, v_state_4402_, v___x_4399_);
if (v_isShared_4405_ == 0)
{
lean_ctor_set(v___x_4404_, 1, v_state_4406_);
v___x_4408_ = v___x_4404_;
goto v_reusejp_4407_;
}
else
{
lean_object* v_reuseFailAlloc_4409_; 
v_reuseFailAlloc_4409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4409_, 0, v_importedEntries_4401_);
lean_ctor_set(v_reuseFailAlloc_4409_, 1, v_state_4406_);
v___x_4408_ = v_reuseFailAlloc_4409_;
goto v_reusejp_4407_;
}
v_reusejp_4407_:
{
return v___x_4408_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder(lean_object* v_env_4411_, lean_object* v_builderId_4412_, lean_object* v_ref_4413_, lean_object* v_args_4414_){
_start:
{
lean_object* v_entry_4416_; lean_object* v___x_4417_; 
v_entry_4416_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_entry_4416_, 0, v_builderId_4412_);
lean_ctor_set(v_entry_4416_, 1, v_ref_4413_);
lean_ctor_set(v_entry_4416_, 2, v_args_4414_);
lean_inc_ref(v_entry_4416_);
v___x_4417_ = l_Lean_mkAttributeImplOfEntry(v_entry_4416_);
if (lean_ptr_tag(v___x_4417_) == 0)
{
lean_object* v_a_4418_; lean_object* v___x_4420_; uint8_t v_isShared_4421_; uint8_t v_isSharedCheck_4452_; 
v_a_4418_ = lean_ctor_get(v___x_4417_, 0);
v_isSharedCheck_4452_ = !lean_is_exclusive(v___x_4417_);
if (v_isSharedCheck_4452_ == 0)
{
v___x_4420_ = v___x_4417_;
v_isShared_4421_ = v_isSharedCheck_4452_;
goto v_resetjp_4419_;
}
else
{
lean_inc(v_a_4418_);
lean_dec(v___x_4417_);
v___x_4420_ = lean_box(0);
v_isShared_4421_ = v_isSharedCheck_4452_;
goto v_resetjp_4419_;
}
v_resetjp_4419_:
{
lean_object* v_toAttributeImplCore_4422_; lean_object* v_name_4423_; uint8_t v___x_4424_; 
v_toAttributeImplCore_4422_ = lean_ctor_get(v_a_4418_, 0);
v_name_4423_ = lean_ctor_get(v_toAttributeImplCore_4422_, 1);
v___x_4424_ = l_Lean_isAttribute(v_env_4411_, v_name_4423_);
if (v___x_4424_ == 0)
{
lean_object* v___x_4425_; lean_object* v_toEnvExtension_4426_; lean_object* v_addEntryFn_4427_; lean_object* v_asyncMode_4428_; uint8_t v_logWrites_4429_; lean_object* v___x_4430_; lean_object* v___f_4431_; lean_object* v___x_4432_; uint8_t v___x_4433_; 
v___x_4425_ = l_Lean_attributeExtension;
v_toEnvExtension_4426_ = lean_ctor_get(v___x_4425_, 0);
v_addEntryFn_4427_ = lean_ctor_get(v___x_4425_, 3);
v_asyncMode_4428_ = lean_ctor_get(v_toEnvExtension_4426_, 2);
v_logWrites_4429_ = lean_ctor_get_uint8(v_toEnvExtension_4426_, sizeof(void*)*6);
v___x_4430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4430_, 0, v_entry_4416_);
lean_ctor_set(v___x_4430_, 1, v_a_4418_);
lean_inc(v_addEntryFn_4427_);
v___f_4431_ = lean_alloc_closure((void*)(l_Lean_registerAttributeOfBuilder___lam__0), 3, 2);
lean_closure_set(v___f_4431_, 0, v_addEntryFn_4427_);
lean_closure_set(v___f_4431_, 1, v___x_4430_);
v___x_4432_ = lean_box(0);
v___x_4433_ = 1;
if (v_logWrites_4429_ == 0)
{
lean_object* v___x_4434_; lean_object* v___x_4436_; 
lean_inc_ref(v_toEnvExtension_4426_);
v___x_4434_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4426_, v_env_4411_, v___f_4431_, v_asyncMode_4428_, v___x_4432_, v___x_4433_);
if (v_isShared_4421_ == 0)
{
lean_ctor_set(v___x_4420_, 0, v___x_4434_);
v___x_4436_ = v___x_4420_;
goto v_reusejp_4435_;
}
else
{
lean_object* v_reuseFailAlloc_4437_; 
v_reuseFailAlloc_4437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4437_, 0, v___x_4434_);
v___x_4436_ = v_reuseFailAlloc_4437_;
goto v_reusejp_4435_;
}
v_reusejp_4435_:
{
return v___x_4436_;
}
}
else
{
lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4441_; 
lean_inc_ref_n(v_toEnvExtension_4426_, 2);
v___x_4438_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4426_, v_env_4411_);
lean_dec_ref(v_env_4411_);
v___x_4439_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4426_, v___x_4438_, v___f_4431_, v_asyncMode_4428_, v___x_4432_, v___x_4433_);
if (v_isShared_4421_ == 0)
{
lean_ctor_set(v___x_4420_, 0, v___x_4439_);
v___x_4441_ = v___x_4420_;
goto v_reusejp_4440_;
}
else
{
lean_object* v_reuseFailAlloc_4442_; 
v_reuseFailAlloc_4442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4442_, 0, v___x_4439_);
v___x_4441_ = v_reuseFailAlloc_4442_;
goto v_reusejp_4440_;
}
v_reusejp_4440_:
{
return v___x_4441_;
}
}
}
else
{
lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___x_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___x_4448_; lean_object* v___x_4450_; 
lean_inc(v_name_4423_);
lean_dec(v_a_4418_);
lean_dec_ref_known(v_entry_4416_, 3);
lean_dec_ref(v_env_4411_);
v___x_4443_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__2));
v___x_4444_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4423_, v___x_4424_);
v___x_4445_ = lean_string_append(v___x_4443_, v___x_4444_);
lean_dec_ref(v___x_4444_);
v___x_4446_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__3));
v___x_4447_ = lean_string_append(v___x_4445_, v___x_4446_);
v___x_4448_ = lean_mk_io_user_error(v___x_4447_);
if (v_isShared_4421_ == 0)
{
lean_ctor_set_tag(v___x_4420_, 1);
lean_ctor_set(v___x_4420_, 0, v___x_4448_);
v___x_4450_ = v___x_4420_;
goto v_reusejp_4449_;
}
else
{
lean_object* v_reuseFailAlloc_4451_; 
v_reuseFailAlloc_4451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4451_, 0, v___x_4448_);
v___x_4450_ = v_reuseFailAlloc_4451_;
goto v_reusejp_4449_;
}
v_reusejp_4449_:
{
return v___x_4450_;
}
}
}
}
else
{
lean_object* v_a_4453_; lean_object* v___x_4455_; uint8_t v_isShared_4456_; uint8_t v_isSharedCheck_4460_; 
lean_dec_ref_known(v_entry_4416_, 3);
lean_dec_ref(v_env_4411_);
v_a_4453_ = lean_ctor_get(v___x_4417_, 0);
v_isSharedCheck_4460_ = !lean_is_exclusive(v___x_4417_);
if (v_isSharedCheck_4460_ == 0)
{
v___x_4455_ = v___x_4417_;
v_isShared_4456_ = v_isSharedCheck_4460_;
goto v_resetjp_4454_;
}
else
{
lean_inc(v_a_4453_);
lean_dec(v___x_4417_);
v___x_4455_ = lean_box(0);
v_isShared_4456_ = v_isSharedCheck_4460_;
goto v_resetjp_4454_;
}
v_resetjp_4454_:
{
lean_object* v___x_4458_; 
if (v_isShared_4456_ == 0)
{
v___x_4458_ = v___x_4455_;
goto v_reusejp_4457_;
}
else
{
lean_object* v_reuseFailAlloc_4459_; 
v_reuseFailAlloc_4459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4459_, 0, v_a_4453_);
v___x_4458_ = v_reuseFailAlloc_4459_;
goto v_reusejp_4457_;
}
v_reusejp_4457_:
{
return v___x_4458_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___boxed(lean_object* v_env_4461_, lean_object* v_builderId_4462_, lean_object* v_ref_4463_, lean_object* v_args_4464_, lean_object* v_a_4465_){
_start:
{
lean_object* v_res_4466_; 
v_res_4466_ = l_Lean_registerAttributeOfBuilder(v_env_4461_, v_builderId_4462_, v_ref_4463_, v_args_4464_);
return v_res_4466_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(lean_object* v_x_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_){
_start:
{
if (lean_ptr_tag(v_x_4467_) == 0)
{
lean_object* v_a_4471_; lean_object* v___x_4472_; lean_object* v___x_4473_; 
v_a_4471_ = lean_ctor_get(v_x_4467_, 0);
lean_inc(v_a_4471_);
lean_dec_ref_known(v_x_4467_, 1);
v___x_4472_ = l_Lean_stringToMessageData(v_a_4471_);
v___x_4473_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_4472_, v___y_4468_, v___y_4469_);
return v___x_4473_;
}
else
{
lean_object* v_a_4474_; lean_object* v___x_4476_; uint8_t v_isShared_4477_; uint8_t v_isSharedCheck_4481_; 
v_a_4474_ = lean_ctor_get(v_x_4467_, 0);
v_isSharedCheck_4481_ = !lean_is_exclusive(v_x_4467_);
if (v_isSharedCheck_4481_ == 0)
{
v___x_4476_ = v_x_4467_;
v_isShared_4477_ = v_isSharedCheck_4481_;
goto v_resetjp_4475_;
}
else
{
lean_inc(v_a_4474_);
lean_dec(v_x_4467_);
v___x_4476_ = lean_box(0);
v_isShared_4477_ = v_isSharedCheck_4481_;
goto v_resetjp_4475_;
}
v_resetjp_4475_:
{
lean_object* v___x_4479_; 
if (v_isShared_4477_ == 0)
{
lean_ctor_set_tag(v___x_4476_, 0);
v___x_4479_ = v___x_4476_;
goto v_reusejp_4478_;
}
else
{
lean_object* v_reuseFailAlloc_4480_; 
v_reuseFailAlloc_4480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4480_, 0, v_a_4474_);
v___x_4479_ = v_reuseFailAlloc_4480_;
goto v_reusejp_4478_;
}
v_reusejp_4478_:
{
return v___x_4479_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg___boxed(lean_object* v_x_4482_, lean_object* v___y_4483_, lean_object* v___y_4484_, lean_object* v___y_4485_){
_start:
{
lean_object* v_res_4486_; 
v_res_4486_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v_x_4482_, v___y_4483_, v___y_4484_);
lean_dec(v___y_4484_);
lean_dec_ref(v___y_4483_);
return v_res_4486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_add(lean_object* v_declName_4487_, lean_object* v_attrName_4488_, lean_object* v_stx_4489_, uint8_t v_kind_4490_, lean_object* v_a_4491_, lean_object* v_a_4492_){
_start:
{
lean_object* v___x_4494_; lean_object* v_env_4495_; lean_object* v___x_4496_; lean_object* v___x_4497_; 
v___x_4494_ = lean_st_ref_get(v_a_4492_);
v_env_4495_ = lean_ctor_get(v___x_4494_, 0);
lean_inc_ref(v_env_4495_);
lean_dec(v___x_4494_);
v___x_4496_ = l_Lean_getAttributeImpl(v_env_4495_, v_attrName_4488_);
lean_dec_ref(v_env_4495_);
v___x_4497_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v___x_4496_, v_a_4491_, v_a_4492_);
if (lean_ptr_tag(v___x_4497_) == 0)
{
lean_object* v_a_4498_; lean_object* v_add_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; 
v_a_4498_ = lean_ctor_get(v___x_4497_, 0);
lean_inc(v_a_4498_);
lean_dec_ref_known(v___x_4497_, 1);
v_add_4499_ = lean_ctor_get(v_a_4498_, 1);
lean_inc_ref(v_add_4499_);
lean_dec(v_a_4498_);
v___x_4500_ = lean_box(v_kind_4490_);
lean_inc(v_a_4492_);
lean_inc_ref(v_a_4491_);
v___x_4501_ = lean_apply_6(v_add_4499_, v_declName_4487_, v_stx_4489_, v___x_4500_, v_a_4491_, v_a_4492_, lean_box(0));
return v___x_4501_;
}
else
{
lean_object* v_a_4502_; lean_object* v___x_4504_; uint8_t v_isShared_4505_; uint8_t v_isSharedCheck_4509_; 
lean_dec(v_stx_4489_);
lean_dec(v_declName_4487_);
v_a_4502_ = lean_ctor_get(v___x_4497_, 0);
v_isSharedCheck_4509_ = !lean_is_exclusive(v___x_4497_);
if (v_isSharedCheck_4509_ == 0)
{
v___x_4504_ = v___x_4497_;
v_isShared_4505_ = v_isSharedCheck_4509_;
goto v_resetjp_4503_;
}
else
{
lean_inc(v_a_4502_);
lean_dec(v___x_4497_);
v___x_4504_ = lean_box(0);
v_isShared_4505_ = v_isSharedCheck_4509_;
goto v_resetjp_4503_;
}
v_resetjp_4503_:
{
lean_object* v___x_4507_; 
if (v_isShared_4505_ == 0)
{
v___x_4507_ = v___x_4504_;
goto v_reusejp_4506_;
}
else
{
lean_object* v_reuseFailAlloc_4508_; 
v_reuseFailAlloc_4508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4508_, 0, v_a_4502_);
v___x_4507_ = v_reuseFailAlloc_4508_;
goto v_reusejp_4506_;
}
v_reusejp_4506_:
{
return v___x_4507_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_add___boxed(lean_object* v_declName_4510_, lean_object* v_attrName_4511_, lean_object* v_stx_4512_, lean_object* v_kind_4513_, lean_object* v_a_4514_, lean_object* v_a_4515_, lean_object* v_a_4516_){
_start:
{
uint8_t v_kind_boxed_4517_; lean_object* v_res_4518_; 
v_kind_boxed_4517_ = lean_unbox(v_kind_4513_);
v_res_4518_ = l_Lean_Attribute_add(v_declName_4510_, v_attrName_4511_, v_stx_4512_, v_kind_boxed_4517_, v_a_4514_, v_a_4515_);
lean_dec(v_a_4515_);
lean_dec_ref(v_a_4514_);
return v_res_4518_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(lean_object* v_00_u03b1_4519_, lean_object* v_x_4520_, lean_object* v___y_4521_, lean_object* v___y_4522_){
_start:
{
lean_object* v___x_4524_; 
v___x_4524_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v_x_4520_, v___y_4521_, v___y_4522_);
return v___x_4524_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___boxed(lean_object* v_00_u03b1_4525_, lean_object* v_x_4526_, lean_object* v___y_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_){
_start:
{
lean_object* v_res_4530_; 
v_res_4530_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(v_00_u03b1_4525_, v_x_4526_, v___y_4527_, v___y_4528_);
lean_dec(v___y_4528_);
lean_dec_ref(v___y_4527_);
return v_res_4530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_erase(lean_object* v_declName_4531_, lean_object* v_attrName_4532_, lean_object* v_a_4533_, lean_object* v_a_4534_){
_start:
{
lean_object* v___x_4536_; lean_object* v_env_4537_; lean_object* v___x_4538_; lean_object* v___x_4539_; 
v___x_4536_ = lean_st_ref_get(v_a_4534_);
v_env_4537_ = lean_ctor_get(v___x_4536_, 0);
lean_inc_ref(v_env_4537_);
lean_dec(v___x_4536_);
v___x_4538_ = l_Lean_getAttributeImpl(v_env_4537_, v_attrName_4532_);
lean_dec_ref(v_env_4537_);
v___x_4539_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v___x_4538_, v_a_4533_, v_a_4534_);
if (lean_ptr_tag(v___x_4539_) == 0)
{
lean_object* v_a_4540_; lean_object* v_erase_4541_; lean_object* v___x_4542_; 
v_a_4540_ = lean_ctor_get(v___x_4539_, 0);
lean_inc(v_a_4540_);
lean_dec_ref_known(v___x_4539_, 1);
v_erase_4541_ = lean_ctor_get(v_a_4540_, 2);
lean_inc_ref(v_erase_4541_);
lean_dec(v_a_4540_);
lean_inc(v_a_4534_);
lean_inc_ref(v_a_4533_);
v___x_4542_ = lean_apply_4(v_erase_4541_, v_declName_4531_, v_a_4533_, v_a_4534_, lean_box(0));
return v___x_4542_;
}
else
{
lean_object* v_a_4543_; lean_object* v___x_4545_; uint8_t v_isShared_4546_; uint8_t v_isSharedCheck_4550_; 
lean_dec(v_declName_4531_);
v_a_4543_ = lean_ctor_get(v___x_4539_, 0);
v_isSharedCheck_4550_ = !lean_is_exclusive(v___x_4539_);
if (v_isSharedCheck_4550_ == 0)
{
v___x_4545_ = v___x_4539_;
v_isShared_4546_ = v_isSharedCheck_4550_;
goto v_resetjp_4544_;
}
else
{
lean_inc(v_a_4543_);
lean_dec(v___x_4539_);
v___x_4545_ = lean_box(0);
v_isShared_4546_ = v_isSharedCheck_4550_;
goto v_resetjp_4544_;
}
v_resetjp_4544_:
{
lean_object* v___x_4548_; 
if (v_isShared_4546_ == 0)
{
v___x_4548_ = v___x_4545_;
goto v_reusejp_4547_;
}
else
{
lean_object* v_reuseFailAlloc_4549_; 
v_reuseFailAlloc_4549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4549_, 0, v_a_4543_);
v___x_4548_ = v_reuseFailAlloc_4549_;
goto v_reusejp_4547_;
}
v_reusejp_4547_:
{
return v___x_4548_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_erase___boxed(lean_object* v_declName_4551_, lean_object* v_attrName_4552_, lean_object* v_a_4553_, lean_object* v_a_4554_, lean_object* v_a_4555_){
_start:
{
lean_object* v_res_4556_; 
v_res_4556_ = l_Lean_Attribute_erase(v_declName_4551_, v_attrName_4552_, v_a_4553_, v_a_4554_);
lean_dec(v_a_4554_);
lean_dec_ref(v_a_4553_);
return v_res_4556_;
}
}
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___lam__0(lean_object* v___y_4557_, lean_object* v_ps_4558_){
_start:
{
lean_object* v_importedEntries_4559_; lean_object* v___x_4561_; uint8_t v_isShared_4562_; uint8_t v_isSharedCheck_4566_; 
v_importedEntries_4559_ = lean_ctor_get(v_ps_4558_, 0);
v_isSharedCheck_4566_ = !lean_is_exclusive(v_ps_4558_);
if (v_isSharedCheck_4566_ == 0)
{
lean_object* v_unused_4567_; 
v_unused_4567_ = lean_ctor_get(v_ps_4558_, 1);
lean_dec(v_unused_4567_);
v___x_4561_ = v_ps_4558_;
v_isShared_4562_ = v_isSharedCheck_4566_;
goto v_resetjp_4560_;
}
else
{
lean_inc(v_importedEntries_4559_);
lean_dec(v_ps_4558_);
v___x_4561_ = lean_box(0);
v_isShared_4562_ = v_isSharedCheck_4566_;
goto v_resetjp_4560_;
}
v_resetjp_4560_:
{
lean_object* v___x_4564_; 
if (v_isShared_4562_ == 0)
{
lean_ctor_set(v___x_4561_, 1, v___y_4557_);
v___x_4564_ = v___x_4561_;
goto v_reusejp_4563_;
}
else
{
lean_object* v_reuseFailAlloc_4565_; 
v_reuseFailAlloc_4565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4565_, 0, v_importedEntries_4559_);
lean_ctor_set(v_reuseFailAlloc_4565_, 1, v___y_4557_);
v___x_4564_ = v_reuseFailAlloc_4565_;
goto v_reusejp_4563_;
}
v_reusejp_4563_:
{
return v___x_4564_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(lean_object* v_x_4568_, lean_object* v_x_4569_){
_start:
{
if (!lean_is_scalar(v_x_4569_))
{
lean_object* v_key_4570_; lean_object* v_value_4571_; lean_object* v_tail_4572_; lean_object* v_newEntries_4573_; lean_object* v_map_4574_; uint8_t v___x_4575_; 
v_key_4570_ = lean_ctor_get(v_x_4569_, 0);
lean_inc(v_key_4570_);
v_value_4571_ = lean_ctor_get(v_x_4569_, 1);
lean_inc(v_value_4571_);
v_tail_4572_ = lean_ctor_get(v_x_4569_, 2);
lean_inc(v_tail_4572_);
lean_dec_ref_known(v_x_4569_, 3);
v_newEntries_4573_ = lean_ctor_get(v_x_4568_, 0);
v_map_4574_ = lean_ctor_get(v_x_4568_, 1);
v___x_4575_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_map_4574_, v_key_4570_);
if (v___x_4575_ == 0)
{
lean_object* v___x_4577_; uint8_t v_isShared_4578_; uint8_t v_isSharedCheck_4584_; 
lean_inc_ref(v_map_4574_);
lean_inc(v_newEntries_4573_);
v_isSharedCheck_4584_ = !lean_is_exclusive(v_x_4568_);
if (v_isSharedCheck_4584_ == 0)
{
lean_object* v_unused_4585_; lean_object* v_unused_4586_; 
v_unused_4585_ = lean_ctor_get(v_x_4568_, 1);
lean_dec(v_unused_4585_);
v_unused_4586_ = lean_ctor_get(v_x_4568_, 0);
lean_dec(v_unused_4586_);
v___x_4577_ = v_x_4568_;
v_isShared_4578_ = v_isSharedCheck_4584_;
goto v_resetjp_4576_;
}
else
{
lean_dec(v_x_4568_);
v___x_4577_ = lean_box(0);
v_isShared_4578_ = v_isSharedCheck_4584_;
goto v_resetjp_4576_;
}
v_resetjp_4576_:
{
lean_object* v___x_4579_; lean_object* v___x_4581_; 
v___x_4579_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_map_4574_, v_key_4570_, v_value_4571_);
if (v_isShared_4578_ == 0)
{
lean_ctor_set(v___x_4577_, 1, v___x_4579_);
v___x_4581_ = v___x_4577_;
goto v_reusejp_4580_;
}
else
{
lean_object* v_reuseFailAlloc_4583_; 
v_reuseFailAlloc_4583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4583_, 0, v_newEntries_4573_);
lean_ctor_set(v_reuseFailAlloc_4583_, 1, v___x_4579_);
v___x_4581_ = v_reuseFailAlloc_4583_;
goto v_reusejp_4580_;
}
v_reusejp_4580_:
{
v_x_4568_ = v___x_4581_;
v_x_4569_ = v_tail_4572_;
goto _start;
}
}
}
else
{
lean_dec(v_value_4571_);
lean_dec(v_key_4570_);
v_x_4569_ = v_tail_4572_;
goto _start;
}
}
else
{
return v_x_4568_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(lean_object* v_as_4588_, size_t v_i_4589_, size_t v_stop_4590_, lean_object* v_b_4591_){
_start:
{
uint8_t v___x_4592_; 
v___x_4592_ = lean_usize_dec_eq(v_i_4589_, v_stop_4590_);
if (v___x_4592_ == 0)
{
lean_object* v___x_4593_; lean_object* v___x_4594_; size_t v___x_4595_; size_t v___x_4596_; 
v___x_4593_ = lean_array_uget_borrowed(v_as_4588_, v_i_4589_);
lean_inc(v___x_4593_);
v___x_4594_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(v_b_4591_, v___x_4593_);
v___x_4595_ = ((size_t)1ULL);
v___x_4596_ = lean_usize_add(v_i_4589_, v___x_4595_);
v_i_4589_ = v___x_4596_;
v_b_4591_ = v___x_4594_;
goto _start;
}
else
{
return v_b_4591_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1___boxed(lean_object* v_as_4598_, lean_object* v_i_4599_, lean_object* v_stop_4600_, lean_object* v_b_4601_){
_start:
{
size_t v_i_boxed_4602_; size_t v_stop_boxed_4603_; lean_object* v_res_4604_; 
v_i_boxed_4602_ = lean_unbox_usize(v_i_4599_);
lean_dec(v_i_4599_);
v_stop_boxed_4603_ = lean_unbox_usize(v_stop_4600_);
lean_dec(v_stop_4600_);
v_res_4604_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(v_as_4598_, v_i_boxed_4602_, v_stop_boxed_4603_, v_b_4601_);
lean_dec_ref(v_as_4598_);
return v_res_4604_;
}
}
LEAN_EXPORT lean_object* lean_update_env_attributes(lean_object* v_env_4605_){
_start:
{
lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; lean_object* v_toEnvExtension_4610_; lean_object* v_asyncMode_4611_; uint8_t v_logWrites_4612_; lean_object* v___y_4614_; lean_object* v___x_4623_; uint8_t v___x_4624_; lean_object* v___x_4625_; lean_object* v___x_4626_; lean_object* v_state_4627_; lean_object* v_buckets_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; uint8_t v___x_4631_; 
v___x_4607_ = l_Lean_attributeMapRef;
v___x_4608_ = lean_st_ref_get(v___x_4607_);
v___x_4609_ = l_Lean_attributeExtension;
v_toEnvExtension_4610_ = lean_ctor_get(v___x_4609_, 0);
v_asyncMode_4611_ = lean_ctor_get(v_toEnvExtension_4610_, 2);
v_logWrites_4612_ = lean_ctor_get_uint8(v_toEnvExtension_4610_, sizeof(void*)*6);
v___x_4623_ = lean_box(0);
v___x_4624_ = 0;
v___x_4625_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4626_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4625_, v_toEnvExtension_4610_, v_env_4605_, v_asyncMode_4611_, v___x_4623_, v___x_4624_);
v_state_4627_ = lean_ctor_get(v___x_4626_, 1);
lean_inc(v_state_4627_);
lean_dec(v___x_4626_);
v_buckets_4628_ = lean_ctor_get(v___x_4608_, 1);
lean_inc_ref(v_buckets_4628_);
lean_dec(v___x_4608_);
v___x_4629_ = lean_unsigned_to_nat(0u);
v___x_4630_ = lean_array_get_size(v_buckets_4628_);
v___x_4631_ = lean_nat_dec_lt(v___x_4629_, v___x_4630_);
if (v___x_4631_ == 0)
{
lean_dec_ref(v_buckets_4628_);
v___y_4614_ = v_state_4627_;
goto v___jp_4613_;
}
else
{
size_t v___x_4632_; size_t v___x_4633_; lean_object* v___x_4634_; 
v___x_4632_ = ((size_t)0ULL);
v___x_4633_ = lean_usize_of_nat(v___x_4630_);
v___x_4634_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(v_buckets_4628_, v___x_4632_, v___x_4633_, v_state_4627_);
lean_dec_ref(v_buckets_4628_);
v___y_4614_ = v___x_4634_;
goto v___jp_4613_;
}
v___jp_4613_:
{
lean_object* v___f_4615_; lean_object* v___x_4616_; uint8_t v___x_4617_; 
v___f_4615_ = lean_alloc_closure((void*)(l_Lean_updateEnvAttributesImpl___lam__0), 2, 1);
lean_closure_set(v___f_4615_, 0, v___y_4614_);
v___x_4616_ = lean_box(0);
v___x_4617_ = 1;
if (v_logWrites_4612_ == 0)
{
lean_object* v___x_4618_; lean_object* v___x_4619_; 
lean_inc_ref(v_toEnvExtension_4610_);
v___x_4618_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4610_, v_env_4605_, v___f_4615_, v_asyncMode_4611_, v___x_4616_, v___x_4617_);
v___x_4619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4619_, 0, v___x_4618_);
return v___x_4619_;
}
else
{
lean_object* v___x_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; 
lean_inc_ref_n(v_toEnvExtension_4610_, 2);
v___x_4620_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4610_, v_env_4605_);
lean_dec_ref(v_env_4605_);
v___x_4621_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4610_, v___x_4620_, v___f_4615_, v_asyncMode_4611_, v___x_4616_, v___x_4617_);
v___x_4622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4622_, 0, v___x_4621_);
return v___x_4622_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___boxed(lean_object* v_env_4635_, lean_object* v_a_4636_){
_start:
{
lean_object* v_res_4637_; 
v_res_4637_ = lean_update_env_attributes(v_env_4635_);
return v_res_4637_;
}
}
LEAN_EXPORT lean_object* lean_get_num_attributes(){
_start:
{
lean_object* v___x_4639_; lean_object* v___x_4640_; lean_object* v_size_4641_; lean_object* v___x_4642_; 
v___x_4639_ = l_Lean_attributeMapRef;
v___x_4640_ = lean_st_ref_get(v___x_4639_);
v_size_4641_ = lean_ctor_get(v___x_4640_, 0);
lean_inc(v_size_4641_);
lean_dec(v___x_4640_);
v___x_4642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4642_, 0, v_size_4641_);
return v___x_4642_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNumBuiltinAttributesImpl___boxed(lean_object* v_a_4643_){
_start:
{
lean_object* v_res_4644_; 
v_res_4644_ = lean_get_num_attributes();
return v_res_4644_;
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
res = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_attributeMapRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_attributeMapRef);
lean_dec_ref(res);
res = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_automationAttrsRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_automationAttrsRef);
lean_dec_ref(res);
l_Lean_instInhabitedTagAttribute_default = _init_l_Lean_instInhabitedTagAttribute_default();
lean_mark_persistent(l_Lean_instInhabitedTagAttribute_default);
l_Lean_instInhabitedTagAttribute = _init_l_Lean_instInhabitedTagAttribute();
lean_mark_persistent(l_Lean_instInhabitedTagAttribute);
res = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_attributeImplBuilderTableRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_attributeImplBuilderTableRef);
lean_dec_ref(res);
l_Lean_instInhabitedAttributeExtensionState_default = _init_l_Lean_instInhabitedAttributeExtensionState_default();
lean_mark_persistent(l_Lean_instInhabitedAttributeExtensionState_default);
l_Lean_instInhabitedAttributeExtensionState = _init_l_Lean_instInhabitedAttributeExtensionState();
lean_mark_persistent(l_Lean_instInhabitedAttributeExtensionState);
res = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_();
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
