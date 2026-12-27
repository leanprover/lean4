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
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_initializing();
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Array_binSearchAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_findByName_x3f___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Array_reverse___redArg(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "parametric attribute"};
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__0_value)}};
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__1_value;
static const lean_ctor_object l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__2 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__2_value;
static const lean_ctor_object l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__2_value),((lean_object*)&l_Lean_registerTagAttribute___lam__2___closed__4_value)}};
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__3 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_registerParametricAttributeExt___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerParametricAttributeExt___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__0 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__0_value;
static const lean_closure_object l_Lean_registerParametricAttributeExt___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerParametricAttributeExt___redArg___lam__2, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__1 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__1_value;
static const lean_closure_object l_Lean_registerParametricAttributeExt___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerParametricAttributeExt___redArg___lam__3___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__2 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__2_value;
static const lean_ctor_object l_Lean_registerParametricAttributeExt___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__3 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__3_value;
static const lean_closure_object l_Lean_registerParametricAttributeExt___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerParametricAttributeExt___redArg___lam__4___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__3_value)} };
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__4 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__4_value;
static const lean_closure_object l_Lean_registerParametricAttributeExt___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerParametricAttributeExt___redArg___lam__5___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__3_value)} };
static const lean_object* l_Lean_registerParametricAttributeExt___redArg___closed__5 = (const lean_object*)&l_Lean_registerParametricAttributeExt___redArg___closed__5_value;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_closure_object l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2_value;
static const lean_closure_object l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__3 = (const lean_object*)&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__3_value;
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
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__4(lean_object*, lean_object*);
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
static const lean_closure_object l_Lean_registerEnumAttributes___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerEnumAttributes___redArg___lam__3___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerEnumAttributes___redArg___closed__3 = (const lean_object*)&l_Lean_registerEnumAttributes___redArg___closed__3_value;
static const lean_closure_object l_Lean_registerEnumAttributes___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerEnumAttributes___redArg___lam__4, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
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
v___x_103_ = l_Lean_MessageData_ofFormat(v___x_102_);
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
default: 
{
lean_object* v___x_291_; 
v___x_291_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
return v___x_291_;
}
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
v___x_354_ = lean_alloc_ctor(3, 2, 0);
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
v___x_395_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_395_, 0, v___x_393_);
lean_ctor_set(v___x_395_, 1, v___x_394_);
v___x_396_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_397_ = lean_alloc_ctor(7, 2, 0);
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
v___x_862_ = lean_alloc_ctor(7, 2, 0);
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
v___x_962_ = lean_alloc_ctor(7, 2, 0);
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
v___x_992_ = lean_alloc_ctor(7, 2, 0);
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
v___x_1017_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1015_);
lean_ctor_set(v___x_1017_, 1, v___x_1016_);
v___x_1018_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3);
v___x_1019_ = lean_alloc_ctor(7, 2, 0);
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
default: 
{
lean_object* v___x_1030_; 
v___x_1030_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
v___y_1021_ = v___x_1030_;
goto v___jp_1020_;
}
}
v___jp_1020_:
{
lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
lean_inc_ref(v___y_1021_);
v___x_1022_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1022_, 0, v___y_1021_);
v___x_1023_ = l_Lean_MessageData_ofFormat(v___x_1022_);
v___x_1024_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1019_);
lean_ctor_set(v___x_1024_, 1, v___x_1023_);
v___x_1025_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_1026_ = lean_alloc_ctor(7, 2, 0);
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
v___x_1067_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1067_, 0, v___x_1065_);
lean_ctor_set(v___x_1067_, 1, v___x_1066_);
v___x_1068_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1069_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1069_, 0, v___x_1067_);
lean_ctor_set(v___x_1069_, 1, v___x_1068_);
v___x_1070_ = 0;
v___x_1071_ = l_Lean_MessageData_ofConstName(v_declName_1064_, v___x_1070_);
v___x_1072_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1069_);
lean_ctor_set(v___x_1072_, 1, v___x_1071_);
v___x_1073_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5);
v___x_1074_ = lean_alloc_ctor(7, 2, 0);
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
v___x_1112_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1112_, 0, v___x_1110_);
lean_ctor_set(v___x_1112_, 1, v___x_1111_);
v___x_1113_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_1114_ = lean_alloc_ctor(7, 2, 0);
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
v___x_1098_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1096_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
v___x_1099_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1100_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1098_);
lean_ctor_set(v___x_1100_, 1, v___x_1099_);
v___x_1101_ = 0;
v___x_1102_ = l_Lean_MessageData_ofConstName(v_declName_1092_, v___x_1101_);
v___x_1103_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1103_, 0, v___x_1100_);
lean_ctor_set(v___x_1103_, 1, v___x_1102_);
v___x_1104_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1);
v___x_1105_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1105_, 0, v___x_1103_);
lean_ctor_set(v___x_1105_, 1, v___x_1104_);
v___x_1106_ = lean_alloc_ctor(7, 2, 0);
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
v___x_1143_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1143_, 0, v___x_1141_);
lean_ctor_set(v___x_1143_, 1, v___x_1142_);
v___x_1144_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1145_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1143_);
lean_ctor_set(v___x_1145_, 1, v___x_1144_);
v___x_1146_ = 0;
v___x_1147_ = l_Lean_MessageData_ofConstName(v_declName_1138_, v___x_1146_);
v___x_1148_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1145_);
lean_ctor_set(v___x_1148_, 1, v___x_1147_);
v___x_1149_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3);
v___x_1150_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1148_);
lean_ctor_set(v___x_1150_, 1, v___x_1149_);
v___x_1151_ = l_Lean_indentExpr(v_givenType_1139_);
v___x_1152_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1152_, 0, v___x_1150_);
lean_ctor_set(v___x_1152_, 1, v___x_1151_);
v___x_1153_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5);
v___x_1154_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1152_);
lean_ctor_set(v___x_1154_, 1, v___x_1153_);
v___x_1155_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
lean_ctor_set(v___x_1155_, 1, v___x_1142_);
v___x_1156_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7);
v___x_1157_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1155_);
lean_ctor_set(v___x_1157_, 1, v___x_1156_);
v___x_1158_ = l_Lean_indentExpr(v_expectedType_1140_);
v___x_1159_ = lean_alloc_ctor(7, 2, 0);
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
lean_object* v___y_1387_; lean_object* v___y_1388_; uint8_t v___y_1389_; lean_object* v___y_1390_; lean_object* v___y_1391_; lean_object* v___y_1392_; uint8_t v___y_1393_; lean_object* v_toCold_1394_; lean_object* v___y_1395_; lean_object* v___y_1424_; lean_object* v___y_1425_; uint8_t v___y_1426_; lean_object* v___y_1427_; uint8_t v___y_1428_; lean_object* v___y_1429_; uint8_t v___y_1430_; lean_object* v___y_1431_; lean_object* v___y_1451_; uint8_t v___y_1452_; lean_object* v___y_1453_; uint8_t v___y_1454_; lean_object* v___y_1455_; uint8_t v___y_1456_; lean_object* v___y_1457_; uint8_t v___y_1461_; uint8_t v___y_1462_; uint8_t v___x_1472_; uint8_t v___y_1474_; uint8_t v___x_1480_; 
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
v___x_1399_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1399_, 0, v___x_1398_);
lean_ctor_set(v___x_1399_, 1, v___y_1392_);
lean_inc_ref(v___y_1391_);
lean_inc_ref(v___y_1388_);
v___x_1400_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1400_, 0, v___y_1388_);
lean_ctor_set(v___x_1400_, 1, v___y_1390_);
lean_ctor_set(v___x_1400_, 2, v___y_1387_);
lean_ctor_set(v___x_1400_, 3, v___y_1391_);
lean_ctor_set(v___x_1400_, 4, v___x_1399_);
lean_ctor_set_uint8(v___x_1400_, sizeof(void*)*5, v___y_1389_);
lean_ctor_set_uint8(v___x_1400_, sizeof(void*)*5 + 1, v___y_1393_);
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
v_fileName_1432_ = lean_ctor_get(v___y_1429_, 0);
v_fileMap_1433_ = lean_ctor_get(v___y_1429_, 1);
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
v___x_1440_ = l_Lean_FileMap_toPosition(v_fileMap_1433_, v___y_1427_);
lean_dec(v___y_1427_);
v___x_1441_ = l_Lean_FileMap_toPosition(v_fileMap_1433_, v___y_1431_);
lean_dec(v___y_1431_);
v___x_1442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1442_, 0, v___x_1441_);
v___x_1443_ = ((lean_object*)(l_Lean_instInhabitedAttributeImplCore_default___closed__3));
if (v___y_1428_ == 0)
{
lean_del_object(v___x_1438_);
lean_dec_ref(v___y_1425_);
v___y_1387_ = v___x_1442_;
v___y_1388_ = v_fileName_1432_;
v___y_1389_ = v___y_1426_;
v___y_1390_ = v___x_1440_;
v___y_1391_ = v___x_1443_;
v___y_1392_ = v_a_1436_;
v___y_1393_ = v___y_1430_;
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
v___y_1387_ = v___x_1442_;
v___y_1388_ = v_fileName_1432_;
v___y_1389_ = v___y_1426_;
v___y_1390_ = v___x_1440_;
v___y_1391_ = v___x_1443_;
v___y_1392_ = v_a_1436_;
v___y_1393_ = v___y_1430_;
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
v___y_1426_ = v___y_1454_;
v___y_1427_ = v___y_1457_;
v___y_1428_ = v___y_1452_;
v___y_1429_ = v___y_1451_;
v___y_1430_ = v___y_1456_;
v___y_1431_ = v_val_1459_;
goto v___jp_1423_;
}
else
{
lean_inc(v___y_1457_);
v___y_1424_ = v___y_1451_;
v___y_1425_ = v___y_1453_;
v___y_1426_ = v___y_1454_;
v___y_1427_ = v___y_1457_;
v___y_1428_ = v___y_1452_;
v___y_1429_ = v___y_1451_;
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
v___x_1563_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1560_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
v___x_1564_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3);
v___x_1565_ = lean_alloc_ctor(7, 2, 0);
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
v___x_1591_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1591_, 0, v___x_1589_);
lean_ctor_set(v___x_1591_, 1, v___x_1590_);
v___x_1592_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1593_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1593_, 0, v___x_1591_);
lean_ctor_set(v___x_1593_, 1, v___x_1592_);
v___x_1594_ = lean_unbox(v_a_1584_);
lean_dec(v_a_1584_);
v___x_1595_ = l_Lean_MessageData_ofConstName(v_declName_1576_, v___x_1594_);
v___x_1596_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1596_, 0, v___x_1593_);
lean_ctor_set(v___x_1596_, 1, v___x_1595_);
v___x_1597_ = lean_obj_once(&l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1, &l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1_once, _init_l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1);
v___x_1598_ = lean_alloc_ctor(7, 2, 0);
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
v___x_1669_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1669_, 0, v___x_1667_);
lean_ctor_set(v___x_1669_, 1, v___x_1668_);
v___x_1670_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1671_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1669_);
lean_ctor_set(v___x_1671_, 1, v___x_1670_);
v___x_1672_ = l_Lean_MessageData_ofConstName(v_declName_1653_, v___x_1666_);
v___x_1673_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1673_, 0, v___x_1671_);
lean_ctor_set(v___x_1673_, 1, v___x_1672_);
v___x_1674_ = lean_obj_once(&l_Lean_ensureAttrDeclIsMeta___closed__1, &l_Lean_ensureAttrDeclIsMeta___closed__1_once, _init_l_Lean_ensureAttrDeclIsMeta___closed__1);
v___x_1675_ = lean_alloc_ctor(7, 2, 0);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(lean_object* v_hi_1785_, lean_object* v_pivot_1786_, lean_object* v_as_1787_, lean_object* v_i_1788_, lean_object* v_k_1789_){
_start:
{
uint8_t v___x_1790_; 
v___x_1790_ = lean_nat_dec_lt(v_k_1789_, v_hi_1785_);
if (v___x_1790_ == 0)
{
lean_object* v___x_1791_; lean_object* v___x_1792_; 
lean_dec(v_k_1789_);
v___x_1791_ = lean_array_fswap(v_as_1787_, v_i_1788_, v_hi_1785_);
v___x_1792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1792_, 0, v_i_1788_);
lean_ctor_set(v___x_1792_, 1, v___x_1791_);
return v___x_1792_;
}
else
{
lean_object* v___x_1793_; uint8_t v___x_1794_; 
v___x_1793_ = lean_array_fget_borrowed(v_as_1787_, v_k_1789_);
v___x_1794_ = l_Lean_Name_quickLt(v___x_1793_, v_pivot_1786_);
if (v___x_1794_ == 0)
{
lean_object* v___x_1795_; lean_object* v___x_1796_; 
v___x_1795_ = lean_unsigned_to_nat(1u);
v___x_1796_ = lean_nat_add(v_k_1789_, v___x_1795_);
lean_dec(v_k_1789_);
v_k_1789_ = v___x_1796_;
goto _start;
}
else
{
lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___x_1798_ = lean_array_fswap(v_as_1787_, v_i_1788_, v_k_1789_);
v___x_1799_ = lean_unsigned_to_nat(1u);
v___x_1800_ = lean_nat_add(v_i_1788_, v___x_1799_);
lean_dec(v_i_1788_);
v___x_1801_ = lean_nat_add(v_k_1789_, v___x_1799_);
lean_dec(v_k_1789_);
v_as_1787_ = v___x_1798_;
v_i_1788_ = v___x_1800_;
v_k_1789_ = v___x_1801_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg___boxed(lean_object* v_hi_1803_, lean_object* v_pivot_1804_, lean_object* v_as_1805_, lean_object* v_i_1806_, lean_object* v_k_1807_){
_start:
{
lean_object* v_res_1808_; 
v_res_1808_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(v_hi_1803_, v_pivot_1804_, v_as_1805_, v_i_1806_, v_k_1807_);
lean_dec(v_pivot_1804_);
lean_dec(v_hi_1803_);
return v_res_1808_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(lean_object* v_n_1809_, lean_object* v_as_1810_, lean_object* v_lo_1811_, lean_object* v_hi_1812_){
_start:
{
lean_object* v___y_1814_; uint8_t v___x_1824_; 
v___x_1824_ = lean_nat_dec_lt(v_lo_1811_, v_hi_1812_);
if (v___x_1824_ == 0)
{
lean_dec(v_lo_1811_);
return v_as_1810_;
}
else
{
lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v_mid_1827_; lean_object* v___y_1829_; lean_object* v___y_1835_; lean_object* v___x_1840_; lean_object* v___x_1841_; uint8_t v___x_1842_; 
v___x_1825_ = lean_nat_add(v_lo_1811_, v_hi_1812_);
v___x_1826_ = lean_unsigned_to_nat(1u);
v_mid_1827_ = lean_nat_shiftr(v___x_1825_, v___x_1826_);
lean_dec(v___x_1825_);
v___x_1840_ = lean_array_fget_borrowed(v_as_1810_, v_mid_1827_);
v___x_1841_ = lean_array_fget_borrowed(v_as_1810_, v_lo_1811_);
v___x_1842_ = l_Lean_Name_quickLt(v___x_1840_, v___x_1841_);
if (v___x_1842_ == 0)
{
v___y_1835_ = v_as_1810_;
goto v___jp_1834_;
}
else
{
lean_object* v___x_1843_; 
v___x_1843_ = lean_array_fswap(v_as_1810_, v_lo_1811_, v_mid_1827_);
v___y_1835_ = v___x_1843_;
goto v___jp_1834_;
}
v___jp_1828_:
{
lean_object* v___x_1830_; lean_object* v___x_1831_; uint8_t v___x_1832_; 
v___x_1830_ = lean_array_fget_borrowed(v___y_1829_, v_mid_1827_);
v___x_1831_ = lean_array_fget_borrowed(v___y_1829_, v_hi_1812_);
v___x_1832_ = l_Lean_Name_quickLt(v___x_1830_, v___x_1831_);
if (v___x_1832_ == 0)
{
lean_dec(v_mid_1827_);
v___y_1814_ = v___y_1829_;
goto v___jp_1813_;
}
else
{
lean_object* v___x_1833_; 
v___x_1833_ = lean_array_fswap(v___y_1829_, v_mid_1827_, v_hi_1812_);
lean_dec(v_mid_1827_);
v___y_1814_ = v___x_1833_;
goto v___jp_1813_;
}
}
v___jp_1834_:
{
lean_object* v___x_1836_; lean_object* v___x_1837_; uint8_t v___x_1838_; 
v___x_1836_ = lean_array_fget_borrowed(v___y_1835_, v_hi_1812_);
v___x_1837_ = lean_array_fget_borrowed(v___y_1835_, v_lo_1811_);
v___x_1838_ = l_Lean_Name_quickLt(v___x_1836_, v___x_1837_);
if (v___x_1838_ == 0)
{
v___y_1829_ = v___y_1835_;
goto v___jp_1828_;
}
else
{
lean_object* v___x_1839_; 
v___x_1839_ = lean_array_fswap(v___y_1835_, v_lo_1811_, v_hi_1812_);
v___y_1829_ = v___x_1839_;
goto v___jp_1828_;
}
}
}
v___jp_1813_:
{
lean_object* v_pivot_1815_; lean_object* v___x_1816_; lean_object* v_fst_1817_; lean_object* v_snd_1818_; uint8_t v___x_1819_; 
v_pivot_1815_ = lean_array_fget(v___y_1814_, v_hi_1812_);
lean_inc_n(v_lo_1811_, 2);
v___x_1816_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(v_hi_1812_, v_pivot_1815_, v___y_1814_, v_lo_1811_, v_lo_1811_);
lean_dec(v_pivot_1815_);
v_fst_1817_ = lean_ctor_get(v___x_1816_, 0);
lean_inc(v_fst_1817_);
v_snd_1818_ = lean_ctor_get(v___x_1816_, 1);
lean_inc(v_snd_1818_);
lean_dec_ref(v___x_1816_);
v___x_1819_ = lean_nat_dec_le(v_hi_1812_, v_fst_1817_);
if (v___x_1819_ == 0)
{
lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; 
v___x_1820_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_n_1809_, v_snd_1818_, v_lo_1811_, v_fst_1817_);
v___x_1821_ = lean_unsigned_to_nat(1u);
v___x_1822_ = lean_nat_add(v_fst_1817_, v___x_1821_);
lean_dec(v_fst_1817_);
v_as_1810_ = v___x_1820_;
v_lo_1811_ = v___x_1822_;
goto _start;
}
else
{
lean_dec(v_fst_1817_);
lean_dec(v_lo_1811_);
return v_snd_1818_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg___boxed(lean_object* v_n_1844_, lean_object* v_as_1845_, lean_object* v_lo_1846_, lean_object* v_hi_1847_){
_start:
{
lean_object* v_res_1848_; 
v_res_1848_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_n_1844_, v_as_1845_, v_lo_1846_, v_hi_1847_);
lean_dec(v_hi_1847_);
lean_dec(v_n_1844_);
return v_res_1848_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(lean_object* v_env_1849_, lean_object* v_as_1850_, size_t v_i_1851_, size_t v_stop_1852_, lean_object* v_b_1853_){
_start:
{
lean_object* v___y_1855_; uint8_t v___x_1859_; 
v___x_1859_ = lean_usize_dec_eq(v_i_1851_, v_stop_1852_);
if (v___x_1859_ == 0)
{
lean_object* v___x_1860_; uint8_t v___x_1861_; lean_object* v___x_1862_; uint8_t v___x_1863_; 
v___x_1860_ = lean_array_uget_borrowed(v_as_1850_, v_i_1851_);
v___x_1861_ = 1;
lean_inc_ref(v_env_1849_);
v___x_1862_ = l_Lean_Environment_setExporting(v_env_1849_, v___x_1861_);
v___x_1863_ = l_Lean_Environment_contains(v___x_1862_, v___x_1860_, v___x_1861_);
lean_dec_ref(v___x_1862_);
if (v___x_1863_ == 0)
{
v___y_1855_ = v_b_1853_;
goto v___jp_1854_;
}
else
{
lean_object* v___x_1864_; 
lean_inc(v___x_1860_);
v___x_1864_ = lean_array_push(v_b_1853_, v___x_1860_);
v___y_1855_ = v___x_1864_;
goto v___jp_1854_;
}
}
else
{
lean_dec_ref(v_env_1849_);
return v_b_1853_;
}
v___jp_1854_:
{
size_t v___x_1856_; size_t v___x_1857_; 
v___x_1856_ = ((size_t)1ULL);
v___x_1857_ = lean_usize_add(v_i_1851_, v___x_1856_);
v_i_1851_ = v___x_1857_;
v_b_1853_ = v___y_1855_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2___boxed(lean_object* v_env_1865_, lean_object* v_as_1866_, lean_object* v_i_1867_, lean_object* v_stop_1868_, lean_object* v_b_1869_){
_start:
{
size_t v_i_boxed_1870_; size_t v_stop_boxed_1871_; lean_object* v_res_1872_; 
v_i_boxed_1870_ = lean_unbox_usize(v_i_1867_);
lean_dec(v_i_1867_);
v_stop_boxed_1871_ = lean_unbox_usize(v_stop_1868_);
lean_dec(v_stop_1868_);
v_res_1872_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(v_env_1865_, v_as_1866_, v_i_boxed_1870_, v_stop_boxed_1871_, v_b_1869_);
lean_dec_ref(v_as_1866_);
return v_res_1872_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(lean_object* v_init_1873_, lean_object* v_x_1874_){
_start:
{
if (!lean_is_scalar(v_x_1874_))
{
lean_object* v_k_1875_; lean_object* v_l_1876_; lean_object* v_r_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; 
v_k_1875_ = lean_ctor_get(v_x_1874_, 1);
lean_inc(v_k_1875_);
v_l_1876_ = lean_ctor_get(v_x_1874_, 3);
lean_inc(v_l_1876_);
v_r_1877_ = lean_ctor_get(v_x_1874_, 4);
lean_inc(v_r_1877_);
lean_dec_ref_known(v_x_1874_, 5);
v___x_1878_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v_init_1873_, v_l_1876_);
v___x_1879_ = lean_array_push(v___x_1878_, v_k_1875_);
v_init_1873_ = v___x_1879_;
v_x_1874_ = v_r_1877_;
goto _start;
}
else
{
return v_init_1873_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__3(lean_object* v_env_1881_, lean_object* v_es_1882_){
_start:
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___y_1886_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___y_1897_; lean_object* v___y_1898_; uint8_t v___x_1900_; 
v___x_1883_ = lean_unsigned_to_nat(0u);
v___x_1884_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0));
v___x_1894_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v___x_1884_, v_es_1882_);
v___x_1895_ = lean_array_get_size(v___x_1894_);
v___x_1900_ = lean_nat_dec_eq(v___x_1895_, v___x_1883_);
if (v___x_1900_ == 0)
{
lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___y_1904_; uint8_t v___x_1906_; 
v___x_1901_ = lean_unsigned_to_nat(1u);
v___x_1902_ = lean_nat_sub(v___x_1895_, v___x_1901_);
v___x_1906_ = lean_nat_dec_le(v___x_1883_, v___x_1902_);
if (v___x_1906_ == 0)
{
lean_inc(v___x_1902_);
v___y_1904_ = v___x_1902_;
goto v___jp_1903_;
}
else
{
v___y_1904_ = v___x_1883_;
goto v___jp_1903_;
}
v___jp_1903_:
{
uint8_t v___x_1905_; 
v___x_1905_ = lean_nat_dec_le(v___y_1904_, v___x_1902_);
if (v___x_1905_ == 0)
{
lean_dec(v___x_1902_);
lean_inc(v___y_1904_);
v___y_1897_ = v___y_1904_;
v___y_1898_ = v___y_1904_;
goto v___jp_1896_;
}
else
{
v___y_1897_ = v___y_1904_;
v___y_1898_ = v___x_1902_;
goto v___jp_1896_;
}
}
}
else
{
v___y_1886_ = v___x_1894_;
goto v___jp_1885_;
}
v___jp_1885_:
{
lean_object* v___x_1887_; uint8_t v___x_1888_; 
v___x_1887_ = lean_array_get_size(v___y_1886_);
v___x_1888_ = lean_nat_dec_lt(v___x_1883_, v___x_1887_);
if (v___x_1888_ == 0)
{
lean_object* v___x_1889_; 
lean_dec_ref(v_env_1881_);
v___x_1889_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1889_, 0, v___x_1884_);
lean_ctor_set(v___x_1889_, 1, v___x_1884_);
lean_ctor_set(v___x_1889_, 2, v___y_1886_);
return v___x_1889_;
}
else
{
size_t v___x_1890_; size_t v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; 
v___x_1890_ = ((size_t)0ULL);
v___x_1891_ = lean_usize_of_nat(v___x_1887_);
v___x_1892_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(v_env_1881_, v___y_1886_, v___x_1890_, v___x_1891_, v___x_1884_);
lean_inc_ref(v___x_1892_);
v___x_1893_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1893_, 0, v___x_1892_);
lean_ctor_set(v___x_1893_, 1, v___x_1892_);
lean_ctor_set(v___x_1893_, 2, v___y_1886_);
return v___x_1893_;
}
}
v___jp_1896_:
{
lean_object* v___x_1899_; 
v___x_1899_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v___x_1895_, v___x_1894_, v___y_1897_, v___y_1898_);
lean_dec(v___y_1898_);
v___y_1886_ = v___x_1899_;
goto v___jp_1885_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4(lean_object* v_name_1907_, lean_object* v_decl_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_){
_start:
{
lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; 
v___x_1912_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_1913_ = l_Lean_MessageData_ofName(v_name_1907_);
v___x_1914_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1914_, 0, v___x_1912_);
lean_ctor_set(v___x_1914_, 1, v___x_1913_);
v___x_1915_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_1916_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1916_, 0, v___x_1914_);
lean_ctor_set(v___x_1916_, 1, v___x_1915_);
v___x_1917_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1916_, v___y_1909_, v___y_1910_);
return v___x_1917_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4___boxed(lean_object* v_name_1918_, lean_object* v_decl_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_){
_start:
{
lean_object* v_res_1923_; 
v_res_1923_ = l_Lean_registerTagAttribute___lam__4(v_name_1918_, v_decl_1919_, v___y_1920_, v___y_1921_);
lean_dec(v___y_1921_);
lean_dec_ref(v___y_1920_);
lean_dec(v_decl_1919_);
return v_res_1923_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5(lean_object* v___x_1924_, lean_object* v_x_1925_, lean_object* v_x_1926_){
_start:
{
lean_object* v___x_1928_; 
v___x_1928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1928_, 0, v___x_1924_);
return v___x_1928_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5___boxed(lean_object* v___x_1929_, lean_object* v_x_1930_, lean_object* v_x_1931_, lean_object* v___y_1932_){
_start:
{
lean_object* v_res_1933_; 
v_res_1933_ = l_Lean_registerTagAttribute___lam__5(v___x_1929_, v_x_1930_, v_x_1931_);
lean_dec_ref(v_x_1931_);
lean_dec_ref(v_x_1930_);
return v_res_1933_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6(lean_object* v___x_1934_){
_start:
{
lean_object* v___x_1936_; 
v___x_1936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1936_, 0, v___x_1934_);
return v___x_1936_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6___boxed(lean_object* v___x_1937_, lean_object* v___y_1938_){
_start:
{
lean_object* v_res_1939_; 
v_res_1939_ = l_Lean_registerTagAttribute___lam__6(v___x_1937_);
return v_res_1939_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__7(lean_object* v_a_1940_, lean_object* v_decl_1941_, lean_object* v_s_1942_){
_start:
{
lean_object* v_addEntryFn_1943_; lean_object* v_importedEntries_1944_; lean_object* v_state_1945_; lean_object* v___x_1947_; uint8_t v_isShared_1948_; uint8_t v_isSharedCheck_1953_; 
v_addEntryFn_1943_ = lean_ctor_get(v_a_1940_, 3);
lean_inc(v_addEntryFn_1943_);
lean_dec_ref(v_a_1940_);
v_importedEntries_1944_ = lean_ctor_get(v_s_1942_, 0);
v_state_1945_ = lean_ctor_get(v_s_1942_, 1);
v_isSharedCheck_1953_ = !lean_is_exclusive(v_s_1942_);
if (v_isSharedCheck_1953_ == 0)
{
v___x_1947_ = v_s_1942_;
v_isShared_1948_ = v_isSharedCheck_1953_;
goto v_resetjp_1946_;
}
else
{
lean_inc(v_state_1945_);
lean_inc(v_importedEntries_1944_);
lean_dec(v_s_1942_);
v___x_1947_ = lean_box(0);
v_isShared_1948_ = v_isSharedCheck_1953_;
goto v_resetjp_1946_;
}
v_resetjp_1946_:
{
lean_object* v_state_1949_; lean_object* v___x_1951_; 
v_state_1949_ = lean_apply_2(v_addEntryFn_1943_, v_state_1945_, v_decl_1941_);
if (v_isShared_1948_ == 0)
{
lean_ctor_set(v___x_1947_, 1, v_state_1949_);
v___x_1951_ = v___x_1947_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v_importedEntries_1944_);
lean_ctor_set(v_reuseFailAlloc_1952_, 1, v_state_1949_);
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
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(lean_object* v_attrName_1954_, lean_object* v_declName_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_){
_start:
{
lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; uint8_t v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; 
v___x_1959_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1960_ = l_Lean_MessageData_ofName(v_attrName_1954_);
v___x_1961_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1959_);
lean_ctor_set(v___x_1961_, 1, v___x_1960_);
v___x_1962_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1963_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1963_, 0, v___x_1961_);
lean_ctor_set(v___x_1963_, 1, v___x_1962_);
v___x_1964_ = 0;
v___x_1965_ = l_Lean_MessageData_ofConstName(v_declName_1955_, v___x_1964_);
v___x_1966_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1963_);
lean_ctor_set(v___x_1966_, 1, v___x_1965_);
v___x_1967_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5);
v___x_1968_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1968_, 0, v___x_1966_);
lean_ctor_set(v___x_1968_, 1, v___x_1967_);
v___x_1969_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1968_, v___y_1956_, v___y_1957_);
return v___x_1969_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg___boxed(lean_object* v_attrName_1970_, lean_object* v_declName_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_){
_start:
{
lean_object* v_res_1975_; 
v_res_1975_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_attrName_1970_, v_declName_1971_, v___y_1972_, v___y_1973_);
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
return v_res_1975_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(lean_object* v_attrName_1976_, lean_object* v_declName_1977_, lean_object* v_asyncPrefix_x3f_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_){
_start:
{
lean_object* v___y_1983_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_1978_))
{
lean_object* v_val_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; 
v_val_1997_ = lean_ctor_get(v_asyncPrefix_x3f_1978_, 0);
lean_inc(v_val_1997_);
lean_dec_ref_known(v_asyncPrefix_x3f_1978_, 1);
v___x_1998_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3);
v___x_1999_ = l_Lean_MessageData_ofName(v_val_1997_);
v___x_2000_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2000_, 0, v___x_1998_);
lean_ctor_set(v___x_2000_, 1, v___x_1999_);
v___x_2001_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_2002_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2002_, 0, v___x_2000_);
lean_ctor_set(v___x_2002_, 1, v___x_2001_);
v___y_1983_ = v___x_2002_;
goto v___jp_1982_;
}
else
{
lean_object* v___x_1996_; 
v___x_1996_ = l_Lean_MessageData_nil;
v___y_1983_ = v___x_1996_;
goto v___jp_1982_;
}
v___jp_1982_:
{
lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; uint8_t v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1984_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1985_ = l_Lean_MessageData_ofName(v_attrName_1976_);
v___x_1986_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1986_, 0, v___x_1984_);
lean_ctor_set(v___x_1986_, 1, v___x_1985_);
v___x_1987_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1988_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1988_, 0, v___x_1986_);
lean_ctor_set(v___x_1988_, 1, v___x_1987_);
v___x_1989_ = 0;
v___x_1990_ = l_Lean_MessageData_ofConstName(v_declName_1977_, v___x_1989_);
v___x_1991_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1988_);
lean_ctor_set(v___x_1991_, 1, v___x_1990_);
v___x_1992_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1);
v___x_1993_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1993_, 0, v___x_1991_);
lean_ctor_set(v___x_1993_, 1, v___x_1992_);
v___x_1994_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1994_, 0, v___x_1993_);
lean_ctor_set(v___x_1994_, 1, v___y_1983_);
v___x_1995_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1994_, v___y_1979_, v___y_1980_);
return v___x_1995_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg___boxed(lean_object* v_attrName_2003_, lean_object* v_declName_2004_, lean_object* v_asyncPrefix_x3f_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_){
_start:
{
lean_object* v_res_2009_; 
v_res_2009_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_attrName_2003_, v_declName_2004_, v_asyncPrefix_x3f_2005_, v___y_2006_, v___y_2007_);
lean_dec(v___y_2007_);
lean_dec_ref(v___y_2006_);
return v_res_2009_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(lean_object* v_name_2010_, uint8_t v_kind_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_){
_start:
{
lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___y_2021_; 
v___x_2015_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1);
v___x_2016_ = l_Lean_MessageData_ofName(v_name_2010_);
v___x_2017_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2015_);
lean_ctor_set(v___x_2017_, 1, v___x_2016_);
v___x_2018_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3);
v___x_2019_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2019_, 0, v___x_2017_);
lean_ctor_set(v___x_2019_, 1, v___x_2018_);
switch(v_kind_2011_)
{
case 0:
{
lean_object* v___x_2028_; 
v___x_2028_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__0));
v___y_2021_ = v___x_2028_;
goto v___jp_2020_;
}
case 1:
{
lean_object* v___x_2029_; 
v___x_2029_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__1));
v___y_2021_ = v___x_2029_;
goto v___jp_2020_;
}
default: 
{
lean_object* v___x_2030_; 
v___x_2030_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
v___y_2021_ = v___x_2030_;
goto v___jp_2020_;
}
}
v___jp_2020_:
{
lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; 
lean_inc_ref(v___y_2021_);
v___x_2022_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2022_, 0, v___y_2021_);
v___x_2023_ = l_Lean_MessageData_ofFormat(v___x_2022_);
v___x_2024_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2024_, 0, v___x_2019_);
lean_ctor_set(v___x_2024_, 1, v___x_2023_);
v___x_2025_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_2026_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2026_, 0, v___x_2024_);
lean_ctor_set(v___x_2026_, 1, v___x_2025_);
v___x_2027_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_2026_, v___y_2012_, v___y_2013_);
return v___x_2027_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg___boxed(lean_object* v_name_2031_, lean_object* v_kind_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_){
_start:
{
uint8_t v_kind_boxed_2036_; lean_object* v_res_2037_; 
v_kind_boxed_2036_ = lean_unbox(v_kind_2032_);
v_res_2037_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2031_, v_kind_boxed_2036_, v___y_2033_, v___y_2034_);
lean_dec(v___y_2034_);
lean_dec_ref(v___y_2033_);
return v_res_2037_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8(lean_object* v_a_2038_, lean_object* v_validate_2039_, lean_object* v_name_2040_, lean_object* v_decl_2041_, lean_object* v_stx_2042_, uint8_t v_kind_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_){
_start:
{
lean_object* v___y_2048_; lean_object* v___y_2049_; lean_object* v_nextMacroScope_2050_; lean_object* v_ngen_2051_; lean_object* v_auxDeclNGen_2052_; lean_object* v_traceState_2053_; lean_object* v_recordedDeps_2054_; lean_object* v_messages_2055_; lean_object* v_infoState_2056_; lean_object* v_snapshotTasks_2057_; lean_object* v___y_2058_; lean_object* v___f_2063_; lean_object* v___y_2065_; lean_object* v___y_2066_; lean_object* v___y_2087_; lean_object* v___y_2088_; lean_object* v___y_2089_; lean_object* v___x_2100_; 
lean_inc(v_decl_2041_);
lean_inc_ref(v_a_2038_);
v___f_2063_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__7), 3, 2);
lean_closure_set(v___f_2063_, 0, v_a_2038_);
lean_closure_set(v___f_2063_, 1, v_decl_2041_);
v___x_2100_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_2042_, v___y_2044_, v___y_2045_);
if (lean_ptr_tag(v___x_2100_) == 0)
{
uint8_t v___x_2101_; uint8_t v___x_2102_; 
lean_dec_ref_known(v___x_2100_, 1);
v___x_2101_ = 0;
v___x_2102_ = l_Lean_instBEqAttributeKind_beq(v_kind_2043_, v___x_2101_);
if (v___x_2102_ == 0)
{
lean_object* v___x_2103_; 
lean_dec_ref(v___f_2063_);
lean_dec(v_decl_2041_);
lean_dec_ref(v_validate_2039_);
lean_dec_ref(v_a_2038_);
v___x_2103_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2040_, v_kind_2043_, v___y_2044_, v___y_2045_);
return v___x_2103_;
}
else
{
goto v___jp_2095_;
}
}
else
{
lean_dec_ref(v___f_2063_);
lean_dec(v_decl_2041_);
lean_dec(v_name_2040_);
lean_dec_ref(v_validate_2039_);
lean_dec_ref(v_a_2038_);
return v___x_2100_;
}
v___jp_2047_:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; 
v___x_2059_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_2060_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2060_, 0, v___y_2058_);
lean_ctor_set(v___x_2060_, 1, v_nextMacroScope_2050_);
lean_ctor_set(v___x_2060_, 2, v_ngen_2051_);
lean_ctor_set(v___x_2060_, 3, v_auxDeclNGen_2052_);
lean_ctor_set(v___x_2060_, 4, v_traceState_2053_);
lean_ctor_set(v___x_2060_, 5, v___x_2059_);
lean_ctor_set(v___x_2060_, 6, v_recordedDeps_2054_);
lean_ctor_set(v___x_2060_, 7, v_messages_2055_);
lean_ctor_set(v___x_2060_, 8, v_infoState_2056_);
lean_ctor_set(v___x_2060_, 9, v_snapshotTasks_2057_);
v___x_2061_ = lean_st_ref_put(v___y_2048_, v___x_2060_);
v___x_2062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2062_, 0, v___y_2049_);
return v___x_2062_;
}
v___jp_2064_:
{
lean_object* v___x_2067_; 
lean_inc(v___y_2066_);
lean_inc_ref(v___y_2065_);
lean_inc(v_decl_2041_);
v___x_2067_ = lean_apply_4(v_validate_2039_, v_decl_2041_, v___y_2065_, v___y_2066_, lean_box(0));
if (lean_ptr_tag(v___x_2067_) == 0)
{
lean_object* v___x_2068_; lean_object* v_toEnvExtension_2069_; lean_object* v_env_2070_; lean_object* v_nextMacroScope_2071_; lean_object* v_ngen_2072_; lean_object* v_auxDeclNGen_2073_; lean_object* v_traceState_2074_; lean_object* v_recordedDeps_2075_; lean_object* v_messages_2076_; lean_object* v_infoState_2077_; lean_object* v_snapshotTasks_2078_; lean_object* v_asyncMode_2079_; uint8_t v_logWrites_2080_; lean_object* v___x_2081_; uint8_t v___x_2082_; 
lean_dec_ref_known(v___x_2067_, 1);
v___x_2068_ = lean_st_ref_take(v___y_2066_);
v_toEnvExtension_2069_ = lean_ctor_get(v_a_2038_, 0);
lean_inc_ref(v_toEnvExtension_2069_);
lean_dec_ref(v_a_2038_);
v_env_2070_ = lean_ctor_get(v___x_2068_, 0);
lean_inc_ref(v_env_2070_);
v_nextMacroScope_2071_ = lean_ctor_get(v___x_2068_, 1);
lean_inc(v_nextMacroScope_2071_);
v_ngen_2072_ = lean_ctor_get(v___x_2068_, 2);
lean_inc_ref(v_ngen_2072_);
v_auxDeclNGen_2073_ = lean_ctor_get(v___x_2068_, 3);
lean_inc_ref(v_auxDeclNGen_2073_);
v_traceState_2074_ = lean_ctor_get(v___x_2068_, 4);
lean_inc_ref(v_traceState_2074_);
v_recordedDeps_2075_ = lean_ctor_get(v___x_2068_, 6);
lean_inc_ref(v_recordedDeps_2075_);
v_messages_2076_ = lean_ctor_get(v___x_2068_, 7);
lean_inc_ref(v_messages_2076_);
v_infoState_2077_ = lean_ctor_get(v___x_2068_, 8);
lean_inc_ref(v_infoState_2077_);
v_snapshotTasks_2078_ = lean_ctor_get(v___x_2068_, 9);
lean_inc_ref(v_snapshotTasks_2078_);
lean_dec(v___x_2068_);
v_asyncMode_2079_ = lean_ctor_get(v_toEnvExtension_2069_, 2);
lean_inc(v_asyncMode_2079_);
v_logWrites_2080_ = lean_ctor_get_uint8(v_toEnvExtension_2069_, sizeof(void*)*6);
v___x_2081_ = lean_box(0);
v___x_2082_ = 1;
if (v_logWrites_2080_ == 0)
{
lean_object* v___x_2083_; 
v___x_2083_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2069_, v_env_2070_, v___f_2063_, v_asyncMode_2079_, v_decl_2041_, v___x_2082_);
lean_dec(v_asyncMode_2079_);
v___y_2048_ = v___y_2066_;
v___y_2049_ = v___x_2081_;
v_nextMacroScope_2050_ = v_nextMacroScope_2071_;
v_ngen_2051_ = v_ngen_2072_;
v_auxDeclNGen_2052_ = v_auxDeclNGen_2073_;
v_traceState_2053_ = v_traceState_2074_;
v_recordedDeps_2054_ = v_recordedDeps_2075_;
v_messages_2055_ = v_messages_2076_;
v_infoState_2056_ = v_infoState_2077_;
v_snapshotTasks_2057_ = v_snapshotTasks_2078_;
v___y_2058_ = v___x_2083_;
goto v___jp_2047_;
}
else
{
lean_object* v___x_2084_; lean_object* v___x_2085_; 
lean_inc(v_decl_2041_);
v___x_2084_ = l_Lean_Environment_logDeclChange(v_env_2070_, v_decl_2041_);
v___x_2085_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2069_, v___x_2084_, v___f_2063_, v_asyncMode_2079_, v_decl_2041_, v___x_2082_);
lean_dec(v_asyncMode_2079_);
v___y_2048_ = v___y_2066_;
v___y_2049_ = v___x_2081_;
v_nextMacroScope_2050_ = v_nextMacroScope_2071_;
v_ngen_2051_ = v_ngen_2072_;
v_auxDeclNGen_2052_ = v_auxDeclNGen_2073_;
v_traceState_2053_ = v_traceState_2074_;
v_recordedDeps_2054_ = v_recordedDeps_2075_;
v_messages_2055_ = v_messages_2076_;
v_infoState_2056_ = v_infoState_2077_;
v_snapshotTasks_2057_ = v_snapshotTasks_2078_;
v___y_2058_ = v___x_2085_;
goto v___jp_2047_;
}
}
else
{
lean_dec_ref(v___f_2063_);
lean_dec(v_decl_2041_);
lean_dec_ref(v_a_2038_);
return v___x_2067_;
}
}
v___jp_2086_:
{
lean_object* v_toEnvExtension_2090_; lean_object* v_asyncMode_2091_; uint8_t v___x_2092_; 
v_toEnvExtension_2090_ = lean_ctor_get(v_a_2038_, 0);
v_asyncMode_2091_ = lean_ctor_get(v_toEnvExtension_2090_, 2);
lean_inc(v_decl_2041_);
lean_inc_ref(v___y_2087_);
v___x_2092_ = l_Lean_EnvExtension_asyncMayModify___redArg(v___y_2087_, v_decl_2041_, v_asyncMode_2091_);
if (v___x_2092_ == 0)
{
lean_object* v___x_2093_; lean_object* v___x_2094_; 
lean_dec_ref(v___f_2063_);
lean_dec_ref(v_validate_2039_);
lean_dec_ref(v_a_2038_);
v___x_2093_ = l_Lean_Environment_asyncPrefix_x3f(v___y_2087_);
v___x_2094_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_name_2040_, v_decl_2041_, v___x_2093_, v___y_2088_, v___y_2089_);
return v___x_2094_;
}
else
{
lean_dec_ref(v___y_2087_);
lean_dec(v_name_2040_);
v___y_2065_ = v___y_2088_;
v___y_2066_ = v___y_2089_;
goto v___jp_2064_;
}
}
v___jp_2095_:
{
lean_object* v___x_2096_; lean_object* v_env_2097_; lean_object* v___x_2098_; 
v___x_2096_ = lean_st_ref_get(v___y_2045_);
v_env_2097_ = lean_ctor_get(v___x_2096_, 0);
lean_inc_ref(v_env_2097_);
lean_dec(v___x_2096_);
v___x_2098_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2097_, v_decl_2041_);
if (!lean_is_scalar(v___x_2098_))
{
lean_object* v___x_2099_; 
lean_dec_ref_known(v___x_2098_, 1);
lean_dec_ref(v_env_2097_);
lean_dec_ref(v___f_2063_);
lean_dec_ref(v_validate_2039_);
lean_dec_ref(v_a_2038_);
v___x_2099_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_name_2040_, v_decl_2041_, v___y_2044_, v___y_2045_);
return v___x_2099_;
}
else
{
v___y_2087_ = v_env_2097_;
v___y_2088_ = v___y_2044_;
v___y_2089_ = v___y_2045_;
goto v___jp_2086_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8___boxed(lean_object* v_a_2104_, lean_object* v_validate_2105_, lean_object* v_name_2106_, lean_object* v_decl_2107_, lean_object* v_stx_2108_, lean_object* v_kind_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_){
_start:
{
uint8_t v_kind_boxed_2113_; lean_object* v_res_2114_; 
v_kind_boxed_2113_ = lean_unbox(v_kind_2109_);
v_res_2114_ = l_Lean_registerTagAttribute___lam__8(v_a_2104_, v_validate_2105_, v_name_2106_, v_decl_2107_, v_stx_2108_, v_kind_boxed_2113_, v___y_2110_, v___y_2111_);
lean_dec(v___y_2111_);
lean_dec_ref(v___y_2110_);
return v_res_2114_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___closed__5(void){
_start:
{
lean_object* v___x_2120_; lean_object* v___f_2121_; 
v___x_2120_ = l_Lean_NameSet_empty;
v___f_2121_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__5___boxed), 4, 1);
lean_closure_set(v___f_2121_, 0, v___x_2120_);
return v___f_2121_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___closed__6(void){
_start:
{
lean_object* v___x_2122_; lean_object* v___f_2123_; 
v___x_2122_ = l_Lean_NameSet_empty;
v___f_2123_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__6___boxed), 2, 1);
lean_closure_set(v___f_2123_, 0, v___x_2122_);
return v___f_2123_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute(lean_object* v_name_2126_, lean_object* v_descr_2127_, lean_object* v_validate_2128_, lean_object* v_ref_2129_, uint8_t v_applicationTime_2130_, lean_object* v_asyncMode_2131_, uint8_t v_logWrites_2132_){
_start:
{
lean_object* v___f_2134_; lean_object* v___f_2135_; lean_object* v___f_2136_; lean_object* v___f_2137_; lean_object* v___f_2138_; lean_object* v___f_2139_; lean_object* v___f_2140_; lean_object* v___f_2141_; lean_object* v___x_2142_; uint8_t v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; 
v___f_2134_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
v___f_2135_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__0));
v___f_2136_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__2));
v___f_2137_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__3));
v___f_2138_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__4));
lean_inc(v_name_2126_);
v___f_2139_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__4___boxed), 5, 1);
lean_closure_set(v___f_2139_, 0, v_name_2126_);
v___f_2140_ = lean_obj_once(&l_Lean_registerTagAttribute___closed__5, &l_Lean_registerTagAttribute___closed__5_once, _init_l_Lean_registerTagAttribute___closed__5);
v___f_2141_ = lean_obj_once(&l_Lean_registerTagAttribute___closed__6, &l_Lean_registerTagAttribute___closed__6_once, _init_l_Lean_registerTagAttribute___closed__6);
v___x_2142_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__7));
v___x_2143_ = 0;
lean_inc(v_ref_2129_);
v___x_2144_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_2144_, 0, v_ref_2129_);
lean_ctor_set(v___x_2144_, 1, v___f_2141_);
lean_ctor_set(v___x_2144_, 2, v___f_2140_);
lean_ctor_set(v___x_2144_, 3, v___f_2138_);
lean_ctor_set(v___x_2144_, 4, v___f_2137_);
lean_ctor_set(v___x_2144_, 5, v___f_2136_);
lean_ctor_set(v___x_2144_, 6, v_asyncMode_2131_);
lean_ctor_set(v___x_2144_, 7, v___x_2142_);
lean_ctor_set_uint8(v___x_2144_, sizeof(void*)*8, v___x_2143_);
lean_ctor_set_uint8(v___x_2144_, sizeof(void*)*8 + 1, v_logWrites_2132_);
v___x_2145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2145_, 0, v___x_2144_);
lean_ctor_set(v___x_2145_, 1, v___f_2135_);
v___x_2146_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2145_);
if (lean_ptr_tag(v___x_2146_) == 0)
{
lean_object* v_a_2147_; lean_object* v___f_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; 
v_a_2147_ = lean_ctor_get(v___x_2146_, 0);
lean_inc_n(v_a_2147_, 2);
lean_dec_ref_known(v___x_2146_, 1);
lean_inc(v_name_2126_);
v___f_2148_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__8___boxed), 9, 3);
lean_closure_set(v___f_2148_, 0, v_a_2147_);
lean_closure_set(v___f_2148_, 1, v_validate_2128_);
lean_closure_set(v___f_2148_, 2, v_name_2126_);
v___x_2149_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2149_, 0, v_ref_2129_);
lean_ctor_set(v___x_2149_, 1, v_name_2126_);
lean_ctor_set(v___x_2149_, 2, v_descr_2127_);
lean_ctor_set_uint8(v___x_2149_, sizeof(void*)*3, v_applicationTime_2130_);
v___x_2150_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2150_, 0, v___x_2149_);
lean_ctor_set(v___x_2150_, 1, v___f_2148_);
lean_ctor_set(v___x_2150_, 2, v___f_2139_);
lean_ctor_set(v___x_2150_, 3, v___f_2134_);
lean_inc_ref(v___x_2150_);
v___x_2151_ = l_Lean_registerBuiltinAttribute(v___x_2150_);
if (lean_ptr_tag(v___x_2151_) == 0)
{
lean_object* v___x_2153_; uint8_t v_isShared_2154_; uint8_t v_isSharedCheck_2159_; 
v_isSharedCheck_2159_ = !lean_is_exclusive(v___x_2151_);
if (v_isSharedCheck_2159_ == 0)
{
lean_object* v_unused_2160_; 
v_unused_2160_ = lean_ctor_get(v___x_2151_, 0);
lean_dec(v_unused_2160_);
v___x_2153_ = v___x_2151_;
v_isShared_2154_ = v_isSharedCheck_2159_;
goto v_resetjp_2152_;
}
else
{
lean_dec(v___x_2151_);
v___x_2153_ = lean_box(0);
v_isShared_2154_ = v_isSharedCheck_2159_;
goto v_resetjp_2152_;
}
v_resetjp_2152_:
{
lean_object* v___x_2155_; lean_object* v___x_2157_; 
v___x_2155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2155_, 0, v___x_2150_);
lean_ctor_set(v___x_2155_, 1, v_a_2147_);
if (v_isShared_2154_ == 0)
{
lean_ctor_set(v___x_2153_, 0, v___x_2155_);
v___x_2157_ = v___x_2153_;
goto v_reusejp_2156_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v___x_2155_);
v___x_2157_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2156_;
}
v_reusejp_2156_:
{
return v___x_2157_;
}
}
}
else
{
lean_object* v_a_2161_; lean_object* v___x_2163_; uint8_t v_isShared_2164_; uint8_t v_isSharedCheck_2168_; 
lean_dec_ref_known(v___x_2150_, 4);
lean_dec(v_a_2147_);
v_a_2161_ = lean_ctor_get(v___x_2151_, 0);
v_isSharedCheck_2168_ = !lean_is_exclusive(v___x_2151_);
if (v_isSharedCheck_2168_ == 0)
{
v___x_2163_ = v___x_2151_;
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
else
{
lean_inc(v_a_2161_);
lean_dec(v___x_2151_);
v___x_2163_ = lean_box(0);
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
v_resetjp_2162_:
{
lean_object* v___x_2166_; 
if (v_isShared_2164_ == 0)
{
v___x_2166_ = v___x_2163_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v_a_2161_);
v___x_2166_ = v_reuseFailAlloc_2167_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
return v___x_2166_;
}
}
}
}
else
{
lean_object* v_a_2169_; lean_object* v___x_2171_; uint8_t v_isShared_2172_; uint8_t v_isSharedCheck_2176_; 
lean_dec_ref(v___f_2139_);
lean_dec(v_ref_2129_);
lean_dec_ref(v_validate_2128_);
lean_dec_ref(v_descr_2127_);
lean_dec(v_name_2126_);
v_a_2169_ = lean_ctor_get(v___x_2146_, 0);
v_isSharedCheck_2176_ = !lean_is_exclusive(v___x_2146_);
if (v_isSharedCheck_2176_ == 0)
{
v___x_2171_ = v___x_2146_;
v_isShared_2172_ = v_isSharedCheck_2176_;
goto v_resetjp_2170_;
}
else
{
lean_inc(v_a_2169_);
lean_dec(v___x_2146_);
v___x_2171_ = lean_box(0);
v_isShared_2172_ = v_isSharedCheck_2176_;
goto v_resetjp_2170_;
}
v_resetjp_2170_:
{
lean_object* v___x_2174_; 
if (v_isShared_2172_ == 0)
{
v___x_2174_ = v___x_2171_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v_a_2169_);
v___x_2174_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
return v___x_2174_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___boxed(lean_object* v_name_2177_, lean_object* v_descr_2178_, lean_object* v_validate_2179_, lean_object* v_ref_2180_, lean_object* v_applicationTime_2181_, lean_object* v_asyncMode_2182_, lean_object* v_logWrites_2183_, lean_object* v_a_2184_){
_start:
{
uint8_t v_applicationTime_boxed_2185_; uint8_t v_logWrites_boxed_2186_; lean_object* v_res_2187_; 
v_applicationTime_boxed_2185_ = lean_unbox(v_applicationTime_2181_);
v_logWrites_boxed_2186_ = lean_unbox(v_logWrites_2183_);
v_res_2187_ = l_Lean_registerTagAttribute(v_name_2177_, v_descr_2178_, v_validate_2179_, v_ref_2180_, v_applicationTime_boxed_2185_, v_asyncMode_2182_, v_logWrites_boxed_2186_);
return v_res_2187_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1(lean_object* v_init_2188_, lean_object* v_t_2189_){
_start:
{
lean_object* v___x_2190_; 
v___x_2190_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v_init_2188_, v_t_2189_);
return v___x_2190_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3(lean_object* v_n_2191_, lean_object* v_as_2192_, lean_object* v_lo_2193_, lean_object* v_hi_2194_, lean_object* v_w_2195_, lean_object* v_hlo_2196_, lean_object* v_hhi_2197_){
_start:
{
lean_object* v___x_2198_; 
v___x_2198_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_n_2191_, v_as_2192_, v_lo_2193_, v_hi_2194_);
return v___x_2198_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___boxed(lean_object* v_n_2199_, lean_object* v_as_2200_, lean_object* v_lo_2201_, lean_object* v_hi_2202_, lean_object* v_w_2203_, lean_object* v_hlo_2204_, lean_object* v_hhi_2205_){
_start:
{
lean_object* v_res_2206_; 
v_res_2206_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3(v_n_2199_, v_as_2200_, v_lo_2201_, v_hi_2202_, v_w_2203_, v_hlo_2204_, v_hhi_2205_);
lean_dec(v_hi_2202_);
lean_dec(v_n_2199_);
return v_res_2206_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(lean_object* v_00_u03b1_2207_, lean_object* v_attrName_2208_, lean_object* v_declName_2209_, lean_object* v_asyncPrefix_x3f_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_){
_start:
{
lean_object* v___x_2214_; 
v___x_2214_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_attrName_2208_, v_declName_2209_, v_asyncPrefix_x3f_2210_, v___y_2211_, v___y_2212_);
return v___x_2214_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___boxed(lean_object* v_00_u03b1_2215_, lean_object* v_attrName_2216_, lean_object* v_declName_2217_, lean_object* v_asyncPrefix_x3f_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_){
_start:
{
lean_object* v_res_2222_; 
v_res_2222_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(v_00_u03b1_2215_, v_attrName_2216_, v_declName_2217_, v_asyncPrefix_x3f_2218_, v___y_2219_, v___y_2220_);
lean_dec(v___y_2220_);
lean_dec_ref(v___y_2219_);
return v_res_2222_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(lean_object* v_00_u03b1_2223_, lean_object* v_attrName_2224_, lean_object* v_declName_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_){
_start:
{
lean_object* v___x_2229_; 
v___x_2229_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_attrName_2224_, v_declName_2225_, v___y_2226_, v___y_2227_);
return v___x_2229_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___boxed(lean_object* v_00_u03b1_2230_, lean_object* v_attrName_2231_, lean_object* v_declName_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_){
_start:
{
lean_object* v_res_2236_; 
v_res_2236_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(v_00_u03b1_2230_, v_attrName_2231_, v_declName_2232_, v___y_2233_, v___y_2234_);
lean_dec(v___y_2234_);
lean_dec_ref(v___y_2233_);
return v_res_2236_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(lean_object* v_00_u03b1_2237_, lean_object* v_name_2238_, uint8_t v_kind_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
lean_object* v___x_2243_; 
v___x_2243_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2238_, v_kind_2239_, v___y_2240_, v___y_2241_);
return v___x_2243_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___boxed(lean_object* v_00_u03b1_2244_, lean_object* v_name_2245_, lean_object* v_kind_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_){
_start:
{
uint8_t v_kind_boxed_2250_; lean_object* v_res_2251_; 
v_kind_boxed_2250_ = lean_unbox(v_kind_2246_);
v_res_2251_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(v_00_u03b1_2244_, v_name_2245_, v_kind_boxed_2250_, v___y_2247_, v___y_2248_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2247_);
return v_res_2251_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4(lean_object* v_n_2252_, lean_object* v_lo_2253_, lean_object* v_hi_2254_, lean_object* v_hhi_2255_, lean_object* v_pivot_2256_, lean_object* v_as_2257_, lean_object* v_i_2258_, lean_object* v_k_2259_, lean_object* v_ilo_2260_, lean_object* v_ik_2261_, lean_object* v_w_2262_){
_start:
{
lean_object* v___x_2263_; 
v___x_2263_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(v_hi_2254_, v_pivot_2256_, v_as_2257_, v_i_2258_, v_k_2259_);
return v___x_2263_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___boxed(lean_object* v_n_2264_, lean_object* v_lo_2265_, lean_object* v_hi_2266_, lean_object* v_hhi_2267_, lean_object* v_pivot_2268_, lean_object* v_as_2269_, lean_object* v_i_2270_, lean_object* v_k_2271_, lean_object* v_ilo_2272_, lean_object* v_ik_2273_, lean_object* v_w_2274_){
_start:
{
lean_object* v_res_2275_; 
v_res_2275_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4(v_n_2264_, v_lo_2265_, v_hi_2266_, v_hhi_2267_, v_pivot_2268_, v_as_2269_, v_i_2270_, v_k_2271_, v_ilo_2272_, v_ik_2273_, v_w_2274_);
lean_dec(v_pivot_2268_);
lean_dec(v_hi_2266_);
lean_dec(v_lo_2265_);
lean_dec(v_n_2264_);
return v_res_2275_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__0(lean_object* v_addEntryFn_2276_, lean_object* v_decl_2277_, lean_object* v_s_2278_){
_start:
{
lean_object* v_importedEntries_2279_; lean_object* v_state_2280_; lean_object* v___x_2282_; uint8_t v_isShared_2283_; uint8_t v_isSharedCheck_2288_; 
v_importedEntries_2279_ = lean_ctor_get(v_s_2278_, 0);
v_state_2280_ = lean_ctor_get(v_s_2278_, 1);
v_isSharedCheck_2288_ = !lean_is_exclusive(v_s_2278_);
if (v_isSharedCheck_2288_ == 0)
{
v___x_2282_ = v_s_2278_;
v_isShared_2283_ = v_isSharedCheck_2288_;
goto v_resetjp_2281_;
}
else
{
lean_inc(v_state_2280_);
lean_inc(v_importedEntries_2279_);
lean_dec(v_s_2278_);
v___x_2282_ = lean_box(0);
v_isShared_2283_ = v_isSharedCheck_2288_;
goto v_resetjp_2281_;
}
v_resetjp_2281_:
{
lean_object* v_state_2284_; lean_object* v___x_2286_; 
v_state_2284_ = lean_apply_2(v_addEntryFn_2276_, v_state_2280_, v_decl_2277_);
if (v_isShared_2283_ == 0)
{
lean_ctor_set(v___x_2282_, 1, v_state_2284_);
v___x_2286_ = v___x_2282_;
goto v_reusejp_2285_;
}
else
{
lean_object* v_reuseFailAlloc_2287_; 
v_reuseFailAlloc_2287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2287_, 0, v_importedEntries_2279_);
lean_ctor_set(v_reuseFailAlloc_2287_, 1, v_state_2284_);
v___x_2286_ = v_reuseFailAlloc_2287_;
goto v_reusejp_2285_;
}
v_reusejp_2285_:
{
return v___x_2286_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__1(lean_object* v_attr_2289_, lean_object* v_decl_2290_, lean_object* v_env_2291_){
_start:
{
lean_object* v_ext_2292_; lean_object* v_toEnvExtension_2293_; lean_object* v_addEntryFn_2294_; lean_object* v_asyncMode_2295_; uint8_t v_logWrites_2296_; lean_object* v___f_2297_; uint8_t v___x_2298_; 
v_ext_2292_ = lean_ctor_get(v_attr_2289_, 1);
lean_inc_ref(v_ext_2292_);
lean_dec_ref(v_attr_2289_);
v_toEnvExtension_2293_ = lean_ctor_get(v_ext_2292_, 0);
lean_inc_ref(v_toEnvExtension_2293_);
v_addEntryFn_2294_ = lean_ctor_get(v_ext_2292_, 3);
lean_inc(v_addEntryFn_2294_);
lean_dec_ref(v_ext_2292_);
v_asyncMode_2295_ = lean_ctor_get(v_toEnvExtension_2293_, 2);
lean_inc(v_asyncMode_2295_);
v_logWrites_2296_ = lean_ctor_get_uint8(v_toEnvExtension_2293_, sizeof(void*)*6);
lean_inc(v_decl_2290_);
v___f_2297_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2297_, 0, v_addEntryFn_2294_);
lean_closure_set(v___f_2297_, 1, v_decl_2290_);
v___x_2298_ = 1;
if (v_logWrites_2296_ == 0)
{
lean_object* v___x_2299_; 
v___x_2299_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2293_, v_env_2291_, v___f_2297_, v_asyncMode_2295_, v_decl_2290_, v___x_2298_);
lean_dec(v_asyncMode_2295_);
return v___x_2299_;
}
else
{
lean_object* v___x_2300_; lean_object* v___x_2301_; 
lean_inc_ref(v_toEnvExtension_2293_);
v___x_2300_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2293_, v_env_2291_);
lean_dec_ref(v_env_2291_);
v___x_2301_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2293_, v___x_2300_, v___f_2297_, v_asyncMode_2295_, v_decl_2290_, v___x_2298_);
lean_dec(v_asyncMode_2295_);
return v___x_2301_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__2(lean_object* v_modifyEnv_2302_, lean_object* v___f_2303_, lean_object* v_____r_2304_){
_start:
{
lean_object* v___x_2305_; 
v___x_2305_ = lean_apply_1(v_modifyEnv_2302_, v___f_2303_);
return v___x_2305_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__3(lean_object* v_attr_2306_, lean_object* v_env_2307_, lean_object* v_decl_2308_, lean_object* v_inst_2309_, lean_object* v_inst_2310_, lean_object* v_toBind_2311_, lean_object* v___f_2312_, lean_object* v_modifyEnv_2313_, lean_object* v___f_2314_, lean_object* v_____r_2315_){
_start:
{
lean_object* v_ext_2316_; lean_object* v_toEnvExtension_2317_; lean_object* v_attr_2318_; lean_object* v_asyncMode_2319_; uint8_t v___x_2320_; 
v_ext_2316_ = lean_ctor_get(v_attr_2306_, 1);
v_toEnvExtension_2317_ = lean_ctor_get(v_ext_2316_, 0);
lean_inc_ref(v_toEnvExtension_2317_);
v_attr_2318_ = lean_ctor_get(v_attr_2306_, 0);
lean_inc_ref(v_attr_2318_);
lean_dec_ref(v_attr_2306_);
v_asyncMode_2319_ = lean_ctor_get(v_toEnvExtension_2317_, 2);
lean_inc(v_asyncMode_2319_);
lean_dec_ref(v_toEnvExtension_2317_);
lean_inc(v_decl_2308_);
lean_inc_ref(v_env_2307_);
v___x_2320_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_2307_, v_decl_2308_, v_asyncMode_2319_);
lean_dec(v_asyncMode_2319_);
if (v___x_2320_ == 0)
{
lean_object* v_toAttributeImplCore_2321_; lean_object* v_name_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; 
lean_dec_ref(v___f_2314_);
lean_dec(v_modifyEnv_2313_);
v_toAttributeImplCore_2321_ = lean_ctor_get(v_attr_2318_, 0);
lean_inc_ref(v_toAttributeImplCore_2321_);
lean_dec_ref(v_attr_2318_);
v_name_2322_ = lean_ctor_get(v_toAttributeImplCore_2321_, 1);
lean_inc(v_name_2322_);
lean_dec_ref(v_toAttributeImplCore_2321_);
v___x_2323_ = l_Lean_Environment_asyncPrefix_x3f(v_env_2307_);
v___x_2324_ = l_Lean_throwAttrNotInAsyncCtx___redArg(v_inst_2309_, v_inst_2310_, v_name_2322_, v_decl_2308_, v___x_2323_);
v___x_2325_ = lean_apply_4(v_toBind_2311_, lean_box(0), lean_box(0), v___x_2324_, v___f_2312_);
return v___x_2325_;
}
else
{
lean_object* v___x_2326_; 
lean_dec_ref(v_attr_2318_);
lean_dec(v___f_2312_);
lean_dec(v_toBind_2311_);
lean_dec_ref(v_inst_2310_);
lean_dec_ref(v_inst_2309_);
lean_dec(v_decl_2308_);
lean_dec_ref(v_env_2307_);
v___x_2326_ = lean_apply_1(v_modifyEnv_2313_, v___f_2314_);
return v___x_2326_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__4(lean_object* v___f_2327_, lean_object* v_____r_2328_){
_start:
{
lean_object* v___x_2329_; 
v___x_2329_ = lean_apply_1(v___f_2327_, v_____r_2328_);
return v___x_2329_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__5(lean_object* v_attr_2330_, lean_object* v_decl_2331_, lean_object* v_inst_2332_, lean_object* v_inst_2333_, lean_object* v_toBind_2334_, lean_object* v___f_2335_, lean_object* v_modifyEnv_2336_, lean_object* v___f_2337_, lean_object* v_env_2338_){
_start:
{
lean_object* v___f_2339_; lean_object* v___x_2340_; 
lean_inc_ref(v___f_2337_);
lean_inc(v_modifyEnv_2336_);
lean_inc(v___f_2335_);
lean_inc(v_toBind_2334_);
lean_inc_ref(v_inst_2333_);
lean_inc_ref(v_inst_2332_);
lean_inc(v_decl_2331_);
lean_inc_ref(v_env_2338_);
lean_inc_ref(v_attr_2330_);
v___f_2339_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__3), 10, 9);
lean_closure_set(v___f_2339_, 0, v_attr_2330_);
lean_closure_set(v___f_2339_, 1, v_env_2338_);
lean_closure_set(v___f_2339_, 2, v_decl_2331_);
lean_closure_set(v___f_2339_, 3, v_inst_2332_);
lean_closure_set(v___f_2339_, 4, v_inst_2333_);
lean_closure_set(v___f_2339_, 5, v_toBind_2334_);
lean_closure_set(v___f_2339_, 6, v___f_2335_);
lean_closure_set(v___f_2339_, 7, v_modifyEnv_2336_);
lean_closure_set(v___f_2339_, 8, v___f_2337_);
v___x_2340_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2338_, v_decl_2331_);
if (!lean_is_scalar(v___x_2340_))
{
lean_object* v_attr_2343_; lean_object* v_toAttributeImplCore_2344_; lean_object* v_name_2345_; lean_object* v___f_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; 
lean_dec_ref_known(v___x_2340_, 1);
lean_dec_ref(v_env_2338_);
lean_dec_ref(v___f_2337_);
lean_dec(v_modifyEnv_2336_);
lean_dec(v___f_2335_);
v_attr_2343_ = lean_ctor_get(v_attr_2330_, 0);
lean_inc_ref(v_attr_2343_);
lean_dec_ref(v_attr_2330_);
v_toAttributeImplCore_2344_ = lean_ctor_get(v_attr_2343_, 0);
lean_inc_ref(v_toAttributeImplCore_2344_);
lean_dec_ref(v_attr_2343_);
v_name_2345_ = lean_ctor_get(v_toAttributeImplCore_2344_, 1);
lean_inc(v_name_2345_);
lean_dec_ref(v_toAttributeImplCore_2344_);
v___f_2346_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__4), 2, 1);
lean_closure_set(v___f_2346_, 0, v___f_2339_);
v___x_2347_ = l_Lean_throwAttrDeclInImportedModule___redArg(v_inst_2332_, v_inst_2333_, v_name_2345_, v_decl_2331_);
v___x_2348_ = lean_apply_4(v_toBind_2334_, lean_box(0), lean_box(0), v___x_2347_, v___f_2346_);
return v___x_2348_;
}
else
{
lean_object* v___x_2341_; lean_object* v___x_2342_; 
lean_dec_ref(v___f_2339_);
v___x_2341_ = lean_box(0);
v___x_2342_ = l_Lean_TagAttribute_setTag___redArg___lam__3(v_attr_2330_, v_env_2338_, v_decl_2331_, v_inst_2332_, v_inst_2333_, v_toBind_2334_, v___f_2335_, v_modifyEnv_2336_, v___f_2337_, v___x_2341_);
return v___x_2342_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg(lean_object* v_inst_2349_, lean_object* v_inst_2350_, lean_object* v_inst_2351_, lean_object* v_attr_2352_, lean_object* v_decl_2353_){
_start:
{
lean_object* v_toBind_2354_; lean_object* v_getEnv_2355_; lean_object* v_modifyEnv_2356_; lean_object* v___f_2357_; lean_object* v___f_2358_; lean_object* v___f_2359_; lean_object* v___x_2360_; 
v_toBind_2354_ = lean_ctor_get(v_inst_2349_, 1);
lean_inc_n(v_toBind_2354_, 2);
v_getEnv_2355_ = lean_ctor_get(v_inst_2351_, 0);
lean_inc(v_getEnv_2355_);
v_modifyEnv_2356_ = lean_ctor_get(v_inst_2351_, 1);
lean_inc_n(v_modifyEnv_2356_, 2);
lean_dec_ref(v_inst_2351_);
lean_inc(v_decl_2353_);
lean_inc_ref(v_attr_2352_);
v___f_2357_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2357_, 0, v_attr_2352_);
lean_closure_set(v___f_2357_, 1, v_decl_2353_);
lean_inc_ref(v___f_2357_);
v___f_2358_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2358_, 0, v_modifyEnv_2356_);
lean_closure_set(v___f_2358_, 1, v___f_2357_);
v___f_2359_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__5), 9, 8);
lean_closure_set(v___f_2359_, 0, v_attr_2352_);
lean_closure_set(v___f_2359_, 1, v_decl_2353_);
lean_closure_set(v___f_2359_, 2, v_inst_2349_);
lean_closure_set(v___f_2359_, 3, v_inst_2350_);
lean_closure_set(v___f_2359_, 4, v_toBind_2354_);
lean_closure_set(v___f_2359_, 5, v___f_2358_);
lean_closure_set(v___f_2359_, 6, v_modifyEnv_2356_);
lean_closure_set(v___f_2359_, 7, v___f_2357_);
v___x_2360_ = lean_apply_4(v_toBind_2354_, lean_box(0), lean_box(0), v_getEnv_2355_, v___f_2359_);
return v___x_2360_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag(lean_object* v_m_2361_, lean_object* v_inst_2362_, lean_object* v_inst_2363_, lean_object* v_inst_2364_, lean_object* v_attr_2365_, lean_object* v_decl_2366_){
_start:
{
lean_object* v___x_2367_; 
v___x_2367_ = l_Lean_TagAttribute_setTag___redArg(v_inst_2362_, v_inst_2363_, v_inst_2364_, v_attr_2365_, v_decl_2366_);
return v___x_2367_;
}
}
static lean_object* _init_l_Lean_TagAttribute_hasTag___closed__0(void){
_start:
{
lean_object* v___x_2368_; lean_object* v___x_2369_; 
v___x_2368_ = lean_box(1);
v___x_2369_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2368_);
return v___x_2369_;
}
}
LEAN_EXPORT uint8_t l_Lean_TagAttribute_hasTag(lean_object* v_attr_2370_, lean_object* v_env_2371_, lean_object* v_decl_2372_){
_start:
{
lean_object* v___x_2373_; lean_object* v___x_2374_; 
v___x_2373_ = lean_box(1);
v___x_2374_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2371_, v_decl_2372_);
if (!lean_is_scalar(v___x_2374_))
{
lean_object* v_val_2383_; lean_object* v_ext_2384_; uint8_t v___x_2385_; lean_object* v___x_2386_; uint8_t v___x_2387_; 
v_val_2383_ = lean_ctor_get(v___x_2374_, 0);
lean_inc(v_val_2383_);
lean_dec_ref_known(v___x_2374_, 1);
v_ext_2384_ = lean_ctor_get(v_attr_2370_, 1);
v___x_2385_ = 0;
v___x_2386_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2373_, v_ext_2384_, v_env_2371_, v_val_2383_, v___x_2385_);
lean_dec(v_val_2383_);
v___x_2387_ = l_Lean_containsSortedName(v___x_2386_, v_decl_2372_);
lean_dec(v_decl_2372_);
lean_dec_ref(v___x_2386_);
return v___x_2387_;
}
else
{
lean_object* v_ext_2375_; lean_object* v_toEnvExtension_2376_; lean_object* v_asyncMode_2377_; uint8_t v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v_state_2381_; uint8_t v___x_2382_; 
v_ext_2375_ = lean_ctor_get(v_attr_2370_, 1);
v_toEnvExtension_2376_ = lean_ctor_get(v_ext_2375_, 0);
v_asyncMode_2377_ = lean_ctor_get(v_toEnvExtension_2376_, 2);
v___x_2378_ = 0;
v___x_2379_ = lean_obj_once(&l_Lean_TagAttribute_hasTag___closed__0, &l_Lean_TagAttribute_hasTag___closed__0_once, _init_l_Lean_TagAttribute_hasTag___closed__0);
lean_inc(v_decl_2372_);
v___x_2380_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2379_, v_toEnvExtension_2376_, v_env_2371_, v_asyncMode_2377_, v_decl_2372_, v___x_2378_);
v_state_2381_ = lean_ctor_get(v___x_2380_, 1);
lean_inc(v_state_2381_);
lean_dec(v___x_2380_);
v___x_2382_ = l_Lean_NameSet_contains(v_state_2381_, v_decl_2372_);
lean_dec(v_decl_2372_);
lean_dec(v_state_2381_);
return v___x_2382_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_hasTag___boxed(lean_object* v_attr_2388_, lean_object* v_env_2389_, lean_object* v_decl_2390_){
_start:
{
uint8_t v_res_2391_; lean_object* v_r_2392_; 
v_res_2391_ = l_Lean_TagAttribute_hasTag(v_attr_2388_, v_env_2389_, v_decl_2390_);
lean_dec_ref(v_env_2389_);
lean_dec_ref(v_attr_2388_);
v_r_2392_ = lean_box(v_res_2391_);
return v_r_2392_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(lean_object* v_x_2393_, lean_object* v___y_2394_){
_start:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; 
v___x_2396_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_2397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2397_, 0, v___x_2396_);
return v___x_2397_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0___boxed(lean_object* v_x_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_){
_start:
{
lean_object* v_res_2401_; 
v_res_2401_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(v_x_2398_, v___y_2399_);
lean_dec_ref(v___y_2399_);
lean_dec_ref(v_x_2398_);
return v_res_2401_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(lean_object* v_s_2402_, lean_object* v_x_2403_){
_start:
{
lean_inc_ref(v_s_2402_);
return v_s_2402_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1___boxed(lean_object* v_s_2404_, lean_object* v_x_2405_){
_start:
{
lean_object* v_res_2406_; 
v_res_2406_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(v_s_2404_, v_x_2405_);
lean_dec_ref(v_x_2405_);
lean_dec_ref(v_s_2404_);
return v_res_2406_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(lean_object* v_x_2411_, lean_object* v_x_2412_){
_start:
{
lean_object* v___x_2413_; 
v___x_2413_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1));
return v___x_2413_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___boxed(lean_object* v_x_2414_, lean_object* v_x_2415_){
_start:
{
lean_object* v_res_2416_; 
v_res_2416_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(v_x_2414_, v_x_2415_);
lean_dec_ref(v_x_2415_);
lean_dec_ref(v_x_2414_);
return v_res_2416_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(lean_object* v_x_2417_){
_start:
{
lean_object* v___x_2418_; 
v___x_2418_ = lean_box(0);
return v___x_2418_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3___boxed(lean_object* v_x_2419_){
_start:
{
lean_object* v_res_2420_; 
v_res_2420_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(v_x_2419_);
lean_dec_ref(v_x_2419_);
return v_res_2420_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4(void){
_start:
{
lean_object* v___f_2425_; lean_object* v___f_2426_; lean_object* v___f_2427_; lean_object* v___f_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; 
v___f_2425_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__3));
v___f_2426_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__2));
v___f_2427_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__1));
v___f_2428_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__0));
v___x_2429_ = lean_box(0);
v___x_2430_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_2431_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2431_, 0, v___x_2430_);
lean_ctor_set(v___x_2431_, 1, v___x_2429_);
lean_ctor_set(v___x_2431_, 2, v___f_2428_);
lean_ctor_set(v___x_2431_, 3, v___f_2427_);
lean_ctor_set(v___x_2431_, 4, v___f_2426_);
lean_ctor_set(v___x_2431_, 5, v___f_2425_);
return v___x_2431_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5(void){
_start:
{
uint8_t v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; 
v___x_2432_ = 0;
v___x_2433_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4, &l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4_once, _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4);
v___x_2434_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default));
v___x_2435_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2435_, 0, v___x_2434_);
lean_ctor_set(v___x_2435_, 1, v___x_2433_);
lean_ctor_set_uint8(v___x_2435_, sizeof(void*)*2, v___x_2432_);
return v___x_2435_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg(){
_start:
{
lean_object* v___x_2437_; 
v___x_2437_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5, &l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5_once, _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5);
return v___x_2437_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___boxed(lean_object* v___dummy_2438_){
_start:
{
lean_object* v_res_2439_; 
v_res_2439_ = l_Lean_instInhabitedParametricAttribute_default___redArg();
return v_res_2439_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___closed__0(void){
_start:
{
lean_object* v___x_2440_; 
v___x_2440_ = l_Lean_instInhabitedParametricAttribute_default___redArg();
return v___x_2440_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default(lean_object* v_00_u03b1_2441_){
_start:
{
lean_object* v___x_2442_; 
v___x_2442_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2442_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg(){
_start:
{
lean_object* v___x_2444_; 
v___x_2444_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2444_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg___boxed(lean_object* v___dummy_2445_){
_start:
{
lean_object* v_res_2446_; 
v_res_2446_ = l_Lean_instInhabitedParametricAttribute___redArg();
return v_res_2446_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute(lean_object* v_a_2447_){
_start:
{
lean_object* v___x_2448_; 
v___x_2448_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2448_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__0(lean_object* v_x_2449_, lean_object* v_p_2450_){
_start:
{
lean_object* v_fst_2451_; lean_object* v_snd_2452_; lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2469_; 
v_fst_2451_ = lean_ctor_get(v_x_2449_, 0);
v_snd_2452_ = lean_ctor_get(v_x_2449_, 1);
v_isSharedCheck_2469_ = !lean_is_exclusive(v_x_2449_);
if (v_isSharedCheck_2469_ == 0)
{
v___x_2454_ = v_x_2449_;
v_isShared_2455_ = v_isSharedCheck_2469_;
goto v_resetjp_2453_;
}
else
{
lean_inc(v_snd_2452_);
lean_inc(v_fst_2451_);
lean_dec(v_x_2449_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2469_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
lean_object* v_fst_2456_; lean_object* v_snd_2457_; lean_object* v___x_2459_; uint8_t v_isShared_2460_; uint8_t v_isSharedCheck_2468_; 
v_fst_2456_ = lean_ctor_get(v_p_2450_, 0);
v_snd_2457_ = lean_ctor_get(v_p_2450_, 1);
v_isSharedCheck_2468_ = !lean_is_exclusive(v_p_2450_);
if (v_isSharedCheck_2468_ == 0)
{
v___x_2459_ = v_p_2450_;
v_isShared_2460_ = v_isSharedCheck_2468_;
goto v_resetjp_2458_;
}
else
{
lean_inc(v_snd_2457_);
lean_inc(v_fst_2456_);
lean_dec(v_p_2450_);
v___x_2459_ = lean_box(0);
v_isShared_2460_ = v_isSharedCheck_2468_;
goto v_resetjp_2458_;
}
v_resetjp_2458_:
{
lean_object* v___x_2462_; 
lean_inc(v_fst_2456_);
if (v_isShared_2455_ == 0)
{
lean_ctor_set_tag(v___x_2454_, 1);
lean_ctor_set(v___x_2454_, 1, v_fst_2451_);
lean_ctor_set(v___x_2454_, 0, v_fst_2456_);
v___x_2462_ = v___x_2454_;
goto v_reusejp_2461_;
}
else
{
lean_object* v_reuseFailAlloc_2467_; 
v_reuseFailAlloc_2467_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2467_, 0, v_fst_2456_);
lean_ctor_set(v_reuseFailAlloc_2467_, 1, v_fst_2451_);
v___x_2462_ = v_reuseFailAlloc_2467_;
goto v_reusejp_2461_;
}
v_reusejp_2461_:
{
lean_object* v___x_2463_; lean_object* v___x_2465_; 
v___x_2463_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_2456_, v_snd_2457_, v_snd_2452_);
if (v_isShared_2460_ == 0)
{
lean_ctor_set(v___x_2459_, 1, v___x_2463_);
lean_ctor_set(v___x_2459_, 0, v___x_2462_);
v___x_2465_ = v___x_2459_;
goto v_reusejp_2464_;
}
else
{
lean_object* v_reuseFailAlloc_2466_; 
v_reuseFailAlloc_2466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2466_, 0, v___x_2462_);
lean_ctor_set(v_reuseFailAlloc_2466_, 1, v___x_2463_);
v___x_2465_ = v_reuseFailAlloc_2466_;
goto v_reusejp_2464_;
}
v_reusejp_2464_:
{
return v___x_2465_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(lean_object* v_init_2470_, lean_object* v_x_2471_){
_start:
{
if (!lean_is_scalar(v_x_2471_))
{
lean_object* v_k_2472_; lean_object* v_v_2473_; lean_object* v_l_2474_; lean_object* v_r_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; 
v_k_2472_ = lean_ctor_get(v_x_2471_, 1);
v_v_2473_ = lean_ctor_get(v_x_2471_, 2);
v_l_2474_ = lean_ctor_get(v_x_2471_, 3);
v_r_2475_ = lean_ctor_get(v_x_2471_, 4);
v___x_2476_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2470_, v_l_2474_);
lean_inc(v_v_2473_);
lean_inc(v_k_2472_);
v___x_2477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2477_, 0, v_k_2472_);
lean_ctor_set(v___x_2477_, 1, v_v_2473_);
v___x_2478_ = lean_array_push(v___x_2476_, v___x_2477_);
v_init_2470_ = v___x_2478_;
v_x_2471_ = v_r_2475_;
goto _start;
}
else
{
return v_init_2470_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg___boxed(lean_object* v_init_2480_, lean_object* v_x_2481_){
_start:
{
lean_object* v_res_2482_; 
v_res_2482_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2480_, v_x_2481_);
lean_dec(v_x_2481_);
return v_res_2482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(lean_object* v_snd_2483_, lean_object* v_as_2484_, size_t v_i_2485_, size_t v_stop_2486_, lean_object* v_b_2487_){
_start:
{
lean_object* v___y_2489_; uint8_t v___x_2493_; 
v___x_2493_ = lean_usize_dec_eq(v_i_2485_, v_stop_2486_);
if (v___x_2493_ == 0)
{
lean_object* v___x_2494_; lean_object* v___x_2495_; 
v___x_2494_ = lean_array_uget_borrowed(v_as_2484_, v_i_2485_);
v___x_2495_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_2483_, v___x_2494_);
if (!lean_is_scalar(v___x_2495_))
{
lean_object* v_val_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; 
v_val_2496_ = lean_ctor_get(v___x_2495_, 0);
lean_inc(v_val_2496_);
lean_dec_ref_known(v___x_2495_, 1);
lean_inc(v___x_2494_);
v___x_2497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2497_, 0, v___x_2494_);
lean_ctor_set(v___x_2497_, 1, v_val_2496_);
v___x_2498_ = lean_array_push(v_b_2487_, v___x_2497_);
v___y_2489_ = v___x_2498_;
goto v___jp_2488_;
}
else
{
v___y_2489_ = v_b_2487_;
goto v___jp_2488_;
}
}
else
{
return v_b_2487_;
}
v___jp_2488_:
{
size_t v___x_2490_; size_t v___x_2491_; 
v___x_2490_ = ((size_t)1ULL);
v___x_2491_ = lean_usize_add(v_i_2485_, v___x_2490_);
v_i_2485_ = v___x_2491_;
v_b_2487_ = v___y_2489_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg___boxed(lean_object* v_snd_2499_, lean_object* v_as_2500_, lean_object* v_i_2501_, lean_object* v_stop_2502_, lean_object* v_b_2503_){
_start:
{
size_t v_i_boxed_2504_; size_t v_stop_boxed_2505_; lean_object* v_res_2506_; 
v_i_boxed_2504_ = lean_unbox_usize(v_i_2501_);
lean_dec(v_i_2501_);
v_stop_boxed_2505_ = lean_unbox_usize(v_stop_2502_);
lean_dec(v_stop_2502_);
v_res_2506_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2499_, v_as_2500_, v_i_boxed_2504_, v_stop_boxed_2505_, v_b_2503_);
lean_dec_ref(v_as_2500_);
lean_dec(v_snd_2499_);
return v_res_2506_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(lean_object* v_snd_2507_, lean_object* v_as_2508_, lean_object* v_start_2509_, lean_object* v_stop_2510_){
_start:
{
lean_object* v___x_2511_; uint8_t v___x_2512_; 
v___x_2511_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_2512_ = lean_nat_dec_lt(v_start_2509_, v_stop_2510_);
if (v___x_2512_ == 0)
{
return v___x_2511_;
}
else
{
lean_object* v___x_2513_; uint8_t v___x_2514_; 
v___x_2513_ = lean_array_get_size(v_as_2508_);
v___x_2514_ = lean_nat_dec_le(v_stop_2510_, v___x_2513_);
if (v___x_2514_ == 0)
{
uint8_t v___x_2515_; 
v___x_2515_ = lean_nat_dec_lt(v_start_2509_, v___x_2513_);
if (v___x_2515_ == 0)
{
return v___x_2511_;
}
else
{
size_t v___x_2516_; size_t v___x_2517_; lean_object* v___x_2518_; 
v___x_2516_ = lean_usize_of_nat(v_start_2509_);
v___x_2517_ = lean_usize_of_nat(v___x_2513_);
v___x_2518_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2507_, v_as_2508_, v___x_2516_, v___x_2517_, v___x_2511_);
return v___x_2518_;
}
}
else
{
size_t v___x_2519_; size_t v___x_2520_; lean_object* v___x_2521_; 
v___x_2519_ = lean_usize_of_nat(v_start_2509_);
v___x_2520_ = lean_usize_of_nat(v_stop_2510_);
v___x_2521_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2507_, v_as_2508_, v___x_2519_, v___x_2520_, v___x_2511_);
return v___x_2521_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg___boxed(lean_object* v_snd_2522_, lean_object* v_as_2523_, lean_object* v_start_2524_, lean_object* v_stop_2525_){
_start:
{
lean_object* v_res_2526_; 
v_res_2526_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2522_, v_as_2523_, v_start_2524_, v_stop_2525_);
lean_dec(v_stop_2525_);
lean_dec(v_start_2524_);
lean_dec_ref(v_as_2523_);
lean_dec(v_snd_2522_);
return v_res_2526_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(lean_object* v_hi_2527_, lean_object* v_pivot_2528_, lean_object* v_as_2529_, lean_object* v_i_2530_, lean_object* v_k_2531_){
_start:
{
uint8_t v___x_2532_; 
v___x_2532_ = lean_nat_dec_lt(v_k_2531_, v_hi_2527_);
if (v___x_2532_ == 0)
{
lean_object* v___x_2533_; lean_object* v___x_2534_; 
lean_dec(v_k_2531_);
v___x_2533_ = lean_array_fswap(v_as_2529_, v_i_2530_, v_hi_2527_);
v___x_2534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2534_, 0, v_i_2530_);
lean_ctor_set(v___x_2534_, 1, v___x_2533_);
return v___x_2534_;
}
else
{
lean_object* v___x_2535_; lean_object* v_fst_2536_; lean_object* v_fst_2537_; uint8_t v___x_2538_; 
v___x_2535_ = lean_array_fget_borrowed(v_as_2529_, v_k_2531_);
v_fst_2536_ = lean_ctor_get(v___x_2535_, 0);
v_fst_2537_ = lean_ctor_get(v_pivot_2528_, 0);
v___x_2538_ = l_Lean_Name_quickLt(v_fst_2536_, v_fst_2537_);
if (v___x_2538_ == 0)
{
lean_object* v___x_2539_; lean_object* v___x_2540_; 
v___x_2539_ = lean_unsigned_to_nat(1u);
v___x_2540_ = lean_nat_add(v_k_2531_, v___x_2539_);
lean_dec(v_k_2531_);
v_k_2531_ = v___x_2540_;
goto _start;
}
else
{
lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; 
v___x_2542_ = lean_array_fswap(v_as_2529_, v_i_2530_, v_k_2531_);
v___x_2543_ = lean_unsigned_to_nat(1u);
v___x_2544_ = lean_nat_add(v_i_2530_, v___x_2543_);
lean_dec(v_i_2530_);
v___x_2545_ = lean_nat_add(v_k_2531_, v___x_2543_);
lean_dec(v_k_2531_);
v_as_2529_ = v___x_2542_;
v_i_2530_ = v___x_2544_;
v_k_2531_ = v___x_2545_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg___boxed(lean_object* v_hi_2547_, lean_object* v_pivot_2548_, lean_object* v_as_2549_, lean_object* v_i_2550_, lean_object* v_k_2551_){
_start:
{
lean_object* v_res_2552_; 
v_res_2552_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(v_hi_2547_, v_pivot_2548_, v_as_2549_, v_i_2550_, v_k_2551_);
lean_dec_ref(v_pivot_2548_);
lean_dec(v_hi_2547_);
return v_res_2552_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(lean_object* v_a_2553_, lean_object* v_b_2554_){
_start:
{
lean_object* v_fst_2555_; lean_object* v_fst_2556_; uint8_t v___x_2557_; 
v_fst_2555_ = lean_ctor_get(v_a_2553_, 0);
v_fst_2556_ = lean_ctor_get(v_b_2554_, 0);
v___x_2557_ = l_Lean_Name_quickLt(v_fst_2555_, v_fst_2556_);
return v___x_2557_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0___boxed(lean_object* v_a_2558_, lean_object* v_b_2559_){
_start:
{
uint8_t v_res_2560_; lean_object* v_r_2561_; 
v_res_2560_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v_a_2558_, v_b_2559_);
lean_dec_ref(v_b_2559_);
lean_dec_ref(v_a_2558_);
v_r_2561_ = lean_box(v_res_2560_);
return v_r_2561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(lean_object* v_n_2562_, lean_object* v_as_2563_, lean_object* v_lo_2564_, lean_object* v_hi_2565_){
_start:
{
lean_object* v___y_2567_; uint8_t v___x_2577_; 
v___x_2577_ = lean_nat_dec_lt(v_lo_2564_, v_hi_2565_);
if (v___x_2577_ == 0)
{
lean_dec(v_lo_2564_);
return v_as_2563_;
}
else
{
lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v_mid_2580_; lean_object* v___y_2582_; lean_object* v___y_2588_; lean_object* v___x_2593_; lean_object* v___x_2594_; uint8_t v___x_2595_; 
v___x_2578_ = lean_nat_add(v_lo_2564_, v_hi_2565_);
v___x_2579_ = lean_unsigned_to_nat(1u);
v_mid_2580_ = lean_nat_shiftr(v___x_2578_, v___x_2579_);
lean_dec(v___x_2578_);
v___x_2593_ = lean_array_fget_borrowed(v_as_2563_, v_mid_2580_);
v___x_2594_ = lean_array_fget_borrowed(v_as_2563_, v_lo_2564_);
v___x_2595_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v___x_2593_, v___x_2594_);
if (v___x_2595_ == 0)
{
v___y_2588_ = v_as_2563_;
goto v___jp_2587_;
}
else
{
lean_object* v___x_2596_; 
v___x_2596_ = lean_array_fswap(v_as_2563_, v_lo_2564_, v_mid_2580_);
v___y_2588_ = v___x_2596_;
goto v___jp_2587_;
}
v___jp_2581_:
{
lean_object* v___x_2583_; lean_object* v___x_2584_; uint8_t v___x_2585_; 
v___x_2583_ = lean_array_fget_borrowed(v___y_2582_, v_mid_2580_);
v___x_2584_ = lean_array_fget_borrowed(v___y_2582_, v_hi_2565_);
v___x_2585_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v___x_2583_, v___x_2584_);
if (v___x_2585_ == 0)
{
lean_dec(v_mid_2580_);
v___y_2567_ = v___y_2582_;
goto v___jp_2566_;
}
else
{
lean_object* v___x_2586_; 
v___x_2586_ = lean_array_fswap(v___y_2582_, v_mid_2580_, v_hi_2565_);
lean_dec(v_mid_2580_);
v___y_2567_ = v___x_2586_;
goto v___jp_2566_;
}
}
v___jp_2587_:
{
lean_object* v___x_2589_; lean_object* v___x_2590_; uint8_t v___x_2591_; 
v___x_2589_ = lean_array_fget_borrowed(v___y_2588_, v_hi_2565_);
v___x_2590_ = lean_array_fget_borrowed(v___y_2588_, v_lo_2564_);
v___x_2591_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v___x_2589_, v___x_2590_);
if (v___x_2591_ == 0)
{
v___y_2582_ = v___y_2588_;
goto v___jp_2581_;
}
else
{
lean_object* v___x_2592_; 
v___x_2592_ = lean_array_fswap(v___y_2588_, v_lo_2564_, v_hi_2565_);
v___y_2582_ = v___x_2592_;
goto v___jp_2581_;
}
}
}
v___jp_2566_:
{
lean_object* v_pivot_2568_; lean_object* v___x_2569_; lean_object* v_fst_2570_; lean_object* v_snd_2571_; uint8_t v___x_2572_; 
v_pivot_2568_ = lean_array_fget(v___y_2567_, v_hi_2565_);
lean_inc_n(v_lo_2564_, 2);
v___x_2569_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(v_hi_2565_, v_pivot_2568_, v___y_2567_, v_lo_2564_, v_lo_2564_);
lean_dec(v_pivot_2568_);
v_fst_2570_ = lean_ctor_get(v___x_2569_, 0);
lean_inc(v_fst_2570_);
v_snd_2571_ = lean_ctor_get(v___x_2569_, 1);
lean_inc(v_snd_2571_);
lean_dec_ref(v___x_2569_);
v___x_2572_ = lean_nat_dec_le(v_hi_2565_, v_fst_2570_);
if (v___x_2572_ == 0)
{
lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; 
v___x_2573_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_n_2562_, v_snd_2571_, v_lo_2564_, v_fst_2570_);
v___x_2574_ = lean_unsigned_to_nat(1u);
v___x_2575_ = lean_nat_add(v_fst_2570_, v___x_2574_);
lean_dec(v_fst_2570_);
v_as_2563_ = v___x_2573_;
v_lo_2564_ = v___x_2575_;
goto _start;
}
else
{
lean_dec(v_fst_2570_);
lean_dec(v_lo_2564_);
return v_snd_2571_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___boxed(lean_object* v_n_2597_, lean_object* v_as_2598_, lean_object* v_lo_2599_, lean_object* v_hi_2600_){
_start:
{
lean_object* v_res_2601_; 
v_res_2601_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_n_2597_, v_as_2598_, v_lo_2599_, v_hi_2600_);
lean_dec(v_hi_2600_);
lean_dec(v_n_2597_);
return v_res_2601_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(lean_object* v_filterExport_2602_, lean_object* v_env_2603_, lean_object* v_as_2604_, size_t v_i_2605_, size_t v_stop_2606_, lean_object* v_b_2607_){
_start:
{
lean_object* v___y_2609_; uint8_t v___x_2613_; 
v___x_2613_ = lean_usize_dec_eq(v_i_2605_, v_stop_2606_);
if (v___x_2613_ == 0)
{
lean_object* v___x_2614_; lean_object* v_fst_2615_; lean_object* v_snd_2616_; lean_object* v___x_2617_; uint8_t v___x_2618_; 
v___x_2614_ = lean_array_uget_borrowed(v_as_2604_, v_i_2605_);
v_fst_2615_ = lean_ctor_get(v___x_2614_, 0);
v_snd_2616_ = lean_ctor_get(v___x_2614_, 1);
lean_inc_ref(v_filterExport_2602_);
lean_inc(v_snd_2616_);
lean_inc(v_fst_2615_);
lean_inc_ref(v_env_2603_);
v___x_2617_ = lean_apply_3(v_filterExport_2602_, v_env_2603_, v_fst_2615_, v_snd_2616_);
v___x_2618_ = lean_unbox(v___x_2617_);
if (v___x_2618_ == 0)
{
v___y_2609_ = v_b_2607_;
goto v___jp_2608_;
}
else
{
lean_object* v___x_2619_; 
lean_inc(v___x_2614_);
v___x_2619_ = lean_array_push(v_b_2607_, v___x_2614_);
v___y_2609_ = v___x_2619_;
goto v___jp_2608_;
}
}
else
{
lean_dec_ref(v_env_2603_);
lean_dec_ref(v_filterExport_2602_);
return v_b_2607_;
}
v___jp_2608_:
{
size_t v___x_2610_; size_t v___x_2611_; 
v___x_2610_ = ((size_t)1ULL);
v___x_2611_ = lean_usize_add(v_i_2605_, v___x_2610_);
v_i_2605_ = v___x_2611_;
v_b_2607_ = v___y_2609_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg___boxed(lean_object* v_filterExport_2620_, lean_object* v_env_2621_, lean_object* v_as_2622_, lean_object* v_i_2623_, lean_object* v_stop_2624_, lean_object* v_b_2625_){
_start:
{
size_t v_i_boxed_2626_; size_t v_stop_boxed_2627_; lean_object* v_res_2628_; 
v_i_boxed_2626_ = lean_unbox_usize(v_i_2623_);
lean_dec(v_i_2623_);
v_stop_boxed_2627_ = lean_unbox_usize(v_stop_2624_);
lean_dec(v_stop_2624_);
v_res_2628_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2620_, v_env_2621_, v_as_2622_, v_i_boxed_2626_, v_stop_boxed_2627_, v_b_2625_);
lean_dec_ref(v_as_2622_);
return v_res_2628_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1(lean_object* v_filterExport_2629_, uint8_t v_preserveOrder_2630_, lean_object* v_env_2631_, lean_object* v_x_2632_){
_start:
{
lean_object* v___y_2634_; 
if (v_preserveOrder_2630_ == 0)
{
lean_object* v_snd_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v_r_2647_; lean_object* v___x_2648_; lean_object* v___y_2650_; lean_object* v___y_2651_; uint8_t v___x_2653_; 
v_snd_2644_ = lean_ctor_get(v_x_2632_, 1);
lean_inc(v_snd_2644_);
lean_dec_ref(v_x_2632_);
v___x_2645_ = lean_unsigned_to_nat(0u);
v___x_2646_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v_r_2647_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v___x_2646_, v_snd_2644_);
lean_dec(v_snd_2644_);
v___x_2648_ = lean_array_get_size(v_r_2647_);
v___x_2653_ = lean_nat_dec_eq(v___x_2648_, v___x_2645_);
if (v___x_2653_ == 0)
{
lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___y_2657_; uint8_t v___x_2659_; 
v___x_2654_ = lean_unsigned_to_nat(1u);
v___x_2655_ = lean_nat_sub(v___x_2648_, v___x_2654_);
v___x_2659_ = lean_nat_dec_le(v___x_2645_, v___x_2655_);
if (v___x_2659_ == 0)
{
lean_inc(v___x_2655_);
v___y_2657_ = v___x_2655_;
goto v___jp_2656_;
}
else
{
v___y_2657_ = v___x_2645_;
goto v___jp_2656_;
}
v___jp_2656_:
{
uint8_t v___x_2658_; 
v___x_2658_ = lean_nat_dec_le(v___y_2657_, v___x_2655_);
if (v___x_2658_ == 0)
{
lean_dec(v___x_2655_);
lean_inc(v___y_2657_);
v___y_2650_ = v___y_2657_;
v___y_2651_ = v___y_2657_;
goto v___jp_2649_;
}
else
{
v___y_2650_ = v___y_2657_;
v___y_2651_ = v___x_2655_;
goto v___jp_2649_;
}
}
}
else
{
v___y_2634_ = v_r_2647_;
goto v___jp_2633_;
}
v___jp_2649_:
{
lean_object* v___x_2652_; 
v___x_2652_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v___x_2648_, v_r_2647_, v___y_2650_, v___y_2651_);
lean_dec(v___y_2651_);
v___y_2634_ = v___x_2652_;
goto v___jp_2633_;
}
}
else
{
lean_object* v_fst_2660_; lean_object* v_snd_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; 
v_fst_2660_ = lean_ctor_get(v_x_2632_, 0);
lean_inc(v_fst_2660_);
v_snd_2661_ = lean_ctor_get(v_x_2632_, 1);
lean_inc(v_snd_2661_);
lean_dec_ref(v_x_2632_);
v___x_2662_ = lean_array_mk(v_fst_2660_);
v___x_2663_ = l_Array_reverse___redArg(v___x_2662_);
v___x_2664_ = lean_unsigned_to_nat(0u);
v___x_2665_ = lean_array_get_size(v___x_2663_);
v___x_2666_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2661_, v___x_2663_, v___x_2664_, v___x_2665_);
lean_dec_ref(v___x_2663_);
lean_dec(v_snd_2661_);
v___y_2634_ = v___x_2666_;
goto v___jp_2633_;
}
v___jp_2633_:
{
lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; uint8_t v___x_2638_; 
v___x_2635_ = lean_unsigned_to_nat(0u);
v___x_2636_ = lean_array_get_size(v___y_2634_);
v___x_2637_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_2638_ = lean_nat_dec_lt(v___x_2635_, v___x_2636_);
if (v___x_2638_ == 0)
{
lean_object* v___x_2639_; 
lean_dec_ref(v_env_2631_);
lean_dec_ref(v_filterExport_2629_);
v___x_2639_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2639_, 0, v___x_2637_);
lean_ctor_set(v___x_2639_, 1, v___x_2637_);
lean_ctor_set(v___x_2639_, 2, v___y_2634_);
return v___x_2639_;
}
else
{
size_t v___x_2640_; size_t v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; 
v___x_2640_ = ((size_t)0ULL);
v___x_2641_ = lean_usize_of_nat(v___x_2636_);
v___x_2642_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2629_, v_env_2631_, v___y_2634_, v___x_2640_, v___x_2641_, v___x_2637_);
lean_inc_ref(v___x_2642_);
v___x_2643_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2643_, 0, v___x_2642_);
lean_ctor_set(v___x_2643_, 1, v___x_2642_);
lean_ctor_set(v___x_2643_, 2, v___y_2634_);
return v___x_2643_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed(lean_object* v_filterExport_2667_, lean_object* v_preserveOrder_2668_, lean_object* v_env_2669_, lean_object* v_x_2670_){
_start:
{
uint8_t v_preserveOrder_boxed_2671_; lean_object* v_res_2672_; 
v_preserveOrder_boxed_2671_ = lean_unbox(v_preserveOrder_2668_);
v_res_2672_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v_filterExport_2667_, v_preserveOrder_boxed_2671_, v_env_2669_, v_x_2670_);
return v_res_2672_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2(lean_object* v_x_2682_){
_start:
{
lean_object* v_snd_2683_; lean_object* v___x_2685_; uint8_t v_isShared_2686_; uint8_t v_isSharedCheck_2697_; 
v_snd_2683_ = lean_ctor_get(v_x_2682_, 1);
v_isSharedCheck_2697_ = !lean_is_exclusive(v_x_2682_);
if (v_isSharedCheck_2697_ == 0)
{
lean_object* v_unused_2698_; 
v_unused_2698_ = lean_ctor_get(v_x_2682_, 0);
lean_dec(v_unused_2698_);
v___x_2685_ = v_x_2682_;
v_isShared_2686_ = v_isSharedCheck_2697_;
goto v_resetjp_2684_;
}
else
{
lean_inc(v_snd_2683_);
lean_dec(v_x_2682_);
v___x_2685_ = lean_box(0);
v_isShared_2686_ = v_isSharedCheck_2697_;
goto v_resetjp_2684_;
}
v_resetjp_2684_:
{
lean_object* v___x_2687_; lean_object* v___y_2689_; 
v___x_2687_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__3));
if (!lean_is_scalar(v_snd_2683_))
{
lean_object* v_size_2695_; 
v_size_2695_ = lean_ctor_get(v_snd_2683_, 0);
lean_inc(v_size_2695_);
lean_dec_ref_known(v_snd_2683_, 5);
v___y_2689_ = v_size_2695_;
goto v___jp_2688_;
}
else
{
lean_object* v___x_2696_; 
v___x_2696_ = lean_unsigned_to_nat(0u);
v___y_2689_ = v___x_2696_;
goto v___jp_2688_;
}
v___jp_2688_:
{
lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2693_; 
v___x_2690_ = l_Nat_reprFast(v___y_2689_);
lean_dec(v___y_2689_);
v___x_2691_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2691_, 0, v___x_2690_);
if (v_isShared_2686_ == 0)
{
lean_ctor_set_tag(v___x_2685_, 5);
lean_ctor_set(v___x_2685_, 1, v___x_2691_);
lean_ctor_set(v___x_2685_, 0, v___x_2687_);
v___x_2693_ = v___x_2685_;
goto v_reusejp_2692_;
}
else
{
lean_object* v_reuseFailAlloc_2694_; 
v_reuseFailAlloc_2694_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2694_, 0, v___x_2687_);
lean_ctor_set(v_reuseFailAlloc_2694_, 1, v___x_2691_);
v___x_2693_ = v_reuseFailAlloc_2694_;
goto v_reusejp_2692_;
}
v_reusejp_2692_:
{
return v___x_2693_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3(lean_object* v_x_2699_){
_start:
{
lean_object* v___x_2700_; 
v___x_2700_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
return v___x_2700_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3___boxed(lean_object* v_x_2701_){
_start:
{
lean_object* v_res_2702_; 
v_res_2702_ = l_Lean_registerParametricAttributeExt___redArg___lam__3(v_x_2701_);
lean_dec_ref(v_x_2701_);
return v_res_2702_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4(lean_object* v___x_2703_){
_start:
{
lean_object* v___x_2705_; 
v___x_2705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2705_, 0, v___x_2703_);
return v___x_2705_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4___boxed(lean_object* v___x_2706_, lean_object* v___y_2707_){
_start:
{
lean_object* v_res_2708_; 
v_res_2708_ = l_Lean_registerParametricAttributeExt___redArg___lam__4(v___x_2706_);
return v_res_2708_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5(lean_object* v___x_2709_, lean_object* v_x_2710_, lean_object* v___y_2711_){
_start:
{
lean_object* v___x_2713_; 
v___x_2713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2713_, 0, v___x_2709_);
return v___x_2713_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5___boxed(lean_object* v___x_2714_, lean_object* v_x_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_){
_start:
{
lean_object* v_res_2718_; 
v_res_2718_ = l_Lean_registerParametricAttributeExt___redArg___lam__5(v___x_2714_, v_x_2715_, v___y_2716_);
lean_dec_ref(v___y_2716_);
lean_dec_ref(v_x_2715_);
return v_res_2718_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg(lean_object* v_ref_2729_, uint8_t v_preserveOrder_2730_, lean_object* v_filterExport_2731_, uint8_t v_logWrites_2732_){
_start:
{
lean_object* v___f_2734_; lean_object* v___x_2735_; lean_object* v___f_2736_; lean_object* v___f_2737_; lean_object* v___f_2738_; lean_object* v___f_2739_; lean_object* v___f_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; uint8_t v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; 
v___f_2734_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__0));
v___x_2735_ = lean_box(v_preserveOrder_2730_);
v___f_2736_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2736_, 0, v_filterExport_2731_);
lean_closure_set(v___f_2736_, 1, v___x_2735_);
v___f_2737_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__1));
v___f_2738_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__2));
v___f_2739_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__4));
v___f_2740_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__5));
v___x_2741_ = lean_box(2);
v___x_2742_ = lean_box(0);
v___x_2743_ = 0;
v___x_2744_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_2744_, 0, v_ref_2729_);
lean_ctor_set(v___x_2744_, 1, v___f_2739_);
lean_ctor_set(v___x_2744_, 2, v___f_2740_);
lean_ctor_set(v___x_2744_, 3, v___f_2734_);
lean_ctor_set(v___x_2744_, 4, v___f_2736_);
lean_ctor_set(v___x_2744_, 5, v___f_2737_);
lean_ctor_set(v___x_2744_, 6, v___x_2741_);
lean_ctor_set(v___x_2744_, 7, v___x_2742_);
lean_ctor_set_uint8(v___x_2744_, sizeof(void*)*8, v___x_2743_);
lean_ctor_set_uint8(v___x_2744_, sizeof(void*)*8 + 1, v_logWrites_2732_);
v___x_2745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2745_, 0, v___x_2744_);
lean_ctor_set(v___x_2745_, 1, v___f_2738_);
v___x_2746_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2745_);
return v___x_2746_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___boxed(lean_object* v_ref_2747_, lean_object* v_preserveOrder_2748_, lean_object* v_filterExport_2749_, lean_object* v_logWrites_2750_, lean_object* v_a_2751_){
_start:
{
uint8_t v_preserveOrder_boxed_2752_; uint8_t v_logWrites_boxed_2753_; lean_object* v_res_2754_; 
v_preserveOrder_boxed_2752_ = lean_unbox(v_preserveOrder_2748_);
v_logWrites_boxed_2753_ = lean_unbox(v_logWrites_2750_);
v_res_2754_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_2747_, v_preserveOrder_boxed_2752_, v_filterExport_2749_, v_logWrites_boxed_2753_);
return v_res_2754_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt(lean_object* v_00_u03b1_2755_, lean_object* v_ref_2756_, uint8_t v_preserveOrder_2757_, lean_object* v_filterExport_2758_, uint8_t v_logWrites_2759_){
_start:
{
lean_object* v___x_2761_; 
v___x_2761_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_2756_, v_preserveOrder_2757_, v_filterExport_2758_, v_logWrites_2759_);
return v___x_2761_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___boxed(lean_object* v_00_u03b1_2762_, lean_object* v_ref_2763_, lean_object* v_preserveOrder_2764_, lean_object* v_filterExport_2765_, lean_object* v_logWrites_2766_, lean_object* v_a_2767_){
_start:
{
uint8_t v_preserveOrder_boxed_2768_; uint8_t v_logWrites_boxed_2769_; lean_object* v_res_2770_; 
v_preserveOrder_boxed_2768_ = lean_unbox(v_preserveOrder_2764_);
v_logWrites_boxed_2769_ = lean_unbox(v_logWrites_2766_);
v_res_2770_ = l_Lean_registerParametricAttributeExt(v_00_u03b1_2762_, v_ref_2763_, v_preserveOrder_boxed_2768_, v_filterExport_2765_, v_logWrites_boxed_2769_);
return v_res_2770_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0(lean_object* v_00_u03b1_2771_, lean_object* v_filterExport_2772_, lean_object* v_env_2773_, lean_object* v_as_2774_, size_t v_i_2775_, size_t v_stop_2776_, lean_object* v_b_2777_){
_start:
{
lean_object* v___x_2778_; 
v___x_2778_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2772_, v_env_2773_, v_as_2774_, v_i_2775_, v_stop_2776_, v_b_2777_);
return v___x_2778_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___boxed(lean_object* v_00_u03b1_2779_, lean_object* v_filterExport_2780_, lean_object* v_env_2781_, lean_object* v_as_2782_, lean_object* v_i_2783_, lean_object* v_stop_2784_, lean_object* v_b_2785_){
_start:
{
size_t v_i_boxed_2786_; size_t v_stop_boxed_2787_; lean_object* v_res_2788_; 
v_i_boxed_2786_ = lean_unbox_usize(v_i_2783_);
lean_dec(v_i_2783_);
v_stop_boxed_2787_ = lean_unbox_usize(v_stop_2784_);
lean_dec(v_stop_2784_);
v_res_2788_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0(v_00_u03b1_2779_, v_filterExport_2780_, v_env_2781_, v_as_2782_, v_i_boxed_2786_, v_stop_boxed_2787_, v_b_2785_);
lean_dec_ref(v_as_2782_);
return v_res_2788_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg(lean_object* v_init_2789_, lean_object* v_t_2790_){
_start:
{
lean_object* v___x_2791_; 
v___x_2791_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2789_, v_t_2790_);
return v___x_2791_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg___boxed(lean_object* v_init_2792_, lean_object* v_t_2793_){
_start:
{
lean_object* v_res_2794_; 
v_res_2794_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg(v_init_2792_, v_t_2793_);
lean_dec(v_t_2793_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1(lean_object* v_00_u03b1_2795_, lean_object* v_init_2796_, lean_object* v_t_2797_){
_start:
{
lean_object* v___x_2798_; 
v___x_2798_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2796_, v_t_2797_);
return v___x_2798_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___boxed(lean_object* v_00_u03b1_2799_, lean_object* v_init_2800_, lean_object* v_t_2801_){
_start:
{
lean_object* v_res_2802_; 
v_res_2802_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1(v_00_u03b1_2799_, v_init_2800_, v_t_2801_);
lean_dec(v_t_2801_);
return v_res_2802_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2(lean_object* v_00_u03b1_2803_, lean_object* v_n_2804_, lean_object* v_as_2805_, lean_object* v_lo_2806_, lean_object* v_hi_2807_, lean_object* v_w_2808_, lean_object* v_hlo_2809_, lean_object* v_hhi_2810_){
_start:
{
lean_object* v___x_2811_; 
v___x_2811_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_n_2804_, v_as_2805_, v_lo_2806_, v_hi_2807_);
return v___x_2811_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___boxed(lean_object* v_00_u03b1_2812_, lean_object* v_n_2813_, lean_object* v_as_2814_, lean_object* v_lo_2815_, lean_object* v_hi_2816_, lean_object* v_w_2817_, lean_object* v_hlo_2818_, lean_object* v_hhi_2819_){
_start:
{
lean_object* v_res_2820_; 
v_res_2820_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2(v_00_u03b1_2812_, v_n_2813_, v_as_2814_, v_lo_2815_, v_hi_2816_, v_w_2817_, v_hlo_2818_, v_hhi_2819_);
lean_dec(v_hi_2816_);
lean_dec(v_n_2813_);
return v_res_2820_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(lean_object* v_00_u03b1_2821_, lean_object* v_snd_2822_, lean_object* v_as_2823_, lean_object* v_start_2824_, lean_object* v_stop_2825_){
_start:
{
lean_object* v___x_2826_; 
v___x_2826_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2822_, v_as_2823_, v_start_2824_, v_stop_2825_);
return v___x_2826_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___boxed(lean_object* v_00_u03b1_2827_, lean_object* v_snd_2828_, lean_object* v_as_2829_, lean_object* v_start_2830_, lean_object* v_stop_2831_){
_start:
{
lean_object* v_res_2832_; 
v_res_2832_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(v_00_u03b1_2827_, v_snd_2828_, v_as_2829_, v_start_2830_, v_stop_2831_);
lean_dec(v_stop_2831_);
lean_dec(v_start_2830_);
lean_dec_ref(v_as_2829_);
lean_dec(v_snd_2828_);
return v_res_2832_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(lean_object* v_00_u03b1_2833_, lean_object* v_init_2834_, lean_object* v_x_2835_){
_start:
{
lean_object* v___x_2836_; 
v___x_2836_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2834_, v_x_2835_);
return v___x_2836_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2837_, lean_object* v_init_2838_, lean_object* v_x_2839_){
_start:
{
lean_object* v_res_2840_; 
v_res_2840_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(v_00_u03b1_2837_, v_init_2838_, v_x_2839_);
lean_dec(v_x_2839_);
return v_res_2840_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3(lean_object* v_00_u03b1_2841_, lean_object* v_n_2842_, lean_object* v_lo_2843_, lean_object* v_hi_2844_, lean_object* v_hhi_2845_, lean_object* v_pivot_2846_, lean_object* v_as_2847_, lean_object* v_i_2848_, lean_object* v_k_2849_, lean_object* v_ilo_2850_, lean_object* v_ik_2851_, lean_object* v_w_2852_){
_start:
{
lean_object* v___x_2853_; 
v___x_2853_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(v_hi_2844_, v_pivot_2846_, v_as_2847_, v_i_2848_, v_k_2849_);
return v___x_2853_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___boxed(lean_object* v_00_u03b1_2854_, lean_object* v_n_2855_, lean_object* v_lo_2856_, lean_object* v_hi_2857_, lean_object* v_hhi_2858_, lean_object* v_pivot_2859_, lean_object* v_as_2860_, lean_object* v_i_2861_, lean_object* v_k_2862_, lean_object* v_ilo_2863_, lean_object* v_ik_2864_, lean_object* v_w_2865_){
_start:
{
lean_object* v_res_2866_; 
v_res_2866_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3(v_00_u03b1_2854_, v_n_2855_, v_lo_2856_, v_hi_2857_, v_hhi_2858_, v_pivot_2859_, v_as_2860_, v_i_2861_, v_k_2862_, v_ilo_2863_, v_ik_2864_, v_w_2865_);
lean_dec_ref(v_pivot_2859_);
lean_dec(v_hi_2857_);
lean_dec(v_lo_2856_);
lean_dec(v_n_2855_);
return v_res_2866_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5(lean_object* v_00_u03b1_2867_, lean_object* v_snd_2868_, lean_object* v_as_2869_, size_t v_i_2870_, size_t v_stop_2871_, lean_object* v_b_2872_){
_start:
{
lean_object* v___x_2873_; 
v___x_2873_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2868_, v_as_2869_, v_i_2870_, v_stop_2871_, v_b_2872_);
return v___x_2873_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___boxed(lean_object* v_00_u03b1_2874_, lean_object* v_snd_2875_, lean_object* v_as_2876_, lean_object* v_i_2877_, lean_object* v_stop_2878_, lean_object* v_b_2879_){
_start:
{
size_t v_i_boxed_2880_; size_t v_stop_boxed_2881_; lean_object* v_res_2882_; 
v_i_boxed_2880_ = lean_unbox_usize(v_i_2877_);
lean_dec(v_i_2877_);
v_stop_boxed_2881_ = lean_unbox_usize(v_stop_2878_);
lean_dec(v_stop_2878_);
v_res_2882_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5(v_00_u03b1_2874_, v_snd_2875_, v_as_2876_, v_i_boxed_2880_, v_stop_boxed_2881_, v_b_2879_);
lean_dec_ref(v_as_2876_);
lean_dec(v_snd_2875_);
return v_res_2882_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(lean_object* v_env_2883_, lean_object* v___y_2884_){
_start:
{
lean_object* v___x_2886_; lean_object* v_nextMacroScope_2887_; lean_object* v_ngen_2888_; lean_object* v_auxDeclNGen_2889_; lean_object* v_traceState_2890_; lean_object* v_recordedDeps_2891_; lean_object* v_messages_2892_; lean_object* v_infoState_2893_; lean_object* v_snapshotTasks_2894_; lean_object* v___x_2896_; uint8_t v_isShared_2897_; uint8_t v_isSharedCheck_2905_; 
v___x_2886_ = lean_st_ref_take(v___y_2884_);
v_nextMacroScope_2887_ = lean_ctor_get(v___x_2886_, 1);
v_ngen_2888_ = lean_ctor_get(v___x_2886_, 2);
v_auxDeclNGen_2889_ = lean_ctor_get(v___x_2886_, 3);
v_traceState_2890_ = lean_ctor_get(v___x_2886_, 4);
v_recordedDeps_2891_ = lean_ctor_get(v___x_2886_, 6);
v_messages_2892_ = lean_ctor_get(v___x_2886_, 7);
v_infoState_2893_ = lean_ctor_get(v___x_2886_, 8);
v_snapshotTasks_2894_ = lean_ctor_get(v___x_2886_, 9);
v_isSharedCheck_2905_ = !lean_is_exclusive(v___x_2886_);
if (v_isSharedCheck_2905_ == 0)
{
lean_object* v_unused_2906_; lean_object* v_unused_2907_; 
v_unused_2906_ = lean_ctor_get(v___x_2886_, 5);
lean_dec(v_unused_2906_);
v_unused_2907_ = lean_ctor_get(v___x_2886_, 0);
lean_dec(v_unused_2907_);
v___x_2896_ = v___x_2886_;
v_isShared_2897_ = v_isSharedCheck_2905_;
goto v_resetjp_2895_;
}
else
{
lean_inc(v_snapshotTasks_2894_);
lean_inc(v_infoState_2893_);
lean_inc(v_messages_2892_);
lean_inc(v_recordedDeps_2891_);
lean_inc(v_traceState_2890_);
lean_inc(v_auxDeclNGen_2889_);
lean_inc(v_ngen_2888_);
lean_inc(v_nextMacroScope_2887_);
lean_dec(v___x_2886_);
v___x_2896_ = lean_box(0);
v_isShared_2897_ = v_isSharedCheck_2905_;
goto v_resetjp_2895_;
}
v_resetjp_2895_:
{
lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2901_; 
v___x_2898_ = lean_box(0);
v___x_2899_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
if (v_isShared_2897_ == 0)
{
lean_ctor_set(v___x_2896_, 5, v___x_2899_);
lean_ctor_set(v___x_2896_, 0, v_env_2883_);
v___x_2901_ = v___x_2896_;
goto v_reusejp_2900_;
}
else
{
lean_object* v_reuseFailAlloc_2904_; 
v_reuseFailAlloc_2904_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2904_, 0, v_env_2883_);
lean_ctor_set(v_reuseFailAlloc_2904_, 1, v_nextMacroScope_2887_);
lean_ctor_set(v_reuseFailAlloc_2904_, 2, v_ngen_2888_);
lean_ctor_set(v_reuseFailAlloc_2904_, 3, v_auxDeclNGen_2889_);
lean_ctor_set(v_reuseFailAlloc_2904_, 4, v_traceState_2890_);
lean_ctor_set(v_reuseFailAlloc_2904_, 5, v___x_2899_);
lean_ctor_set(v_reuseFailAlloc_2904_, 6, v_recordedDeps_2891_);
lean_ctor_set(v_reuseFailAlloc_2904_, 7, v_messages_2892_);
lean_ctor_set(v_reuseFailAlloc_2904_, 8, v_infoState_2893_);
lean_ctor_set(v_reuseFailAlloc_2904_, 9, v_snapshotTasks_2894_);
v___x_2901_ = v_reuseFailAlloc_2904_;
goto v_reusejp_2900_;
}
v_reusejp_2900_:
{
lean_object* v___x_2902_; lean_object* v___x_2903_; 
v___x_2902_ = lean_st_ref_put(v___y_2884_, v___x_2901_);
v___x_2903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2903_, 0, v___x_2898_);
return v___x_2903_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg___boxed(lean_object* v_env_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_){
_start:
{
lean_object* v_res_2911_; 
v_res_2911_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v_env_2908_, v___y_2909_);
lean_dec(v___y_2909_);
return v_res_2911_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(lean_object* v_env_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_){
_start:
{
lean_object* v___x_2916_; 
v___x_2916_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v_env_2912_, v___y_2914_);
return v___x_2916_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___boxed(lean_object* v_env_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_){
_start:
{
lean_object* v_res_2921_; 
v_res_2921_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(v_env_2917_, v___y_2918_, v___y_2919_);
lean_dec(v___y_2919_);
lean_dec_ref(v___y_2918_);
return v_res_2921_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__1(lean_object* v_addEntryFn_2922_, lean_object* v___x_2923_, lean_object* v_s_2924_){
_start:
{
lean_object* v_importedEntries_2925_; lean_object* v_state_2926_; lean_object* v___x_2928_; uint8_t v_isShared_2929_; uint8_t v_isSharedCheck_2934_; 
v_importedEntries_2925_ = lean_ctor_get(v_s_2924_, 0);
v_state_2926_ = lean_ctor_get(v_s_2924_, 1);
v_isSharedCheck_2934_ = !lean_is_exclusive(v_s_2924_);
if (v_isSharedCheck_2934_ == 0)
{
v___x_2928_ = v_s_2924_;
v_isShared_2929_ = v_isSharedCheck_2934_;
goto v_resetjp_2927_;
}
else
{
lean_inc(v_state_2926_);
lean_inc(v_importedEntries_2925_);
lean_dec(v_s_2924_);
v___x_2928_ = lean_box(0);
v_isShared_2929_ = v_isSharedCheck_2934_;
goto v_resetjp_2927_;
}
v_resetjp_2927_:
{
lean_object* v_state_2930_; lean_object* v___x_2932_; 
v_state_2930_ = lean_apply_2(v_addEntryFn_2922_, v_state_2926_, v___x_2923_);
if (v_isShared_2929_ == 0)
{
lean_ctor_set(v___x_2928_, 1, v_state_2930_);
v___x_2932_ = v___x_2928_;
goto v_reusejp_2931_;
}
else
{
lean_object* v_reuseFailAlloc_2933_; 
v_reuseFailAlloc_2933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2933_, 0, v_importedEntries_2925_);
lean_ctor_set(v_reuseFailAlloc_2933_, 1, v_state_2930_);
v___x_2932_ = v_reuseFailAlloc_2933_;
goto v_reusejp_2931_;
}
v_reusejp_2931_:
{
return v___x_2932_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0(lean_object* v_afterSet_2935_, lean_object* v_getParam_2936_, lean_object* v_ext_2937_, lean_object* v_toAttributeImplCore_2938_, lean_object* v_decl_2939_, lean_object* v_stx_2940_, uint8_t v_kind_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_){
_start:
{
lean_object* v___y_2946_; lean_object* v___y_2947_; lean_object* v_nextMacroScope_2948_; lean_object* v_ngen_2949_; lean_object* v_auxDeclNGen_2950_; lean_object* v_traceState_2951_; lean_object* v_recordedDeps_2952_; lean_object* v_messages_2953_; lean_object* v_infoState_2954_; lean_object* v_snapshotTasks_2955_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2968_; lean_object* v___y_2969_; lean_object* v___y_2970_; uint8_t v___x_3007_; uint8_t v___x_3008_; 
v___x_3007_ = 0;
v___x_3008_ = l_Lean_instBEqAttributeKind_beq(v_kind_2941_, v___x_3007_);
if (v___x_3008_ == 0)
{
lean_object* v_name_3009_; lean_object* v___x_3010_; 
lean_dec(v_stx_2940_);
lean_dec(v_decl_2939_);
lean_dec_ref(v_ext_2937_);
lean_dec_ref(v_getParam_2936_);
lean_dec_ref(v_afterSet_2935_);
v_name_3009_ = lean_ctor_get(v_toAttributeImplCore_2938_, 1);
lean_inc(v_name_3009_);
lean_dec_ref(v_toAttributeImplCore_2938_);
v___x_3010_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_3009_, v_kind_2941_, v___y_2942_, v___y_2943_);
return v___x_3010_;
}
else
{
goto v___jp_3001_;
}
v___jp_2945_:
{
lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; 
v___x_2959_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_2960_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2960_, 0, v___y_2958_);
lean_ctor_set(v___x_2960_, 1, v_nextMacroScope_2948_);
lean_ctor_set(v___x_2960_, 2, v_ngen_2949_);
lean_ctor_set(v___x_2960_, 3, v_auxDeclNGen_2950_);
lean_ctor_set(v___x_2960_, 4, v_traceState_2951_);
lean_ctor_set(v___x_2960_, 5, v___x_2959_);
lean_ctor_set(v___x_2960_, 6, v_recordedDeps_2952_);
lean_ctor_set(v___x_2960_, 7, v_messages_2953_);
lean_ctor_set(v___x_2960_, 8, v_infoState_2954_);
lean_ctor_set(v___x_2960_, 9, v_snapshotTasks_2955_);
v___x_2961_ = lean_st_ref_put(v___y_2957_, v___x_2960_);
lean_inc(v___y_2957_);
lean_inc_ref(v___y_2946_);
v___x_2962_ = lean_apply_5(v_afterSet_2935_, v_decl_2939_, v___y_2956_, v___y_2946_, v___y_2957_, lean_box(0));
if (lean_ptr_tag(v___x_2962_) == 0)
{
lean_dec_ref(v___y_2947_);
return v___x_2962_;
}
else
{
lean_object* v_a_2963_; uint8_t v___x_2964_; 
v_a_2963_ = lean_ctor_get(v___x_2962_, 0);
lean_inc(v_a_2963_);
v___x_2964_ = l_Lean_Exception_isInterrupt(v_a_2963_);
if (v___x_2964_ == 0)
{
uint8_t v___x_2965_; 
v___x_2965_ = l_Lean_Exception_isRuntime(v_a_2963_);
if (v___x_2965_ == 0)
{
lean_object* v___x_2966_; 
lean_dec_ref_known(v___x_2962_, 1);
v___x_2966_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v___y_2947_, v___y_2957_);
return v___x_2966_;
}
else
{
lean_dec_ref(v___y_2947_);
return v___x_2962_;
}
}
else
{
lean_dec(v_a_2963_);
lean_dec_ref(v___y_2947_);
return v___x_2962_;
}
}
}
v___jp_2967_:
{
lean_object* v___x_2971_; 
lean_inc(v___y_2970_);
lean_inc_ref(v___y_2969_);
lean_inc(v_decl_2939_);
v___x_2971_ = lean_apply_5(v_getParam_2936_, v_decl_2939_, v_stx_2940_, v___y_2969_, v___y_2970_, lean_box(0));
if (lean_ptr_tag(v___x_2971_) == 0)
{
lean_object* v_a_2972_; lean_object* v___x_2973_; lean_object* v_toEnvExtension_2974_; lean_object* v_env_2975_; lean_object* v_nextMacroScope_2976_; lean_object* v_ngen_2977_; lean_object* v_auxDeclNGen_2978_; lean_object* v_traceState_2979_; lean_object* v_recordedDeps_2980_; lean_object* v_messages_2981_; lean_object* v_infoState_2982_; lean_object* v_snapshotTasks_2983_; lean_object* v_addEntryFn_2984_; lean_object* v_asyncMode_2985_; uint8_t v_logWrites_2986_; lean_object* v___x_2987_; lean_object* v___f_2988_; uint8_t v___x_2989_; 
v_a_2972_ = lean_ctor_get(v___x_2971_, 0);
lean_inc_n(v_a_2972_, 2);
lean_dec_ref_known(v___x_2971_, 1);
v___x_2973_ = lean_st_ref_take(v___y_2970_);
v_toEnvExtension_2974_ = lean_ctor_get(v_ext_2937_, 0);
lean_inc_ref(v_toEnvExtension_2974_);
v_env_2975_ = lean_ctor_get(v___x_2973_, 0);
lean_inc_ref(v_env_2975_);
v_nextMacroScope_2976_ = lean_ctor_get(v___x_2973_, 1);
lean_inc(v_nextMacroScope_2976_);
v_ngen_2977_ = lean_ctor_get(v___x_2973_, 2);
lean_inc_ref(v_ngen_2977_);
v_auxDeclNGen_2978_ = lean_ctor_get(v___x_2973_, 3);
lean_inc_ref(v_auxDeclNGen_2978_);
v_traceState_2979_ = lean_ctor_get(v___x_2973_, 4);
lean_inc_ref(v_traceState_2979_);
v_recordedDeps_2980_ = lean_ctor_get(v___x_2973_, 6);
lean_inc_ref(v_recordedDeps_2980_);
v_messages_2981_ = lean_ctor_get(v___x_2973_, 7);
lean_inc_ref(v_messages_2981_);
v_infoState_2982_ = lean_ctor_get(v___x_2973_, 8);
lean_inc_ref(v_infoState_2982_);
v_snapshotTasks_2983_ = lean_ctor_get(v___x_2973_, 9);
lean_inc_ref(v_snapshotTasks_2983_);
lean_dec(v___x_2973_);
v_addEntryFn_2984_ = lean_ctor_get(v_ext_2937_, 3);
lean_inc(v_addEntryFn_2984_);
lean_dec_ref(v_ext_2937_);
v_asyncMode_2985_ = lean_ctor_get(v_toEnvExtension_2974_, 2);
lean_inc(v_asyncMode_2985_);
v_logWrites_2986_ = lean_ctor_get_uint8(v_toEnvExtension_2974_, sizeof(void*)*6);
lean_inc(v_decl_2939_);
v___x_2987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2987_, 0, v_decl_2939_);
lean_ctor_set(v___x_2987_, 1, v_a_2972_);
v___f_2988_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2988_, 0, v_addEntryFn_2984_);
lean_closure_set(v___f_2988_, 1, v___x_2987_);
v___x_2989_ = 1;
if (v_logWrites_2986_ == 0)
{
lean_object* v___x_2990_; 
lean_inc(v_decl_2939_);
v___x_2990_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2974_, v_env_2975_, v___f_2988_, v_asyncMode_2985_, v_decl_2939_, v___x_2989_);
lean_dec(v_asyncMode_2985_);
v___y_2946_ = v___y_2969_;
v___y_2947_ = v___y_2968_;
v_nextMacroScope_2948_ = v_nextMacroScope_2976_;
v_ngen_2949_ = v_ngen_2977_;
v_auxDeclNGen_2950_ = v_auxDeclNGen_2978_;
v_traceState_2951_ = v_traceState_2979_;
v_recordedDeps_2952_ = v_recordedDeps_2980_;
v_messages_2953_ = v_messages_2981_;
v_infoState_2954_ = v_infoState_2982_;
v_snapshotTasks_2955_ = v_snapshotTasks_2983_;
v___y_2956_ = v_a_2972_;
v___y_2957_ = v___y_2970_;
v___y_2958_ = v___x_2990_;
goto v___jp_2945_;
}
else
{
lean_object* v___x_2991_; lean_object* v___x_2992_; 
lean_inc_n(v_decl_2939_, 2);
v___x_2991_ = l_Lean_Environment_logDeclChange(v_env_2975_, v_decl_2939_);
v___x_2992_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2974_, v___x_2991_, v___f_2988_, v_asyncMode_2985_, v_decl_2939_, v___x_2989_);
lean_dec(v_asyncMode_2985_);
v___y_2946_ = v___y_2969_;
v___y_2947_ = v___y_2968_;
v_nextMacroScope_2948_ = v_nextMacroScope_2976_;
v_ngen_2949_ = v_ngen_2977_;
v_auxDeclNGen_2950_ = v_auxDeclNGen_2978_;
v_traceState_2951_ = v_traceState_2979_;
v_recordedDeps_2952_ = v_recordedDeps_2980_;
v_messages_2953_ = v_messages_2981_;
v_infoState_2954_ = v_infoState_2982_;
v_snapshotTasks_2955_ = v_snapshotTasks_2983_;
v___y_2956_ = v_a_2972_;
v___y_2957_ = v___y_2970_;
v___y_2958_ = v___x_2992_;
goto v___jp_2945_;
}
}
else
{
lean_object* v_a_2993_; lean_object* v___x_2995_; uint8_t v_isShared_2996_; uint8_t v_isSharedCheck_3000_; 
lean_dec_ref(v___y_2968_);
lean_dec(v_decl_2939_);
lean_dec_ref(v_ext_2937_);
lean_dec_ref(v_afterSet_2935_);
v_a_2993_ = lean_ctor_get(v___x_2971_, 0);
v_isSharedCheck_3000_ = !lean_is_exclusive(v___x_2971_);
if (v_isSharedCheck_3000_ == 0)
{
v___x_2995_ = v___x_2971_;
v_isShared_2996_ = v_isSharedCheck_3000_;
goto v_resetjp_2994_;
}
else
{
lean_inc(v_a_2993_);
lean_dec(v___x_2971_);
v___x_2995_ = lean_box(0);
v_isShared_2996_ = v_isSharedCheck_3000_;
goto v_resetjp_2994_;
}
v_resetjp_2994_:
{
lean_object* v___x_2998_; 
if (v_isShared_2996_ == 0)
{
v___x_2998_ = v___x_2995_;
goto v_reusejp_2997_;
}
else
{
lean_object* v_reuseFailAlloc_2999_; 
v_reuseFailAlloc_2999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2999_, 0, v_a_2993_);
v___x_2998_ = v_reuseFailAlloc_2999_;
goto v_reusejp_2997_;
}
v_reusejp_2997_:
{
return v___x_2998_;
}
}
}
}
v___jp_3001_:
{
lean_object* v___x_3002_; lean_object* v_env_3003_; lean_object* v___x_3004_; 
v___x_3002_ = lean_st_ref_get(v___y_2943_);
v_env_3003_ = lean_ctor_get(v___x_3002_, 0);
lean_inc_ref(v_env_3003_);
lean_dec(v___x_3002_);
v___x_3004_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3003_, v_decl_2939_);
if (!lean_is_scalar(v___x_3004_))
{
lean_object* v_name_3005_; lean_object* v___x_3006_; 
lean_dec_ref_known(v___x_3004_, 1);
lean_dec_ref(v_env_3003_);
lean_dec(v_stx_2940_);
lean_dec_ref(v_ext_2937_);
lean_dec_ref(v_getParam_2936_);
lean_dec_ref(v_afterSet_2935_);
v_name_3005_ = lean_ctor_get(v_toAttributeImplCore_2938_, 1);
lean_inc(v_name_3005_);
lean_dec_ref(v_toAttributeImplCore_2938_);
v___x_3006_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_name_3005_, v_decl_2939_, v___y_2942_, v___y_2943_);
return v___x_3006_;
}
else
{
lean_dec_ref(v_toAttributeImplCore_2938_);
v___y_2968_ = v_env_3003_;
v___y_2969_ = v___y_2942_;
v___y_2970_ = v___y_2943_;
goto v___jp_2967_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed(lean_object* v_afterSet_3011_, lean_object* v_getParam_3012_, lean_object* v_ext_3013_, lean_object* v_toAttributeImplCore_3014_, lean_object* v_decl_3015_, lean_object* v_stx_3016_, lean_object* v_kind_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_){
_start:
{
uint8_t v_kind_boxed_3021_; lean_object* v_res_3022_; 
v_kind_boxed_3021_ = lean_unbox(v_kind_3017_);
v_res_3022_ = l_Lean_registerParametricAttributeForExt___redArg___lam__0(v_afterSet_3011_, v_getParam_3012_, v_ext_3013_, v_toAttributeImplCore_3014_, v_decl_3015_, v_stx_3016_, v_kind_boxed_3021_, v___y_3018_, v___y_3019_);
lean_dec(v___y_3019_);
lean_dec_ref(v___y_3018_);
return v_res_3022_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2(lean_object* v_toAttributeImplCore_3023_, lean_object* v_decl_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_){
_start:
{
lean_object* v_name_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; 
v_name_3028_ = lean_ctor_get(v_toAttributeImplCore_3023_, 1);
lean_inc(v_name_3028_);
lean_dec_ref(v_toAttributeImplCore_3023_);
v___x_3029_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_3030_ = l_Lean_MessageData_ofName(v_name_3028_);
v___x_3031_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3031_, 0, v___x_3029_);
lean_ctor_set(v___x_3031_, 1, v___x_3030_);
v___x_3032_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_3033_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3033_, 0, v___x_3031_);
lean_ctor_set(v___x_3033_, 1, v___x_3032_);
v___x_3034_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_3033_, v___y_3025_, v___y_3026_);
return v___x_3034_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed(lean_object* v_toAttributeImplCore_3035_, lean_object* v_decl_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_){
_start:
{
lean_object* v_res_3040_; 
v_res_3040_ = l_Lean_registerParametricAttributeForExt___redArg___lam__2(v_toAttributeImplCore_3035_, v_decl_3036_, v___y_3037_, v___y_3038_);
lean_dec(v___y_3038_);
lean_dec_ref(v___y_3037_);
lean_dec(v_decl_3036_);
return v_res_3040_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg(lean_object* v_impl_3041_, lean_object* v_ext_3042_){
_start:
{
lean_object* v_toAttributeImplCore_3044_; lean_object* v_getParam_3045_; lean_object* v_afterSet_3046_; uint8_t v_preserveOrder_3047_; lean_object* v___f_3048_; lean_object* v___f_3049_; lean_object* v___f_3050_; lean_object* v_attrImpl_3051_; lean_object* v___x_3052_; 
v_toAttributeImplCore_3044_ = lean_ctor_get(v_impl_3041_, 0);
lean_inc_ref_n(v_toAttributeImplCore_3044_, 3);
v_getParam_3045_ = lean_ctor_get(v_impl_3041_, 1);
lean_inc_ref(v_getParam_3045_);
v_afterSet_3046_ = lean_ctor_get(v_impl_3041_, 2);
lean_inc_ref(v_afterSet_3046_);
v_preserveOrder_3047_ = lean_ctor_get_uint8(v_impl_3041_, sizeof(void*)*4);
lean_dec_ref(v_impl_3041_);
v___f_3048_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
lean_inc_ref(v_ext_3042_);
v___f_3049_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_3049_, 0, v_afterSet_3046_);
lean_closure_set(v___f_3049_, 1, v_getParam_3045_);
lean_closure_set(v___f_3049_, 2, v_ext_3042_);
lean_closure_set(v___f_3049_, 3, v_toAttributeImplCore_3044_);
v___f_3050_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed), 5, 1);
lean_closure_set(v___f_3050_, 0, v_toAttributeImplCore_3044_);
v_attrImpl_3051_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_attrImpl_3051_, 0, v_toAttributeImplCore_3044_);
lean_ctor_set(v_attrImpl_3051_, 1, v___f_3049_);
lean_ctor_set(v_attrImpl_3051_, 2, v___f_3050_);
lean_ctor_set(v_attrImpl_3051_, 3, v___f_3048_);
lean_inc_ref(v_attrImpl_3051_);
v___x_3052_ = l_Lean_registerBuiltinAttribute(v_attrImpl_3051_);
if (lean_ptr_tag(v___x_3052_) == 0)
{
lean_object* v___x_3054_; uint8_t v_isShared_3055_; uint8_t v_isSharedCheck_3060_; 
v_isSharedCheck_3060_ = !lean_is_exclusive(v___x_3052_);
if (v_isSharedCheck_3060_ == 0)
{
lean_object* v_unused_3061_; 
v_unused_3061_ = lean_ctor_get(v___x_3052_, 0);
lean_dec(v_unused_3061_);
v___x_3054_ = v___x_3052_;
v_isShared_3055_ = v_isSharedCheck_3060_;
goto v_resetjp_3053_;
}
else
{
lean_dec(v___x_3052_);
v___x_3054_ = lean_box(0);
v_isShared_3055_ = v_isSharedCheck_3060_;
goto v_resetjp_3053_;
}
v_resetjp_3053_:
{
lean_object* v___x_3056_; lean_object* v___x_3058_; 
v___x_3056_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3056_, 0, v_attrImpl_3051_);
lean_ctor_set(v___x_3056_, 1, v_ext_3042_);
lean_ctor_set_uint8(v___x_3056_, sizeof(void*)*2, v_preserveOrder_3047_);
if (v_isShared_3055_ == 0)
{
lean_ctor_set(v___x_3054_, 0, v___x_3056_);
v___x_3058_ = v___x_3054_;
goto v_reusejp_3057_;
}
else
{
lean_object* v_reuseFailAlloc_3059_; 
v_reuseFailAlloc_3059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3059_, 0, v___x_3056_);
v___x_3058_ = v_reuseFailAlloc_3059_;
goto v_reusejp_3057_;
}
v_reusejp_3057_:
{
return v___x_3058_;
}
}
}
else
{
lean_object* v_a_3062_; lean_object* v___x_3064_; uint8_t v_isShared_3065_; uint8_t v_isSharedCheck_3069_; 
lean_dec_ref_known(v_attrImpl_3051_, 4);
lean_dec_ref(v_ext_3042_);
v_a_3062_ = lean_ctor_get(v___x_3052_, 0);
v_isSharedCheck_3069_ = !lean_is_exclusive(v___x_3052_);
if (v_isSharedCheck_3069_ == 0)
{
v___x_3064_ = v___x_3052_;
v_isShared_3065_ = v_isSharedCheck_3069_;
goto v_resetjp_3063_;
}
else
{
lean_inc(v_a_3062_);
lean_dec(v___x_3052_);
v___x_3064_ = lean_box(0);
v_isShared_3065_ = v_isSharedCheck_3069_;
goto v_resetjp_3063_;
}
v_resetjp_3063_:
{
lean_object* v___x_3067_; 
if (v_isShared_3065_ == 0)
{
v___x_3067_ = v___x_3064_;
goto v_reusejp_3066_;
}
else
{
lean_object* v_reuseFailAlloc_3068_; 
v_reuseFailAlloc_3068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3068_, 0, v_a_3062_);
v___x_3067_ = v_reuseFailAlloc_3068_;
goto v_reusejp_3066_;
}
v_reusejp_3066_:
{
return v___x_3067_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___boxed(lean_object* v_impl_3070_, lean_object* v_ext_3071_, lean_object* v_a_3072_){
_start:
{
lean_object* v_res_3073_; 
v_res_3073_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3070_, v_ext_3071_);
return v_res_3073_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt(lean_object* v_00_u03b1_3074_, lean_object* v_impl_3075_, lean_object* v_ext_3076_){
_start:
{
lean_object* v___x_3078_; 
v___x_3078_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3075_, v_ext_3076_);
return v___x_3078_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___boxed(lean_object* v_00_u03b1_3079_, lean_object* v_impl_3080_, lean_object* v_ext_3081_, lean_object* v_a_3082_){
_start:
{
lean_object* v_res_3083_; 
v_res_3083_ = l_Lean_registerParametricAttributeForExt(v_00_u03b1_3079_, v_impl_3080_, v_ext_3081_);
return v_res_3083_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg(lean_object* v_impl_3084_){
_start:
{
lean_object* v_toAttributeImplCore_3086_; uint8_t v_preserveOrder_3087_; lean_object* v_filterExport_3088_; lean_object* v_ref_3089_; uint8_t v___x_3090_; lean_object* v___x_3091_; 
v_toAttributeImplCore_3086_ = lean_ctor_get(v_impl_3084_, 0);
v_preserveOrder_3087_ = lean_ctor_get_uint8(v_impl_3084_, sizeof(void*)*4);
v_filterExport_3088_ = lean_ctor_get(v_impl_3084_, 3);
v_ref_3089_ = lean_ctor_get(v_toAttributeImplCore_3086_, 0);
v___x_3090_ = 0;
lean_inc_ref(v_filterExport_3088_);
lean_inc(v_ref_3089_);
v___x_3091_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_3089_, v_preserveOrder_3087_, v_filterExport_3088_, v___x_3090_);
if (lean_ptr_tag(v___x_3091_) == 0)
{
lean_object* v_a_3092_; lean_object* v___x_3093_; 
v_a_3092_ = lean_ctor_get(v___x_3091_, 0);
lean_inc(v_a_3092_);
lean_dec_ref_known(v___x_3091_, 1);
v___x_3093_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3084_, v_a_3092_);
return v___x_3093_;
}
else
{
lean_object* v_a_3094_; lean_object* v___x_3096_; uint8_t v_isShared_3097_; uint8_t v_isSharedCheck_3101_; 
lean_dec_ref(v_impl_3084_);
v_a_3094_ = lean_ctor_get(v___x_3091_, 0);
v_isSharedCheck_3101_ = !lean_is_exclusive(v___x_3091_);
if (v_isSharedCheck_3101_ == 0)
{
v___x_3096_ = v___x_3091_;
v_isShared_3097_ = v_isSharedCheck_3101_;
goto v_resetjp_3095_;
}
else
{
lean_inc(v_a_3094_);
lean_dec(v___x_3091_);
v___x_3096_ = lean_box(0);
v_isShared_3097_ = v_isSharedCheck_3101_;
goto v_resetjp_3095_;
}
v_resetjp_3095_:
{
lean_object* v___x_3099_; 
if (v_isShared_3097_ == 0)
{
v___x_3099_ = v___x_3096_;
goto v_reusejp_3098_;
}
else
{
lean_object* v_reuseFailAlloc_3100_; 
v_reuseFailAlloc_3100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3100_, 0, v_a_3094_);
v___x_3099_ = v_reuseFailAlloc_3100_;
goto v_reusejp_3098_;
}
v_reusejp_3098_:
{
return v___x_3099_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg___boxed(lean_object* v_impl_3102_, lean_object* v_a_3103_){
_start:
{
lean_object* v_res_3104_; 
v_res_3104_ = l_Lean_registerParametricAttribute___redArg(v_impl_3102_);
return v_res_3104_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute(lean_object* v_00_u03b1_3105_, lean_object* v_impl_3106_){
_start:
{
lean_object* v___x_3108_; 
v___x_3108_ = l_Lean_registerParametricAttribute___redArg(v_impl_3106_);
return v___x_3108_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___boxed(lean_object* v_00_u03b1_3109_, lean_object* v_impl_3110_, lean_object* v_a_3111_){
_start:
{
lean_object* v_res_3112_; 
v_res_3112_ = l_Lean_registerParametricAttribute(v_00_u03b1_3109_, v_impl_3110_);
return v_res_3112_;
}
}
static lean_object* _init_l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1(void){
_start:
{
lean_object* v___x_3116_; lean_object* v___x_3117_; 
v___x_3116_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0));
v___x_3117_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3116_);
return v___x_3117_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(lean_object* v_inst_3120_, lean_object* v_ext_3121_, uint8_t v_preserveOrder_3122_, lean_object* v_env_3123_, lean_object* v_decl_3124_, lean_object* v_modIdx_x3f_3125_){
_start:
{
lean_object* v___y_3127_; lean_object* v___x_3138_; 
v___x_3138_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0));
if (!lean_is_scalar(v_modIdx_x3f_3125_))
{
if (v_preserveOrder_3122_ == 0)
{
lean_object* v_val_3148_; uint8_t v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; uint8_t v___x_3153_; 
v_val_3148_ = lean_ctor_get(v_modIdx_x3f_3125_, 0);
v___x_3149_ = 0;
v___x_3150_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3138_, v_ext_3121_, v_env_3123_, v_val_3148_, v___x_3149_);
v___x_3151_ = lean_unsigned_to_nat(0u);
v___x_3152_ = lean_array_get_size(v___x_3150_);
v___x_3153_ = lean_nat_dec_lt(v___x_3151_, v___x_3152_);
if (v___x_3153_ == 0)
{
lean_object* v___x_3154_; 
lean_dec_ref(v___x_3150_);
lean_dec(v_decl_3124_);
lean_dec(v_inst_3120_);
v___x_3154_ = lean_box(0);
return v___x_3154_;
}
else
{
lean_object* v___x_3155_; lean_object* v___x_3156_; uint8_t v___x_3157_; 
v___x_3155_ = lean_unsigned_to_nat(1u);
v___x_3156_ = lean_nat_sub(v___x_3152_, v___x_3155_);
v___x_3157_ = lean_nat_dec_le(v___x_3151_, v___x_3156_);
if (v___x_3157_ == 0)
{
lean_object* v___x_3158_; 
lean_dec(v___x_3156_);
lean_dec_ref(v___x_3150_);
lean_dec(v_decl_3124_);
lean_dec(v_inst_3120_);
v___x_3158_ = lean_box(0);
return v___x_3158_;
}
else
{
lean_object* v___f_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; 
v___f_3159_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2));
v___x_3160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3160_, 0, v_decl_3124_);
lean_ctor_set(v___x_3160_, 1, v_inst_3120_);
v___x_3161_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__3));
v___x_3162_ = l_Array_binSearchAux___redArg(v___f_3159_, v___x_3161_, v___x_3150_, v___x_3160_, v___x_3151_, v___x_3156_);
lean_dec_ref(v___x_3150_);
v___y_3127_ = v___x_3162_;
goto v___jp_3126_;
}
}
}
else
{
lean_object* v_val_3163_; uint8_t v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; 
lean_dec(v_inst_3120_);
v_val_3163_ = lean_ctor_get(v_modIdx_x3f_3125_, 0);
v___x_3164_ = 0;
v___x_3165_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3138_, v_ext_3121_, v_env_3123_, v_val_3163_, v___x_3164_);
v___x_3166_ = l_Lean_findByName_x3f___redArg(v___x_3165_, v_decl_3124_);
lean_dec(v_decl_3124_);
lean_dec_ref(v___x_3165_);
v___y_3127_ = v___x_3166_;
goto v___jp_3126_;
}
}
else
{
lean_object* v_toEnvExtension_3139_; lean_object* v_asyncMode_3140_; lean_object* v___x_3141_; uint8_t v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v_state_3145_; lean_object* v_snd_3146_; lean_object* v___x_3147_; 
lean_dec(v_inst_3120_);
v_toEnvExtension_3139_ = lean_ctor_get(v_ext_3121_, 0);
v_asyncMode_3140_ = lean_ctor_get(v_toEnvExtension_3139_, 2);
v___x_3141_ = lean_box(0);
v___x_3142_ = 0;
v___x_3143_ = lean_obj_once(&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1, &l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1_once, _init_l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1);
v___x_3144_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3143_, v_toEnvExtension_3139_, v_env_3123_, v_asyncMode_3140_, v___x_3141_, v___x_3142_);
v_state_3145_ = lean_ctor_get(v___x_3144_, 1);
lean_inc(v_state_3145_);
lean_dec(v___x_3144_);
v_snd_3146_ = lean_ctor_get(v_state_3145_, 1);
lean_inc(v_snd_3146_);
lean_dec(v_state_3145_);
v___x_3147_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_3146_, v_decl_3124_);
lean_dec(v_decl_3124_);
lean_dec(v_snd_3146_);
return v___x_3147_;
}
v___jp_3126_:
{
if (!lean_is_scalar(v___y_3127_))
{
lean_object* v_val_3129_; lean_object* v___x_3131_; uint8_t v_isShared_3132_; uint8_t v_isSharedCheck_3137_; 
v_val_3129_ = lean_ctor_get(v___y_3127_, 0);
v_isSharedCheck_3137_ = !lean_is_exclusive(v___y_3127_);
if (v_isSharedCheck_3137_ == 0)
{
v___x_3131_ = v___y_3127_;
v_isShared_3132_ = v_isSharedCheck_3137_;
goto v_resetjp_3130_;
}
else
{
lean_inc(v_val_3129_);
lean_dec(v___y_3127_);
v___x_3131_ = lean_box(0);
v_isShared_3132_ = v_isSharedCheck_3137_;
goto v_resetjp_3130_;
}
v_resetjp_3130_:
{
lean_object* v_snd_3133_; lean_object* v___x_3135_; 
v_snd_3133_ = lean_ctor_get(v_val_3129_, 1);
lean_inc(v_snd_3133_);
lean_dec(v_val_3129_);
if (v_isShared_3132_ == 0)
{
lean_ctor_set(v___x_3131_, 0, v_snd_3133_);
v___x_3135_ = v___x_3131_;
goto v_reusejp_3134_;
}
else
{
lean_object* v_reuseFailAlloc_3136_; 
v_reuseFailAlloc_3136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3136_, 0, v_snd_3133_);
v___x_3135_ = v_reuseFailAlloc_3136_;
goto v_reusejp_3134_;
}
v_reusejp_3134_:
{
return v___x_3135_;
}
}
}
else
{
lean_object* v___x_3128_; 
v___x_3128_ = lean_box(0);
return v___x_3128_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___boxed(lean_object* v_inst_3167_, lean_object* v_ext_3168_, lean_object* v_preserveOrder_3169_, lean_object* v_env_3170_, lean_object* v_decl_3171_, lean_object* v_modIdx_x3f_3172_){
_start:
{
uint8_t v_preserveOrder_boxed_3173_; lean_object* v_res_3174_; 
v_preserveOrder_boxed_3173_ = lean_unbox(v_preserveOrder_3169_);
v_res_3174_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3167_, v_ext_3168_, v_preserveOrder_boxed_3173_, v_env_3170_, v_decl_3171_, v_modIdx_x3f_3172_);
lean_dec(v_modIdx_x3f_3172_);
lean_dec_ref(v_env_3170_);
lean_dec_ref(v_ext_3168_);
return v_res_3174_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f(lean_object* v_00_u03b1_3175_, lean_object* v_inst_3176_, lean_object* v_ext_3177_, uint8_t v_preserveOrder_3178_, lean_object* v_env_3179_, lean_object* v_decl_3180_, lean_object* v_modIdx_x3f_3181_){
_start:
{
lean_object* v___x_3182_; 
v___x_3182_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3176_, v_ext_3177_, v_preserveOrder_3178_, v_env_3179_, v_decl_3180_, v_modIdx_x3f_3181_);
return v___x_3182_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___boxed(lean_object* v_00_u03b1_3183_, lean_object* v_inst_3184_, lean_object* v_ext_3185_, lean_object* v_preserveOrder_3186_, lean_object* v_env_3187_, lean_object* v_decl_3188_, lean_object* v_modIdx_x3f_3189_){
_start:
{
uint8_t v_preserveOrder_boxed_3190_; lean_object* v_res_3191_; 
v_preserveOrder_boxed_3190_ = lean_unbox(v_preserveOrder_3186_);
v_res_3191_ = l_Lean_ParametricAttribute_getParamFromExt_x3f(v_00_u03b1_3183_, v_inst_3184_, v_ext_3185_, v_preserveOrder_boxed_3190_, v_env_3187_, v_decl_3188_, v_modIdx_x3f_3189_);
lean_dec(v_modIdx_x3f_3189_);
lean_dec_ref(v_env_3187_);
lean_dec_ref(v_ext_3185_);
return v_res_3191_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object* v_inst_3192_, lean_object* v_attr_3193_, lean_object* v_env_3194_, lean_object* v_decl_3195_, lean_object* v_modIdx_x3f_3196_){
_start:
{
lean_object* v_ext_3197_; uint8_t v_preserveOrder_3198_; lean_object* v___x_3199_; 
v_ext_3197_ = lean_ctor_get(v_attr_3193_, 1);
v_preserveOrder_3198_ = lean_ctor_get_uint8(v_attr_3193_, sizeof(void*)*2);
v___x_3199_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3192_, v_ext_3197_, v_preserveOrder_3198_, v_env_3194_, v_decl_3195_, v_modIdx_x3f_3196_);
return v___x_3199_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg___boxed(lean_object* v_inst_3200_, lean_object* v_attr_3201_, lean_object* v_env_3202_, lean_object* v_decl_3203_, lean_object* v_modIdx_x3f_3204_){
_start:
{
lean_object* v_res_3205_; 
v_res_3205_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v_inst_3200_, v_attr_3201_, v_env_3202_, v_decl_3203_, v_modIdx_x3f_3204_);
lean_dec(v_modIdx_x3f_3204_);
lean_dec_ref(v_env_3202_);
lean_dec_ref(v_attr_3201_);
return v_res_3205_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f(lean_object* v_00_u03b1_3206_, lean_object* v_inst_3207_, lean_object* v_attr_3208_, lean_object* v_env_3209_, lean_object* v_decl_3210_, lean_object* v_modIdx_x3f_3211_){
_start:
{
lean_object* v___x_3212_; 
v___x_3212_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v_inst_3207_, v_attr_3208_, v_env_3209_, v_decl_3210_, v_modIdx_x3f_3211_);
return v___x_3212_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___boxed(lean_object* v_00_u03b1_3213_, lean_object* v_inst_3214_, lean_object* v_attr_3215_, lean_object* v_env_3216_, lean_object* v_decl_3217_, lean_object* v_modIdx_x3f_3218_){
_start:
{
lean_object* v_res_3219_; 
v_res_3219_ = l_Lean_ParametricAttribute_getParam_x3f(v_00_u03b1_3213_, v_inst_3214_, v_attr_3215_, v_env_3216_, v_decl_3217_, v_modIdx_x3f_3218_);
lean_dec(v_modIdx_x3f_3218_);
lean_dec_ref(v_env_3216_);
lean_dec_ref(v_attr_3215_);
return v_res_3219_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt___redArg(lean_object* v_ext_3224_, lean_object* v_attr_3225_, lean_object* v_env_3226_, lean_object* v_decl_3227_, lean_object* v_param_3228_){
_start:
{
lean_object* v___x_3229_; 
v___x_3229_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3226_, v_decl_3227_);
if (!lean_is_scalar(v___x_3229_))
{
lean_object* v___x_3277_; uint8_t v_isShared_3278_; uint8_t v_isSharedCheck_3294_; 
lean_dec(v_param_3228_);
lean_dec_ref(v_env_3226_);
lean_dec_ref(v_ext_3224_);
v_isSharedCheck_3294_ = !lean_is_exclusive(v___x_3229_);
if (v_isSharedCheck_3294_ == 0)
{
lean_object* v_unused_3295_; 
v_unused_3295_ = lean_ctor_get(v___x_3229_, 0);
lean_dec(v_unused_3295_);
v___x_3277_ = v___x_3229_;
v_isShared_3278_ = v_isSharedCheck_3294_;
goto v_resetjp_3276_;
}
else
{
lean_dec(v___x_3229_);
v___x_3277_ = lean_box(0);
v_isShared_3278_ = v_isSharedCheck_3294_;
goto v_resetjp_3276_;
}
v_resetjp_3276_:
{
lean_object* v_toAttributeImplCore_3279_; lean_object* v_name_3280_; uint8_t v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3290_; lean_object* v___x_3292_; 
v_toAttributeImplCore_3279_ = lean_ctor_get(v_attr_3225_, 0);
lean_inc_ref(v_toAttributeImplCore_3279_);
lean_dec_ref(v_attr_3225_);
v_name_3280_ = lean_ctor_get(v_toAttributeImplCore_3279_, 1);
lean_inc(v_name_3280_);
lean_dec_ref(v_toAttributeImplCore_3279_);
v___x_3281_ = 1;
v___x_3282_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0));
v___x_3283_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3280_, v___x_3281_);
v___x_3284_ = lean_string_append(v___x_3282_, v___x_3283_);
lean_dec_ref(v___x_3283_);
v___x_3285_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1));
v___x_3286_ = lean_string_append(v___x_3284_, v___x_3285_);
v___x_3287_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3227_, v___x_3281_);
v___x_3288_ = lean_string_append(v___x_3286_, v___x_3287_);
lean_dec_ref(v___x_3287_);
v___x_3289_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__3));
v___x_3290_ = lean_string_append(v___x_3288_, v___x_3289_);
if (v_isShared_3278_ == 0)
{
lean_ctor_set_tag(v___x_3277_, 0);
lean_ctor_set(v___x_3277_, 0, v___x_3290_);
v___x_3292_ = v___x_3277_;
goto v_reusejp_3291_;
}
else
{
lean_object* v_reuseFailAlloc_3293_; 
v_reuseFailAlloc_3293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3293_, 0, v___x_3290_);
v___x_3292_ = v_reuseFailAlloc_3293_;
goto v_reusejp_3291_;
}
v_reusejp_3291_:
{
return v___x_3292_;
}
}
}
else
{
lean_object* v_toEnvExtension_3230_; lean_object* v_addEntryFn_3231_; lean_object* v_asyncMode_3232_; uint8_t v_logWrites_3233_; uint8_t v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v_state_3238_; lean_object* v_snd_3239_; lean_object* v___x_3241_; uint8_t v_isShared_3242_; uint8_t v_isSharedCheck_3274_; 
v_toEnvExtension_3230_ = lean_ctor_get(v_ext_3224_, 0);
lean_inc_ref(v_toEnvExtension_3230_);
v_addEntryFn_3231_ = lean_ctor_get(v_ext_3224_, 3);
lean_inc(v_addEntryFn_3231_);
lean_dec_ref(v_ext_3224_);
v_asyncMode_3232_ = lean_ctor_get(v_toEnvExtension_3230_, 2);
lean_inc(v_asyncMode_3232_);
v_logWrites_3233_ = lean_ctor_get_uint8(v_toEnvExtension_3230_, sizeof(void*)*6);
v___x_3234_ = 0;
v___x_3235_ = lean_box(0);
v___x_3236_ = lean_obj_once(&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1, &l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1_once, _init_l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1);
v___x_3237_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3236_, v_toEnvExtension_3230_, v_env_3226_, v_asyncMode_3232_, v___x_3235_, v___x_3234_);
v_state_3238_ = lean_ctor_get(v___x_3237_, 1);
lean_inc(v_state_3238_);
lean_dec(v___x_3237_);
v_snd_3239_ = lean_ctor_get(v_state_3238_, 1);
v_isSharedCheck_3274_ = !lean_is_exclusive(v_state_3238_);
if (v_isSharedCheck_3274_ == 0)
{
lean_object* v_unused_3275_; 
v_unused_3275_ = lean_ctor_get(v_state_3238_, 0);
lean_dec(v_unused_3275_);
v___x_3241_ = v_state_3238_;
v_isShared_3242_ = v_isSharedCheck_3274_;
goto v_resetjp_3240_;
}
else
{
lean_inc(v_snd_3239_);
lean_dec(v_state_3238_);
v___x_3241_ = lean_box(0);
v_isShared_3242_ = v_isSharedCheck_3274_;
goto v_resetjp_3240_;
}
v_resetjp_3240_:
{
lean_object* v___x_3243_; 
v___x_3243_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_3239_, v_decl_3227_);
lean_dec(v_snd_3239_);
if (!lean_is_scalar(v___x_3243_))
{
lean_object* v___x_3255_; uint8_t v_isShared_3256_; uint8_t v_isSharedCheck_3272_; 
lean_del_object(v___x_3241_);
lean_dec(v_asyncMode_3232_);
lean_dec(v_addEntryFn_3231_);
lean_dec_ref(v_toEnvExtension_3230_);
lean_dec(v_param_3228_);
lean_dec_ref(v_env_3226_);
v_isSharedCheck_3272_ = !lean_is_exclusive(v___x_3243_);
if (v_isSharedCheck_3272_ == 0)
{
lean_object* v_unused_3273_; 
v_unused_3273_ = lean_ctor_get(v___x_3243_, 0);
lean_dec(v_unused_3273_);
v___x_3255_ = v___x_3243_;
v_isShared_3256_ = v_isSharedCheck_3272_;
goto v_resetjp_3254_;
}
else
{
lean_dec(v___x_3243_);
v___x_3255_ = lean_box(0);
v_isShared_3256_ = v_isSharedCheck_3272_;
goto v_resetjp_3254_;
}
v_resetjp_3254_:
{
lean_object* v_toAttributeImplCore_3257_; lean_object* v_name_3258_; uint8_t v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3270_; 
v_toAttributeImplCore_3257_ = lean_ctor_get(v_attr_3225_, 0);
lean_inc_ref(v_toAttributeImplCore_3257_);
lean_dec_ref(v_attr_3225_);
v_name_3258_ = lean_ctor_get(v_toAttributeImplCore_3257_, 1);
lean_inc(v_name_3258_);
lean_dec_ref(v_toAttributeImplCore_3257_);
v___x_3259_ = 1;
v___x_3260_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0));
v___x_3261_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3258_, v___x_3259_);
v___x_3262_ = lean_string_append(v___x_3260_, v___x_3261_);
lean_dec_ref(v___x_3261_);
v___x_3263_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1));
v___x_3264_ = lean_string_append(v___x_3262_, v___x_3263_);
v___x_3265_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3227_, v___x_3259_);
v___x_3266_ = lean_string_append(v___x_3264_, v___x_3265_);
lean_dec_ref(v___x_3265_);
v___x_3267_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__2));
v___x_3268_ = lean_string_append(v___x_3266_, v___x_3267_);
if (v_isShared_3256_ == 0)
{
lean_ctor_set_tag(v___x_3255_, 0);
lean_ctor_set(v___x_3255_, 0, v___x_3268_);
v___x_3270_ = v___x_3255_;
goto v_reusejp_3269_;
}
else
{
lean_object* v_reuseFailAlloc_3271_; 
v_reuseFailAlloc_3271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3271_, 0, v___x_3268_);
v___x_3270_ = v_reuseFailAlloc_3271_;
goto v_reusejp_3269_;
}
v_reusejp_3269_:
{
return v___x_3270_;
}
}
}
else
{
lean_object* v___x_3245_; 
lean_dec_ref(v_attr_3225_);
if (v_isShared_3242_ == 0)
{
lean_ctor_set(v___x_3241_, 1, v_param_3228_);
lean_ctor_set(v___x_3241_, 0, v_decl_3227_);
v___x_3245_ = v___x_3241_;
goto v_reusejp_3244_;
}
else
{
lean_object* v_reuseFailAlloc_3253_; 
v_reuseFailAlloc_3253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3253_, 0, v_decl_3227_);
lean_ctor_set(v_reuseFailAlloc_3253_, 1, v_param_3228_);
v___x_3245_ = v_reuseFailAlloc_3253_;
goto v_reusejp_3244_;
}
v_reusejp_3244_:
{
lean_object* v___f_3246_; uint8_t v___x_3247_; 
v___f_3246_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3246_, 0, v_addEntryFn_3231_);
lean_closure_set(v___f_3246_, 1, v___x_3245_);
v___x_3247_ = 1;
if (v_logWrites_3233_ == 0)
{
lean_object* v___x_3248_; lean_object* v___x_3249_; 
v___x_3248_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3230_, v_env_3226_, v___f_3246_, v_asyncMode_3232_, v___x_3235_, v___x_3247_);
lean_dec(v_asyncMode_3232_);
v___x_3249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3249_, 0, v___x_3248_);
return v___x_3249_;
}
else
{
lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; 
lean_inc_ref(v_toEnvExtension_3230_);
v___x_3250_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3230_, v_env_3226_);
lean_dec_ref(v_env_3226_);
v___x_3251_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3230_, v___x_3250_, v___f_3246_, v_asyncMode_3232_, v___x_3235_, v___x_3247_);
lean_dec(v_asyncMode_3232_);
v___x_3252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3252_, 0, v___x_3251_);
return v___x_3252_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt(lean_object* v_00_u03b1_3296_, lean_object* v_ext_3297_, lean_object* v_attr_3298_, lean_object* v_env_3299_, lean_object* v_decl_3300_, lean_object* v_param_3301_){
_start:
{
lean_object* v___x_3302_; 
v___x_3302_ = l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3297_, v_attr_3298_, v_env_3299_, v_decl_3300_, v_param_3301_);
return v___x_3302_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam___redArg(lean_object* v_attr_3303_, lean_object* v_env_3304_, lean_object* v_decl_3305_, lean_object* v_param_3306_){
_start:
{
lean_object* v_attr_3307_; lean_object* v_ext_3308_; lean_object* v___x_3309_; 
v_attr_3307_ = lean_ctor_get(v_attr_3303_, 0);
lean_inc_ref(v_attr_3307_);
v_ext_3308_ = lean_ctor_get(v_attr_3303_, 1);
lean_inc_ref(v_ext_3308_);
lean_dec_ref(v_attr_3303_);
v___x_3309_ = l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3308_, v_attr_3307_, v_env_3304_, v_decl_3305_, v_param_3306_);
return v___x_3309_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam(lean_object* v_00_u03b1_3310_, lean_object* v_attr_3311_, lean_object* v_env_3312_, lean_object* v_decl_3313_, lean_object* v_param_3314_){
_start:
{
lean_object* v___x_3315_; 
v___x_3315_ = l_Lean_ParametricAttribute_setParam___redArg(v_attr_3311_, v_env_3312_, v_decl_3313_, v_param_3314_);
return v___x_3315_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(lean_object* v_x_3316_, lean_object* v___y_3317_){
_start:
{
lean_object* v___x_3319_; lean_object* v___x_3320_; 
v___x_3319_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_3320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3320_, 0, v___x_3319_);
return v___x_3320_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0___boxed(lean_object* v_x_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_){
_start:
{
lean_object* v_res_3324_; 
v_res_3324_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(v_x_3321_, v___y_3322_);
lean_dec_ref(v___y_3322_);
lean_dec_ref(v_x_3321_);
return v_res_3324_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(lean_object* v_s_3325_, lean_object* v_x_3326_){
_start:
{
lean_inc(v_s_3325_);
return v_s_3325_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1___boxed(lean_object* v_s_3327_, lean_object* v_x_3328_){
_start:
{
lean_object* v_res_3329_; 
v_res_3329_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(v_s_3327_, v_x_3328_);
lean_dec_ref(v_x_3328_);
lean_dec(v_s_3327_);
return v_res_3329_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(lean_object* v_x_3330_, lean_object* v_x_3331_){
_start:
{
lean_object* v___x_3332_; 
v___x_3332_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1));
return v___x_3332_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2___boxed(lean_object* v_x_3333_, lean_object* v_x_3334_){
_start:
{
lean_object* v_res_3335_; 
v_res_3335_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(v_x_3333_, v_x_3334_);
lean_dec(v_x_3334_);
lean_dec_ref(v_x_3333_);
return v_res_3335_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3(void){
_start:
{
lean_object* v___f_3339_; lean_object* v___f_3340_; lean_object* v___f_3341_; lean_object* v___f_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; 
v___f_3339_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__3));
v___f_3340_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__2));
v___f_3341_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__1));
v___f_3342_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__0));
v___x_3343_ = lean_box(0);
v___x_3344_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_3345_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3345_, 0, v___x_3344_);
lean_ctor_set(v___x_3345_, 1, v___x_3343_);
lean_ctor_set(v___x_3345_, 2, v___f_3342_);
lean_ctor_set(v___x_3345_, 3, v___f_3341_);
lean_ctor_set(v___x_3345_, 4, v___f_3340_);
lean_ctor_set(v___x_3345_, 5, v___f_3339_);
return v___x_3345_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; 
v___x_3346_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3, &l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3_once, _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3);
v___x_3347_ = lean_box(0);
v___x_3348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3348_, 0, v___x_3347_);
lean_ctor_set(v___x_3348_, 1, v___x_3346_);
return v___x_3348_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg(){
_start:
{
lean_object* v___x_3350_; 
v___x_3350_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4, &l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4_once, _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4);
return v___x_3350_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___boxed(lean_object* v___dummy_3351_){
_start:
{
lean_object* v_res_3352_; 
v_res_3352_ = l_Lean_instInhabitedEnumAttributes_default___redArg();
return v_res_3352_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___closed__0(void){
_start:
{
lean_object* v___x_3353_; 
v___x_3353_ = l_Lean_instInhabitedEnumAttributes_default___redArg();
return v___x_3353_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default(lean_object* v_00_u03b1_3354_){
_start:
{
lean_object* v___x_3355_; 
v___x_3355_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg(){
_start:
{
lean_object* v___x_3357_; 
v___x_3357_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3357_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg___boxed(lean_object* v___dummy_3358_){
_start:
{
lean_object* v_res_3359_; 
v_res_3359_ = l_Lean_instInhabitedEnumAttributes___redArg();
return v_res_3359_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes(lean_object* v_a_3360_){
_start:
{
lean_object* v___x_3361_; 
v___x_3361_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3361_;
}
}
static lean_object* _init_l_Lean_registerEnumAttributes___auto__1(void){
_start:
{
lean_object* v___x_3362_; 
v___x_3362_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_3362_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0(lean_object* v_x_3363_){
_start:
{
lean_object* v___x_3364_; 
v___x_3364_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
return v___x_3364_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0___boxed(lean_object* v_x_3365_){
_start:
{
lean_object* v_res_3366_; 
v_res_3366_ = l_Lean_registerEnumAttributes___redArg___lam__0(v_x_3365_);
lean_dec(v_x_3365_);
return v_res_3366_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(lean_object* v_newState_3367_, lean_object* v_x_3368_, lean_object* v_x_3369_){
_start:
{
if (!lean_is_scalar(v_x_3369_))
{
lean_object* v_head_3370_; lean_object* v_tail_3371_; lean_object* v___x_3372_; 
v_head_3370_ = lean_ctor_get(v_x_3369_, 0);
lean_inc(v_head_3370_);
v_tail_3371_ = lean_ctor_get(v_x_3369_, 1);
lean_inc(v_tail_3371_);
lean_dec_ref_known(v_x_3369_, 2);
v___x_3372_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_newState_3367_, v_head_3370_);
if (lean_obj_tag(v___x_3372_) == 1)
{
lean_object* v_val_3373_; lean_object* v___x_3374_; 
v_val_3373_ = lean_ctor_get(v___x_3372_, 0);
lean_inc(v_val_3373_);
lean_dec_ref_known(v___x_3372_, 1);
v___x_3374_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_head_3370_, v_val_3373_, v_x_3368_);
v_x_3368_ = v___x_3374_;
v_x_3369_ = v_tail_3371_;
goto _start;
}
else
{
lean_dec(v___x_3372_);
lean_dec(v_head_3370_);
v_x_3369_ = v_tail_3371_;
goto _start;
}
}
else
{
return v_x_3368_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg___boxed(lean_object* v_newState_3377_, lean_object* v_x_3378_, lean_object* v_x_3379_){
_start:
{
lean_object* v_res_3380_; 
v_res_3380_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3377_, v_x_3378_, v_x_3379_);
lean_dec(v_newState_3377_);
return v_res_3380_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1(lean_object* v_x_3381_, lean_object* v_newState_3382_, lean_object* v_consts_3383_, lean_object* v_st_3384_){
_start:
{
lean_object* v___x_3385_; 
v___x_3385_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3382_, v_st_3384_, v_consts_3383_);
return v___x_3385_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1___boxed(lean_object* v_x_3386_, lean_object* v_newState_3387_, lean_object* v_consts_3388_, lean_object* v_st_3389_){
_start:
{
lean_object* v_res_3390_; 
v_res_3390_ = l_Lean_registerEnumAttributes___redArg___lam__1(v_x_3386_, v_newState_3387_, v_consts_3388_, v_st_3389_);
lean_dec(v_newState_3387_);
lean_dec(v_x_3386_);
return v_res_3390_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2(lean_object* v_s_3400_){
_start:
{
lean_object* v___x_3401_; lean_object* v___y_3403_; 
v___x_3401_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___lam__2___closed__3));
if (!lean_is_scalar(v_s_3400_))
{
lean_object* v_size_3407_; 
v_size_3407_ = lean_ctor_get(v_s_3400_, 0);
v___y_3403_ = v_size_3407_;
goto v___jp_3402_;
}
else
{
lean_object* v___x_3408_; 
v___x_3408_ = lean_unsigned_to_nat(0u);
v___y_3403_ = v___x_3408_;
goto v___jp_3402_;
}
v___jp_3402_:
{
lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; 
v___x_3404_ = l_Nat_reprFast(v___y_3403_);
v___x_3405_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3405_, 0, v___x_3404_);
v___x_3406_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3406_, 0, v___x_3401_);
lean_ctor_set(v___x_3406_, 1, v___x_3405_);
return v___x_3406_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2___boxed(lean_object* v_s_3409_){
_start:
{
lean_object* v_res_3410_; 
v_res_3410_ = l_Lean_registerEnumAttributes___redArg___lam__2(v_s_3409_);
lean_dec(v_s_3409_);
return v_res_3410_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(lean_object* v_env_3411_, lean_object* v_as_3412_, size_t v_i_3413_, size_t v_stop_3414_, lean_object* v_b_3415_){
_start:
{
lean_object* v___y_3417_; uint8_t v___x_3421_; 
v___x_3421_ = lean_usize_dec_eq(v_i_3413_, v_stop_3414_);
if (v___x_3421_ == 0)
{
lean_object* v___x_3422_; lean_object* v_fst_3423_; uint8_t v___x_3424_; lean_object* v___x_3425_; uint8_t v___x_3426_; 
v___x_3422_ = lean_array_uget_borrowed(v_as_3412_, v_i_3413_);
v_fst_3423_ = lean_ctor_get(v___x_3422_, 0);
v___x_3424_ = 1;
lean_inc_ref(v_env_3411_);
v___x_3425_ = l_Lean_Environment_setExporting(v_env_3411_, v___x_3424_);
v___x_3426_ = l_Lean_Environment_contains(v___x_3425_, v_fst_3423_, v___x_3424_);
lean_dec_ref(v___x_3425_);
if (v___x_3426_ == 0)
{
v___y_3417_ = v_b_3415_;
goto v___jp_3416_;
}
else
{
lean_object* v___x_3427_; 
lean_inc(v___x_3422_);
v___x_3427_ = lean_array_push(v_b_3415_, v___x_3422_);
v___y_3417_ = v___x_3427_;
goto v___jp_3416_;
}
}
else
{
lean_dec_ref(v_env_3411_);
return v_b_3415_;
}
v___jp_3416_:
{
size_t v___x_3418_; size_t v___x_3419_; 
v___x_3418_ = ((size_t)1ULL);
v___x_3419_ = lean_usize_add(v_i_3413_, v___x_3418_);
v_i_3413_ = v___x_3419_;
v_b_3415_ = v___y_3417_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg___boxed(lean_object* v_env_3428_, lean_object* v_as_3429_, lean_object* v_i_3430_, lean_object* v_stop_3431_, lean_object* v_b_3432_){
_start:
{
size_t v_i_boxed_3433_; size_t v_stop_boxed_3434_; lean_object* v_res_3435_; 
v_i_boxed_3433_ = lean_unbox_usize(v_i_3430_);
lean_dec(v_i_3430_);
v_stop_boxed_3434_ = lean_unbox_usize(v_stop_3431_);
lean_dec(v_stop_3431_);
v_res_3435_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3428_, v_as_3429_, v_i_boxed_3433_, v_stop_boxed_3434_, v_b_3432_);
lean_dec_ref(v_as_3429_);
return v_res_3435_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3(lean_object* v_env_3436_, lean_object* v_m_3437_){
_start:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___y_3441_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___y_3452_; lean_object* v___y_3453_; uint8_t v___x_3455_; 
v___x_3438_ = lean_unsigned_to_nat(0u);
v___x_3439_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_3449_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v___x_3439_, v_m_3437_);
v___x_3450_ = lean_array_get_size(v___x_3449_);
v___x_3455_ = lean_nat_dec_eq(v___x_3450_, v___x_3438_);
if (v___x_3455_ == 0)
{
lean_object* v___x_3456_; lean_object* v___x_3457_; lean_object* v___y_3459_; uint8_t v___x_3461_; 
v___x_3456_ = lean_unsigned_to_nat(1u);
v___x_3457_ = lean_nat_sub(v___x_3450_, v___x_3456_);
v___x_3461_ = lean_nat_dec_le(v___x_3438_, v___x_3457_);
if (v___x_3461_ == 0)
{
lean_inc(v___x_3457_);
v___y_3459_ = v___x_3457_;
goto v___jp_3458_;
}
else
{
v___y_3459_ = v___x_3438_;
goto v___jp_3458_;
}
v___jp_3458_:
{
uint8_t v___x_3460_; 
v___x_3460_ = lean_nat_dec_le(v___y_3459_, v___x_3457_);
if (v___x_3460_ == 0)
{
lean_dec(v___x_3457_);
lean_inc(v___y_3459_);
v___y_3452_ = v___y_3459_;
v___y_3453_ = v___y_3459_;
goto v___jp_3451_;
}
else
{
v___y_3452_ = v___y_3459_;
v___y_3453_ = v___x_3457_;
goto v___jp_3451_;
}
}
}
else
{
v___y_3441_ = v___x_3449_;
goto v___jp_3440_;
}
v___jp_3440_:
{
lean_object* v___x_3442_; uint8_t v___x_3443_; 
v___x_3442_ = lean_array_get_size(v___y_3441_);
v___x_3443_ = lean_nat_dec_lt(v___x_3438_, v___x_3442_);
if (v___x_3443_ == 0)
{
lean_object* v___x_3444_; 
lean_dec_ref(v_env_3436_);
v___x_3444_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3444_, 0, v___x_3439_);
lean_ctor_set(v___x_3444_, 1, v___x_3439_);
lean_ctor_set(v___x_3444_, 2, v___y_3441_);
return v___x_3444_;
}
else
{
size_t v___x_3445_; size_t v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; 
v___x_3445_ = ((size_t)0ULL);
v___x_3446_ = lean_usize_of_nat(v___x_3442_);
v___x_3447_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3436_, v___y_3441_, v___x_3445_, v___x_3446_, v___x_3439_);
lean_inc_ref(v___x_3447_);
v___x_3448_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3448_, 0, v___x_3447_);
lean_ctor_set(v___x_3448_, 1, v___x_3447_);
lean_ctor_set(v___x_3448_, 2, v___y_3441_);
return v___x_3448_;
}
}
v___jp_3451_:
{
lean_object* v___x_3454_; 
v___x_3454_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v___x_3450_, v___x_3449_, v___y_3452_, v___y_3453_);
lean_dec(v___y_3453_);
v___y_3441_ = v___x_3454_;
goto v___jp_3440_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3___boxed(lean_object* v_env_3462_, lean_object* v_m_3463_){
_start:
{
lean_object* v_res_3464_; 
v_res_3464_ = l_Lean_registerEnumAttributes___redArg___lam__3(v_env_3462_, v_m_3463_);
lean_dec(v_m_3463_);
return v_res_3464_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__4(lean_object* v_s_3465_, lean_object* v_p_3466_){
_start:
{
lean_object* v_fst_3467_; lean_object* v_snd_3468_; lean_object* v___x_3469_; 
v_fst_3467_ = lean_ctor_get(v_p_3466_, 0);
lean_inc(v_fst_3467_);
v_snd_3468_ = lean_ctor_get(v_p_3466_, 1);
lean_inc(v_snd_3468_);
lean_dec_ref(v_p_3466_);
v___x_3469_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_3467_, v_snd_3468_, v_s_3465_);
return v___x_3469_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6(lean_object* v___x_3470_, lean_object* v_x_3471_, lean_object* v_x_3472_){
_start:
{
lean_object* v___x_3474_; 
v___x_3474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3474_, 0, v___x_3470_);
return v___x_3474_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6___boxed(lean_object* v___x_3475_, lean_object* v_x_3476_, lean_object* v_x_3477_, lean_object* v___y_3478_){
_start:
{
lean_object* v_res_3479_; 
v_res_3479_ = l_Lean_registerEnumAttributes___redArg___lam__6(v___x_3475_, v_x_3476_, v_x_3477_);
lean_dec_ref(v_x_3477_);
lean_dec_ref(v_x_3476_);
return v_res_3479_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3(lean_object* v_as_3480_){
_start:
{
if (!lean_is_scalar(v_as_3480_))
{
lean_object* v_head_3484_; lean_object* v_tail_3485_; lean_object* v___x_3486_; 
v_head_3484_ = lean_ctor_get(v_as_3480_, 0);
lean_inc(v_head_3484_);
v_tail_3485_ = lean_ctor_get(v_as_3480_, 1);
lean_inc(v_tail_3485_);
lean_dec_ref_known(v_as_3480_, 2);
v___x_3486_ = l_Lean_registerBuiltinAttribute(v_head_3484_);
if (lean_ptr_tag(v___x_3486_) == 0)
{
lean_dec_ref_known(v___x_3486_, 1);
v_as_3480_ = v_tail_3485_;
goto _start;
}
else
{
lean_dec(v_tail_3485_);
return v___x_3486_;
}
}
else
{
lean_object* v___x_3482_; lean_object* v___x_3483_; 
v___x_3482_ = lean_box(0);
v___x_3483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3483_, 0, v___x_3482_);
return v___x_3483_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3___boxed(lean_object* v_as_3488_, lean_object* v___y_3489_){
_start:
{
lean_object* v_res_3490_; 
v_res_3490_ = l_List_forM___at___00Lean_registerEnumAttributes_spec__3(v_as_3488_);
return v_res_3490_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0(lean_object* v_addEntryFn_3491_, lean_object* v___x_3492_, lean_object* v_s_3493_){
_start:
{
lean_object* v_importedEntries_3494_; lean_object* v_state_3495_; lean_object* v___x_3497_; uint8_t v_isShared_3498_; uint8_t v_isSharedCheck_3503_; 
v_importedEntries_3494_ = lean_ctor_get(v_s_3493_, 0);
v_state_3495_ = lean_ctor_get(v_s_3493_, 1);
v_isSharedCheck_3503_ = !lean_is_exclusive(v_s_3493_);
if (v_isSharedCheck_3503_ == 0)
{
v___x_3497_ = v_s_3493_;
v_isShared_3498_ = v_isSharedCheck_3503_;
goto v_resetjp_3496_;
}
else
{
lean_inc(v_state_3495_);
lean_inc(v_importedEntries_3494_);
lean_dec(v_s_3493_);
v___x_3497_ = lean_box(0);
v_isShared_3498_ = v_isSharedCheck_3503_;
goto v_resetjp_3496_;
}
v_resetjp_3496_:
{
lean_object* v_state_3499_; lean_object* v___x_3501_; 
v_state_3499_ = lean_apply_2(v_addEntryFn_3491_, v_state_3495_, v___x_3492_);
if (v_isShared_3498_ == 0)
{
lean_ctor_set(v___x_3497_, 1, v_state_3499_);
v___x_3501_ = v___x_3497_;
goto v_reusejp_3500_;
}
else
{
lean_object* v_reuseFailAlloc_3502_; 
v_reuseFailAlloc_3502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3502_, 0, v_importedEntries_3494_);
lean_ctor_set(v_reuseFailAlloc_3502_, 1, v_state_3499_);
v___x_3501_ = v_reuseFailAlloc_3502_;
goto v_reusejp_3500_;
}
v_reusejp_3500_:
{
return v___x_3501_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(lean_object* v_validate_3504_, lean_object* v_snd_3505_, lean_object* v_a_3506_, lean_object* v_fst_3507_, lean_object* v_decl_3508_, lean_object* v_stx_3509_, uint8_t v_kind_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_){
_start:
{
lean_object* v_nextMacroScope_3515_; lean_object* v_ngen_3516_; lean_object* v_auxDeclNGen_3517_; lean_object* v_traceState_3518_; lean_object* v_recordedDeps_3519_; lean_object* v_messages_3520_; lean_object* v_infoState_3521_; lean_object* v_snapshotTasks_3522_; lean_object* v___y_3523_; lean_object* v___y_3524_; lean_object* v___y_3525_; lean_object* v___y_3531_; lean_object* v___y_3532_; lean_object* v___x_3560_; 
v___x_3560_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_3509_, v___y_3511_, v___y_3512_);
if (lean_ptr_tag(v___x_3560_) == 0)
{
uint8_t v___x_3561_; uint8_t v___x_3562_; 
lean_dec_ref_known(v___x_3560_, 1);
v___x_3561_ = 0;
v___x_3562_ = l_Lean_instBEqAttributeKind_beq(v_kind_3510_, v___x_3561_);
if (v___x_3562_ == 0)
{
lean_object* v___x_3563_; 
lean_dec(v_decl_3508_);
lean_dec_ref(v_a_3506_);
lean_dec(v_snd_3505_);
lean_dec_ref(v_validate_3504_);
v___x_3563_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_fst_3507_, v_kind_3510_, v___y_3511_, v___y_3512_);
return v___x_3563_;
}
else
{
goto v___jp_3555_;
}
}
else
{
lean_dec(v_decl_3508_);
lean_dec(v_fst_3507_);
lean_dec_ref(v_a_3506_);
lean_dec(v_snd_3505_);
lean_dec_ref(v_validate_3504_);
return v___x_3560_;
}
v___jp_3514_:
{
lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; 
v___x_3526_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_3527_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3527_, 0, v___y_3525_);
lean_ctor_set(v___x_3527_, 1, v_nextMacroScope_3515_);
lean_ctor_set(v___x_3527_, 2, v_ngen_3516_);
lean_ctor_set(v___x_3527_, 3, v_auxDeclNGen_3517_);
lean_ctor_set(v___x_3527_, 4, v_traceState_3518_);
lean_ctor_set(v___x_3527_, 5, v___x_3526_);
lean_ctor_set(v___x_3527_, 6, v_recordedDeps_3519_);
lean_ctor_set(v___x_3527_, 7, v_messages_3520_);
lean_ctor_set(v___x_3527_, 8, v_infoState_3521_);
lean_ctor_set(v___x_3527_, 9, v_snapshotTasks_3522_);
v___x_3528_ = lean_st_ref_put(v___y_3524_, v___x_3527_);
v___x_3529_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3529_, 0, v___y_3523_);
return v___x_3529_;
}
v___jp_3530_:
{
lean_object* v___x_3533_; 
lean_inc(v___y_3532_);
lean_inc_ref(v___y_3531_);
lean_inc(v_snd_3505_);
lean_inc(v_decl_3508_);
v___x_3533_ = lean_apply_5(v_validate_3504_, v_decl_3508_, v_snd_3505_, v___y_3531_, v___y_3532_, lean_box(0));
if (lean_ptr_tag(v___x_3533_) == 0)
{
lean_object* v___x_3534_; lean_object* v_toEnvExtension_3535_; lean_object* v_env_3536_; lean_object* v_nextMacroScope_3537_; lean_object* v_ngen_3538_; lean_object* v_auxDeclNGen_3539_; lean_object* v_traceState_3540_; lean_object* v_recordedDeps_3541_; lean_object* v_messages_3542_; lean_object* v_infoState_3543_; lean_object* v_snapshotTasks_3544_; lean_object* v_addEntryFn_3545_; lean_object* v_asyncMode_3546_; uint8_t v_logWrites_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___f_3550_; uint8_t v___x_3551_; 
lean_dec_ref_known(v___x_3533_, 1);
v___x_3534_ = lean_st_ref_take(v___y_3532_);
v_toEnvExtension_3535_ = lean_ctor_get(v_a_3506_, 0);
lean_inc_ref(v_toEnvExtension_3535_);
v_env_3536_ = lean_ctor_get(v___x_3534_, 0);
lean_inc_ref(v_env_3536_);
v_nextMacroScope_3537_ = lean_ctor_get(v___x_3534_, 1);
lean_inc(v_nextMacroScope_3537_);
v_ngen_3538_ = lean_ctor_get(v___x_3534_, 2);
lean_inc_ref(v_ngen_3538_);
v_auxDeclNGen_3539_ = lean_ctor_get(v___x_3534_, 3);
lean_inc_ref(v_auxDeclNGen_3539_);
v_traceState_3540_ = lean_ctor_get(v___x_3534_, 4);
lean_inc_ref(v_traceState_3540_);
v_recordedDeps_3541_ = lean_ctor_get(v___x_3534_, 6);
lean_inc_ref(v_recordedDeps_3541_);
v_messages_3542_ = lean_ctor_get(v___x_3534_, 7);
lean_inc_ref(v_messages_3542_);
v_infoState_3543_ = lean_ctor_get(v___x_3534_, 8);
lean_inc_ref(v_infoState_3543_);
v_snapshotTasks_3544_ = lean_ctor_get(v___x_3534_, 9);
lean_inc_ref(v_snapshotTasks_3544_);
lean_dec(v___x_3534_);
v_addEntryFn_3545_ = lean_ctor_get(v_a_3506_, 3);
lean_inc(v_addEntryFn_3545_);
lean_dec_ref(v_a_3506_);
v_asyncMode_3546_ = lean_ctor_get(v_toEnvExtension_3535_, 2);
lean_inc(v_asyncMode_3546_);
v_logWrites_3547_ = lean_ctor_get_uint8(v_toEnvExtension_3535_, sizeof(void*)*6);
v___x_3548_ = lean_box(0);
lean_inc(v_decl_3508_);
v___x_3549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3549_, 0, v_decl_3508_);
lean_ctor_set(v___x_3549_, 1, v_snd_3505_);
v___f_3550_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3550_, 0, v_addEntryFn_3545_);
lean_closure_set(v___f_3550_, 1, v___x_3549_);
v___x_3551_ = 1;
if (v_logWrites_3547_ == 0)
{
lean_object* v___x_3552_; 
v___x_3552_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3535_, v_env_3536_, v___f_3550_, v_asyncMode_3546_, v_decl_3508_, v___x_3551_);
lean_dec(v_asyncMode_3546_);
v_nextMacroScope_3515_ = v_nextMacroScope_3537_;
v_ngen_3516_ = v_ngen_3538_;
v_auxDeclNGen_3517_ = v_auxDeclNGen_3539_;
v_traceState_3518_ = v_traceState_3540_;
v_recordedDeps_3519_ = v_recordedDeps_3541_;
v_messages_3520_ = v_messages_3542_;
v_infoState_3521_ = v_infoState_3543_;
v_snapshotTasks_3522_ = v_snapshotTasks_3544_;
v___y_3523_ = v___x_3548_;
v___y_3524_ = v___y_3532_;
v___y_3525_ = v___x_3552_;
goto v___jp_3514_;
}
else
{
lean_object* v___x_3553_; lean_object* v___x_3554_; 
lean_inc_ref(v_toEnvExtension_3535_);
v___x_3553_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3535_, v_env_3536_);
lean_dec_ref(v_env_3536_);
v___x_3554_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3535_, v___x_3553_, v___f_3550_, v_asyncMode_3546_, v_decl_3508_, v___x_3551_);
lean_dec(v_asyncMode_3546_);
v_nextMacroScope_3515_ = v_nextMacroScope_3537_;
v_ngen_3516_ = v_ngen_3538_;
v_auxDeclNGen_3517_ = v_auxDeclNGen_3539_;
v_traceState_3518_ = v_traceState_3540_;
v_recordedDeps_3519_ = v_recordedDeps_3541_;
v_messages_3520_ = v_messages_3542_;
v_infoState_3521_ = v_infoState_3543_;
v_snapshotTasks_3522_ = v_snapshotTasks_3544_;
v___y_3523_ = v___x_3548_;
v___y_3524_ = v___y_3532_;
v___y_3525_ = v___x_3554_;
goto v___jp_3514_;
}
}
else
{
lean_dec(v_decl_3508_);
lean_dec_ref(v_a_3506_);
lean_dec(v_snd_3505_);
return v___x_3533_;
}
}
v___jp_3555_:
{
lean_object* v___x_3556_; lean_object* v_env_3557_; lean_object* v___x_3558_; 
v___x_3556_ = lean_st_ref_get(v___y_3512_);
v_env_3557_ = lean_ctor_get(v___x_3556_, 0);
lean_inc_ref(v_env_3557_);
lean_dec(v___x_3556_);
v___x_3558_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3557_, v_decl_3508_);
lean_dec_ref(v_env_3557_);
if (!lean_is_scalar(v___x_3558_))
{
lean_object* v___x_3559_; 
lean_dec_ref_known(v___x_3558_, 1);
lean_dec_ref(v_a_3506_);
lean_dec(v_snd_3505_);
lean_dec_ref(v_validate_3504_);
v___x_3559_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_fst_3507_, v_decl_3508_, v___y_3511_, v___y_3512_);
return v___x_3559_;
}
else
{
lean_dec(v_fst_3507_);
v___y_3531_ = v___y_3511_;
v___y_3532_ = v___y_3512_;
goto v___jp_3530_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed(lean_object* v_validate_3564_, lean_object* v_snd_3565_, lean_object* v_a_3566_, lean_object* v_fst_3567_, lean_object* v_decl_3568_, lean_object* v_stx_3569_, lean_object* v_kind_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_){
_start:
{
uint8_t v_kind_boxed_3574_; lean_object* v_res_3575_; 
v_kind_boxed_3574_ = lean_unbox(v_kind_3570_);
v_res_3575_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(v_validate_3564_, v_snd_3565_, v_a_3566_, v_fst_3567_, v_decl_3568_, v_stx_3569_, v_kind_boxed_3574_, v___y_3571_, v___y_3572_);
lean_dec(v___y_3572_);
lean_dec_ref(v___y_3571_);
return v_res_3575_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(lean_object* v_fst_3576_, lean_object* v_decl_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_){
_start:
{
lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; 
v___x_3581_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_3582_ = l_Lean_MessageData_ofName(v_fst_3576_);
v___x_3583_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3583_, 0, v___x_3581_);
lean_ctor_set(v___x_3583_, 1, v___x_3582_);
v___x_3584_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_3585_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3585_, 0, v___x_3583_);
lean_ctor_set(v___x_3585_, 1, v___x_3584_);
v___x_3586_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_3585_, v___y_3578_, v___y_3579_);
return v___x_3586_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1___boxed(lean_object* v_fst_3587_, lean_object* v_decl_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_){
_start:
{
lean_object* v_res_3592_; 
v_res_3592_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(v_fst_3587_, v_decl_3588_, v___y_3589_, v___y_3590_);
lean_dec(v___y_3590_);
lean_dec_ref(v___y_3589_);
lean_dec(v_decl_3588_);
return v_res_3592_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(lean_object* v_validate_3593_, lean_object* v_a_3594_, lean_object* v_ref_3595_, uint8_t v_applicationTime_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_){
_start:
{
if (!lean_is_scalar(v_a_3597_))
{
lean_object* v_head_3600_; lean_object* v_snd_3601_; lean_object* v_tail_3602_; lean_object* v___x_3604_; uint8_t v_isShared_3605_; uint8_t v_isSharedCheck_3618_; 
v_head_3600_ = lean_ctor_get(v_a_3597_, 0);
lean_inc(v_head_3600_);
v_snd_3601_ = lean_ctor_get(v_head_3600_, 1);
lean_inc(v_snd_3601_);
v_tail_3602_ = lean_ctor_get(v_a_3597_, 1);
v_isSharedCheck_3618_ = !lean_is_exclusive(v_a_3597_);
if (v_isSharedCheck_3618_ == 0)
{
lean_object* v_unused_3619_; 
v_unused_3619_ = lean_ctor_get(v_a_3597_, 0);
lean_dec(v_unused_3619_);
v___x_3604_ = v_a_3597_;
v_isShared_3605_ = v_isSharedCheck_3618_;
goto v_resetjp_3603_;
}
else
{
lean_inc(v_tail_3602_);
lean_dec(v_a_3597_);
v___x_3604_ = lean_box(0);
v_isShared_3605_ = v_isSharedCheck_3618_;
goto v_resetjp_3603_;
}
v_resetjp_3603_:
{
lean_object* v_fst_3606_; lean_object* v_fst_3607_; lean_object* v_snd_3608_; lean_object* v___f_3609_; lean_object* v___f_3610_; lean_object* v___f_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3615_; 
v_fst_3606_ = lean_ctor_get(v_head_3600_, 0);
lean_inc_n(v_fst_3606_, 3);
lean_dec(v_head_3600_);
v_fst_3607_ = lean_ctor_get(v_snd_3601_, 0);
lean_inc(v_fst_3607_);
v_snd_3608_ = lean_ctor_get(v_snd_3601_, 1);
lean_inc(v_snd_3608_);
lean_dec(v_snd_3601_);
v___f_3609_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
v___f_3610_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_3610_, 0, v_fst_3606_);
lean_inc_ref(v_a_3594_);
lean_inc_ref(v_validate_3593_);
v___f_3611_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed), 10, 4);
lean_closure_set(v___f_3611_, 0, v_validate_3593_);
lean_closure_set(v___f_3611_, 1, v_snd_3608_);
lean_closure_set(v___f_3611_, 2, v_a_3594_);
lean_closure_set(v___f_3611_, 3, v_fst_3606_);
lean_inc(v_ref_3595_);
v___x_3612_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3612_, 0, v_ref_3595_);
lean_ctor_set(v___x_3612_, 1, v_fst_3606_);
lean_ctor_set(v___x_3612_, 2, v_fst_3607_);
lean_ctor_set_uint8(v___x_3612_, sizeof(void*)*3, v_applicationTime_3596_);
v___x_3613_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3613_, 0, v___x_3612_);
lean_ctor_set(v___x_3613_, 1, v___f_3611_);
lean_ctor_set(v___x_3613_, 2, v___f_3610_);
lean_ctor_set(v___x_3613_, 3, v___f_3609_);
if (v_isShared_3605_ == 0)
{
lean_ctor_set(v___x_3604_, 1, v_a_3598_);
lean_ctor_set(v___x_3604_, 0, v___x_3613_);
v___x_3615_ = v___x_3604_;
goto v_reusejp_3614_;
}
else
{
lean_object* v_reuseFailAlloc_3617_; 
v_reuseFailAlloc_3617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3617_, 0, v___x_3613_);
lean_ctor_set(v_reuseFailAlloc_3617_, 1, v_a_3598_);
v___x_3615_ = v_reuseFailAlloc_3617_;
goto v_reusejp_3614_;
}
v_reusejp_3614_:
{
v_a_3597_ = v_tail_3602_;
v_a_3598_ = v___x_3615_;
goto _start;
}
}
}
else
{
lean_object* v___x_3599_; 
lean_dec(v_ref_3595_);
lean_dec_ref(v_a_3594_);
lean_dec_ref(v_validate_3593_);
v___x_3599_ = l_List_reverse___redArg(v_a_3598_);
return v___x_3599_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___boxed(lean_object* v_validate_3620_, lean_object* v_a_3621_, lean_object* v_ref_3622_, lean_object* v_applicationTime_3623_, lean_object* v_a_3624_, lean_object* v_a_3625_){
_start:
{
uint8_t v_applicationTime_boxed_3626_; lean_object* v_res_3627_; 
v_applicationTime_boxed_3626_ = lean_unbox(v_applicationTime_3623_);
v_res_3627_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3620_, v_a_3621_, v_ref_3622_, v_applicationTime_boxed_3626_, v_a_3624_, v_a_3625_);
return v_res_3627_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg(lean_object* v_attrDescrs_3641_, lean_object* v_validate_3642_, uint8_t v_applicationTime_3643_, lean_object* v_ref_3644_){
_start:
{
lean_object* v___f_3646_; lean_object* v___f_3647_; lean_object* v___f_3648_; lean_object* v___f_3649_; lean_object* v___f_3650_; lean_object* v___f_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; uint8_t v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; 
v___f_3646_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__0));
v___f_3647_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__2));
v___f_3648_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__3));
v___f_3649_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__4));
v___f_3650_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__5));
v___f_3651_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__6));
v___x_3652_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__7));
v___x_3653_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__8));
v___x_3654_ = 0;
lean_inc(v_ref_3644_);
v___x_3655_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_3655_, 0, v_ref_3644_);
lean_ctor_set(v___x_3655_, 1, v___f_3650_);
lean_ctor_set(v___x_3655_, 2, v___f_3651_);
lean_ctor_set(v___x_3655_, 3, v___f_3649_);
lean_ctor_set(v___x_3655_, 4, v___f_3648_);
lean_ctor_set(v___x_3655_, 5, v___f_3647_);
lean_ctor_set(v___x_3655_, 6, v___x_3652_);
lean_ctor_set(v___x_3655_, 7, v___x_3653_);
lean_ctor_set_uint8(v___x_3655_, sizeof(void*)*8, v___x_3654_);
lean_ctor_set_uint8(v___x_3655_, sizeof(void*)*8 + 1, v___x_3654_);
v___x_3656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3656_, 0, v___x_3655_);
lean_ctor_set(v___x_3656_, 1, v___f_3646_);
v___x_3657_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_3656_);
if (lean_ptr_tag(v___x_3657_) == 0)
{
lean_object* v_a_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; 
v_a_3658_ = lean_ctor_get(v___x_3657_, 0);
lean_inc_n(v_a_3658_, 2);
lean_dec_ref_known(v___x_3657_, 1);
v___x_3659_ = lean_box(0);
v___x_3660_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3642_, v_a_3658_, v_ref_3644_, v_applicationTime_3643_, v_attrDescrs_3641_, v___x_3659_);
lean_inc(v___x_3660_);
v___x_3661_ = l_List_forM___at___00Lean_registerEnumAttributes_spec__3(v___x_3660_);
if (lean_ptr_tag(v___x_3661_) == 0)
{
lean_object* v___x_3663_; uint8_t v_isShared_3664_; uint8_t v_isSharedCheck_3669_; 
v_isSharedCheck_3669_ = !lean_is_exclusive(v___x_3661_);
if (v_isSharedCheck_3669_ == 0)
{
lean_object* v_unused_3670_; 
v_unused_3670_ = lean_ctor_get(v___x_3661_, 0);
lean_dec(v_unused_3670_);
v___x_3663_ = v___x_3661_;
v_isShared_3664_ = v_isSharedCheck_3669_;
goto v_resetjp_3662_;
}
else
{
lean_dec(v___x_3661_);
v___x_3663_ = lean_box(0);
v_isShared_3664_ = v_isSharedCheck_3669_;
goto v_resetjp_3662_;
}
v_resetjp_3662_:
{
lean_object* v___x_3665_; lean_object* v___x_3667_; 
v___x_3665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3665_, 0, v___x_3660_);
lean_ctor_set(v___x_3665_, 1, v_a_3658_);
if (v_isShared_3664_ == 0)
{
lean_ctor_set(v___x_3663_, 0, v___x_3665_);
v___x_3667_ = v___x_3663_;
goto v_reusejp_3666_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v___x_3665_);
v___x_3667_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3666_;
}
v_reusejp_3666_:
{
return v___x_3667_;
}
}
}
else
{
lean_object* v_a_3671_; lean_object* v___x_3673_; uint8_t v_isShared_3674_; uint8_t v_isSharedCheck_3678_; 
lean_dec(v___x_3660_);
lean_dec(v_a_3658_);
v_a_3671_ = lean_ctor_get(v___x_3661_, 0);
v_isSharedCheck_3678_ = !lean_is_exclusive(v___x_3661_);
if (v_isSharedCheck_3678_ == 0)
{
v___x_3673_ = v___x_3661_;
v_isShared_3674_ = v_isSharedCheck_3678_;
goto v_resetjp_3672_;
}
else
{
lean_inc(v_a_3671_);
lean_dec(v___x_3661_);
v___x_3673_ = lean_box(0);
v_isShared_3674_ = v_isSharedCheck_3678_;
goto v_resetjp_3672_;
}
v_resetjp_3672_:
{
lean_object* v___x_3676_; 
if (v_isShared_3674_ == 0)
{
v___x_3676_ = v___x_3673_;
goto v_reusejp_3675_;
}
else
{
lean_object* v_reuseFailAlloc_3677_; 
v_reuseFailAlloc_3677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3677_, 0, v_a_3671_);
v___x_3676_ = v_reuseFailAlloc_3677_;
goto v_reusejp_3675_;
}
v_reusejp_3675_:
{
return v___x_3676_;
}
}
}
}
else
{
lean_object* v_a_3679_; lean_object* v___x_3681_; uint8_t v_isShared_3682_; uint8_t v_isSharedCheck_3686_; 
lean_dec(v_ref_3644_);
lean_dec_ref(v_validate_3642_);
lean_dec(v_attrDescrs_3641_);
v_a_3679_ = lean_ctor_get(v___x_3657_, 0);
v_isSharedCheck_3686_ = !lean_is_exclusive(v___x_3657_);
if (v_isSharedCheck_3686_ == 0)
{
v___x_3681_ = v___x_3657_;
v_isShared_3682_ = v_isSharedCheck_3686_;
goto v_resetjp_3680_;
}
else
{
lean_inc(v_a_3679_);
lean_dec(v___x_3657_);
v___x_3681_ = lean_box(0);
v_isShared_3682_ = v_isSharedCheck_3686_;
goto v_resetjp_3680_;
}
v_resetjp_3680_:
{
lean_object* v___x_3684_; 
if (v_isShared_3682_ == 0)
{
v___x_3684_ = v___x_3681_;
goto v_reusejp_3683_;
}
else
{
lean_object* v_reuseFailAlloc_3685_; 
v_reuseFailAlloc_3685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3685_, 0, v_a_3679_);
v___x_3684_ = v_reuseFailAlloc_3685_;
goto v_reusejp_3683_;
}
v_reusejp_3683_:
{
return v___x_3684_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___boxed(lean_object* v_attrDescrs_3687_, lean_object* v_validate_3688_, lean_object* v_applicationTime_3689_, lean_object* v_ref_3690_, lean_object* v_a_3691_){
_start:
{
uint8_t v_applicationTime_boxed_3692_; lean_object* v_res_3693_; 
v_applicationTime_boxed_3692_ = lean_unbox(v_applicationTime_3689_);
v_res_3693_ = l_Lean_registerEnumAttributes___redArg(v_attrDescrs_3687_, v_validate_3688_, v_applicationTime_boxed_3692_, v_ref_3690_);
return v_res_3693_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes(lean_object* v_00_u03b1_3694_, lean_object* v_attrDescrs_3695_, lean_object* v_validate_3696_, uint8_t v_applicationTime_3697_, lean_object* v_ref_3698_){
_start:
{
lean_object* v___x_3700_; 
v___x_3700_ = l_Lean_registerEnumAttributes___redArg(v_attrDescrs_3695_, v_validate_3696_, v_applicationTime_3697_, v_ref_3698_);
return v___x_3700_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___boxed(lean_object* v_00_u03b1_3701_, lean_object* v_attrDescrs_3702_, lean_object* v_validate_3703_, lean_object* v_applicationTime_3704_, lean_object* v_ref_3705_, lean_object* v_a_3706_){
_start:
{
uint8_t v_applicationTime_boxed_3707_; lean_object* v_res_3708_; 
v_applicationTime_boxed_3707_ = lean_unbox(v_applicationTime_3704_);
v_res_3708_ = l_Lean_registerEnumAttributes(v_00_u03b1_3701_, v_attrDescrs_3702_, v_validate_3703_, v_applicationTime_boxed_3707_, v_ref_3705_);
return v_res_3708_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(lean_object* v_00_u03b1_3709_, lean_object* v_env_3710_, lean_object* v_as_3711_, size_t v_i_3712_, size_t v_stop_3713_, lean_object* v_b_3714_){
_start:
{
lean_object* v___x_3715_; 
v___x_3715_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3710_, v_as_3711_, v_i_3712_, v_stop_3713_, v_b_3714_);
return v___x_3715_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___boxed(lean_object* v_00_u03b1_3716_, lean_object* v_env_3717_, lean_object* v_as_3718_, lean_object* v_i_3719_, lean_object* v_stop_3720_, lean_object* v_b_3721_){
_start:
{
size_t v_i_boxed_3722_; size_t v_stop_boxed_3723_; lean_object* v_res_3724_; 
v_i_boxed_3722_ = lean_unbox_usize(v_i_3719_);
lean_dec(v_i_3719_);
v_stop_boxed_3723_ = lean_unbox_usize(v_stop_3720_);
lean_dec(v_stop_3720_);
v_res_3724_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(v_00_u03b1_3716_, v_env_3717_, v_as_3718_, v_i_boxed_3722_, v_stop_boxed_3723_, v_b_3721_);
lean_dec_ref(v_as_3718_);
return v_res_3724_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(lean_object* v_00_u03b1_3725_, lean_object* v_newState_3726_, lean_object* v_x_3727_, lean_object* v_x_3728_){
_start:
{
lean_object* v___x_3729_; 
v___x_3729_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3726_, v_x_3727_, v_x_3728_);
return v___x_3729_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___boxed(lean_object* v_00_u03b1_3730_, lean_object* v_newState_3731_, lean_object* v_x_3732_, lean_object* v_x_3733_){
_start:
{
lean_object* v_res_3734_; 
v_res_3734_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(v_00_u03b1_3730_, v_newState_3731_, v_x_3732_, v_x_3733_);
lean_dec(v_newState_3731_);
return v_res_3734_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(lean_object* v_00_u03b1_3735_, lean_object* v_validate_3736_, lean_object* v_a_3737_, lean_object* v_ref_3738_, uint8_t v_applicationTime_3739_, lean_object* v_a_3740_, lean_object* v_a_3741_){
_start:
{
lean_object* v___x_3742_; 
v___x_3742_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3736_, v_a_3737_, v_ref_3738_, v_applicationTime_3739_, v_a_3740_, v_a_3741_);
return v___x_3742_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___boxed(lean_object* v_00_u03b1_3743_, lean_object* v_validate_3744_, lean_object* v_a_3745_, lean_object* v_ref_3746_, lean_object* v_applicationTime_3747_, lean_object* v_a_3748_, lean_object* v_a_3749_){
_start:
{
uint8_t v_applicationTime_boxed_3750_; lean_object* v_res_3751_; 
v_applicationTime_boxed_3750_ = lean_unbox(v_applicationTime_3747_);
v_res_3751_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(v_00_u03b1_3743_, v_validate_3744_, v_a_3745_, v_ref_3746_, v_applicationTime_boxed_3750_, v_a_3748_, v_a_3749_);
return v_res_3751_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___redArg(lean_object* v_inst_3752_, lean_object* v_attr_3753_, lean_object* v_env_3754_, lean_object* v_decl_3755_){
_start:
{
lean_object* v___x_3756_; lean_object* v___x_3757_; 
v___x_3756_ = lean_box(1);
v___x_3757_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3754_, v_decl_3755_);
if (!lean_is_scalar(v___x_3757_))
{
lean_object* v_val_3766_; lean_object* v_ext_3767_; lean_object* v___x_3769_; uint8_t v_isShared_3770_; uint8_t v_isSharedCheck_3797_; 
v_val_3766_ = lean_ctor_get(v___x_3757_, 0);
lean_inc(v_val_3766_);
lean_dec_ref_known(v___x_3757_, 1);
v_ext_3767_ = lean_ctor_get(v_attr_3753_, 1);
v_isSharedCheck_3797_ = !lean_is_exclusive(v_attr_3753_);
if (v_isSharedCheck_3797_ == 0)
{
lean_object* v_unused_3798_; 
v_unused_3798_ = lean_ctor_get(v_attr_3753_, 0);
lean_dec(v_unused_3798_);
v___x_3769_ = v_attr_3753_;
v_isShared_3770_ = v_isSharedCheck_3797_;
goto v_resetjp_3768_;
}
else
{
lean_inc(v_ext_3767_);
lean_dec(v_attr_3753_);
v___x_3769_ = lean_box(0);
v_isShared_3770_ = v_isSharedCheck_3797_;
goto v_resetjp_3768_;
}
v_resetjp_3768_:
{
uint8_t v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; uint8_t v___x_3775_; 
v___x_3771_ = 0;
v___x_3772_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3756_, v_ext_3767_, v_env_3754_, v_val_3766_, v___x_3771_);
lean_dec(v_val_3766_);
lean_dec_ref(v_ext_3767_);
v___x_3773_ = lean_unsigned_to_nat(0u);
v___x_3774_ = lean_array_get_size(v___x_3772_);
v___x_3775_ = lean_nat_dec_lt(v___x_3773_, v___x_3774_);
if (v___x_3775_ == 0)
{
lean_object* v___x_3776_; 
lean_dec_ref(v___x_3772_);
lean_del_object(v___x_3769_);
lean_dec(v_decl_3755_);
lean_dec(v_inst_3752_);
v___x_3776_ = lean_box(0);
return v___x_3776_;
}
else
{
lean_object* v___x_3777_; lean_object* v___x_3778_; uint8_t v___x_3779_; 
v___x_3777_ = lean_unsigned_to_nat(1u);
v___x_3778_ = lean_nat_sub(v___x_3774_, v___x_3777_);
v___x_3779_ = lean_nat_dec_le(v___x_3773_, v___x_3778_);
if (v___x_3779_ == 0)
{
lean_object* v___x_3780_; 
lean_dec(v___x_3778_);
lean_dec_ref(v___x_3772_);
lean_del_object(v___x_3769_);
lean_dec(v_decl_3755_);
lean_dec(v_inst_3752_);
v___x_3780_ = lean_box(0);
return v___x_3780_;
}
else
{
lean_object* v___f_3781_; lean_object* v___x_3783_; 
v___f_3781_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2));
if (v_isShared_3770_ == 0)
{
lean_ctor_set(v___x_3769_, 1, v_inst_3752_);
lean_ctor_set(v___x_3769_, 0, v_decl_3755_);
v___x_3783_ = v___x_3769_;
goto v_reusejp_3782_;
}
else
{
lean_object* v_reuseFailAlloc_3796_; 
v_reuseFailAlloc_3796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3796_, 0, v_decl_3755_);
lean_ctor_set(v_reuseFailAlloc_3796_, 1, v_inst_3752_);
v___x_3783_ = v_reuseFailAlloc_3796_;
goto v_reusejp_3782_;
}
v_reusejp_3782_:
{
lean_object* v___x_3784_; lean_object* v___x_3785_; 
v___x_3784_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__3));
v___x_3785_ = l_Array_binSearchAux___redArg(v___f_3781_, v___x_3784_, v___x_3772_, v___x_3783_, v___x_3773_, v___x_3778_);
lean_dec_ref(v___x_3772_);
if (!lean_is_scalar(v___x_3785_))
{
lean_object* v_val_3787_; lean_object* v___x_3789_; uint8_t v_isShared_3790_; uint8_t v_isSharedCheck_3795_; 
v_val_3787_ = lean_ctor_get(v___x_3785_, 0);
v_isSharedCheck_3795_ = !lean_is_exclusive(v___x_3785_);
if (v_isSharedCheck_3795_ == 0)
{
v___x_3789_ = v___x_3785_;
v_isShared_3790_ = v_isSharedCheck_3795_;
goto v_resetjp_3788_;
}
else
{
lean_inc(v_val_3787_);
lean_dec(v___x_3785_);
v___x_3789_ = lean_box(0);
v_isShared_3790_ = v_isSharedCheck_3795_;
goto v_resetjp_3788_;
}
v_resetjp_3788_:
{
lean_object* v_snd_3791_; lean_object* v___x_3793_; 
v_snd_3791_ = lean_ctor_get(v_val_3787_, 1);
lean_inc(v_snd_3791_);
lean_dec(v_val_3787_);
if (v_isShared_3790_ == 0)
{
lean_ctor_set(v___x_3789_, 0, v_snd_3791_);
v___x_3793_ = v___x_3789_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3794_; 
v_reuseFailAlloc_3794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3794_, 0, v_snd_3791_);
v___x_3793_ = v_reuseFailAlloc_3794_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
return v___x_3793_;
}
}
}
else
{
lean_object* v___x_3786_; 
v___x_3786_ = lean_box(0);
return v___x_3786_;
}
}
}
}
}
}
else
{
lean_object* v_ext_3758_; lean_object* v_toEnvExtension_3759_; lean_object* v_asyncMode_3760_; uint8_t v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v_state_3764_; lean_object* v___x_3765_; 
lean_dec(v_inst_3752_);
v_ext_3758_ = lean_ctor_get(v_attr_3753_, 1);
lean_inc_ref(v_ext_3758_);
lean_dec_ref(v_attr_3753_);
v_toEnvExtension_3759_ = lean_ctor_get(v_ext_3758_, 0);
lean_inc_ref(v_toEnvExtension_3759_);
lean_dec_ref(v_ext_3758_);
v_asyncMode_3760_ = lean_ctor_get(v_toEnvExtension_3759_, 2);
lean_inc(v_asyncMode_3760_);
v___x_3761_ = 0;
v___x_3762_ = lean_obj_once(&l_Lean_TagAttribute_hasTag___closed__0, &l_Lean_TagAttribute_hasTag___closed__0_once, _init_l_Lean_TagAttribute_hasTag___closed__0);
lean_inc(v_decl_3755_);
v___x_3763_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3762_, v_toEnvExtension_3759_, v_env_3754_, v_asyncMode_3760_, v_decl_3755_, v___x_3761_);
lean_dec(v_asyncMode_3760_);
lean_dec_ref(v_toEnvExtension_3759_);
v_state_3764_ = lean_ctor_get(v___x_3763_, 1);
lean_inc(v_state_3764_);
lean_dec(v___x_3763_);
v___x_3765_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_state_3764_, v_decl_3755_);
lean_dec(v_decl_3755_);
lean_dec(v_state_3764_);
return v___x_3765_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___redArg___boxed(lean_object* v_inst_3799_, lean_object* v_attr_3800_, lean_object* v_env_3801_, lean_object* v_decl_3802_){
_start:
{
lean_object* v_res_3803_; 
v_res_3803_ = l_Lean_EnumAttributes_getValue___redArg(v_inst_3799_, v_attr_3800_, v_env_3801_, v_decl_3802_);
lean_dec_ref(v_env_3801_);
return v_res_3803_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue(lean_object* v_00_u03b1_3804_, lean_object* v_inst_3805_, lean_object* v_attr_3806_, lean_object* v_env_3807_, lean_object* v_decl_3808_){
_start:
{
lean_object* v___x_3809_; 
v___x_3809_ = l_Lean_EnumAttributes_getValue___redArg(v_inst_3805_, v_attr_3806_, v_env_3807_, v_decl_3808_);
return v___x_3809_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___boxed(lean_object* v_00_u03b1_3810_, lean_object* v_inst_3811_, lean_object* v_attr_3812_, lean_object* v_env_3813_, lean_object* v_decl_3814_){
_start:
{
lean_object* v_res_3815_; 
v_res_3815_ = l_Lean_EnumAttributes_getValue(v_00_u03b1_3810_, v_inst_3811_, v_attr_3812_, v_env_3813_, v_decl_3814_);
lean_dec_ref(v_env_3813_);
return v_res_3815_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue___redArg(lean_object* v_attrs_3824_, lean_object* v_env_3825_, lean_object* v_decl_3826_, lean_object* v_val_3827_){
_start:
{
lean_object* v_ext_3828_; lean_object* v_toEnvExtension_3829_; lean_object* v_name_3830_; lean_object* v_addEntryFn_3831_; lean_object* v___x_3832_; uint8_t v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v_pfx_3841_; lean_object* v___x_3842_; 
v_ext_3828_ = lean_ctor_get(v_attrs_3824_, 1);
lean_inc_ref(v_ext_3828_);
lean_dec_ref(v_attrs_3824_);
v_toEnvExtension_3829_ = lean_ctor_get(v_ext_3828_, 0);
lean_inc_ref(v_toEnvExtension_3829_);
v_name_3830_ = lean_ctor_get(v_ext_3828_, 1);
lean_inc(v_name_3830_);
v_addEntryFn_3831_ = lean_ctor_get(v_ext_3828_, 3);
lean_inc(v_addEntryFn_3831_);
lean_dec_ref(v_ext_3828_);
v___x_3832_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__0));
v___x_3833_ = 1;
v___x_3834_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3830_, v___x_3833_);
v___x_3835_ = lean_string_append(v___x_3832_, v___x_3834_);
lean_dec_ref(v___x_3834_);
v___x_3836_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__1));
v___x_3837_ = lean_string_append(v___x_3835_, v___x_3836_);
lean_inc(v_decl_3826_);
v___x_3838_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3826_, v___x_3833_);
v___x_3839_ = lean_string_append(v___x_3837_, v___x_3838_);
lean_dec_ref(v___x_3838_);
v___x_3840_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v_pfx_3841_ = lean_string_append(v___x_3839_, v___x_3840_);
v___x_3842_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3825_, v_decl_3826_);
if (!lean_is_scalar(v___x_3842_))
{
lean_object* v___x_3892_; uint8_t v_isShared_3893_; uint8_t v_isSharedCheck_3899_; 
lean_dec(v_addEntryFn_3831_);
lean_dec_ref(v_toEnvExtension_3829_);
lean_dec(v_val_3827_);
lean_dec(v_decl_3826_);
lean_dec_ref(v_env_3825_);
v_isSharedCheck_3899_ = !lean_is_exclusive(v___x_3842_);
if (v_isSharedCheck_3899_ == 0)
{
lean_object* v_unused_3900_; 
v_unused_3900_ = lean_ctor_get(v___x_3842_, 0);
lean_dec(v_unused_3900_);
v___x_3892_ = v___x_3842_;
v_isShared_3893_ = v_isSharedCheck_3899_;
goto v_resetjp_3891_;
}
else
{
lean_dec(v___x_3842_);
v___x_3892_ = lean_box(0);
v_isShared_3893_ = v_isSharedCheck_3899_;
goto v_resetjp_3891_;
}
v_resetjp_3891_:
{
lean_object* v___x_3894_; lean_object* v___x_3895_; lean_object* v___x_3897_; 
v___x_3894_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__7));
v___x_3895_ = lean_string_append(v_pfx_3841_, v___x_3894_);
if (v_isShared_3893_ == 0)
{
lean_ctor_set_tag(v___x_3892_, 0);
lean_ctor_set(v___x_3892_, 0, v___x_3895_);
v___x_3897_ = v___x_3892_;
goto v_reusejp_3896_;
}
else
{
lean_object* v_reuseFailAlloc_3898_; 
v_reuseFailAlloc_3898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3898_, 0, v___x_3895_);
v___x_3897_ = v_reuseFailAlloc_3898_;
goto v_reusejp_3896_;
}
v_reusejp_3896_:
{
return v___x_3897_;
}
}
}
else
{
lean_object* v_asyncMode_3843_; uint8_t v_logWrites_3844_; uint8_t v___x_3845_; 
v_asyncMode_3843_ = lean_ctor_get(v_toEnvExtension_3829_, 2);
lean_inc(v_asyncMode_3843_);
v_logWrites_3844_ = lean_ctor_get_uint8(v_toEnvExtension_3829_, sizeof(void*)*6);
lean_inc(v_decl_3826_);
lean_inc_ref(v_env_3825_);
v___x_3845_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_3825_, v_decl_3826_, v_asyncMode_3843_);
if (v___x_3845_ == 0)
{
lean_object* v___x_3846_; lean_object* v___x_3847_; lean_object* v___y_3849_; lean_object* v___x_3853_; 
lean_dec(v_asyncMode_3843_);
lean_dec(v_addEntryFn_3831_);
lean_dec_ref(v_toEnvExtension_3829_);
lean_dec(v_val_3827_);
lean_dec(v_decl_3826_);
v___x_3846_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__2));
v___x_3847_ = lean_string_append(v_pfx_3841_, v___x_3846_);
v___x_3853_ = l_Lean_Environment_asyncPrefix_x3f(v_env_3825_);
if (!lean_is_scalar(v___x_3853_))
{
lean_object* v_val_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; 
v_val_3855_ = lean_ctor_get(v___x_3853_, 0);
lean_inc(v_val_3855_);
lean_dec_ref_known(v___x_3853_, 1);
v___x_3856_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__4));
v___x_3857_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_3855_, v___x_3833_);
v___x_3858_ = l_addParenHeuristic(v___x_3857_);
v___x_3859_ = lean_string_append(v___x_3856_, v___x_3858_);
lean_dec_ref(v___x_3858_);
v___x_3860_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__5));
v___x_3861_ = lean_string_append(v___x_3859_, v___x_3860_);
v___y_3849_ = v___x_3861_;
goto v___jp_3848_;
}
else
{
lean_object* v___x_3854_; 
v___x_3854_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__3));
v___y_3849_ = v___x_3854_;
goto v___jp_3848_;
}
v___jp_3848_:
{
lean_object* v___x_3850_; lean_object* v___x_3851_; lean_object* v___x_3852_; 
v___x_3850_ = lean_string_append(v___x_3847_, v___y_3849_);
lean_dec_ref(v___y_3849_);
v___x_3851_ = lean_string_append(v___x_3850_, v___x_3840_);
v___x_3852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3852_, 0, v___x_3851_);
return v___x_3852_;
}
}
else
{
uint8_t v___x_3862_; lean_object* v___x_3863_; lean_object* v___x_3864_; lean_object* v_state_3865_; lean_object* v___x_3867_; uint8_t v_isShared_3868_; uint8_t v_isSharedCheck_3889_; 
v___x_3862_ = 0;
v___x_3863_ = lean_obj_once(&l_Lean_TagAttribute_hasTag___closed__0, &l_Lean_TagAttribute_hasTag___closed__0_once, _init_l_Lean_TagAttribute_hasTag___closed__0);
lean_inc(v_decl_3826_);
v___x_3864_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3863_, v_toEnvExtension_3829_, v_env_3825_, v_asyncMode_3843_, v_decl_3826_, v___x_3862_);
v_state_3865_ = lean_ctor_get(v___x_3864_, 1);
v_isSharedCheck_3889_ = !lean_is_exclusive(v___x_3864_);
if (v_isSharedCheck_3889_ == 0)
{
lean_object* v_unused_3890_; 
v_unused_3890_ = lean_ctor_get(v___x_3864_, 0);
lean_dec(v_unused_3890_);
v___x_3867_ = v___x_3864_;
v_isShared_3868_ = v_isSharedCheck_3889_;
goto v_resetjp_3866_;
}
else
{
lean_inc(v_state_3865_);
lean_dec(v___x_3864_);
v___x_3867_ = lean_box(0);
v_isShared_3868_ = v_isSharedCheck_3889_;
goto v_resetjp_3866_;
}
v_resetjp_3866_:
{
lean_object* v___x_3869_; 
v___x_3869_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_state_3865_, v_decl_3826_);
lean_dec(v_state_3865_);
if (!lean_is_scalar(v___x_3869_))
{
lean_object* v___x_3880_; uint8_t v_isShared_3881_; uint8_t v_isSharedCheck_3887_; 
lean_del_object(v___x_3867_);
lean_dec(v_asyncMode_3843_);
lean_dec(v_addEntryFn_3831_);
lean_dec_ref(v_toEnvExtension_3829_);
lean_dec(v_val_3827_);
lean_dec(v_decl_3826_);
lean_dec_ref(v_env_3825_);
v_isSharedCheck_3887_ = !lean_is_exclusive(v___x_3869_);
if (v_isSharedCheck_3887_ == 0)
{
lean_object* v_unused_3888_; 
v_unused_3888_ = lean_ctor_get(v___x_3869_, 0);
lean_dec(v_unused_3888_);
v___x_3880_ = v___x_3869_;
v_isShared_3881_ = v_isSharedCheck_3887_;
goto v_resetjp_3879_;
}
else
{
lean_dec(v___x_3869_);
v___x_3880_ = lean_box(0);
v_isShared_3881_ = v_isSharedCheck_3887_;
goto v_resetjp_3879_;
}
v_resetjp_3879_:
{
lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3885_; 
v___x_3882_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__6));
v___x_3883_ = lean_string_append(v_pfx_3841_, v___x_3882_);
if (v_isShared_3881_ == 0)
{
lean_ctor_set_tag(v___x_3880_, 0);
lean_ctor_set(v___x_3880_, 0, v___x_3883_);
v___x_3885_ = v___x_3880_;
goto v_reusejp_3884_;
}
else
{
lean_object* v_reuseFailAlloc_3886_; 
v_reuseFailAlloc_3886_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3886_, 0, v___x_3883_);
v___x_3885_ = v_reuseFailAlloc_3886_;
goto v_reusejp_3884_;
}
v_reusejp_3884_:
{
return v___x_3885_;
}
}
}
else
{
lean_object* v___x_3871_; 
lean_dec_ref(v_pfx_3841_);
lean_inc(v_decl_3826_);
if (v_isShared_3868_ == 0)
{
lean_ctor_set(v___x_3867_, 1, v_val_3827_);
lean_ctor_set(v___x_3867_, 0, v_decl_3826_);
v___x_3871_ = v___x_3867_;
goto v_reusejp_3870_;
}
else
{
lean_object* v_reuseFailAlloc_3878_; 
v_reuseFailAlloc_3878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3878_, 0, v_decl_3826_);
lean_ctor_set(v_reuseFailAlloc_3878_, 1, v_val_3827_);
v___x_3871_ = v_reuseFailAlloc_3878_;
goto v_reusejp_3870_;
}
v_reusejp_3870_:
{
lean_object* v___f_3872_; 
v___f_3872_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3872_, 0, v_addEntryFn_3831_);
lean_closure_set(v___f_3872_, 1, v___x_3871_);
if (v_logWrites_3844_ == 0)
{
lean_object* v___x_3873_; lean_object* v___x_3874_; 
v___x_3873_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3829_, v_env_3825_, v___f_3872_, v_asyncMode_3843_, v_decl_3826_, v___x_3845_);
lean_dec(v_asyncMode_3843_);
v___x_3874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3874_, 0, v___x_3873_);
return v___x_3874_;
}
else
{
lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; 
lean_inc_ref(v_toEnvExtension_3829_);
v___x_3875_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3829_, v_env_3825_);
lean_dec_ref(v_env_3825_);
v___x_3876_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3829_, v___x_3875_, v___f_3872_, v_asyncMode_3843_, v_decl_3826_, v___x_3845_);
lean_dec(v_asyncMode_3843_);
v___x_3877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3877_, 0, v___x_3876_);
return v___x_3877_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue(lean_object* v_00_u03b1_3901_, lean_object* v_attrs_3902_, lean_object* v_env_3903_, lean_object* v_decl_3904_, lean_object* v_val_3905_){
_start:
{
lean_object* v___x_3906_; 
v___x_3906_ = l_Lean_EnumAttributes_setValue___redArg(v_attrs_3902_, v_env_3903_, v_decl_3904_, v_val_3905_);
return v___x_3906_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; 
v___x_3908_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_3909_ = lean_st_mk_ref(v___x_3908_);
v___x_3910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3910_, 0, v___x_3909_);
return v___x_3910_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2____boxed(lean_object* v_a_3911_){
_start:
{
lean_object* v_res_3912_; 
v_res_3912_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_();
return v_res_3912_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder(lean_object* v_builderId_3915_, lean_object* v_builder_3916_){
_start:
{
lean_object* v___x_3918_; lean_object* v___x_3919_; uint8_t v___x_3920_; 
v___x_3918_ = l_Lean_attributeImplBuilderTableRef;
v___x_3919_ = lean_st_ref_get(v___x_3918_);
v___x_3920_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_3919_, v_builderId_3915_);
lean_dec(v___x_3919_);
if (v___x_3920_ == 0)
{
lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; 
v___x_3921_ = lean_st_ref_take(v___x_3918_);
v___x_3922_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v___x_3921_, v_builderId_3915_, v_builder_3916_);
v___x_3923_ = lean_st_ref_put(v___x_3918_, v___x_3922_);
v___x_3924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3924_, 0, v___x_3923_);
return v___x_3924_;
}
else
{
lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; 
lean_dec_ref(v_builder_3916_);
v___x_3925_ = ((lean_object*)(l_Lean_registerAttributeImplBuilder___closed__0));
v___x_3926_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_builderId_3915_, v___x_3920_);
v___x_3927_ = lean_string_append(v___x_3925_, v___x_3926_);
lean_dec_ref(v___x_3926_);
v___x_3928_ = ((lean_object*)(l_Lean_registerAttributeImplBuilder___closed__1));
v___x_3929_ = lean_string_append(v___x_3927_, v___x_3928_);
v___x_3930_ = lean_mk_io_user_error(v___x_3929_);
v___x_3931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3931_, 0, v___x_3930_);
return v___x_3931_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder___boxed(lean_object* v_builderId_3932_, lean_object* v_builder_3933_, lean_object* v_a_3934_){
_start:
{
lean_object* v_res_3935_; 
v_res_3935_ = l_Lean_registerAttributeImplBuilder(v_builderId_3932_, v_builder_3933_);
return v_res_3935_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(lean_object* v_e_3936_){
_start:
{
if (lean_ptr_tag(v_e_3936_) == 0)
{
lean_object* v_a_3938_; lean_object* v___x_3940_; uint8_t v_isShared_3941_; uint8_t v_isSharedCheck_3946_; 
v_a_3938_ = lean_ctor_get(v_e_3936_, 0);
v_isSharedCheck_3946_ = !lean_is_exclusive(v_e_3936_);
if (v_isSharedCheck_3946_ == 0)
{
v___x_3940_ = v_e_3936_;
v_isShared_3941_ = v_isSharedCheck_3946_;
goto v_resetjp_3939_;
}
else
{
lean_inc(v_a_3938_);
lean_dec(v_e_3936_);
v___x_3940_ = lean_box(0);
v_isShared_3941_ = v_isSharedCheck_3946_;
goto v_resetjp_3939_;
}
v_resetjp_3939_:
{
lean_object* v___x_3942_; lean_object* v___x_3944_; 
v___x_3942_ = lean_mk_io_user_error(v_a_3938_);
if (v_isShared_3941_ == 0)
{
lean_ctor_set_tag(v___x_3940_, 1);
lean_ctor_set(v___x_3940_, 0, v___x_3942_);
v___x_3944_ = v___x_3940_;
goto v_reusejp_3943_;
}
else
{
lean_object* v_reuseFailAlloc_3945_; 
v_reuseFailAlloc_3945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3945_, 0, v___x_3942_);
v___x_3944_ = v_reuseFailAlloc_3945_;
goto v_reusejp_3943_;
}
v_reusejp_3943_:
{
return v___x_3944_;
}
}
}
else
{
lean_object* v_a_3947_; lean_object* v___x_3949_; uint8_t v_isShared_3950_; uint8_t v_isSharedCheck_3954_; 
v_a_3947_ = lean_ctor_get(v_e_3936_, 0);
v_isSharedCheck_3954_ = !lean_is_exclusive(v_e_3936_);
if (v_isSharedCheck_3954_ == 0)
{
v___x_3949_ = v_e_3936_;
v_isShared_3950_ = v_isSharedCheck_3954_;
goto v_resetjp_3948_;
}
else
{
lean_inc(v_a_3947_);
lean_dec(v_e_3936_);
v___x_3949_ = lean_box(0);
v_isShared_3950_ = v_isSharedCheck_3954_;
goto v_resetjp_3948_;
}
v_resetjp_3948_:
{
lean_object* v___x_3952_; 
if (v_isShared_3950_ == 0)
{
lean_ctor_set_tag(v___x_3949_, 0);
v___x_3952_ = v___x_3949_;
goto v_reusejp_3951_;
}
else
{
lean_object* v_reuseFailAlloc_3953_; 
v_reuseFailAlloc_3953_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3953_, 0, v_a_3947_);
v___x_3952_ = v_reuseFailAlloc_3953_;
goto v_reusejp_3951_;
}
v_reusejp_3951_:
{
return v___x_3952_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg___boxed(lean_object* v_e_3955_, lean_object* v_a_3956_){
_start:
{
lean_object* v_res_3957_; 
v_res_3957_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v_e_3955_);
return v_res_3957_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(lean_object* v_00_u03b1_3958_, lean_object* v_e_3959_){
_start:
{
lean_object* v___x_3961_; 
v___x_3961_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v_e_3959_);
return v___x_3961_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___boxed(lean_object* v_00_u03b1_3962_, lean_object* v_e_3963_, lean_object* v_a_3964_){
_start:
{
lean_object* v_res_3965_; 
v_res_3965_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(v_00_u03b1_3962_, v_e_3963_);
return v_res_3965_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(lean_object* v_a_3966_, lean_object* v_x_3967_){
_start:
{
if (!lean_is_scalar(v_x_3967_))
{
lean_object* v_key_3969_; lean_object* v_value_3970_; lean_object* v_tail_3971_; uint8_t v___x_3972_; 
v_key_3969_ = lean_ctor_get(v_x_3967_, 0);
v_value_3970_ = lean_ctor_get(v_x_3967_, 1);
v_tail_3971_ = lean_ctor_get(v_x_3967_, 2);
v___x_3972_ = lean_name_eq(v_key_3969_, v_a_3966_);
if (v___x_3972_ == 0)
{
v_x_3967_ = v_tail_3971_;
goto _start;
}
else
{
lean_object* v___x_3974_; 
lean_inc(v_value_3970_);
v___x_3974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3974_, 0, v_value_3970_);
return v___x_3974_;
}
}
else
{
lean_object* v___x_3968_; 
v___x_3968_ = lean_box(0);
return v___x_3968_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg___boxed(lean_object* v_a_3975_, lean_object* v_x_3976_){
_start:
{
lean_object* v_res_3977_; 
v_res_3977_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3975_, v_x_3976_);
lean_dec(v_x_3976_);
lean_dec(v_a_3975_);
return v_res_3977_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(lean_object* v_m_3978_, lean_object* v_a_3979_){
_start:
{
lean_object* v_buckets_3980_; lean_object* v___x_3981_; uint64_t v___y_3983_; 
v_buckets_3980_ = lean_ctor_get(v_m_3978_, 1);
v___x_3981_ = lean_array_get_size(v_buckets_3980_);
if (lean_obj_tag(v_a_3979_) == 0)
{
uint64_t v___x_3997_; 
v___x_3997_ = 1723ULL;
v___y_3983_ = v___x_3997_;
goto v___jp_3982_;
}
else
{
uint64_t v_hash_3998_; 
v_hash_3998_ = lean_ctor_get_uint64(v_a_3979_, sizeof(void*)*2);
v___y_3983_ = v_hash_3998_;
goto v___jp_3982_;
}
v___jp_3982_:
{
uint64_t v___x_3984_; uint64_t v___x_3985_; uint64_t v_fold_3986_; uint64_t v___x_3987_; uint64_t v___x_3988_; uint64_t v___x_3989_; size_t v___x_3990_; size_t v___x_3991_; size_t v___x_3992_; size_t v___x_3993_; size_t v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; 
v___x_3984_ = 32ULL;
v___x_3985_ = lean_uint64_shift_right(v___y_3983_, v___x_3984_);
v_fold_3986_ = lean_uint64_xor(v___y_3983_, v___x_3985_);
v___x_3987_ = 16ULL;
v___x_3988_ = lean_uint64_shift_right(v_fold_3986_, v___x_3987_);
v___x_3989_ = lean_uint64_xor(v_fold_3986_, v___x_3988_);
v___x_3990_ = lean_uint64_to_usize(v___x_3989_);
v___x_3991_ = lean_usize_of_nat(v___x_3981_);
v___x_3992_ = ((size_t)1ULL);
v___x_3993_ = lean_usize_sub(v___x_3991_, v___x_3992_);
v___x_3994_ = lean_usize_land(v___x_3990_, v___x_3993_);
v___x_3995_ = lean_array_uget_borrowed(v_buckets_3980_, v___x_3994_);
v___x_3996_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3979_, v___x_3995_);
return v___x_3996_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg___boxed(lean_object* v_m_3999_, lean_object* v_a_4000_){
_start:
{
lean_object* v_res_4001_; 
v_res_4001_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_m_3999_, v_a_4000_);
lean_dec(v_a_4000_);
lean_dec_ref(v_m_3999_);
return v_res_4001_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry(lean_object* v_e_4003_){
_start:
{
lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v_builderId_4007_; lean_object* v_ref_4008_; lean_object* v_args_4009_; lean_object* v___x_4010_; 
v___x_4005_ = l_Lean_attributeImplBuilderTableRef;
v___x_4006_ = lean_st_ref_get(v___x_4005_);
v_builderId_4007_ = lean_ctor_get(v_e_4003_, 0);
lean_inc(v_builderId_4007_);
v_ref_4008_ = lean_ctor_get(v_e_4003_, 1);
lean_inc(v_ref_4008_);
v_args_4009_ = lean_ctor_get(v_e_4003_, 2);
lean_inc(v_args_4009_);
lean_dec_ref(v_e_4003_);
v___x_4010_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v___x_4006_, v_builderId_4007_);
lean_dec(v___x_4006_);
if (!lean_is_scalar(v___x_4010_))
{
lean_object* v_val_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; 
lean_dec(v_builderId_4007_);
v_val_4019_ = lean_ctor_get(v___x_4010_, 0);
lean_inc(v_val_4019_);
lean_dec_ref_known(v___x_4010_, 1);
v___x_4020_ = lean_apply_2(v_val_4019_, v_ref_4008_, v_args_4009_);
v___x_4021_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v___x_4020_);
return v___x_4021_;
}
else
{
lean_object* v___x_4011_; uint8_t v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; 
lean_dec(v_args_4009_);
lean_dec(v_ref_4008_);
v___x_4011_ = ((lean_object*)(l_Lean_mkAttributeImplOfEntry___closed__0));
v___x_4012_ = 1;
v___x_4013_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_builderId_4007_, v___x_4012_);
v___x_4014_ = lean_string_append(v___x_4011_, v___x_4013_);
lean_dec_ref(v___x_4013_);
v___x_4015_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4016_ = lean_string_append(v___x_4014_, v___x_4015_);
v___x_4017_ = lean_mk_io_user_error(v___x_4016_);
v___x_4018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4018_, 0, v___x_4017_);
return v___x_4018_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry___boxed(lean_object* v_e_4022_, lean_object* v_a_4023_){
_start:
{
lean_object* v_res_4024_; 
v_res_4024_ = l_Lean_mkAttributeImplOfEntry(v_e_4022_);
return v_res_4024_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(lean_object* v_00_u03b2_4025_, lean_object* v_m_4026_, lean_object* v_a_4027_){
_start:
{
lean_object* v___x_4028_; 
v___x_4028_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_m_4026_, v_a_4027_);
return v___x_4028_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___boxed(lean_object* v_00_u03b2_4029_, lean_object* v_m_4030_, lean_object* v_a_4031_){
_start:
{
lean_object* v_res_4032_; 
v_res_4032_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(v_00_u03b2_4029_, v_m_4030_, v_a_4031_);
lean_dec(v_a_4031_);
lean_dec_ref(v_m_4030_);
return v_res_4032_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(lean_object* v_00_u03b2_4033_, lean_object* v_a_4034_, lean_object* v_x_4035_){
_start:
{
lean_object* v___x_4036_; 
v___x_4036_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_4034_, v_x_4035_);
return v___x_4036_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4037_, lean_object* v_a_4038_, lean_object* v_x_4039_){
_start:
{
lean_object* v_res_4040_; 
v_res_4040_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(v_00_u03b2_4037_, v_a_4038_, v_x_4039_);
lean_dec(v_x_4039_);
lean_dec(v_a_4038_);
return v_res_4040_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState_default___closed__0(void){
_start:
{
lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; 
v___x_4041_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_4042_ = lean_box(0);
v___x_4043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4043_, 0, v___x_4042_);
lean_ctor_set(v___x_4043_, 1, v___x_4041_);
return v___x_4043_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState_default(void){
_start:
{
lean_object* v___x_4044_; 
v___x_4044_ = lean_obj_once(&l_Lean_instInhabitedAttributeExtensionState_default___closed__0, &l_Lean_instInhabitedAttributeExtensionState_default___closed__0_once, _init_l_Lean_instInhabitedAttributeExtensionState_default___closed__0);
return v___x_4044_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState(void){
_start:
{
lean_object* v___x_4045_; 
v___x_4045_ = l_Lean_instInhabitedAttributeExtensionState_default;
return v___x_4045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial(){
_start:
{
lean_object* v___x_4047_; lean_object* v___x_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___x_4051_; 
v___x_4047_ = l_Lean_attributeMapRef;
v___x_4048_ = lean_st_ref_get(v___x_4047_);
v___x_4049_ = lean_box(0);
v___x_4050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4050_, 0, v___x_4049_);
lean_ctor_set(v___x_4050_, 1, v___x_4048_);
v___x_4051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4051_, 0, v___x_4050_);
return v___x_4051_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed(lean_object* v_a_4052_){
_start:
{
lean_object* v_res_4053_; 
v_res_4053_ = l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial();
return v_res_4053_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe(lean_object* v_env_4059_, lean_object* v_opts_4060_, lean_object* v_declName_4061_){
_start:
{
uint8_t v___x_4064_; lean_object* v___x_4065_; 
v___x_4064_ = 0;
v___x_4065_ = l_Lean_Environment_find_x3f(v_env_4059_, v_declName_4061_, v___x_4064_);
if (!lean_is_scalar(v___x_4065_))
{
lean_object* v_val_4073_; lean_object* v___x_4074_; 
v_val_4073_ = lean_ctor_get(v___x_4065_, 0);
lean_inc(v_val_4073_);
lean_dec_ref_known(v___x_4065_, 1);
v___x_4074_ = l_Lean_ConstantInfo_type(v_val_4073_);
lean_dec(v_val_4073_);
if (lean_ptr_tag(v___x_4074_) == 4)
{
lean_object* v_declName_4075_; 
v_declName_4075_ = lean_ctor_get(v___x_4074_, 0);
lean_inc(v_declName_4075_);
lean_dec_ref_known(v___x_4074_, 2);
if (lean_obj_tag(v_declName_4075_) == 1)
{
lean_object* v_pre_4076_; 
v_pre_4076_ = lean_ctor_get(v_declName_4075_, 0);
lean_inc(v_pre_4076_);
if (lean_obj_tag(v_pre_4076_) == 1)
{
lean_object* v_pre_4077_; 
v_pre_4077_ = lean_ctor_get(v_pre_4076_, 0);
if (lean_obj_tag(v_pre_4077_) == 0)
{
lean_object* v_str_4078_; lean_object* v_str_4079_; lean_object* v___x_4080_; uint8_t v___x_4081_; 
v_str_4078_ = lean_ctor_get(v_declName_4075_, 1);
lean_inc_ref(v_str_4078_);
lean_dec_ref_known(v_declName_4075_, 2);
v_str_4079_ = lean_ctor_get(v_pre_4076_, 1);
lean_inc_ref(v_str_4079_);
lean_dec_ref_known(v_pre_4076_, 2);
v___x_4080_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__0));
v___x_4081_ = lean_string_dec_eq(v_str_4079_, v___x_4080_);
lean_dec_ref(v_str_4079_);
if (v___x_4081_ == 0)
{
lean_dec_ref(v_str_4078_);
lean_dec(v_declName_4061_);
goto v___jp_4062_;
}
else
{
lean_object* v___x_4082_; uint8_t v___x_4083_; 
v___x_4082_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__3));
v___x_4083_ = lean_string_dec_eq(v_str_4078_, v___x_4082_);
lean_dec_ref(v_str_4078_);
if (v___x_4083_ == 0)
{
lean_dec(v_declName_4061_);
goto v___jp_4062_;
}
else
{
lean_object* v___x_4084_; 
v___x_4084_ = l_Lean_Environment_evalConst___redArg(v_env_4059_, v_opts_4060_, v_declName_4061_, v___x_4083_);
lean_dec(v_declName_4061_);
return v___x_4084_;
}
}
}
else
{
lean_dec_ref_known(v_pre_4076_, 2);
lean_dec_ref_known(v_declName_4075_, 2);
lean_dec(v_declName_4061_);
goto v___jp_4062_;
}
}
else
{
lean_dec_ref_known(v_declName_4075_, 2);
lean_dec(v_pre_4076_);
lean_dec(v_declName_4061_);
goto v___jp_4062_;
}
}
else
{
lean_dec(v_declName_4075_);
lean_dec(v_declName_4061_);
goto v___jp_4062_;
}
}
else
{
lean_dec_ref(v___x_4074_);
lean_dec(v_declName_4061_);
goto v___jp_4062_;
}
}
else
{
lean_object* v___x_4066_; uint8_t v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; lean_object* v___x_4072_; 
v___x_4066_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__2));
v___x_4067_ = 1;
v___x_4068_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_4061_, v___x_4067_);
v___x_4069_ = lean_string_append(v___x_4066_, v___x_4068_);
lean_dec_ref(v___x_4068_);
v___x_4070_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4071_ = lean_string_append(v___x_4069_, v___x_4070_);
v___x_4072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4072_, 0, v___x_4071_);
return v___x_4072_;
}
v___jp_4062_:
{
lean_object* v___x_4063_; 
v___x_4063_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__1));
return v___x_4063_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___boxed(lean_object* v_env_4085_, lean_object* v_opts_4086_, lean_object* v_declName_4087_){
_start:
{
lean_object* v_res_4088_; 
v_res_4088_ = l_Lean_mkAttributeImplOfConstantUnsafe(v_env_4085_, v_opts_4086_, v_declName_4087_);
lean_dec_ref(v_opts_4086_);
lean_dec_ref(v_env_4085_);
return v_res_4088_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(lean_object* v_as_4089_, size_t v_i_4090_, size_t v_stop_4091_, lean_object* v_b_4092_){
_start:
{
uint8_t v___x_4094_; 
v___x_4094_ = lean_usize_dec_eq(v_i_4090_, v_stop_4091_);
if (v___x_4094_ == 0)
{
lean_object* v___x_4095_; lean_object* v___x_4096_; 
v___x_4095_ = lean_array_uget_borrowed(v_as_4089_, v_i_4090_);
lean_inc(v___x_4095_);
v___x_4096_ = l_Lean_mkAttributeImplOfEntry(v___x_4095_);
if (lean_ptr_tag(v___x_4096_) == 0)
{
lean_object* v_a_4097_; lean_object* v_toAttributeImplCore_4098_; lean_object* v_name_4099_; lean_object* v___x_4100_; size_t v___x_4101_; size_t v___x_4102_; 
v_a_4097_ = lean_ctor_get(v___x_4096_, 0);
lean_inc(v_a_4097_);
lean_dec_ref_known(v___x_4096_, 1);
v_toAttributeImplCore_4098_ = lean_ctor_get(v_a_4097_, 0);
v_name_4099_ = lean_ctor_get(v_toAttributeImplCore_4098_, 1);
lean_inc(v_name_4099_);
v___x_4100_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_b_4092_, v_name_4099_, v_a_4097_);
v___x_4101_ = ((size_t)1ULL);
v___x_4102_ = lean_usize_add(v_i_4090_, v___x_4101_);
v_i_4090_ = v___x_4102_;
v_b_4092_ = v___x_4100_;
goto _start;
}
else
{
lean_object* v_a_4104_; lean_object* v___x_4106_; uint8_t v_isShared_4107_; uint8_t v_isSharedCheck_4111_; 
lean_dec_ref(v_b_4092_);
v_a_4104_ = lean_ctor_get(v___x_4096_, 0);
v_isSharedCheck_4111_ = !lean_is_exclusive(v___x_4096_);
if (v_isSharedCheck_4111_ == 0)
{
v___x_4106_ = v___x_4096_;
v_isShared_4107_ = v_isSharedCheck_4111_;
goto v_resetjp_4105_;
}
else
{
lean_inc(v_a_4104_);
lean_dec(v___x_4096_);
v___x_4106_ = lean_box(0);
v_isShared_4107_ = v_isSharedCheck_4111_;
goto v_resetjp_4105_;
}
v_resetjp_4105_:
{
lean_object* v___x_4109_; 
if (v_isShared_4107_ == 0)
{
v___x_4109_ = v___x_4106_;
goto v_reusejp_4108_;
}
else
{
lean_object* v_reuseFailAlloc_4110_; 
v_reuseFailAlloc_4110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4110_, 0, v_a_4104_);
v___x_4109_ = v_reuseFailAlloc_4110_;
goto v_reusejp_4108_;
}
v_reusejp_4108_:
{
return v___x_4109_;
}
}
}
}
else
{
lean_object* v___x_4112_; 
v___x_4112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4112_, 0, v_b_4092_);
return v___x_4112_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg___boxed(lean_object* v_as_4113_, lean_object* v_i_4114_, lean_object* v_stop_4115_, lean_object* v_b_4116_, lean_object* v___y_4117_){
_start:
{
size_t v_i_boxed_4118_; size_t v_stop_boxed_4119_; lean_object* v_res_4120_; 
v_i_boxed_4118_ = lean_unbox_usize(v_i_4114_);
lean_dec(v_i_4114_);
v_stop_boxed_4119_ = lean_unbox_usize(v_stop_4115_);
lean_dec(v_stop_4115_);
v_res_4120_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v_as_4113_, v_i_boxed_4118_, v_stop_boxed_4119_, v_b_4116_);
lean_dec_ref(v_as_4113_);
return v_res_4120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(lean_object* v_as_4121_, size_t v_i_4122_, size_t v_stop_4123_, lean_object* v_b_4124_, lean_object* v___y_4125_){
_start:
{
lean_object* v_a_4128_; uint8_t v___x_4132_; 
v___x_4132_ = lean_usize_dec_eq(v_i_4122_, v_stop_4123_);
if (v___x_4132_ == 0)
{
lean_object* v___x_4133_; lean_object* v___x_4134_; lean_object* v___x_4135_; uint8_t v___x_4136_; 
v___x_4133_ = lean_array_uget_borrowed(v_as_4121_, v_i_4122_);
v___x_4134_ = lean_unsigned_to_nat(0u);
v___x_4135_ = lean_array_get_size(v___x_4133_);
v___x_4136_ = lean_nat_dec_lt(v___x_4134_, v___x_4135_);
if (v___x_4136_ == 0)
{
v_a_4128_ = v_b_4124_;
goto v___jp_4127_;
}
else
{
size_t v___x_4137_; size_t v___x_4138_; lean_object* v___x_4139_; 
v___x_4137_ = ((size_t)0ULL);
v___x_4138_ = lean_usize_of_nat(v___x_4135_);
v___x_4139_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v___x_4133_, v___x_4137_, v___x_4138_, v_b_4124_);
if (lean_ptr_tag(v___x_4139_) == 0)
{
lean_object* v_a_4140_; 
v_a_4140_ = lean_ctor_get(v___x_4139_, 0);
lean_inc(v_a_4140_);
lean_dec_ref_known(v___x_4139_, 1);
v_a_4128_ = v_a_4140_;
goto v___jp_4127_;
}
else
{
return v___x_4139_;
}
}
}
else
{
lean_object* v___x_4141_; 
v___x_4141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4141_, 0, v_b_4124_);
return v___x_4141_;
}
v___jp_4127_:
{
size_t v___x_4129_; size_t v___x_4130_; 
v___x_4129_ = ((size_t)1ULL);
v___x_4130_ = lean_usize_add(v_i_4122_, v___x_4129_);
v_i_4122_ = v___x_4130_;
v_b_4124_ = v_a_4128_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1___boxed(lean_object* v_as_4142_, lean_object* v_i_4143_, lean_object* v_stop_4144_, lean_object* v_b_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_){
_start:
{
size_t v_i_boxed_4148_; size_t v_stop_boxed_4149_; lean_object* v_res_4150_; 
v_i_boxed_4148_ = lean_unbox_usize(v_i_4143_);
lean_dec(v_i_4143_);
v_stop_boxed_4149_ = lean_unbox_usize(v_stop_4144_);
lean_dec(v_stop_4144_);
v_res_4150_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(v_as_4142_, v_i_boxed_4148_, v_stop_boxed_4149_, v_b_4145_, v___y_4146_);
lean_dec_ref(v___y_4146_);
lean_dec_ref(v_as_4142_);
return v_res_4150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(lean_object* v_es_4151_, lean_object* v_a_4152_){
_start:
{
lean_object* v_a_4155_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; uint8_t v___x_4163_; 
v___x_4159_ = l_Lean_attributeMapRef;
v___x_4160_ = lean_st_ref_get(v___x_4159_);
v___x_4161_ = lean_unsigned_to_nat(0u);
v___x_4162_ = lean_array_get_size(v_es_4151_);
v___x_4163_ = lean_nat_dec_lt(v___x_4161_, v___x_4162_);
if (v___x_4163_ == 0)
{
v_a_4155_ = v___x_4160_;
goto v___jp_4154_;
}
else
{
size_t v___x_4164_; size_t v___x_4165_; lean_object* v___x_4166_; 
v___x_4164_ = ((size_t)0ULL);
v___x_4165_ = lean_usize_of_nat(v___x_4162_);
v___x_4166_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(v_es_4151_, v___x_4164_, v___x_4165_, v___x_4160_, v_a_4152_);
if (lean_ptr_tag(v___x_4166_) == 0)
{
lean_object* v_a_4167_; 
v_a_4167_ = lean_ctor_get(v___x_4166_, 0);
lean_inc(v_a_4167_);
lean_dec_ref_known(v___x_4166_, 1);
v_a_4155_ = v_a_4167_;
goto v___jp_4154_;
}
else
{
lean_object* v_a_4168_; lean_object* v___x_4170_; uint8_t v_isShared_4171_; uint8_t v_isSharedCheck_4175_; 
v_a_4168_ = lean_ctor_get(v___x_4166_, 0);
v_isSharedCheck_4175_ = !lean_is_exclusive(v___x_4166_);
if (v_isSharedCheck_4175_ == 0)
{
v___x_4170_ = v___x_4166_;
v_isShared_4171_ = v_isSharedCheck_4175_;
goto v_resetjp_4169_;
}
else
{
lean_inc(v_a_4168_);
lean_dec(v___x_4166_);
v___x_4170_ = lean_box(0);
v_isShared_4171_ = v_isSharedCheck_4175_;
goto v_resetjp_4169_;
}
v_resetjp_4169_:
{
lean_object* v___x_4173_; 
if (v_isShared_4171_ == 0)
{
v___x_4173_ = v___x_4170_;
goto v_reusejp_4172_;
}
else
{
lean_object* v_reuseFailAlloc_4174_; 
v_reuseFailAlloc_4174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4174_, 0, v_a_4168_);
v___x_4173_ = v_reuseFailAlloc_4174_;
goto v_reusejp_4172_;
}
v_reusejp_4172_:
{
return v___x_4173_;
}
}
}
}
v___jp_4154_:
{
lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; 
v___x_4156_ = lean_box(0);
v___x_4157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4157_, 0, v___x_4156_);
lean_ctor_set(v___x_4157_, 1, v_a_4155_);
v___x_4158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4158_, 0, v___x_4157_);
return v___x_4158_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported___boxed(lean_object* v_es_4176_, lean_object* v_a_4177_, lean_object* v_a_4178_){
_start:
{
lean_object* v_res_4179_; 
v_res_4179_ = l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(v_es_4176_, v_a_4177_);
lean_dec_ref(v_a_4177_);
lean_dec_ref(v_es_4176_);
return v_res_4179_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(lean_object* v_as_4180_, size_t v_i_4181_, size_t v_stop_4182_, lean_object* v_b_4183_, lean_object* v___y_4184_){
_start:
{
lean_object* v___x_4186_; 
v___x_4186_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v_as_4180_, v_i_4181_, v_stop_4182_, v_b_4183_);
return v___x_4186_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___boxed(lean_object* v_as_4187_, lean_object* v_i_4188_, lean_object* v_stop_4189_, lean_object* v_b_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_){
_start:
{
size_t v_i_boxed_4193_; size_t v_stop_boxed_4194_; lean_object* v_res_4195_; 
v_i_boxed_4193_ = lean_unbox_usize(v_i_4188_);
lean_dec(v_i_4188_);
v_stop_boxed_4194_ = lean_unbox_usize(v_stop_4189_);
lean_dec(v_stop_4189_);
v_res_4195_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(v_as_4187_, v_i_boxed_4193_, v_stop_boxed_4194_, v_b_4190_, v___y_4191_);
lean_dec_ref(v___y_4191_);
lean_dec_ref(v_as_4187_);
return v_res_4195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_addAttrEntry(lean_object* v_s_4196_, lean_object* v_e_4197_){
_start:
{
lean_object* v_snd_4198_; lean_object* v_toAttributeImplCore_4199_; lean_object* v_fst_4200_; lean_object* v___x_4202_; uint8_t v_isShared_4203_; uint8_t v_isSharedCheck_4218_; 
v_snd_4198_ = lean_ctor_get(v_e_4197_, 1);
lean_inc(v_snd_4198_);
v_toAttributeImplCore_4199_ = lean_ctor_get(v_snd_4198_, 0);
v_fst_4200_ = lean_ctor_get(v_e_4197_, 0);
v_isSharedCheck_4218_ = !lean_is_exclusive(v_e_4197_);
if (v_isSharedCheck_4218_ == 0)
{
lean_object* v_unused_4219_; 
v_unused_4219_ = lean_ctor_get(v_e_4197_, 1);
lean_dec(v_unused_4219_);
v___x_4202_ = v_e_4197_;
v_isShared_4203_ = v_isSharedCheck_4218_;
goto v_resetjp_4201_;
}
else
{
lean_inc(v_fst_4200_);
lean_dec(v_e_4197_);
v___x_4202_ = lean_box(0);
v_isShared_4203_ = v_isSharedCheck_4218_;
goto v_resetjp_4201_;
}
v_resetjp_4201_:
{
lean_object* v_newEntries_4204_; lean_object* v_map_4205_; lean_object* v___x_4207_; uint8_t v_isShared_4208_; uint8_t v_isSharedCheck_4217_; 
v_newEntries_4204_ = lean_ctor_get(v_s_4196_, 0);
v_map_4205_ = lean_ctor_get(v_s_4196_, 1);
v_isSharedCheck_4217_ = !lean_is_exclusive(v_s_4196_);
if (v_isSharedCheck_4217_ == 0)
{
v___x_4207_ = v_s_4196_;
v_isShared_4208_ = v_isSharedCheck_4217_;
goto v_resetjp_4206_;
}
else
{
lean_inc(v_map_4205_);
lean_inc(v_newEntries_4204_);
lean_dec(v_s_4196_);
v___x_4207_ = lean_box(0);
v_isShared_4208_ = v_isSharedCheck_4217_;
goto v_resetjp_4206_;
}
v_resetjp_4206_:
{
lean_object* v_name_4209_; lean_object* v___x_4211_; 
v_name_4209_ = lean_ctor_get(v_toAttributeImplCore_4199_, 1);
lean_inc(v_name_4209_);
if (v_isShared_4203_ == 0)
{
lean_ctor_set_tag(v___x_4202_, 1);
lean_ctor_set(v___x_4202_, 1, v_newEntries_4204_);
v___x_4211_ = v___x_4202_;
goto v_reusejp_4210_;
}
else
{
lean_object* v_reuseFailAlloc_4216_; 
v_reuseFailAlloc_4216_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4216_, 0, v_fst_4200_);
lean_ctor_set(v_reuseFailAlloc_4216_, 1, v_newEntries_4204_);
v___x_4211_ = v_reuseFailAlloc_4216_;
goto v_reusejp_4210_;
}
v_reusejp_4210_:
{
lean_object* v___x_4212_; lean_object* v___x_4214_; 
v___x_4212_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_map_4205_, v_name_4209_, v_snd_4198_);
if (v_isShared_4208_ == 0)
{
lean_ctor_set(v___x_4207_, 1, v___x_4212_);
lean_ctor_set(v___x_4207_, 0, v___x_4211_);
v___x_4214_ = v___x_4207_;
goto v_reusejp_4213_;
}
else
{
lean_object* v_reuseFailAlloc_4215_; 
v_reuseFailAlloc_4215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4215_, 0, v___x_4211_);
lean_ctor_set(v_reuseFailAlloc_4215_, 1, v___x_4212_);
v___x_4214_ = v_reuseFailAlloc_4215_;
goto v_reusejp_4213_;
}
v_reusejp_4213_:
{
return v___x_4214_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_x_4220_, lean_object* v_s_4221_){
_start:
{
lean_object* v_newEntries_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; 
v_newEntries_4222_ = lean_ctor_get(v_s_4221_, 0);
lean_inc(v_newEntries_4222_);
lean_dec_ref(v_s_4221_);
v___x_4223_ = l_List_reverse___redArg(v_newEntries_4222_);
v___x_4224_ = lean_array_mk(v___x_4223_);
lean_inc_ref_n(v___x_4224_, 2);
v___x_4225_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4225_, 0, v___x_4224_);
lean_ctor_set(v___x_4225_, 1, v___x_4224_);
lean_ctor_set(v___x_4225_, 2, v___x_4224_);
return v___x_4225_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object* v_x_4226_, lean_object* v_s_4227_){
_start:
{
lean_object* v_res_4228_; 
v_res_4228_ = l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(v_x_4226_, v_s_4227_);
lean_dec_ref(v_x_4226_);
return v_res_4228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_s_4229_){
_start:
{
lean_object* v_newEntries_4230_; lean_object* v___x_4232_; uint8_t v_isShared_4233_; uint8_t v_isSharedCheck_4241_; 
v_newEntries_4230_ = lean_ctor_get(v_s_4229_, 0);
v_isSharedCheck_4241_ = !lean_is_exclusive(v_s_4229_);
if (v_isSharedCheck_4241_ == 0)
{
lean_object* v_unused_4242_; 
v_unused_4242_ = lean_ctor_get(v_s_4229_, 1);
lean_dec(v_unused_4242_);
v___x_4232_ = v_s_4229_;
v_isShared_4233_ = v_isSharedCheck_4241_;
goto v_resetjp_4231_;
}
else
{
lean_inc(v_newEntries_4230_);
lean_dec(v_s_4229_);
v___x_4232_ = lean_box(0);
v_isShared_4233_ = v_isSharedCheck_4241_;
goto v_resetjp_4231_;
}
v_resetjp_4231_:
{
lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4239_; 
v___x_4234_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__2___closed__4));
v___x_4235_ = l_List_lengthTR___redArg(v_newEntries_4230_);
lean_dec(v_newEntries_4230_);
v___x_4236_ = l_Nat_reprFast(v___x_4235_);
lean_dec(v___x_4235_);
v___x_4237_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4237_, 0, v___x_4236_);
if (v_isShared_4233_ == 0)
{
lean_ctor_set_tag(v___x_4232_, 5);
lean_ctor_set(v___x_4232_, 1, v___x_4237_);
lean_ctor_set(v___x_4232_, 0, v___x_4234_);
v___x_4239_ = v___x_4232_;
goto v_reusejp_4238_;
}
else
{
lean_object* v_reuseFailAlloc_4240_; 
v_reuseFailAlloc_4240_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4240_, 0, v___x_4234_);
lean_ctor_set(v_reuseFailAlloc_4240_, 1, v___x_4237_);
v___x_4239_ = v_reuseFailAlloc_4240_;
goto v_reusejp_4238_;
}
v_reusejp_4238_:
{
return v___x_4239_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_s_4243_){
_start:
{
lean_object* v_newEntries_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; 
v_newEntries_4244_ = lean_ctor_get(v_s_4243_, 0);
lean_inc(v_newEntries_4244_);
lean_dec_ref(v_s_4243_);
v___x_4245_ = l_List_reverse___redArg(v_newEntries_4244_);
v___x_4246_ = lean_array_mk(v___x_4245_);
return v___x_4246_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; lean_object* v___f_4259_; lean_object* v___f_4260_; lean_object* v___x_4261_; lean_object* v___x_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; lean_object* v___x_4265_; 
v___x_4256_ = 0;
v___x_4257_ = lean_box(0);
v___x_4258_ = lean_box(2);
v___f_4259_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___f_4260_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4261_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__6_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4262_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__5_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4263_ = lean_alloc_closure((void*)(l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed), 1, 0);
v___x_4264_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__4_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4265_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_4265_, 0, v___x_4264_);
lean_ctor_set(v___x_4265_, 1, v___x_4263_);
lean_ctor_set(v___x_4265_, 2, v___x_4262_);
lean_ctor_set(v___x_4265_, 3, v___x_4261_);
lean_ctor_set(v___x_4265_, 4, v___f_4260_);
lean_ctor_set(v___x_4265_, 5, v___f_4259_);
lean_ctor_set(v___x_4265_, 6, v___x_4258_);
lean_ctor_set(v___x_4265_, 7, v___x_4257_);
lean_ctor_set_uint8(v___x_4265_, sizeof(void*)*8, v___x_4256_);
lean_ctor_set_uint8(v___x_4265_, sizeof(void*)*8 + 1, v___x_4256_);
return v___x_4265_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; 
v___f_4266_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4267_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_);
v___x_4268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4268_, 0, v___x_4267_);
lean_ctor_set(v___x_4268_, 1, v___f_4266_);
return v___x_4268_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4270_; lean_object* v___x_4271_; 
v___x_4270_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_);
v___x_4271_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_4270_);
return v___x_4271_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object* v_a_4272_){
_start:
{
lean_object* v_res_4273_; 
v_res_4273_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_();
return v_res_4273_;
}
}
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute(lean_object* v_n_4274_){
_start:
{
lean_object* v___x_4276_; lean_object* v___x_4277_; uint8_t v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; 
v___x_4276_ = l_Lean_attributeMapRef;
v___x_4277_ = lean_st_ref_get(v___x_4276_);
v___x_4278_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_4277_, v_n_4274_);
lean_dec(v___x_4277_);
v___x_4279_ = lean_box(v___x_4278_);
v___x_4280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4280_, 0, v___x_4279_);
return v___x_4280_;
}
}
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute___boxed(lean_object* v_n_4281_, lean_object* v_a_4282_){
_start:
{
lean_object* v_res_4283_; 
v_res_4283_ = l_Lean_isBuiltinAttribute(v_n_4281_);
lean_dec(v_n_4281_);
return v_res_4283_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(lean_object* v_x_4284_, lean_object* v_x_4285_){
_start:
{
if (!lean_is_scalar(v_x_4285_))
{
lean_object* v_key_4286_; lean_object* v_tail_4287_; lean_object* v___x_4288_; 
v_key_4286_ = lean_ctor_get(v_x_4285_, 0);
v_tail_4287_ = lean_ctor_get(v_x_4285_, 2);
lean_inc(v_key_4286_);
v___x_4288_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4288_, 0, v_key_4286_);
lean_ctor_set(v___x_4288_, 1, v_x_4284_);
v_x_4284_ = v___x_4288_;
v_x_4285_ = v_tail_4287_;
goto _start;
}
else
{
return v_x_4284_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0___boxed(lean_object* v_x_4290_, lean_object* v_x_4291_){
_start:
{
lean_object* v_res_4292_; 
v_res_4292_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(v_x_4290_, v_x_4291_);
lean_dec(v_x_4291_);
return v_res_4292_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(lean_object* v_as_4293_, size_t v_i_4294_, size_t v_stop_4295_, lean_object* v_b_4296_){
_start:
{
uint8_t v___x_4297_; 
v___x_4297_ = lean_usize_dec_eq(v_i_4294_, v_stop_4295_);
if (v___x_4297_ == 0)
{
lean_object* v___x_4298_; lean_object* v___x_4299_; size_t v___x_4300_; size_t v___x_4301_; 
v___x_4298_ = lean_array_uget_borrowed(v_as_4293_, v_i_4294_);
v___x_4299_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(v_b_4296_, v___x_4298_);
v___x_4300_ = ((size_t)1ULL);
v___x_4301_ = lean_usize_add(v_i_4294_, v___x_4300_);
v_i_4294_ = v___x_4301_;
v_b_4296_ = v___x_4299_;
goto _start;
}
else
{
return v_b_4296_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1___boxed(lean_object* v_as_4303_, lean_object* v_i_4304_, lean_object* v_stop_4305_, lean_object* v_b_4306_){
_start:
{
size_t v_i_boxed_4307_; size_t v_stop_boxed_4308_; lean_object* v_res_4309_; 
v_i_boxed_4307_ = lean_unbox_usize(v_i_4304_);
lean_dec(v_i_4304_);
v_stop_boxed_4308_ = lean_unbox_usize(v_stop_4305_);
lean_dec(v_stop_4305_);
v_res_4309_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_as_4303_, v_i_boxed_4307_, v_stop_boxed_4308_, v_b_4306_);
lean_dec_ref(v_as_4303_);
return v_res_4309_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames(){
_start:
{
lean_object* v___x_4311_; lean_object* v___x_4312_; lean_object* v_buckets_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; uint8_t v___x_4317_; 
v___x_4311_ = l_Lean_attributeMapRef;
v___x_4312_ = lean_st_ref_get(v___x_4311_);
v_buckets_4313_ = lean_ctor_get(v___x_4312_, 1);
lean_inc_ref(v_buckets_4313_);
lean_dec(v___x_4312_);
v___x_4314_ = lean_box(0);
v___x_4315_ = lean_unsigned_to_nat(0u);
v___x_4316_ = lean_array_get_size(v_buckets_4313_);
v___x_4317_ = lean_nat_dec_lt(v___x_4315_, v___x_4316_);
if (v___x_4317_ == 0)
{
lean_object* v___x_4318_; 
lean_dec_ref(v_buckets_4313_);
v___x_4318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4318_, 0, v___x_4314_);
return v___x_4318_;
}
else
{
size_t v___x_4319_; size_t v___x_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; 
v___x_4319_ = ((size_t)0ULL);
v___x_4320_ = lean_usize_of_nat(v___x_4316_);
v___x_4321_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_buckets_4313_, v___x_4319_, v___x_4320_, v___x_4314_);
lean_dec_ref(v_buckets_4313_);
v___x_4322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4322_, 0, v___x_4321_);
return v___x_4322_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames___boxed(lean_object* v_a_4323_){
_start:
{
lean_object* v_res_4324_; 
v_res_4324_ = l_Lean_getBuiltinAttributeNames();
return v_res_4324_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl(lean_object* v_attrName_4326_){
_start:
{
lean_object* v___x_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; 
v___x_4328_ = l_Lean_attributeMapRef;
v___x_4329_ = lean_st_ref_get(v___x_4328_);
v___x_4330_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v___x_4329_, v_attrName_4326_);
lean_dec(v___x_4329_);
if (!lean_is_scalar(v___x_4330_))
{
lean_object* v_val_4339_; lean_object* v___x_4341_; uint8_t v_isShared_4342_; uint8_t v_isSharedCheck_4346_; 
lean_dec(v_attrName_4326_);
v_val_4339_ = lean_ctor_get(v___x_4330_, 0);
v_isSharedCheck_4346_ = !lean_is_exclusive(v___x_4330_);
if (v_isSharedCheck_4346_ == 0)
{
v___x_4341_ = v___x_4330_;
v_isShared_4342_ = v_isSharedCheck_4346_;
goto v_resetjp_4340_;
}
else
{
lean_inc(v_val_4339_);
lean_dec(v___x_4330_);
v___x_4341_ = lean_box(0);
v_isShared_4342_ = v_isSharedCheck_4346_;
goto v_resetjp_4340_;
}
v_resetjp_4340_:
{
lean_object* v___x_4344_; 
if (v_isShared_4342_ == 0)
{
lean_ctor_set_tag(v___x_4341_, 0);
v___x_4344_ = v___x_4341_;
goto v_reusejp_4343_;
}
else
{
lean_object* v_reuseFailAlloc_4345_; 
v_reuseFailAlloc_4345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4345_, 0, v_val_4339_);
v___x_4344_ = v_reuseFailAlloc_4345_;
goto v_reusejp_4343_;
}
v_reusejp_4343_:
{
return v___x_4344_;
}
}
}
else
{
lean_object* v___x_4331_; uint8_t v___x_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; lean_object* v___x_4338_; 
v___x_4331_ = ((lean_object*)(l_Lean_getBuiltinAttributeImpl___closed__0));
v___x_4332_ = 1;
v___x_4333_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4326_, v___x_4332_);
v___x_4334_ = lean_string_append(v___x_4331_, v___x_4333_);
lean_dec_ref(v___x_4333_);
v___x_4335_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4336_ = lean_string_append(v___x_4334_, v___x_4335_);
v___x_4337_ = lean_mk_io_user_error(v___x_4336_);
v___x_4338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4338_, 0, v___x_4337_);
return v___x_4338_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl___boxed(lean_object* v_attrName_4347_, lean_object* v_a_4348_){
_start:
{
lean_object* v_res_4349_; 
v_res_4349_ = l_Lean_getBuiltinAttributeImpl(v_attrName_4347_);
return v_res_4349_;
}
}
static lean_object* _init_l_Lean_isAttribute___closed__0(void){
_start:
{
lean_object* v___x_4350_; lean_object* v___x_4351_; 
v___x_4350_ = l_Lean_instInhabitedAttributeExtensionState_default;
v___x_4351_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_4350_);
return v___x_4351_;
}
}
LEAN_EXPORT uint8_t l_Lean_isAttribute(lean_object* v_env_4352_, lean_object* v_attrName_4353_){
_start:
{
lean_object* v___x_4354_; lean_object* v_toEnvExtension_4355_; lean_object* v_asyncMode_4356_; lean_object* v___x_4357_; uint8_t v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v_state_4361_; lean_object* v_map_4362_; uint8_t v___x_4363_; 
v___x_4354_ = l_Lean_attributeExtension;
v_toEnvExtension_4355_ = lean_ctor_get(v___x_4354_, 0);
v_asyncMode_4356_ = lean_ctor_get(v_toEnvExtension_4355_, 2);
v___x_4357_ = lean_box(0);
v___x_4358_ = 0;
v___x_4359_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4360_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4359_, v_toEnvExtension_4355_, v_env_4352_, v_asyncMode_4356_, v___x_4357_, v___x_4358_);
v_state_4361_ = lean_ctor_get(v___x_4360_, 1);
lean_inc(v_state_4361_);
lean_dec(v___x_4360_);
v_map_4362_ = lean_ctor_get(v_state_4361_, 1);
lean_inc_ref(v_map_4362_);
lean_dec(v_state_4361_);
v___x_4363_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_map_4362_, v_attrName_4353_);
lean_dec_ref(v_map_4362_);
return v___x_4363_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAttribute___boxed(lean_object* v_env_4364_, lean_object* v_attrName_4365_){
_start:
{
uint8_t v_res_4366_; lean_object* v_r_4367_; 
v_res_4366_ = l_Lean_isAttribute(v_env_4364_, v_attrName_4365_);
lean_dec(v_attrName_4365_);
lean_dec_ref(v_env_4364_);
v_r_4367_ = lean_box(v_res_4366_);
return v_r_4367_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeNames(lean_object* v_env_4368_){
_start:
{
lean_object* v___x_4369_; lean_object* v_toEnvExtension_4370_; lean_object* v_asyncMode_4371_; lean_object* v___x_4372_; uint8_t v___x_4373_; lean_object* v___x_4374_; lean_object* v___x_4375_; lean_object* v_state_4376_; lean_object* v_map_4377_; lean_object* v_buckets_4378_; lean_object* v___x_4379_; lean_object* v___x_4380_; lean_object* v___x_4381_; uint8_t v___x_4382_; 
v___x_4369_ = l_Lean_attributeExtension;
v_toEnvExtension_4370_ = lean_ctor_get(v___x_4369_, 0);
v_asyncMode_4371_ = lean_ctor_get(v_toEnvExtension_4370_, 2);
v___x_4372_ = lean_box(0);
v___x_4373_ = 0;
v___x_4374_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4375_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4374_, v_toEnvExtension_4370_, v_env_4368_, v_asyncMode_4371_, v___x_4372_, v___x_4373_);
v_state_4376_ = lean_ctor_get(v___x_4375_, 1);
lean_inc(v_state_4376_);
lean_dec(v___x_4375_);
v_map_4377_ = lean_ctor_get(v_state_4376_, 1);
lean_inc_ref(v_map_4377_);
lean_dec(v_state_4376_);
v_buckets_4378_ = lean_ctor_get(v_map_4377_, 1);
lean_inc_ref(v_buckets_4378_);
lean_dec_ref(v_map_4377_);
v___x_4379_ = lean_box(0);
v___x_4380_ = lean_unsigned_to_nat(0u);
v___x_4381_ = lean_array_get_size(v_buckets_4378_);
v___x_4382_ = lean_nat_dec_lt(v___x_4380_, v___x_4381_);
if (v___x_4382_ == 0)
{
lean_dec_ref(v_buckets_4378_);
return v___x_4379_;
}
else
{
size_t v___x_4383_; size_t v___x_4384_; lean_object* v___x_4385_; 
v___x_4383_ = ((size_t)0ULL);
v___x_4384_ = lean_usize_of_nat(v___x_4381_);
v___x_4385_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_buckets_4378_, v___x_4383_, v___x_4384_, v___x_4379_);
lean_dec_ref(v_buckets_4378_);
return v___x_4385_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeNames___boxed(lean_object* v_env_4386_){
_start:
{
lean_object* v_res_4387_; 
v_res_4387_ = l_Lean_getAttributeNames(v_env_4386_);
lean_dec_ref(v_env_4386_);
return v_res_4387_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl(lean_object* v_env_4388_, lean_object* v_attrName_4389_){
_start:
{
lean_object* v___x_4390_; lean_object* v_toEnvExtension_4391_; lean_object* v_asyncMode_4392_; lean_object* v___x_4393_; uint8_t v___x_4394_; lean_object* v___x_4395_; lean_object* v___x_4396_; lean_object* v_state_4397_; lean_object* v_map_4398_; lean_object* v___x_4399_; 
v___x_4390_ = l_Lean_attributeExtension;
v_toEnvExtension_4391_ = lean_ctor_get(v___x_4390_, 0);
v_asyncMode_4392_ = lean_ctor_get(v_toEnvExtension_4391_, 2);
v___x_4393_ = lean_box(0);
v___x_4394_ = 0;
v___x_4395_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4396_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4395_, v_toEnvExtension_4391_, v_env_4388_, v_asyncMode_4392_, v___x_4393_, v___x_4394_);
v_state_4397_ = lean_ctor_get(v___x_4396_, 1);
lean_inc(v_state_4397_);
lean_dec(v___x_4396_);
v_map_4398_ = lean_ctor_get(v_state_4397_, 1);
lean_inc_ref(v_map_4398_);
lean_dec(v_state_4397_);
v___x_4399_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_map_4398_, v_attrName_4389_);
lean_dec_ref(v_map_4398_);
if (!lean_is_scalar(v___x_4399_))
{
lean_object* v_val_4407_; lean_object* v___x_4409_; uint8_t v_isShared_4410_; uint8_t v_isSharedCheck_4414_; 
lean_dec(v_attrName_4389_);
v_val_4407_ = lean_ctor_get(v___x_4399_, 0);
v_isSharedCheck_4414_ = !lean_is_exclusive(v___x_4399_);
if (v_isSharedCheck_4414_ == 0)
{
v___x_4409_ = v___x_4399_;
v_isShared_4410_ = v_isSharedCheck_4414_;
goto v_resetjp_4408_;
}
else
{
lean_inc(v_val_4407_);
lean_dec(v___x_4399_);
v___x_4409_ = lean_box(0);
v_isShared_4410_ = v_isSharedCheck_4414_;
goto v_resetjp_4408_;
}
v_resetjp_4408_:
{
lean_object* v___x_4412_; 
if (v_isShared_4410_ == 0)
{
v___x_4412_ = v___x_4409_;
goto v_reusejp_4411_;
}
else
{
lean_object* v_reuseFailAlloc_4413_; 
v_reuseFailAlloc_4413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4413_, 0, v_val_4407_);
v___x_4412_ = v_reuseFailAlloc_4413_;
goto v_reusejp_4411_;
}
v_reusejp_4411_:
{
return v___x_4412_;
}
}
}
else
{
lean_object* v___x_4400_; uint8_t v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; 
v___x_4400_ = ((lean_object*)(l_Lean_getBuiltinAttributeImpl___closed__0));
v___x_4401_ = 1;
v___x_4402_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4389_, v___x_4401_);
v___x_4403_ = lean_string_append(v___x_4400_, v___x_4402_);
lean_dec_ref(v___x_4402_);
v___x_4404_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4405_ = lean_string_append(v___x_4403_, v___x_4404_);
v___x_4406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4406_, 0, v___x_4405_);
return v___x_4406_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl___boxed(lean_object* v_env_4415_, lean_object* v_attrName_4416_){
_start:
{
lean_object* v_res_4417_; 
v_res_4417_ = l_Lean_getAttributeImpl(v_env_4415_, v_attrName_4416_);
lean_dec_ref(v_env_4415_);
return v_res_4417_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___lam__0(lean_object* v_addEntryFn_4418_, lean_object* v___x_4419_, lean_object* v_s_4420_){
_start:
{
lean_object* v_importedEntries_4421_; lean_object* v_state_4422_; lean_object* v___x_4424_; uint8_t v_isShared_4425_; uint8_t v_isSharedCheck_4430_; 
v_importedEntries_4421_ = lean_ctor_get(v_s_4420_, 0);
v_state_4422_ = lean_ctor_get(v_s_4420_, 1);
v_isSharedCheck_4430_ = !lean_is_exclusive(v_s_4420_);
if (v_isSharedCheck_4430_ == 0)
{
v___x_4424_ = v_s_4420_;
v_isShared_4425_ = v_isSharedCheck_4430_;
goto v_resetjp_4423_;
}
else
{
lean_inc(v_state_4422_);
lean_inc(v_importedEntries_4421_);
lean_dec(v_s_4420_);
v___x_4424_ = lean_box(0);
v_isShared_4425_ = v_isSharedCheck_4430_;
goto v_resetjp_4423_;
}
v_resetjp_4423_:
{
lean_object* v_state_4426_; lean_object* v___x_4428_; 
v_state_4426_ = lean_apply_2(v_addEntryFn_4418_, v_state_4422_, v___x_4419_);
if (v_isShared_4425_ == 0)
{
lean_ctor_set(v___x_4424_, 1, v_state_4426_);
v___x_4428_ = v___x_4424_;
goto v_reusejp_4427_;
}
else
{
lean_object* v_reuseFailAlloc_4429_; 
v_reuseFailAlloc_4429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4429_, 0, v_importedEntries_4421_);
lean_ctor_set(v_reuseFailAlloc_4429_, 1, v_state_4426_);
v___x_4428_ = v_reuseFailAlloc_4429_;
goto v_reusejp_4427_;
}
v_reusejp_4427_:
{
return v___x_4428_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder(lean_object* v_env_4431_, lean_object* v_builderId_4432_, lean_object* v_ref_4433_, lean_object* v_args_4434_){
_start:
{
lean_object* v_entry_4436_; lean_object* v___x_4437_; 
v_entry_4436_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_entry_4436_, 0, v_builderId_4432_);
lean_ctor_set(v_entry_4436_, 1, v_ref_4433_);
lean_ctor_set(v_entry_4436_, 2, v_args_4434_);
lean_inc_ref(v_entry_4436_);
v___x_4437_ = l_Lean_mkAttributeImplOfEntry(v_entry_4436_);
if (lean_ptr_tag(v___x_4437_) == 0)
{
lean_object* v_a_4438_; lean_object* v___x_4440_; uint8_t v_isShared_4441_; uint8_t v_isSharedCheck_4472_; 
v_a_4438_ = lean_ctor_get(v___x_4437_, 0);
v_isSharedCheck_4472_ = !lean_is_exclusive(v___x_4437_);
if (v_isSharedCheck_4472_ == 0)
{
v___x_4440_ = v___x_4437_;
v_isShared_4441_ = v_isSharedCheck_4472_;
goto v_resetjp_4439_;
}
else
{
lean_inc(v_a_4438_);
lean_dec(v___x_4437_);
v___x_4440_ = lean_box(0);
v_isShared_4441_ = v_isSharedCheck_4472_;
goto v_resetjp_4439_;
}
v_resetjp_4439_:
{
lean_object* v_toAttributeImplCore_4442_; lean_object* v_name_4443_; uint8_t v___x_4444_; 
v_toAttributeImplCore_4442_ = lean_ctor_get(v_a_4438_, 0);
v_name_4443_ = lean_ctor_get(v_toAttributeImplCore_4442_, 1);
v___x_4444_ = l_Lean_isAttribute(v_env_4431_, v_name_4443_);
if (v___x_4444_ == 0)
{
lean_object* v___x_4445_; lean_object* v_toEnvExtension_4446_; lean_object* v_addEntryFn_4447_; lean_object* v_asyncMode_4448_; uint8_t v_logWrites_4449_; lean_object* v___x_4450_; lean_object* v___f_4451_; lean_object* v___x_4452_; uint8_t v___x_4453_; 
v___x_4445_ = l_Lean_attributeExtension;
v_toEnvExtension_4446_ = lean_ctor_get(v___x_4445_, 0);
v_addEntryFn_4447_ = lean_ctor_get(v___x_4445_, 3);
v_asyncMode_4448_ = lean_ctor_get(v_toEnvExtension_4446_, 2);
v_logWrites_4449_ = lean_ctor_get_uint8(v_toEnvExtension_4446_, sizeof(void*)*6);
v___x_4450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4450_, 0, v_entry_4436_);
lean_ctor_set(v___x_4450_, 1, v_a_4438_);
lean_inc(v_addEntryFn_4447_);
v___f_4451_ = lean_alloc_closure((void*)(l_Lean_registerAttributeOfBuilder___lam__0), 3, 2);
lean_closure_set(v___f_4451_, 0, v_addEntryFn_4447_);
lean_closure_set(v___f_4451_, 1, v___x_4450_);
v___x_4452_ = lean_box(0);
v___x_4453_ = 1;
if (v_logWrites_4449_ == 0)
{
lean_object* v___x_4454_; lean_object* v___x_4456_; 
lean_inc_ref(v_toEnvExtension_4446_);
v___x_4454_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4446_, v_env_4431_, v___f_4451_, v_asyncMode_4448_, v___x_4452_, v___x_4453_);
if (v_isShared_4441_ == 0)
{
lean_ctor_set(v___x_4440_, 0, v___x_4454_);
v___x_4456_ = v___x_4440_;
goto v_reusejp_4455_;
}
else
{
lean_object* v_reuseFailAlloc_4457_; 
v_reuseFailAlloc_4457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4457_, 0, v___x_4454_);
v___x_4456_ = v_reuseFailAlloc_4457_;
goto v_reusejp_4455_;
}
v_reusejp_4455_:
{
return v___x_4456_;
}
}
else
{
lean_object* v___x_4458_; lean_object* v___x_4459_; lean_object* v___x_4461_; 
lean_inc_ref_n(v_toEnvExtension_4446_, 2);
v___x_4458_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4446_, v_env_4431_);
lean_dec_ref(v_env_4431_);
v___x_4459_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4446_, v___x_4458_, v___f_4451_, v_asyncMode_4448_, v___x_4452_, v___x_4453_);
if (v_isShared_4441_ == 0)
{
lean_ctor_set(v___x_4440_, 0, v___x_4459_);
v___x_4461_ = v___x_4440_;
goto v_reusejp_4460_;
}
else
{
lean_object* v_reuseFailAlloc_4462_; 
v_reuseFailAlloc_4462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4462_, 0, v___x_4459_);
v___x_4461_ = v_reuseFailAlloc_4462_;
goto v_reusejp_4460_;
}
v_reusejp_4460_:
{
return v___x_4461_;
}
}
}
else
{
lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v___x_4467_; lean_object* v___x_4468_; lean_object* v___x_4470_; 
lean_inc(v_name_4443_);
lean_dec(v_a_4438_);
lean_dec_ref_known(v_entry_4436_, 3);
lean_dec_ref(v_env_4431_);
v___x_4463_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__2));
v___x_4464_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4443_, v___x_4444_);
v___x_4465_ = lean_string_append(v___x_4463_, v___x_4464_);
lean_dec_ref(v___x_4464_);
v___x_4466_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__3));
v___x_4467_ = lean_string_append(v___x_4465_, v___x_4466_);
v___x_4468_ = lean_mk_io_user_error(v___x_4467_);
if (v_isShared_4441_ == 0)
{
lean_ctor_set_tag(v___x_4440_, 1);
lean_ctor_set(v___x_4440_, 0, v___x_4468_);
v___x_4470_ = v___x_4440_;
goto v_reusejp_4469_;
}
else
{
lean_object* v_reuseFailAlloc_4471_; 
v_reuseFailAlloc_4471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4471_, 0, v___x_4468_);
v___x_4470_ = v_reuseFailAlloc_4471_;
goto v_reusejp_4469_;
}
v_reusejp_4469_:
{
return v___x_4470_;
}
}
}
}
else
{
lean_object* v_a_4473_; lean_object* v___x_4475_; uint8_t v_isShared_4476_; uint8_t v_isSharedCheck_4480_; 
lean_dec_ref_known(v_entry_4436_, 3);
lean_dec_ref(v_env_4431_);
v_a_4473_ = lean_ctor_get(v___x_4437_, 0);
v_isSharedCheck_4480_ = !lean_is_exclusive(v___x_4437_);
if (v_isSharedCheck_4480_ == 0)
{
v___x_4475_ = v___x_4437_;
v_isShared_4476_ = v_isSharedCheck_4480_;
goto v_resetjp_4474_;
}
else
{
lean_inc(v_a_4473_);
lean_dec(v___x_4437_);
v___x_4475_ = lean_box(0);
v_isShared_4476_ = v_isSharedCheck_4480_;
goto v_resetjp_4474_;
}
v_resetjp_4474_:
{
lean_object* v___x_4478_; 
if (v_isShared_4476_ == 0)
{
v___x_4478_ = v___x_4475_;
goto v_reusejp_4477_;
}
else
{
lean_object* v_reuseFailAlloc_4479_; 
v_reuseFailAlloc_4479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4479_, 0, v_a_4473_);
v___x_4478_ = v_reuseFailAlloc_4479_;
goto v_reusejp_4477_;
}
v_reusejp_4477_:
{
return v___x_4478_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___boxed(lean_object* v_env_4481_, lean_object* v_builderId_4482_, lean_object* v_ref_4483_, lean_object* v_args_4484_, lean_object* v_a_4485_){
_start:
{
lean_object* v_res_4486_; 
v_res_4486_ = l_Lean_registerAttributeOfBuilder(v_env_4481_, v_builderId_4482_, v_ref_4483_, v_args_4484_);
return v_res_4486_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(lean_object* v_x_4487_, lean_object* v___y_4488_, lean_object* v___y_4489_){
_start:
{
if (lean_ptr_tag(v_x_4487_) == 0)
{
lean_object* v_a_4491_; lean_object* v___x_4492_; lean_object* v___x_4493_; 
v_a_4491_ = lean_ctor_get(v_x_4487_, 0);
lean_inc(v_a_4491_);
lean_dec_ref_known(v_x_4487_, 1);
v___x_4492_ = l_Lean_stringToMessageData(v_a_4491_);
v___x_4493_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_4492_, v___y_4488_, v___y_4489_);
return v___x_4493_;
}
else
{
lean_object* v_a_4494_; lean_object* v___x_4496_; uint8_t v_isShared_4497_; uint8_t v_isSharedCheck_4501_; 
v_a_4494_ = lean_ctor_get(v_x_4487_, 0);
v_isSharedCheck_4501_ = !lean_is_exclusive(v_x_4487_);
if (v_isSharedCheck_4501_ == 0)
{
v___x_4496_ = v_x_4487_;
v_isShared_4497_ = v_isSharedCheck_4501_;
goto v_resetjp_4495_;
}
else
{
lean_inc(v_a_4494_);
lean_dec(v_x_4487_);
v___x_4496_ = lean_box(0);
v_isShared_4497_ = v_isSharedCheck_4501_;
goto v_resetjp_4495_;
}
v_resetjp_4495_:
{
lean_object* v___x_4499_; 
if (v_isShared_4497_ == 0)
{
lean_ctor_set_tag(v___x_4496_, 0);
v___x_4499_ = v___x_4496_;
goto v_reusejp_4498_;
}
else
{
lean_object* v_reuseFailAlloc_4500_; 
v_reuseFailAlloc_4500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4500_, 0, v_a_4494_);
v___x_4499_ = v_reuseFailAlloc_4500_;
goto v_reusejp_4498_;
}
v_reusejp_4498_:
{
return v___x_4499_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg___boxed(lean_object* v_x_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_, lean_object* v___y_4505_){
_start:
{
lean_object* v_res_4506_; 
v_res_4506_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v_x_4502_, v___y_4503_, v___y_4504_);
lean_dec(v___y_4504_);
lean_dec_ref(v___y_4503_);
return v_res_4506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_add(lean_object* v_declName_4507_, lean_object* v_attrName_4508_, lean_object* v_stx_4509_, uint8_t v_kind_4510_, lean_object* v_a_4511_, lean_object* v_a_4512_){
_start:
{
lean_object* v___x_4514_; lean_object* v_env_4515_; lean_object* v___x_4516_; lean_object* v___x_4517_; 
v___x_4514_ = lean_st_ref_get(v_a_4512_);
v_env_4515_ = lean_ctor_get(v___x_4514_, 0);
lean_inc_ref(v_env_4515_);
lean_dec(v___x_4514_);
v___x_4516_ = l_Lean_getAttributeImpl(v_env_4515_, v_attrName_4508_);
lean_dec_ref(v_env_4515_);
v___x_4517_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v___x_4516_, v_a_4511_, v_a_4512_);
if (lean_ptr_tag(v___x_4517_) == 0)
{
lean_object* v_a_4518_; lean_object* v_add_4519_; lean_object* v___x_4520_; lean_object* v___x_4521_; 
v_a_4518_ = lean_ctor_get(v___x_4517_, 0);
lean_inc(v_a_4518_);
lean_dec_ref_known(v___x_4517_, 1);
v_add_4519_ = lean_ctor_get(v_a_4518_, 1);
lean_inc_ref(v_add_4519_);
lean_dec(v_a_4518_);
v___x_4520_ = lean_box(v_kind_4510_);
lean_inc(v_a_4512_);
lean_inc_ref(v_a_4511_);
v___x_4521_ = lean_apply_6(v_add_4519_, v_declName_4507_, v_stx_4509_, v___x_4520_, v_a_4511_, v_a_4512_, lean_box(0));
return v___x_4521_;
}
else
{
lean_object* v_a_4522_; lean_object* v___x_4524_; uint8_t v_isShared_4525_; uint8_t v_isSharedCheck_4529_; 
lean_dec(v_stx_4509_);
lean_dec(v_declName_4507_);
v_a_4522_ = lean_ctor_get(v___x_4517_, 0);
v_isSharedCheck_4529_ = !lean_is_exclusive(v___x_4517_);
if (v_isSharedCheck_4529_ == 0)
{
v___x_4524_ = v___x_4517_;
v_isShared_4525_ = v_isSharedCheck_4529_;
goto v_resetjp_4523_;
}
else
{
lean_inc(v_a_4522_);
lean_dec(v___x_4517_);
v___x_4524_ = lean_box(0);
v_isShared_4525_ = v_isSharedCheck_4529_;
goto v_resetjp_4523_;
}
v_resetjp_4523_:
{
lean_object* v___x_4527_; 
if (v_isShared_4525_ == 0)
{
v___x_4527_ = v___x_4524_;
goto v_reusejp_4526_;
}
else
{
lean_object* v_reuseFailAlloc_4528_; 
v_reuseFailAlloc_4528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4528_, 0, v_a_4522_);
v___x_4527_ = v_reuseFailAlloc_4528_;
goto v_reusejp_4526_;
}
v_reusejp_4526_:
{
return v___x_4527_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_add___boxed(lean_object* v_declName_4530_, lean_object* v_attrName_4531_, lean_object* v_stx_4532_, lean_object* v_kind_4533_, lean_object* v_a_4534_, lean_object* v_a_4535_, lean_object* v_a_4536_){
_start:
{
uint8_t v_kind_boxed_4537_; lean_object* v_res_4538_; 
v_kind_boxed_4537_ = lean_unbox(v_kind_4533_);
v_res_4538_ = l_Lean_Attribute_add(v_declName_4530_, v_attrName_4531_, v_stx_4532_, v_kind_boxed_4537_, v_a_4534_, v_a_4535_);
lean_dec(v_a_4535_);
lean_dec_ref(v_a_4534_);
return v_res_4538_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(lean_object* v_00_u03b1_4539_, lean_object* v_x_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_){
_start:
{
lean_object* v___x_4544_; 
v___x_4544_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v_x_4540_, v___y_4541_, v___y_4542_);
return v___x_4544_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___boxed(lean_object* v_00_u03b1_4545_, lean_object* v_x_4546_, lean_object* v___y_4547_, lean_object* v___y_4548_, lean_object* v___y_4549_){
_start:
{
lean_object* v_res_4550_; 
v_res_4550_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(v_00_u03b1_4545_, v_x_4546_, v___y_4547_, v___y_4548_);
lean_dec(v___y_4548_);
lean_dec_ref(v___y_4547_);
return v_res_4550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_erase(lean_object* v_declName_4551_, lean_object* v_attrName_4552_, lean_object* v_a_4553_, lean_object* v_a_4554_){
_start:
{
lean_object* v___x_4556_; lean_object* v_env_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; 
v___x_4556_ = lean_st_ref_get(v_a_4554_);
v_env_4557_ = lean_ctor_get(v___x_4556_, 0);
lean_inc_ref(v_env_4557_);
lean_dec(v___x_4556_);
v___x_4558_ = l_Lean_getAttributeImpl(v_env_4557_, v_attrName_4552_);
lean_dec_ref(v_env_4557_);
v___x_4559_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v___x_4558_, v_a_4553_, v_a_4554_);
if (lean_ptr_tag(v___x_4559_) == 0)
{
lean_object* v_a_4560_; lean_object* v_erase_4561_; lean_object* v___x_4562_; 
v_a_4560_ = lean_ctor_get(v___x_4559_, 0);
lean_inc(v_a_4560_);
lean_dec_ref_known(v___x_4559_, 1);
v_erase_4561_ = lean_ctor_get(v_a_4560_, 2);
lean_inc_ref(v_erase_4561_);
lean_dec(v_a_4560_);
lean_inc(v_a_4554_);
lean_inc_ref(v_a_4553_);
v___x_4562_ = lean_apply_4(v_erase_4561_, v_declName_4551_, v_a_4553_, v_a_4554_, lean_box(0));
return v___x_4562_;
}
else
{
lean_object* v_a_4563_; lean_object* v___x_4565_; uint8_t v_isShared_4566_; uint8_t v_isSharedCheck_4570_; 
lean_dec(v_declName_4551_);
v_a_4563_ = lean_ctor_get(v___x_4559_, 0);
v_isSharedCheck_4570_ = !lean_is_exclusive(v___x_4559_);
if (v_isSharedCheck_4570_ == 0)
{
v___x_4565_ = v___x_4559_;
v_isShared_4566_ = v_isSharedCheck_4570_;
goto v_resetjp_4564_;
}
else
{
lean_inc(v_a_4563_);
lean_dec(v___x_4559_);
v___x_4565_ = lean_box(0);
v_isShared_4566_ = v_isSharedCheck_4570_;
goto v_resetjp_4564_;
}
v_resetjp_4564_:
{
lean_object* v___x_4568_; 
if (v_isShared_4566_ == 0)
{
v___x_4568_ = v___x_4565_;
goto v_reusejp_4567_;
}
else
{
lean_object* v_reuseFailAlloc_4569_; 
v_reuseFailAlloc_4569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4569_, 0, v_a_4563_);
v___x_4568_ = v_reuseFailAlloc_4569_;
goto v_reusejp_4567_;
}
v_reusejp_4567_:
{
return v___x_4568_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_erase___boxed(lean_object* v_declName_4571_, lean_object* v_attrName_4572_, lean_object* v_a_4573_, lean_object* v_a_4574_, lean_object* v_a_4575_){
_start:
{
lean_object* v_res_4576_; 
v_res_4576_ = l_Lean_Attribute_erase(v_declName_4571_, v_attrName_4572_, v_a_4573_, v_a_4574_);
lean_dec(v_a_4574_);
lean_dec_ref(v_a_4573_);
return v_res_4576_;
}
}
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___lam__0(lean_object* v___y_4577_, lean_object* v_ps_4578_){
_start:
{
lean_object* v_importedEntries_4579_; lean_object* v___x_4581_; uint8_t v_isShared_4582_; uint8_t v_isSharedCheck_4586_; 
v_importedEntries_4579_ = lean_ctor_get(v_ps_4578_, 0);
v_isSharedCheck_4586_ = !lean_is_exclusive(v_ps_4578_);
if (v_isSharedCheck_4586_ == 0)
{
lean_object* v_unused_4587_; 
v_unused_4587_ = lean_ctor_get(v_ps_4578_, 1);
lean_dec(v_unused_4587_);
v___x_4581_ = v_ps_4578_;
v_isShared_4582_ = v_isSharedCheck_4586_;
goto v_resetjp_4580_;
}
else
{
lean_inc(v_importedEntries_4579_);
lean_dec(v_ps_4578_);
v___x_4581_ = lean_box(0);
v_isShared_4582_ = v_isSharedCheck_4586_;
goto v_resetjp_4580_;
}
v_resetjp_4580_:
{
lean_object* v___x_4584_; 
if (v_isShared_4582_ == 0)
{
lean_ctor_set(v___x_4581_, 1, v___y_4577_);
v___x_4584_ = v___x_4581_;
goto v_reusejp_4583_;
}
else
{
lean_object* v_reuseFailAlloc_4585_; 
v_reuseFailAlloc_4585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4585_, 0, v_importedEntries_4579_);
lean_ctor_set(v_reuseFailAlloc_4585_, 1, v___y_4577_);
v___x_4584_ = v_reuseFailAlloc_4585_;
goto v_reusejp_4583_;
}
v_reusejp_4583_:
{
return v___x_4584_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(lean_object* v_x_4588_, lean_object* v_x_4589_){
_start:
{
if (!lean_is_scalar(v_x_4589_))
{
lean_object* v_key_4590_; lean_object* v_value_4591_; lean_object* v_tail_4592_; lean_object* v_newEntries_4593_; lean_object* v_map_4594_; uint8_t v___x_4595_; 
v_key_4590_ = lean_ctor_get(v_x_4589_, 0);
lean_inc(v_key_4590_);
v_value_4591_ = lean_ctor_get(v_x_4589_, 1);
lean_inc(v_value_4591_);
v_tail_4592_ = lean_ctor_get(v_x_4589_, 2);
lean_inc(v_tail_4592_);
lean_dec_ref_known(v_x_4589_, 3);
v_newEntries_4593_ = lean_ctor_get(v_x_4588_, 0);
v_map_4594_ = lean_ctor_get(v_x_4588_, 1);
v___x_4595_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_map_4594_, v_key_4590_);
if (v___x_4595_ == 0)
{
lean_object* v___x_4597_; uint8_t v_isShared_4598_; uint8_t v_isSharedCheck_4604_; 
lean_inc_ref(v_map_4594_);
lean_inc(v_newEntries_4593_);
v_isSharedCheck_4604_ = !lean_is_exclusive(v_x_4588_);
if (v_isSharedCheck_4604_ == 0)
{
lean_object* v_unused_4605_; lean_object* v_unused_4606_; 
v_unused_4605_ = lean_ctor_get(v_x_4588_, 1);
lean_dec(v_unused_4605_);
v_unused_4606_ = lean_ctor_get(v_x_4588_, 0);
lean_dec(v_unused_4606_);
v___x_4597_ = v_x_4588_;
v_isShared_4598_ = v_isSharedCheck_4604_;
goto v_resetjp_4596_;
}
else
{
lean_dec(v_x_4588_);
v___x_4597_ = lean_box(0);
v_isShared_4598_ = v_isSharedCheck_4604_;
goto v_resetjp_4596_;
}
v_resetjp_4596_:
{
lean_object* v___x_4599_; lean_object* v___x_4601_; 
v___x_4599_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_map_4594_, v_key_4590_, v_value_4591_);
if (v_isShared_4598_ == 0)
{
lean_ctor_set(v___x_4597_, 1, v___x_4599_);
v___x_4601_ = v___x_4597_;
goto v_reusejp_4600_;
}
else
{
lean_object* v_reuseFailAlloc_4603_; 
v_reuseFailAlloc_4603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4603_, 0, v_newEntries_4593_);
lean_ctor_set(v_reuseFailAlloc_4603_, 1, v___x_4599_);
v___x_4601_ = v_reuseFailAlloc_4603_;
goto v_reusejp_4600_;
}
v_reusejp_4600_:
{
v_x_4588_ = v___x_4601_;
v_x_4589_ = v_tail_4592_;
goto _start;
}
}
}
else
{
lean_dec(v_value_4591_);
lean_dec(v_key_4590_);
v_x_4589_ = v_tail_4592_;
goto _start;
}
}
else
{
return v_x_4588_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(lean_object* v_as_4608_, size_t v_i_4609_, size_t v_stop_4610_, lean_object* v_b_4611_){
_start:
{
uint8_t v___x_4612_; 
v___x_4612_ = lean_usize_dec_eq(v_i_4609_, v_stop_4610_);
if (v___x_4612_ == 0)
{
lean_object* v___x_4613_; lean_object* v___x_4614_; size_t v___x_4615_; size_t v___x_4616_; 
v___x_4613_ = lean_array_uget_borrowed(v_as_4608_, v_i_4609_);
lean_inc(v___x_4613_);
v___x_4614_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(v_b_4611_, v___x_4613_);
v___x_4615_ = ((size_t)1ULL);
v___x_4616_ = lean_usize_add(v_i_4609_, v___x_4615_);
v_i_4609_ = v___x_4616_;
v_b_4611_ = v___x_4614_;
goto _start;
}
else
{
return v_b_4611_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1___boxed(lean_object* v_as_4618_, lean_object* v_i_4619_, lean_object* v_stop_4620_, lean_object* v_b_4621_){
_start:
{
size_t v_i_boxed_4622_; size_t v_stop_boxed_4623_; lean_object* v_res_4624_; 
v_i_boxed_4622_ = lean_unbox_usize(v_i_4619_);
lean_dec(v_i_4619_);
v_stop_boxed_4623_ = lean_unbox_usize(v_stop_4620_);
lean_dec(v_stop_4620_);
v_res_4624_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(v_as_4618_, v_i_boxed_4622_, v_stop_boxed_4623_, v_b_4621_);
lean_dec_ref(v_as_4618_);
return v_res_4624_;
}
}
LEAN_EXPORT lean_object* lean_update_env_attributes(lean_object* v_env_4625_){
_start:
{
lean_object* v___x_4627_; lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v_toEnvExtension_4630_; lean_object* v_asyncMode_4631_; uint8_t v_logWrites_4632_; lean_object* v___y_4634_; lean_object* v___x_4643_; uint8_t v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v_state_4647_; lean_object* v_buckets_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; uint8_t v___x_4651_; 
v___x_4627_ = l_Lean_attributeMapRef;
v___x_4628_ = lean_st_ref_get(v___x_4627_);
v___x_4629_ = l_Lean_attributeExtension;
v_toEnvExtension_4630_ = lean_ctor_get(v___x_4629_, 0);
v_asyncMode_4631_ = lean_ctor_get(v_toEnvExtension_4630_, 2);
v_logWrites_4632_ = lean_ctor_get_uint8(v_toEnvExtension_4630_, sizeof(void*)*6);
v___x_4643_ = lean_box(0);
v___x_4644_ = 0;
v___x_4645_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4646_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4645_, v_toEnvExtension_4630_, v_env_4625_, v_asyncMode_4631_, v___x_4643_, v___x_4644_);
v_state_4647_ = lean_ctor_get(v___x_4646_, 1);
lean_inc(v_state_4647_);
lean_dec(v___x_4646_);
v_buckets_4648_ = lean_ctor_get(v___x_4628_, 1);
lean_inc_ref(v_buckets_4648_);
lean_dec(v___x_4628_);
v___x_4649_ = lean_unsigned_to_nat(0u);
v___x_4650_ = lean_array_get_size(v_buckets_4648_);
v___x_4651_ = lean_nat_dec_lt(v___x_4649_, v___x_4650_);
if (v___x_4651_ == 0)
{
lean_dec_ref(v_buckets_4648_);
v___y_4634_ = v_state_4647_;
goto v___jp_4633_;
}
else
{
size_t v___x_4652_; size_t v___x_4653_; lean_object* v___x_4654_; 
v___x_4652_ = ((size_t)0ULL);
v___x_4653_ = lean_usize_of_nat(v___x_4650_);
v___x_4654_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(v_buckets_4648_, v___x_4652_, v___x_4653_, v_state_4647_);
lean_dec_ref(v_buckets_4648_);
v___y_4634_ = v___x_4654_;
goto v___jp_4633_;
}
v___jp_4633_:
{
lean_object* v___f_4635_; lean_object* v___x_4636_; uint8_t v___x_4637_; 
v___f_4635_ = lean_alloc_closure((void*)(l_Lean_updateEnvAttributesImpl___lam__0), 2, 1);
lean_closure_set(v___f_4635_, 0, v___y_4634_);
v___x_4636_ = lean_box(0);
v___x_4637_ = 1;
if (v_logWrites_4632_ == 0)
{
lean_object* v___x_4638_; lean_object* v___x_4639_; 
lean_inc_ref(v_toEnvExtension_4630_);
v___x_4638_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4630_, v_env_4625_, v___f_4635_, v_asyncMode_4631_, v___x_4636_, v___x_4637_);
v___x_4639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4639_, 0, v___x_4638_);
return v___x_4639_;
}
else
{
lean_object* v___x_4640_; lean_object* v___x_4641_; lean_object* v___x_4642_; 
lean_inc_ref_n(v_toEnvExtension_4630_, 2);
v___x_4640_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4630_, v_env_4625_);
lean_dec_ref(v_env_4625_);
v___x_4641_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4630_, v___x_4640_, v___f_4635_, v_asyncMode_4631_, v___x_4636_, v___x_4637_);
v___x_4642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4642_, 0, v___x_4641_);
return v___x_4642_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___boxed(lean_object* v_env_4655_, lean_object* v_a_4656_){
_start:
{
lean_object* v_res_4657_; 
v_res_4657_ = lean_update_env_attributes(v_env_4655_);
return v_res_4657_;
}
}
LEAN_EXPORT lean_object* lean_get_num_attributes(){
_start:
{
lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v_size_4661_; lean_object* v___x_4662_; 
v___x_4659_ = l_Lean_attributeMapRef;
v___x_4660_ = lean_st_ref_get(v___x_4659_);
v_size_4661_ = lean_ctor_get(v___x_4660_, 0);
lean_inc(v_size_4661_);
lean_dec(v___x_4660_);
v___x_4662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4662_, 0, v_size_4661_);
return v___x_4662_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNumBuiltinAttributesImpl___boxed(lean_object* v_a_4663_){
_start:
{
lean_object* v_res_4664_; 
v_res_4664_ = lean_get_num_attributes();
return v_res_4664_;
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
