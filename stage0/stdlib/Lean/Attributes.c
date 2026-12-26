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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_88_) == 0)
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
uint8_t v___y_1036__boxed_314_; lean_object* v_res_315_; 
v___y_1036__boxed_314_ = lean_unbox(v___y_310_);
v_res_315_ = l_Lean_instInhabitedAttributeImpl_default___lam__0(v_x_308_, v___y_309_, v___y_1036__boxed_314_, v___y_311_, v___y_312_);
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
if (lean_obj_tag(v_x_441_) == 0)
{
uint8_t v___x_442_; 
v___x_442_ = 0;
return v___x_442_;
}
else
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
if (lean_obj_tag(v_x_478_) == 0)
{
lean_dec(v_b_477_);
lean_dec(v_a_476_);
return v_x_478_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_494_, lean_object* v_x_495_){
_start:
{
if (lean_obj_tag(v_x_495_) == 0)
{
return v_x_494_;
}
else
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
lean_object* v_es_530_; lean_object* v___x_531_; lean_object* v_source_532_; lean_object* v_target_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v_es_530_ = lean_array_fget(v_source_526_, v_i_525_);
v___x_531_ = lean_box(0);
v_source_532_ = lean_array_fset(v_source_526_, v_i_525_, v___x_531_);
v_target_533_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(v_target_527_, v_es_530_);
v___x_534_ = lean_unsigned_to_nat(1u);
v___x_535_ = lean_nat_add(v_i_525_, v___x_534_);
lean_dec(v_i_525_);
v_i_525_ = v___x_535_;
v_source_526_ = v_source_532_;
v_target_527_ = v_target_533_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(lean_object* v_data_537_){
_start:
{
lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v_nbuckets_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_538_ = lean_array_get_size(v_data_537_);
v___x_539_ = lean_unsigned_to_nat(2u);
v_nbuckets_540_ = lean_nat_mul(v___x_538_, v___x_539_);
v___x_541_ = lean_unsigned_to_nat(0u);
v___x_542_ = lean_box(0);
v___x_543_ = lean_mk_array(v_nbuckets_540_, v___x_542_);
v___x_544_ = lean_array_propagate_mark(v_data_537_, v___x_543_);
v___x_545_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3___redArg(v___x_541_, v_data_537_, v___x_544_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(lean_object* v_m_546_, lean_object* v_a_547_, lean_object* v_b_548_){
_start:
{
lean_object* v_size_549_; lean_object* v_buckets_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_596_; 
v_size_549_ = lean_ctor_get(v_m_546_, 0);
v_buckets_550_ = lean_ctor_get(v_m_546_, 1);
v_isSharedCheck_596_ = !lean_is_exclusive(v_m_546_);
if (v_isSharedCheck_596_ == 0)
{
v___x_552_ = v_m_546_;
v_isShared_553_ = v_isSharedCheck_596_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_buckets_550_);
lean_inc(v_size_549_);
lean_dec(v_m_546_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_596_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
lean_object* v___x_554_; uint64_t v___y_556_; 
v___x_554_ = lean_array_get_size(v_buckets_550_);
if (lean_obj_tag(v_a_547_) == 0)
{
uint64_t v___x_594_; 
v___x_594_ = 1723ULL;
v___y_556_ = v___x_594_;
goto v___jp_555_;
}
else
{
uint64_t v_hash_595_; 
v_hash_595_ = lean_ctor_get_uint64(v_a_547_, sizeof(void*)*2);
v___y_556_ = v_hash_595_;
goto v___jp_555_;
}
v___jp_555_:
{
uint64_t v___x_557_; uint64_t v___x_558_; uint64_t v_fold_559_; uint64_t v___x_560_; uint64_t v___x_561_; uint64_t v___x_562_; size_t v___x_563_; size_t v___x_564_; size_t v___x_565_; size_t v___x_566_; size_t v___x_567_; lean_object* v_bkt_568_; uint8_t v___x_569_; 
v___x_557_ = 32ULL;
v___x_558_ = lean_uint64_shift_right(v___y_556_, v___x_557_);
v_fold_559_ = lean_uint64_xor(v___y_556_, v___x_558_);
v___x_560_ = 16ULL;
v___x_561_ = lean_uint64_shift_right(v_fold_559_, v___x_560_);
v___x_562_ = lean_uint64_xor(v_fold_559_, v___x_561_);
v___x_563_ = lean_uint64_to_usize(v___x_562_);
v___x_564_ = lean_usize_of_nat(v___x_554_);
v___x_565_ = ((size_t)1ULL);
v___x_566_ = lean_usize_sub(v___x_564_, v___x_565_);
v___x_567_ = lean_usize_land(v___x_563_, v___x_566_);
v_bkt_568_ = lean_array_uget_borrowed(v_buckets_550_, v___x_567_);
v___x_569_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_547_, v_bkt_568_);
if (v___x_569_ == 0)
{
lean_object* v___x_570_; lean_object* v_size_x27_571_; lean_object* v___x_572_; lean_object* v_buckets_x27_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; uint8_t v___x_579_; 
v___x_570_ = lean_unsigned_to_nat(1u);
v_size_x27_571_ = lean_nat_add(v_size_549_, v___x_570_);
lean_dec(v_size_549_);
lean_inc(v_bkt_568_);
v___x_572_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_572_, 0, v_a_547_);
lean_ctor_set(v___x_572_, 1, v_b_548_);
lean_ctor_set(v___x_572_, 2, v_bkt_568_);
v_buckets_x27_573_ = lean_array_uset(v_buckets_550_, v___x_567_, v___x_572_);
v___x_574_ = lean_unsigned_to_nat(4u);
v___x_575_ = lean_nat_mul(v_size_x27_571_, v___x_574_);
v___x_576_ = lean_unsigned_to_nat(3u);
v___x_577_ = lean_nat_div(v___x_575_, v___x_576_);
lean_dec(v___x_575_);
v___x_578_ = lean_array_get_size(v_buckets_x27_573_);
v___x_579_ = lean_nat_dec_le(v___x_577_, v___x_578_);
lean_dec(v___x_577_);
if (v___x_579_ == 0)
{
lean_object* v_val_580_; lean_object* v___x_582_; 
v_val_580_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(v_buckets_x27_573_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 1, v_val_580_);
lean_ctor_set(v___x_552_, 0, v_size_x27_571_);
v___x_582_ = v___x_552_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_size_x27_571_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_val_580_);
v___x_582_ = v_reuseFailAlloc_583_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
return v___x_582_;
}
}
else
{
lean_object* v___x_585_; 
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 1, v_buckets_x27_573_);
lean_ctor_set(v___x_552_, 0, v_size_x27_571_);
v___x_585_ = v___x_552_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_size_x27_571_);
lean_ctor_set(v_reuseFailAlloc_586_, 1, v_buckets_x27_573_);
v___x_585_ = v_reuseFailAlloc_586_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
return v___x_585_;
}
}
}
else
{
lean_object* v___x_587_; lean_object* v_buckets_x27_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_592_; 
lean_inc(v_bkt_568_);
v___x_587_ = lean_box(0);
v_buckets_x27_588_ = lean_array_uset(v_buckets_550_, v___x_567_, v___x_587_);
v___x_589_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(v_a_547_, v_b_548_, v_bkt_568_);
v___x_590_ = lean_array_uset(v_buckets_x27_588_, v___x_567_, v___x_589_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 1, v___x_590_);
v___x_592_ = v___x_552_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_size_549_);
lean_ctor_set(v_reuseFailAlloc_593_, 1, v___x_590_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
return v___x_592_;
}
}
}
}
}
}
static lean_object* _init_l_Lean_registerBuiltinAttribute___closed__1(void){
_start:
{
lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_598_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__0));
v___x_599_ = lean_mk_io_user_error(v___x_598_);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerBuiltinAttribute(lean_object* v_attr_602_){
_start:
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v_toAttributeImplCore_606_; lean_object* v_name_607_; uint8_t v___x_608_; 
v___x_604_ = l_Lean_attributeMapRef;
v___x_605_ = lean_st_ref_get(v___x_604_);
v_toAttributeImplCore_606_ = lean_ctor_get(v_attr_602_, 0);
v_name_607_ = lean_ctor_get(v_toAttributeImplCore_606_, 1);
lean_inc(v_name_607_);
v___x_608_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_605_, v_name_607_);
lean_dec(v___x_605_);
if (v___x_608_ == 0)
{
uint8_t v___x_609_; 
v___x_609_ = l_Lean_initializing();
if (v___x_609_ == 0)
{
lean_object* v___x_610_; lean_object* v___x_611_; 
lean_dec(v_name_607_);
lean_dec_ref(v_attr_602_);
v___x_610_ = lean_obj_once(&l_Lean_registerBuiltinAttribute___closed__1, &l_Lean_registerBuiltinAttribute___closed__1_once, _init_l_Lean_registerBuiltinAttribute___closed__1);
v___x_611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_611_, 0, v___x_610_);
return v___x_611_;
}
else
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_612_ = lean_st_ref_take(v___x_604_);
v___x_613_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v___x_612_, v_name_607_, v_attr_602_);
v___x_614_ = lean_st_ref_put(v___x_604_, v___x_613_);
v___x_615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_615_, 0, v___x_614_);
return v___x_615_;
}
}
else
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; 
lean_dec_ref(v_attr_602_);
v___x_616_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__2));
v___x_617_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_607_, v___x_608_);
v___x_618_ = lean_string_append(v___x_616_, v___x_617_);
lean_dec_ref(v___x_617_);
v___x_619_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__3));
v___x_620_ = lean_string_append(v___x_618_, v___x_619_);
v___x_621_ = lean_mk_io_user_error(v___x_620_);
v___x_622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_622_, 0, v___x_621_);
return v___x_622_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerBuiltinAttribute___boxed(lean_object* v_attr_623_, lean_object* v_a_624_){
_start:
{
lean_object* v_res_625_; 
v_res_625_ = l_Lean_registerBuiltinAttribute(v_attr_623_);
return v_res_625_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0(lean_object* v_00_u03b2_626_, lean_object* v_m_627_, lean_object* v_a_628_){
_start:
{
uint8_t v___x_629_; 
v___x_629_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_m_627_, v_a_628_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___boxed(lean_object* v_00_u03b2_630_, lean_object* v_m_631_, lean_object* v_a_632_){
_start:
{
uint8_t v_res_633_; lean_object* v_r_634_; 
v_res_633_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0(v_00_u03b2_630_, v_m_631_, v_a_632_);
lean_dec(v_a_632_);
lean_dec_ref(v_m_631_);
v_r_634_ = lean_box(v_res_633_);
return v_r_634_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1(lean_object* v_00_u03b2_635_, lean_object* v_m_636_, lean_object* v_a_637_, lean_object* v_b_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_m_636_, v_a_637_, v_b_638_);
return v___x_639_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0(lean_object* v_00_u03b2_640_, lean_object* v_a_641_, lean_object* v_x_642_){
_start:
{
uint8_t v___x_643_; 
v___x_643_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_641_, v_x_642_);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___boxed(lean_object* v_00_u03b2_644_, lean_object* v_a_645_, lean_object* v_x_646_){
_start:
{
uint8_t v_res_647_; lean_object* v_r_648_; 
v_res_647_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0(v_00_u03b2_644_, v_a_645_, v_x_646_);
lean_dec(v_x_646_);
lean_dec(v_a_645_);
v_r_648_ = lean_box(v_res_647_);
return v_r_648_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2(lean_object* v_00_u03b2_649_, lean_object* v_data_650_){
_start:
{
lean_object* v___x_651_; 
v___x_651_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(v_data_650_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3(lean_object* v_00_u03b2_652_, lean_object* v_a_653_, lean_object* v_b_654_, lean_object* v_x_655_){
_start:
{
lean_object* v___x_656_; 
v___x_656_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(v_a_653_, v_b_654_, v_x_655_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_657_, lean_object* v_i_658_, lean_object* v_source_659_, lean_object* v_target_660_){
_start:
{
lean_object* v___x_661_; 
v___x_661_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3___redArg(v_i_658_, v_source_659_, v_target_660_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_662_, lean_object* v_x_663_, lean_object* v_x_664_){
_start:
{
lean_object* v___x_665_; 
v___x_665_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(v_x_663_, v_x_664_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_667_ = lean_box(1);
v___x_668_ = lean_st_mk_ref(v___x_667_);
v___x_669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_669_, 0, v___x_668_);
return v___x_669_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2____boxed(lean_object* v_a_670_){
_start:
{
lean_object* v_res_671_; 
v_res_671_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2_();
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAutomationAttr(lean_object* v_attrName_672_, lean_object* v_isGuardedBy_673_){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_675_ = l_Lean_automationAttrsRef;
v___x_676_ = lean_st_ref_take(v___x_675_);
v___x_677_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_attrName_672_, v_isGuardedBy_673_, v___x_676_);
v___x_678_ = lean_st_ref_put(v___x_675_, v___x_677_);
v___x_679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_679_, 0, v___x_678_);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAutomationAttr___boxed(lean_object* v_attrName_680_, lean_object* v_isGuardedBy_681_, lean_object* v_a_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l_Lean_registerAutomationAttr(v_attrName_680_, v_isGuardedBy_681_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttr(lean_object* v_attrName_684_){
_start:
{
lean_object* v___x_686_; lean_object* v___x_687_; uint8_t v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_686_ = l_Lean_automationAttrsRef;
v___x_687_ = lean_st_ref_get(v___x_686_);
v___x_688_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_attrName_684_, v___x_687_);
lean_dec(v___x_687_);
v___x_689_ = lean_box(v___x_688_);
v___x_690_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_690_, 0, v___x_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttr___boxed(lean_object* v_attrName_691_, lean_object* v_a_692_){
_start:
{
lean_object* v_res_693_; 
v_res_693_ = l_Lean_isAutomationAttr(v_attrName_691_);
lean_dec(v_attrName_691_);
return v_res_693_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttrGuardedBy(lean_object* v_attrName_694_, lean_object* v_p_695_, lean_object* v_declName_696_, lean_object* v_stx_697_, lean_object* v_a_698_, lean_object* v_a_699_){
_start:
{
lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_701_ = l_Lean_automationAttrsRef;
v___x_702_ = lean_st_ref_get(v___x_701_);
v___x_703_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_702_, v_attrName_694_);
lean_dec(v___x_702_);
if (lean_obj_tag(v___x_703_) == 1)
{
lean_object* v_val_704_; lean_object* v___x_705_; 
v_val_704_ = lean_ctor_get(v___x_703_, 0);
lean_inc(v_val_704_);
lean_dec_ref_known(v___x_703_, 1);
lean_inc(v_a_699_);
lean_inc_ref(v_a_698_);
v___x_705_ = lean_apply_6(v_val_704_, v_p_695_, v_declName_696_, v_stx_697_, v_a_698_, v_a_699_, lean_box(0));
return v___x_705_;
}
else
{
uint8_t v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; 
lean_dec(v___x_703_);
lean_dec(v_stx_697_);
lean_dec(v_declName_696_);
lean_dec_ref(v_p_695_);
v___x_706_ = 0;
v___x_707_ = lean_box(v___x_706_);
v___x_708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_708_, 0, v___x_707_);
return v___x_708_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttrGuardedBy___boxed(lean_object* v_attrName_709_, lean_object* v_p_710_, lean_object* v_declName_711_, lean_object* v_stx_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l_Lean_isAutomationAttrGuardedBy(v_attrName_709_, v_p_710_, v_declName_711_, v_stx_712_, v_a_713_, v_a_714_);
lean_dec(v_a_714_);
lean_dec_ref(v_a_713_);
lean_dec(v_attrName_709_);
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(lean_object* v_ref_717_, lean_object* v_msg_718_, lean_object* v___y_719_, lean_object* v___y_720_){
_start:
{
lean_object* v_toCold_722_; lean_object* v_currRecDepth_723_; lean_object* v_ref_724_; uint16_t v_optionFlags_725_; uint8_t v_suppressElabErrors_726_; uint8_t v_checkDeprecated_727_; uint8_t v_isRecordingDeps_728_; lean_object* v_ref_729_; lean_object* v___x_730_; lean_object* v___x_731_; 
v_toCold_722_ = lean_ctor_get(v___y_719_, 0);
v_currRecDepth_723_ = lean_ctor_get(v___y_719_, 1);
v_ref_724_ = lean_ctor_get(v___y_719_, 2);
v_optionFlags_725_ = lean_ctor_get_uint16(v___y_719_, sizeof(void*)*3);
v_suppressElabErrors_726_ = lean_ctor_get_uint8(v___y_719_, sizeof(void*)*3 + 2);
v_checkDeprecated_727_ = lean_ctor_get_uint8(v___y_719_, sizeof(void*)*3 + 3);
v_isRecordingDeps_728_ = lean_ctor_get_uint8(v___y_719_, sizeof(void*)*3 + 4);
v_ref_729_ = l_Lean_replaceRef(v_ref_717_, v_ref_724_);
lean_inc(v_currRecDepth_723_);
lean_inc_ref(v_toCold_722_);
v___x_730_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_730_, 0, v_toCold_722_);
lean_ctor_set(v___x_730_, 1, v_currRecDepth_723_);
lean_ctor_set(v___x_730_, 2, v_ref_729_);
lean_ctor_set_uint16(v___x_730_, sizeof(void*)*3, v_optionFlags_725_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*3 + 2, v_suppressElabErrors_726_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*3 + 3, v_checkDeprecated_727_);
lean_ctor_set_uint8(v___x_730_, sizeof(void*)*3 + 4, v_isRecordingDeps_728_);
v___x_731_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v_msg_718_, v___x_730_, v___y_720_);
lean_dec_ref_known(v___x_730_, 3);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg___boxed(lean_object* v_ref_732_, lean_object* v_msg_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
lean_object* v_res_737_; 
v_res_737_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_ref_732_, v_msg_733_, v___y_734_, v___y_735_);
lean_dec(v___y_735_);
lean_dec_ref(v___y_734_);
lean_dec(v_ref_732_);
return v_res_737_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_ensureNoArgs___closed__4(void){
_start:
{
lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_746_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__3));
v___x_747_ = l_Lean_stringToMessageData(v___x_746_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_ensureNoArgs(lean_object* v_stx_754_, lean_object* v_a_755_, lean_object* v_a_756_){
_start:
{
lean_object* v___x_758_; lean_object* v___x_768_; uint8_t v___x_769_; 
lean_inc(v_stx_754_);
v___x_758_ = l_Lean_Syntax_getKind(v_stx_754_);
v___x_768_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__6));
v___x_769_ = lean_name_eq(v___x_758_, v___x_768_);
if (v___x_769_ == 0)
{
goto v___jp_759_;
}
else
{
lean_object* v___x_770_; lean_object* v___x_771_; uint8_t v___x_772_; 
v___x_770_ = lean_unsigned_to_nat(1u);
v___x_771_ = l_Lean_Syntax_getArg(v_stx_754_, v___x_770_);
v___x_772_ = l_Lean_Syntax_isNone(v___x_771_);
lean_dec(v___x_771_);
if (v___x_772_ == 0)
{
goto v___jp_759_;
}
else
{
lean_object* v___x_773_; lean_object* v___x_774_; uint8_t v___x_775_; 
v___x_773_ = lean_unsigned_to_nat(2u);
v___x_774_ = l_Lean_Syntax_getArg(v_stx_754_, v___x_773_);
v___x_775_ = l_Lean_Syntax_isNone(v___x_774_);
lean_dec(v___x_774_);
if (v___x_775_ == 0)
{
goto v___jp_759_;
}
else
{
lean_object* v___x_776_; lean_object* v___x_777_; 
lean_dec(v___x_758_);
lean_dec(v_stx_754_);
v___x_776_ = lean_box(0);
v___x_777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_777_, 0, v___x_776_);
return v___x_777_;
}
}
}
v___jp_759_:
{
lean_object* v___x_760_; uint8_t v___x_761_; 
v___x_760_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__2));
v___x_761_ = lean_name_eq(v___x_758_, v___x_760_);
lean_dec(v___x_758_);
if (v___x_761_ == 0)
{
if (lean_obj_tag(v_stx_754_) == 0)
{
lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_762_ = lean_box(0);
v___x_763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_763_, 0, v___x_762_);
return v___x_763_;
}
else
{
lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_764_ = lean_obj_once(&l_Lean_Attribute_Builtin_ensureNoArgs___closed__4, &l_Lean_Attribute_Builtin_ensureNoArgs___closed__4_once, _init_l_Lean_Attribute_Builtin_ensureNoArgs___closed__4);
v___x_765_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_754_, v___x_764_, v_a_755_, v_a_756_);
lean_dec(v_stx_754_);
return v___x_765_;
}
}
else
{
lean_object* v___x_766_; lean_object* v___x_767_; 
lean_dec(v_stx_754_);
v___x_766_ = lean_box(0);
v___x_767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_767_, 0, v___x_766_);
return v___x_767_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___boxed(lean_object* v_stx_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_){
_start:
{
lean_object* v_res_782_; 
v_res_782_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_778_, v_a_779_, v_a_780_);
lean_dec(v_a_780_);
lean_dec_ref(v_a_779_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0(lean_object* v_00_u03b1_783_, lean_object* v_ref_784_, lean_object* v_msg_785_, lean_object* v___y_786_, lean_object* v___y_787_){
_start:
{
lean_object* v___x_789_; 
v___x_789_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_ref_784_, v_msg_785_, v___y_786_, v___y_787_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___boxed(lean_object* v_00_u03b1_790_, lean_object* v_ref_791_, lean_object* v_msg_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_){
_start:
{
lean_object* v_res_796_; 
v_res_796_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0(v_00_u03b1_790_, v_ref_791_, v_msg_792_, v___y_793_, v___y_794_);
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
lean_dec(v_ref_791_);
return v_res_796_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_getIdent_x3f___closed__5(void){
_start:
{
lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_810_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent_x3f___closed__4));
v___x_811_ = l_Lean_stringToMessageData(v___x_810_);
return v___x_811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent_x3f(lean_object* v_stx_812_, lean_object* v_a_813_, lean_object* v_a_814_){
_start:
{
lean_object* v___x_824_; lean_object* v___x_825_; uint8_t v___x_826_; 
lean_inc(v_stx_812_);
v___x_824_ = l_Lean_Syntax_getKind(v_stx_812_);
v___x_825_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__6));
v___x_826_ = lean_name_eq(v___x_824_, v___x_825_);
if (v___x_826_ == 0)
{
lean_object* v___x_827_; uint8_t v___x_828_; 
v___x_827_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent_x3f___closed__1));
v___x_828_ = lean_name_eq(v___x_824_, v___x_827_);
if (v___x_828_ == 0)
{
lean_object* v___x_829_; uint8_t v___x_830_; 
v___x_829_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent_x3f___closed__3));
v___x_830_ = lean_name_eq(v___x_824_, v___x_829_);
lean_dec(v___x_824_);
if (v___x_830_ == 0)
{
lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_831_ = lean_obj_once(&l_Lean_Attribute_Builtin_getIdent_x3f___closed__5, &l_Lean_Attribute_Builtin_getIdent_x3f___closed__5_once, _init_l_Lean_Attribute_Builtin_getIdent_x3f___closed__5);
v___x_832_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_812_, v___x_831_, v_a_813_, v_a_814_);
lean_dec(v_stx_812_);
return v___x_832_;
}
else
{
goto v___jp_816_;
}
}
else
{
lean_dec(v___x_824_);
goto v___jp_816_;
}
}
else
{
lean_object* v___x_833_; lean_object* v___x_834_; uint8_t v___x_835_; 
lean_dec(v___x_824_);
v___x_833_ = lean_unsigned_to_nat(1u);
v___x_834_ = l_Lean_Syntax_getArg(v_stx_812_, v___x_833_);
lean_dec(v_stx_812_);
v___x_835_ = l_Lean_Syntax_isNone(v___x_834_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; lean_object* v___x_837_; uint8_t v___x_838_; 
v___x_836_ = lean_unsigned_to_nat(0u);
v___x_837_ = l_Lean_Syntax_getArg(v___x_834_, v___x_836_);
lean_dec(v___x_834_);
v___x_838_ = l_Lean_Syntax_isIdent(v___x_837_);
if (v___x_838_ == 0)
{
lean_dec(v___x_837_);
goto v___jp_821_;
}
else
{
lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_839_, 0, v___x_837_);
v___x_840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_840_, 0, v___x_839_);
return v___x_840_;
}
}
else
{
lean_dec(v___x_834_);
goto v___jp_821_;
}
}
v___jp_816_:
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_817_ = lean_unsigned_to_nat(1u);
v___x_818_ = l_Lean_Syntax_getArg(v_stx_812_, v___x_817_);
lean_dec(v_stx_812_);
v___x_819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_819_, 0, v___x_818_);
v___x_820_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_820_, 0, v___x_819_);
return v___x_820_;
}
v___jp_821_:
{
lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_822_ = lean_box(0);
v___x_823_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_823_, 0, v___x_822_);
return v___x_823_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___boxed(lean_object* v_stx_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_){
_start:
{
lean_object* v_res_845_; 
v_res_845_ = l_Lean_Attribute_Builtin_getIdent_x3f(v_stx_841_, v_a_842_, v_a_843_);
lean_dec(v_a_843_);
lean_dec_ref(v_a_842_);
return v_res_845_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_getIdent___closed__1(void){
_start:
{
lean_object* v___x_847_; lean_object* v___x_848_; 
v___x_847_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent___closed__0));
v___x_848_ = l_Lean_stringToMessageData(v___x_847_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent(lean_object* v_stx_849_, lean_object* v_a_850_, lean_object* v_a_851_){
_start:
{
lean_object* v___x_853_; 
lean_inc(v_stx_849_);
v___x_853_ = l_Lean_Attribute_Builtin_getIdent_x3f(v_stx_849_, v_a_850_, v_a_851_);
if (lean_obj_tag(v___x_853_) == 0)
{
lean_object* v_a_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_867_; 
v_a_854_ = lean_ctor_get(v___x_853_, 0);
v_isSharedCheck_867_ = !lean_is_exclusive(v___x_853_);
if (v_isSharedCheck_867_ == 0)
{
v___x_856_ = v___x_853_;
v_isShared_857_ = v_isSharedCheck_867_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_a_854_);
lean_dec(v___x_853_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_867_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
if (lean_obj_tag(v_a_854_) == 0)
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
lean_del_object(v___x_856_);
v___x_858_ = lean_obj_once(&l_Lean_Attribute_Builtin_getIdent___closed__1, &l_Lean_Attribute_Builtin_getIdent___closed__1_once, _init_l_Lean_Attribute_Builtin_getIdent___closed__1);
lean_inc(v_stx_849_);
v___x_859_ = l_Lean_MessageData_ofSyntax(v_stx_849_);
v___x_860_ = l_Lean_indentD(v___x_859_);
v___x_861_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_861_, 0, v___x_858_);
lean_ctor_set(v___x_861_, 1, v___x_860_);
v___x_862_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_849_, v___x_861_, v_a_850_, v_a_851_);
lean_dec(v_stx_849_);
return v___x_862_;
}
else
{
lean_object* v_val_863_; lean_object* v___x_865_; 
lean_dec(v_stx_849_);
v_val_863_ = lean_ctor_get(v_a_854_, 0);
lean_inc(v_val_863_);
lean_dec_ref_known(v_a_854_, 1);
if (v_isShared_857_ == 0)
{
lean_ctor_set(v___x_856_, 0, v_val_863_);
v___x_865_ = v___x_856_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v_val_863_);
v___x_865_ = v_reuseFailAlloc_866_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
return v___x_865_;
}
}
}
}
else
{
lean_object* v_a_868_; lean_object* v___x_870_; uint8_t v_isShared_871_; uint8_t v_isSharedCheck_875_; 
lean_dec(v_stx_849_);
v_a_868_ = lean_ctor_get(v___x_853_, 0);
v_isSharedCheck_875_ = !lean_is_exclusive(v___x_853_);
if (v_isSharedCheck_875_ == 0)
{
v___x_870_ = v___x_853_;
v_isShared_871_ = v_isSharedCheck_875_;
goto v_resetjp_869_;
}
else
{
lean_inc(v_a_868_);
lean_dec(v___x_853_);
v___x_870_ = lean_box(0);
v_isShared_871_ = v_isSharedCheck_875_;
goto v_resetjp_869_;
}
v_resetjp_869_:
{
lean_object* v___x_873_; 
if (v_isShared_871_ == 0)
{
v___x_873_ = v___x_870_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v_a_868_);
v___x_873_ = v_reuseFailAlloc_874_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
return v___x_873_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent___boxed(lean_object* v_stx_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_){
_start:
{
lean_object* v_res_880_; 
v_res_880_ = l_Lean_Attribute_Builtin_getIdent(v_stx_876_, v_a_877_, v_a_878_);
lean_dec(v_a_878_);
lean_dec_ref(v_a_877_);
return v_res_880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId_x3f(lean_object* v_stx_881_, lean_object* v_a_882_, lean_object* v_a_883_){
_start:
{
lean_object* v___x_885_; 
v___x_885_ = l_Lean_Attribute_Builtin_getIdent_x3f(v_stx_881_, v_a_882_, v_a_883_);
if (lean_obj_tag(v___x_885_) == 0)
{
lean_object* v_a_886_; lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_906_; 
v_a_886_ = lean_ctor_get(v___x_885_, 0);
v_isSharedCheck_906_ = !lean_is_exclusive(v___x_885_);
if (v_isSharedCheck_906_ == 0)
{
v___x_888_ = v___x_885_;
v_isShared_889_ = v_isSharedCheck_906_;
goto v_resetjp_887_;
}
else
{
lean_inc(v_a_886_);
lean_dec(v___x_885_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_906_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
if (lean_obj_tag(v_a_886_) == 0)
{
lean_object* v___x_890_; lean_object* v___x_892_; 
v___x_890_ = lean_box(0);
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 0, v___x_890_);
v___x_892_ = v___x_888_;
goto v_reusejp_891_;
}
else
{
lean_object* v_reuseFailAlloc_893_; 
v_reuseFailAlloc_893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_893_, 0, v___x_890_);
v___x_892_ = v_reuseFailAlloc_893_;
goto v_reusejp_891_;
}
v_reusejp_891_:
{
return v___x_892_;
}
}
else
{
lean_object* v_val_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_905_; 
v_val_894_ = lean_ctor_get(v_a_886_, 0);
v_isSharedCheck_905_ = !lean_is_exclusive(v_a_886_);
if (v_isSharedCheck_905_ == 0)
{
v___x_896_ = v_a_886_;
v_isShared_897_ = v_isSharedCheck_905_;
goto v_resetjp_895_;
}
else
{
lean_inc(v_val_894_);
lean_dec(v_a_886_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_905_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
lean_object* v___x_898_; lean_object* v___x_900_; 
v___x_898_ = l_Lean_Syntax_getId(v_val_894_);
lean_dec(v_val_894_);
if (v_isShared_897_ == 0)
{
lean_ctor_set(v___x_896_, 0, v___x_898_);
v___x_900_ = v___x_896_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v___x_898_);
v___x_900_ = v_reuseFailAlloc_904_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
lean_object* v___x_902_; 
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 0, v___x_900_);
v___x_902_ = v___x_888_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_900_);
v___x_902_ = v_reuseFailAlloc_903_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
return v___x_902_;
}
}
}
}
}
}
else
{
lean_object* v_a_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_914_; 
v_a_907_ = lean_ctor_get(v___x_885_, 0);
v_isSharedCheck_914_ = !lean_is_exclusive(v___x_885_);
if (v_isSharedCheck_914_ == 0)
{
v___x_909_ = v___x_885_;
v_isShared_910_ = v_isSharedCheck_914_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_a_907_);
lean_dec(v___x_885_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_914_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v___x_912_; 
if (v_isShared_910_ == 0)
{
v___x_912_ = v___x_909_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v_a_907_);
v___x_912_ = v_reuseFailAlloc_913_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
return v___x_912_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId_x3f___boxed(lean_object* v_stx_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_){
_start:
{
lean_object* v_res_919_; 
v_res_919_ = l_Lean_Attribute_Builtin_getId_x3f(v_stx_915_, v_a_916_, v_a_917_);
lean_dec(v_a_917_);
lean_dec_ref(v_a_916_);
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId(lean_object* v_stx_920_, lean_object* v_a_921_, lean_object* v_a_922_){
_start:
{
lean_object* v___x_924_; 
v___x_924_ = l_Lean_Attribute_Builtin_getIdent(v_stx_920_, v_a_921_, v_a_922_);
if (lean_obj_tag(v___x_924_) == 0)
{
lean_object* v_a_925_; lean_object* v___x_927_; uint8_t v_isShared_928_; uint8_t v_isSharedCheck_933_; 
v_a_925_ = lean_ctor_get(v___x_924_, 0);
v_isSharedCheck_933_ = !lean_is_exclusive(v___x_924_);
if (v_isSharedCheck_933_ == 0)
{
v___x_927_ = v___x_924_;
v_isShared_928_ = v_isSharedCheck_933_;
goto v_resetjp_926_;
}
else
{
lean_inc(v_a_925_);
lean_dec(v___x_924_);
v___x_927_ = lean_box(0);
v_isShared_928_ = v_isSharedCheck_933_;
goto v_resetjp_926_;
}
v_resetjp_926_:
{
lean_object* v___x_929_; lean_object* v___x_931_; 
v___x_929_ = l_Lean_Syntax_getId(v_a_925_);
lean_dec(v_a_925_);
if (v_isShared_928_ == 0)
{
lean_ctor_set(v___x_927_, 0, v___x_929_);
v___x_931_ = v___x_927_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_929_);
v___x_931_ = v_reuseFailAlloc_932_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
return v___x_931_;
}
}
}
else
{
lean_object* v_a_934_; lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_941_; 
v_a_934_ = lean_ctor_get(v___x_924_, 0);
v_isSharedCheck_941_ = !lean_is_exclusive(v___x_924_);
if (v_isSharedCheck_941_ == 0)
{
v___x_936_ = v___x_924_;
v_isShared_937_ = v_isSharedCheck_941_;
goto v_resetjp_935_;
}
else
{
lean_inc(v_a_934_);
lean_dec(v___x_924_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_941_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
lean_object* v___x_939_; 
if (v_isShared_937_ == 0)
{
v___x_939_ = v___x_936_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v_a_934_);
v___x_939_ = v_reuseFailAlloc_940_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
return v___x_939_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId___boxed(lean_object* v_stx_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_){
_start:
{
lean_object* v_res_946_; 
v_res_946_ = l_Lean_Attribute_Builtin_getId(v_stx_942_, v_a_943_, v_a_944_);
lean_dec(v_a_944_);
lean_dec_ref(v_a_943_);
return v_res_946_;
}
}
static lean_object* _init_l_Lean_getAttrParamOptPrio___closed__1(void){
_start:
{
lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_948_ = ((lean_object*)(l_Lean_getAttrParamOptPrio___closed__0));
v___x_949_ = l_Lean_stringToMessageData(v___x_948_);
return v___x_949_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAttrParamOptPrio(lean_object* v_optPrioStx_950_, lean_object* v_a_951_, lean_object* v_a_952_){
_start:
{
uint8_t v___x_954_; 
v___x_954_ = l_Lean_Syntax_isNone(v_optPrioStx_950_);
if (v___x_954_ == 0)
{
lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; 
v___x_955_ = lean_unsigned_to_nat(0u);
v___x_956_ = l_Lean_Syntax_getArg(v_optPrioStx_950_, v___x_955_);
v___x_957_ = l_Lean_Syntax_isNatLit_x3f(v___x_956_);
lean_dec(v___x_956_);
if (lean_obj_tag(v___x_957_) == 0)
{
lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; 
v___x_958_ = lean_obj_once(&l_Lean_getAttrParamOptPrio___closed__1, &l_Lean_getAttrParamOptPrio___closed__1_once, _init_l_Lean_getAttrParamOptPrio___closed__1);
lean_inc(v_optPrioStx_950_);
v___x_959_ = l_Lean_MessageData_ofSyntax(v_optPrioStx_950_);
v___x_960_ = l_Lean_indentD(v___x_959_);
v___x_961_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_961_, 0, v___x_958_);
lean_ctor_set(v___x_961_, 1, v___x_960_);
v___x_962_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_optPrioStx_950_, v___x_961_, v_a_951_, v_a_952_);
lean_dec(v_optPrioStx_950_);
return v___x_962_;
}
else
{
lean_object* v_val_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_970_; 
lean_dec(v_optPrioStx_950_);
v_val_963_ = lean_ctor_get(v___x_957_, 0);
v_isSharedCheck_970_ = !lean_is_exclusive(v___x_957_);
if (v_isSharedCheck_970_ == 0)
{
v___x_965_ = v___x_957_;
v_isShared_966_ = v_isSharedCheck_970_;
goto v_resetjp_964_;
}
else
{
lean_inc(v_val_963_);
lean_dec(v___x_957_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_970_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
lean_object* v___x_968_; 
if (v_isShared_966_ == 0)
{
lean_ctor_set_tag(v___x_965_, 0);
v___x_968_ = v___x_965_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v_val_963_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
return v___x_968_;
}
}
}
}
else
{
lean_object* v___x_971_; lean_object* v___x_972_; 
lean_dec(v_optPrioStx_950_);
v___x_971_ = lean_unsigned_to_nat(1000u);
v___x_972_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_972_, 0, v___x_971_);
return v___x_972_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttrParamOptPrio___boxed(lean_object* v_optPrioStx_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_){
_start:
{
lean_object* v_res_977_; 
v_res_977_ = l_Lean_getAttrParamOptPrio(v_optPrioStx_973_, v_a_974_, v_a_975_);
lean_dec(v_a_975_);
lean_dec_ref(v_a_974_);
return v_res_977_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_getPrio___closed__1(void){
_start:
{
lean_object* v___x_979_; lean_object* v___x_980_; 
v___x_979_ = ((lean_object*)(l_Lean_Attribute_Builtin_getPrio___closed__0));
v___x_980_ = l_Lean_stringToMessageData(v___x_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getPrio(lean_object* v_stx_981_, lean_object* v_a_982_, lean_object* v_a_983_){
_start:
{
lean_object* v___x_985_; lean_object* v___x_986_; uint8_t v___x_987_; 
lean_inc(v_stx_981_);
v___x_985_ = l_Lean_Syntax_getKind(v_stx_981_);
v___x_986_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__6));
v___x_987_ = lean_name_eq(v___x_985_, v___x_986_);
lean_dec(v___x_985_);
if (v___x_987_ == 0)
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; 
v___x_988_ = lean_obj_once(&l_Lean_Attribute_Builtin_getPrio___closed__1, &l_Lean_Attribute_Builtin_getPrio___closed__1_once, _init_l_Lean_Attribute_Builtin_getPrio___closed__1);
lean_inc(v_stx_981_);
v___x_989_ = l_Lean_MessageData_ofSyntax(v_stx_981_);
v___x_990_ = l_Lean_indentD(v___x_989_);
v___x_991_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_991_, 0, v___x_988_);
lean_ctor_set(v___x_991_, 1, v___x_990_);
v___x_992_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_981_, v___x_991_, v_a_982_, v_a_983_);
lean_dec(v_stx_981_);
return v___x_992_;
}
else
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_993_ = lean_unsigned_to_nat(1u);
v___x_994_ = l_Lean_Syntax_getArg(v_stx_981_, v___x_993_);
lean_dec(v_stx_981_);
v___x_995_ = l_Lean_getAttrParamOptPrio(v___x_994_, v_a_982_, v_a_983_);
return v___x_995_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getPrio___boxed(lean_object* v_stx_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l_Lean_Attribute_Builtin_getPrio(v_stx_996_, v_a_997_, v_a_998_);
lean_dec(v_a_998_);
lean_dec_ref(v_a_997_);
return v_res_1000_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1(void){
_start:
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_1002_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__0));
v___x_1003_ = l_Lean_stringToMessageData(v___x_1002_);
return v___x_1003_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3(void){
_start:
{
lean_object* v___x_1005_; lean_object* v___x_1006_; 
v___x_1005_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__2));
v___x_1006_ = l_Lean_stringToMessageData(v___x_1005_);
return v___x_1006_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5(void){
_start:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; 
v___x_1008_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_1009_ = l_Lean_stringToMessageData(v___x_1008_);
return v___x_1009_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___redArg(lean_object* v_inst_1010_, lean_object* v_inst_1011_, lean_object* v_name_1012_, uint8_t v_kind_1013_){
_start:
{
lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___y_1020_; 
v___x_1014_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1);
v___x_1015_ = l_Lean_MessageData_ofName(v_name_1012_);
v___x_1016_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1014_);
lean_ctor_set(v___x_1016_, 1, v___x_1015_);
v___x_1017_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3);
v___x_1018_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1018_, 0, v___x_1016_);
lean_ctor_set(v___x_1018_, 1, v___x_1017_);
switch(v_kind_1013_)
{
case 0:
{
lean_object* v___x_1027_; 
v___x_1027_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__0));
v___y_1020_ = v___x_1027_;
goto v___jp_1019_;
}
case 1:
{
lean_object* v___x_1028_; 
v___x_1028_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__1));
v___y_1020_ = v___x_1028_;
goto v___jp_1019_;
}
default: 
{
lean_object* v___x_1029_; 
v___x_1029_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
v___y_1020_ = v___x_1029_;
goto v___jp_1019_;
}
}
v___jp_1019_:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
lean_inc_ref(v___y_1020_);
v___x_1021_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1021_, 0, v___y_1020_);
v___x_1022_ = l_Lean_MessageData_ofFormat(v___x_1021_);
v___x_1023_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1018_);
lean_ctor_set(v___x_1023_, 1, v___x_1022_);
v___x_1024_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_1025_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1023_);
lean_ctor_set(v___x_1025_, 1, v___x_1024_);
v___x_1026_ = l_Lean_throwError___redArg(v_inst_1010_, v_inst_1011_, v___x_1025_);
return v___x_1026_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___redArg___boxed(lean_object* v_inst_1030_, lean_object* v_inst_1031_, lean_object* v_name_1032_, lean_object* v_kind_1033_){
_start:
{
uint8_t v_kind_boxed_1034_; lean_object* v_res_1035_; 
v_kind_boxed_1034_ = lean_unbox(v_kind_1033_);
v_res_1035_ = l_Lean_throwAttrMustBeGlobal___redArg(v_inst_1030_, v_inst_1031_, v_name_1032_, v_kind_boxed_1034_);
return v_res_1035_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal(lean_object* v_m_1036_, lean_object* v_inst_1037_, lean_object* v_inst_1038_, lean_object* v_00_u03b1_1039_, lean_object* v_name_1040_, uint8_t v_kind_1041_){
_start:
{
lean_object* v___x_1042_; 
v___x_1042_ = l_Lean_throwAttrMustBeGlobal___redArg(v_inst_1037_, v_inst_1038_, v_name_1040_, v_kind_1041_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___boxed(lean_object* v_m_1043_, lean_object* v_inst_1044_, lean_object* v_inst_1045_, lean_object* v_00_u03b1_1046_, lean_object* v_name_1047_, lean_object* v_kind_1048_){
_start:
{
uint8_t v_kind_boxed_1049_; lean_object* v_res_1050_; 
v_kind_boxed_1049_ = lean_unbox(v_kind_1048_);
v_res_1050_ = l_Lean_throwAttrMustBeGlobal(v_m_1043_, v_inst_1044_, v_inst_1045_, v_00_u03b1_1046_, v_name_1047_, v_kind_boxed_1049_);
return v_res_1050_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1(void){
_start:
{
lean_object* v___x_1052_; lean_object* v___x_1053_; 
v___x_1052_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___redArg___closed__0));
v___x_1053_ = l_Lean_stringToMessageData(v___x_1052_);
return v___x_1053_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3(void){
_start:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1055_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___redArg___closed__2));
v___x_1056_ = l_Lean_stringToMessageData(v___x_1055_);
return v___x_1056_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5(void){
_start:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; 
v___x_1058_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___redArg___closed__4));
v___x_1059_ = l_Lean_stringToMessageData(v___x_1058_);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___redArg(lean_object* v_inst_1060_, lean_object* v_inst_1061_, lean_object* v_attrName_1062_, lean_object* v_declName_1063_){
_start:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; uint8_t v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1064_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1065_ = l_Lean_MessageData_ofName(v_attrName_1062_);
v___x_1066_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1064_);
lean_ctor_set(v___x_1066_, 1, v___x_1065_);
v___x_1067_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1068_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1068_, 0, v___x_1066_);
lean_ctor_set(v___x_1068_, 1, v___x_1067_);
v___x_1069_ = 0;
v___x_1070_ = l_Lean_MessageData_ofConstName(v_declName_1063_, v___x_1069_);
v___x_1071_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1071_, 0, v___x_1068_);
lean_ctor_set(v___x_1071_, 1, v___x_1070_);
v___x_1072_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5);
v___x_1073_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1073_, 0, v___x_1071_);
lean_ctor_set(v___x_1073_, 1, v___x_1072_);
v___x_1074_ = l_Lean_throwError___redArg(v_inst_1060_, v_inst_1061_, v___x_1073_);
return v___x_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule(lean_object* v_m_1075_, lean_object* v_inst_1076_, lean_object* v_inst_1077_, lean_object* v_00_u03b1_1078_, lean_object* v_attrName_1079_, lean_object* v_declName_1080_){
_start:
{
lean_object* v___x_1081_; 
v___x_1081_ = l_Lean_throwAttrDeclInImportedModule___redArg(v_inst_1076_, v_inst_1077_, v_attrName_1079_, v_declName_1080_);
return v___x_1081_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1(void){
_start:
{
lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1083_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___redArg___closed__0));
v___x_1084_ = l_Lean_stringToMessageData(v___x_1083_);
return v___x_1084_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3(void){
_start:
{
lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1086_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___redArg___closed__2));
v___x_1087_ = l_Lean_stringToMessageData(v___x_1086_);
return v___x_1087_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___redArg(lean_object* v_inst_1088_, lean_object* v_inst_1089_, lean_object* v_attrName_1090_, lean_object* v_declName_1091_, lean_object* v_asyncPrefix_x3f_1092_){
_start:
{
lean_object* v___y_1094_; 
if (lean_obj_tag(v_asyncPrefix_x3f_1092_) == 0)
{
lean_object* v___x_1107_; 
v___x_1107_ = l_Lean_MessageData_nil;
v___y_1094_ = v___x_1107_;
goto v___jp_1093_;
}
else
{
lean_object* v_val_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v_val_1108_ = lean_ctor_get(v_asyncPrefix_x3f_1092_, 0);
lean_inc(v_val_1108_);
lean_dec_ref_known(v_asyncPrefix_x3f_1092_, 1);
v___x_1109_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3);
v___x_1110_ = l_Lean_MessageData_ofName(v_val_1108_);
v___x_1111_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1109_);
lean_ctor_set(v___x_1111_, 1, v___x_1110_);
v___x_1112_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_1113_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1113_, 0, v___x_1111_);
lean_ctor_set(v___x_1113_, 1, v___x_1112_);
v___y_1094_ = v___x_1113_;
goto v___jp_1093_;
}
v___jp_1093_:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; uint8_t v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; 
v___x_1095_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1096_ = l_Lean_MessageData_ofName(v_attrName_1090_);
v___x_1097_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1097_, 0, v___x_1095_);
lean_ctor_set(v___x_1097_, 1, v___x_1096_);
v___x_1098_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1099_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1097_);
lean_ctor_set(v___x_1099_, 1, v___x_1098_);
v___x_1100_ = 0;
v___x_1101_ = l_Lean_MessageData_ofConstName(v_declName_1091_, v___x_1100_);
v___x_1102_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1099_);
lean_ctor_set(v___x_1102_, 1, v___x_1101_);
v___x_1103_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1);
v___x_1104_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1104_, 0, v___x_1102_);
lean_ctor_set(v___x_1104_, 1, v___x_1103_);
v___x_1105_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1105_, 0, v___x_1104_);
lean_ctor_set(v___x_1105_, 1, v___y_1094_);
v___x_1106_ = l_Lean_throwError___redArg(v_inst_1088_, v_inst_1089_, v___x_1105_);
return v___x_1106_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx(lean_object* v_m_1114_, lean_object* v_inst_1115_, lean_object* v_inst_1116_, lean_object* v_00_u03b1_1117_, lean_object* v_attrName_1118_, lean_object* v_declName_1119_, lean_object* v_asyncPrefix_x3f_1120_){
_start:
{
lean_object* v___x_1121_; 
v___x_1121_ = l_Lean_throwAttrNotInAsyncCtx___redArg(v_inst_1115_, v_inst_1116_, v_attrName_1118_, v_declName_1119_, v_asyncPrefix_x3f_1120_);
return v___x_1121_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1(void){
_start:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; 
v___x_1123_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__0));
v___x_1124_ = l_Lean_stringToMessageData(v___x_1123_);
return v___x_1124_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3(void){
_start:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1126_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__2));
v___x_1127_ = l_Lean_stringToMessageData(v___x_1126_);
return v___x_1127_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5(void){
_start:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1129_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__4));
v___x_1130_ = l_Lean_stringToMessageData(v___x_1129_);
return v___x_1130_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7(void){
_start:
{
lean_object* v___x_1132_; lean_object* v___x_1133_; 
v___x_1132_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__6));
v___x_1133_ = l_Lean_stringToMessageData(v___x_1132_);
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg(lean_object* v_inst_1134_, lean_object* v_inst_1135_, lean_object* v_attrName_1136_, lean_object* v_declName_1137_, lean_object* v_givenType_1138_, lean_object* v_expectedType_1139_){
_start:
{
lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; uint8_t v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; 
v___x_1140_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1141_ = l_Lean_MessageData_ofName(v_attrName_1136_);
lean_inc_ref(v___x_1141_);
v___x_1142_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1140_);
lean_ctor_set(v___x_1142_, 1, v___x_1141_);
v___x_1143_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1144_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1144_, 0, v___x_1142_);
lean_ctor_set(v___x_1144_, 1, v___x_1143_);
v___x_1145_ = 0;
v___x_1146_ = l_Lean_MessageData_ofConstName(v_declName_1137_, v___x_1145_);
v___x_1147_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1147_, 0, v___x_1144_);
lean_ctor_set(v___x_1147_, 1, v___x_1146_);
v___x_1148_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3);
v___x_1149_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1149_, 0, v___x_1147_);
lean_ctor_set(v___x_1149_, 1, v___x_1148_);
v___x_1150_ = l_Lean_indentExpr(v_givenType_1138_);
v___x_1151_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1149_);
lean_ctor_set(v___x_1151_, 1, v___x_1150_);
v___x_1152_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5);
v___x_1153_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1153_, 0, v___x_1151_);
lean_ctor_set(v___x_1153_, 1, v___x_1152_);
v___x_1154_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1153_);
lean_ctor_set(v___x_1154_, 1, v___x_1141_);
v___x_1155_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7);
v___x_1156_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1154_);
lean_ctor_set(v___x_1156_, 1, v___x_1155_);
v___x_1157_ = l_Lean_indentExpr(v_expectedType_1139_);
v___x_1158_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1156_);
lean_ctor_set(v___x_1158_, 1, v___x_1157_);
v___x_1159_ = l_Lean_throwError___redArg(v_inst_1134_, v_inst_1135_, v___x_1158_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclNotOfExpectedType(lean_object* v_m_1160_, lean_object* v_inst_1161_, lean_object* v_inst_1162_, lean_object* v_00_u03b1_1163_, lean_object* v_attrName_1164_, lean_object* v_declName_1165_, lean_object* v_givenType_1166_, lean_object* v_expectedType_1167_){
_start:
{
lean_object* v___x_1168_; 
v___x_1168_ = l_Lean_throwAttrDeclNotOfExpectedType___redArg(v_inst_1161_, v_inst_1162_, v_attrName_1164_, v_declName_1165_, v_givenType_1166_, v_expectedType_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(lean_object* v_constName_1169_, uint8_t v_skipRealize_1170_, lean_object* v___y_1171_){
_start:
{
lean_object* v___x_1173_; lean_object* v_env_1174_; uint8_t v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
v___x_1173_ = lean_st_ref_get(v___y_1171_);
v_env_1174_ = lean_ctor_get(v___x_1173_, 0);
lean_inc_ref(v_env_1174_);
lean_dec(v___x_1173_);
v___x_1175_ = l_Lean_Environment_contains(v_env_1174_, v_constName_1169_, v_skipRealize_1170_);
lean_dec_ref(v_env_1174_);
v___x_1176_ = lean_box(v___x_1175_);
v___x_1177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1176_);
return v___x_1177_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg___boxed(lean_object* v_constName_1178_, lean_object* v_skipRealize_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_){
_start:
{
uint8_t v_skipRealize_boxed_1182_; lean_object* v_res_1183_; 
v_skipRealize_boxed_1182_ = lean_unbox(v_skipRealize_1179_);
v_res_1183_ = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(v_constName_1178_, v_skipRealize_boxed_1182_, v___y_1180_);
lean_dec(v___y_1180_);
lean_dec(v_constName_1178_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1(lean_object* v_constName_1184_, uint8_t v_skipRealize_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_){
_start:
{
lean_object* v___x_1189_; 
v___x_1189_ = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(v_constName_1184_, v_skipRealize_1185_, v___y_1187_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___boxed(lean_object* v_constName_1190_, lean_object* v_skipRealize_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_){
_start:
{
uint8_t v_skipRealize_boxed_1195_; lean_object* v_res_1196_; 
v_skipRealize_boxed_1195_ = lean_unbox(v_skipRealize_1191_);
v_res_1196_ = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1(v_constName_1190_, v_skipRealize_boxed_1195_, v___y_1192_, v___y_1193_);
lean_dec(v___y_1193_);
lean_dec_ref(v___y_1192_);
lean_dec(v_constName_1190_);
return v_res_1196_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(lean_object* v___y_1197_, uint8_t v_isExporting_1198_, lean_object* v___x_1199_, lean_object* v_a_x3f_1200_){
_start:
{
lean_object* v___x_1202_; lean_object* v_env_1203_; lean_object* v_nextMacroScope_1204_; lean_object* v_ngen_1205_; lean_object* v_auxDeclNGen_1206_; lean_object* v_traceState_1207_; lean_object* v_recordedDeps_1208_; lean_object* v_messages_1209_; lean_object* v_infoState_1210_; lean_object* v_snapshotTasks_1211_; lean_object* v___x_1213_; uint8_t v_isShared_1214_; uint8_t v_isSharedCheck_1222_; 
v___x_1202_ = lean_st_ref_take(v___y_1197_);
v_env_1203_ = lean_ctor_get(v___x_1202_, 0);
v_nextMacroScope_1204_ = lean_ctor_get(v___x_1202_, 1);
v_ngen_1205_ = lean_ctor_get(v___x_1202_, 2);
v_auxDeclNGen_1206_ = lean_ctor_get(v___x_1202_, 3);
v_traceState_1207_ = lean_ctor_get(v___x_1202_, 4);
v_recordedDeps_1208_ = lean_ctor_get(v___x_1202_, 6);
v_messages_1209_ = lean_ctor_get(v___x_1202_, 7);
v_infoState_1210_ = lean_ctor_get(v___x_1202_, 8);
v_snapshotTasks_1211_ = lean_ctor_get(v___x_1202_, 9);
v_isSharedCheck_1222_ = !lean_is_exclusive(v___x_1202_);
if (v_isSharedCheck_1222_ == 0)
{
lean_object* v_unused_1223_; 
v_unused_1223_ = lean_ctor_get(v___x_1202_, 5);
lean_dec(v_unused_1223_);
v___x_1213_ = v___x_1202_;
v_isShared_1214_ = v_isSharedCheck_1222_;
goto v_resetjp_1212_;
}
else
{
lean_inc(v_snapshotTasks_1211_);
lean_inc(v_infoState_1210_);
lean_inc(v_messages_1209_);
lean_inc(v_recordedDeps_1208_);
lean_inc(v_traceState_1207_);
lean_inc(v_auxDeclNGen_1206_);
lean_inc(v_ngen_1205_);
lean_inc(v_nextMacroScope_1204_);
lean_inc(v_env_1203_);
lean_dec(v___x_1202_);
v___x_1213_ = lean_box(0);
v_isShared_1214_ = v_isSharedCheck_1222_;
goto v_resetjp_1212_;
}
v_resetjp_1212_:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1218_; 
v___x_1215_ = lean_box(0);
v___x_1216_ = l_Lean_Environment_setExporting(v_env_1203_, v_isExporting_1198_);
if (v_isShared_1214_ == 0)
{
lean_ctor_set(v___x_1213_, 5, v___x_1199_);
lean_ctor_set(v___x_1213_, 0, v___x_1216_);
v___x_1218_ = v___x_1213_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v___x_1216_);
lean_ctor_set(v_reuseFailAlloc_1221_, 1, v_nextMacroScope_1204_);
lean_ctor_set(v_reuseFailAlloc_1221_, 2, v_ngen_1205_);
lean_ctor_set(v_reuseFailAlloc_1221_, 3, v_auxDeclNGen_1206_);
lean_ctor_set(v_reuseFailAlloc_1221_, 4, v_traceState_1207_);
lean_ctor_set(v_reuseFailAlloc_1221_, 5, v___x_1199_);
lean_ctor_set(v_reuseFailAlloc_1221_, 6, v_recordedDeps_1208_);
lean_ctor_set(v_reuseFailAlloc_1221_, 7, v_messages_1209_);
lean_ctor_set(v_reuseFailAlloc_1221_, 8, v_infoState_1210_);
lean_ctor_set(v_reuseFailAlloc_1221_, 9, v_snapshotTasks_1211_);
v___x_1218_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1219_ = lean_st_ref_put(v___y_1197_, v___x_1218_);
v___x_1220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1220_, 0, v___x_1215_);
return v___x_1220_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0___boxed(lean_object* v___y_1224_, lean_object* v_isExporting_1225_, lean_object* v___x_1226_, lean_object* v_a_x3f_1227_, lean_object* v___y_1228_){
_start:
{
uint8_t v_isExporting_boxed_1229_; lean_object* v_res_1230_; 
v_isExporting_boxed_1229_ = lean_unbox(v_isExporting_1225_);
v_res_1230_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(v___y_1224_, v_isExporting_boxed_1229_, v___x_1226_, v_a_x3f_1227_);
lean_dec(v_a_x3f_1227_);
lean_dec(v___y_1224_);
return v_res_1230_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; 
v___x_1231_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0);
v___x_1232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1232_, 0, v___x_1231_);
return v___x_1232_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1233_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0);
v___x_1234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1233_);
lean_ctor_set(v___x_1234_, 1, v___x_1233_);
return v___x_1234_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(lean_object* v_x_1235_, uint8_t v_isExporting_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_){
_start:
{
lean_object* v___x_1240_; lean_object* v_env_1241_; lean_object* v___x_1242_; uint8_t v_isModule_1243_; 
v___x_1240_ = lean_st_ref_get(v___y_1238_);
v_env_1241_ = lean_ctor_get(v___x_1240_, 0);
lean_inc_ref(v_env_1241_);
lean_dec(v___x_1240_);
v___x_1242_ = l_Lean_Environment_header(v_env_1241_);
v_isModule_1243_ = lean_ctor_get_uint8(v___x_1242_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1242_);
if (v_isModule_1243_ == 0)
{
lean_object* v___x_1244_; 
lean_dec_ref(v_env_1241_);
lean_inc(v___y_1238_);
lean_inc_ref(v___y_1237_);
v___x_1244_ = lean_apply_3(v_x_1235_, v___y_1237_, v___y_1238_, lean_box(0));
return v___x_1244_;
}
else
{
uint8_t v_isExporting_1245_; 
v_isExporting_1245_ = lean_ctor_get_uint8(v_env_1241_, sizeof(void*)*13);
lean_dec_ref(v_env_1241_);
if (v_isExporting_1236_ == 0)
{
if (v_isExporting_1245_ == 0)
{
lean_object* v___x_1297_; 
lean_inc(v___y_1238_);
lean_inc_ref(v___y_1237_);
v___x_1297_ = lean_apply_3(v_x_1235_, v___y_1237_, v___y_1238_, lean_box(0));
return v___x_1297_;
}
else
{
goto v___jp_1246_;
}
}
else
{
if (v_isExporting_1245_ == 0)
{
goto v___jp_1246_;
}
else
{
lean_object* v___x_1298_; 
lean_inc(v___y_1238_);
lean_inc_ref(v___y_1237_);
v___x_1298_ = lean_apply_3(v_x_1235_, v___y_1237_, v___y_1238_, lean_box(0));
return v___x_1298_;
}
}
v___jp_1246_:
{
lean_object* v___x_1247_; lean_object* v_env_1248_; lean_object* v_nextMacroScope_1249_; lean_object* v_ngen_1250_; lean_object* v_auxDeclNGen_1251_; lean_object* v_traceState_1252_; lean_object* v_recordedDeps_1253_; lean_object* v_messages_1254_; lean_object* v_infoState_1255_; lean_object* v_snapshotTasks_1256_; lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1295_; 
v___x_1247_ = lean_st_ref_take(v___y_1238_);
v_env_1248_ = lean_ctor_get(v___x_1247_, 0);
v_nextMacroScope_1249_ = lean_ctor_get(v___x_1247_, 1);
v_ngen_1250_ = lean_ctor_get(v___x_1247_, 2);
v_auxDeclNGen_1251_ = lean_ctor_get(v___x_1247_, 3);
v_traceState_1252_ = lean_ctor_get(v___x_1247_, 4);
v_recordedDeps_1253_ = lean_ctor_get(v___x_1247_, 6);
v_messages_1254_ = lean_ctor_get(v___x_1247_, 7);
v_infoState_1255_ = lean_ctor_get(v___x_1247_, 8);
v_snapshotTasks_1256_ = lean_ctor_get(v___x_1247_, 9);
v_isSharedCheck_1295_ = !lean_is_exclusive(v___x_1247_);
if (v_isSharedCheck_1295_ == 0)
{
lean_object* v_unused_1296_; 
v_unused_1296_ = lean_ctor_get(v___x_1247_, 5);
lean_dec(v_unused_1296_);
v___x_1258_ = v___x_1247_;
v_isShared_1259_ = v_isSharedCheck_1295_;
goto v_resetjp_1257_;
}
else
{
lean_inc(v_snapshotTasks_1256_);
lean_inc(v_infoState_1255_);
lean_inc(v_messages_1254_);
lean_inc(v_recordedDeps_1253_);
lean_inc(v_traceState_1252_);
lean_inc(v_auxDeclNGen_1251_);
lean_inc(v_ngen_1250_);
lean_inc(v_nextMacroScope_1249_);
lean_inc(v_env_1248_);
lean_dec(v___x_1247_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1295_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1263_; 
v___x_1260_ = l_Lean_Environment_setExporting(v_env_1248_, v_isExporting_1236_);
v___x_1261_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 5, v___x_1261_);
lean_ctor_set(v___x_1258_, 0, v___x_1260_);
v___x_1263_ = v___x_1258_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1294_; 
v_reuseFailAlloc_1294_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1294_, 0, v___x_1260_);
lean_ctor_set(v_reuseFailAlloc_1294_, 1, v_nextMacroScope_1249_);
lean_ctor_set(v_reuseFailAlloc_1294_, 2, v_ngen_1250_);
lean_ctor_set(v_reuseFailAlloc_1294_, 3, v_auxDeclNGen_1251_);
lean_ctor_set(v_reuseFailAlloc_1294_, 4, v_traceState_1252_);
lean_ctor_set(v_reuseFailAlloc_1294_, 5, v___x_1261_);
lean_ctor_set(v_reuseFailAlloc_1294_, 6, v_recordedDeps_1253_);
lean_ctor_set(v_reuseFailAlloc_1294_, 7, v_messages_1254_);
lean_ctor_set(v_reuseFailAlloc_1294_, 8, v_infoState_1255_);
lean_ctor_set(v_reuseFailAlloc_1294_, 9, v_snapshotTasks_1256_);
v___x_1263_ = v_reuseFailAlloc_1294_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
lean_object* v___x_1264_; lean_object* v_r_1265_; 
v___x_1264_ = lean_st_ref_put(v___y_1238_, v___x_1263_);
lean_inc(v___y_1238_);
lean_inc_ref(v___y_1237_);
v_r_1265_ = lean_apply_3(v_x_1235_, v___y_1237_, v___y_1238_, lean_box(0));
if (lean_obj_tag(v_r_1265_) == 0)
{
lean_object* v_a_1266_; lean_object* v___x_1268_; uint8_t v_isShared_1269_; uint8_t v_isSharedCheck_1282_; 
v_a_1266_ = lean_ctor_get(v_r_1265_, 0);
v_isSharedCheck_1282_ = !lean_is_exclusive(v_r_1265_);
if (v_isSharedCheck_1282_ == 0)
{
v___x_1268_ = v_r_1265_;
v_isShared_1269_ = v_isSharedCheck_1282_;
goto v_resetjp_1267_;
}
else
{
lean_inc(v_a_1266_);
lean_dec(v_r_1265_);
v___x_1268_ = lean_box(0);
v_isShared_1269_ = v_isSharedCheck_1282_;
goto v_resetjp_1267_;
}
v_resetjp_1267_:
{
lean_object* v___x_1271_; 
lean_inc(v_a_1266_);
if (v_isShared_1269_ == 0)
{
lean_ctor_set_tag(v___x_1268_, 1);
v___x_1271_ = v___x_1268_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1281_; 
v_reuseFailAlloc_1281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1281_, 0, v_a_1266_);
v___x_1271_ = v_reuseFailAlloc_1281_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
lean_object* v___x_1272_; lean_object* v___x_1274_; uint8_t v_isShared_1275_; uint8_t v_isSharedCheck_1279_; 
v___x_1272_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(v___y_1238_, v_isExporting_1245_, v___x_1261_, v___x_1271_);
lean_dec_ref(v___x_1271_);
v_isSharedCheck_1279_ = !lean_is_exclusive(v___x_1272_);
if (v_isSharedCheck_1279_ == 0)
{
lean_object* v_unused_1280_; 
v_unused_1280_ = lean_ctor_get(v___x_1272_, 0);
lean_dec(v_unused_1280_);
v___x_1274_ = v___x_1272_;
v_isShared_1275_ = v_isSharedCheck_1279_;
goto v_resetjp_1273_;
}
else
{
lean_dec(v___x_1272_);
v___x_1274_ = lean_box(0);
v_isShared_1275_ = v_isSharedCheck_1279_;
goto v_resetjp_1273_;
}
v_resetjp_1273_:
{
lean_object* v___x_1277_; 
if (v_isShared_1275_ == 0)
{
lean_ctor_set(v___x_1274_, 0, v_a_1266_);
v___x_1277_ = v___x_1274_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v_a_1266_);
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
else
{
lean_object* v_a_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1287_; uint8_t v_isShared_1288_; uint8_t v_isSharedCheck_1292_; 
v_a_1283_ = lean_ctor_get(v_r_1265_, 0);
lean_inc(v_a_1283_);
lean_dec_ref_known(v_r_1265_, 1);
v___x_1284_ = lean_box(0);
v___x_1285_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(v___y_1238_, v_isExporting_1245_, v___x_1261_, v___x_1284_);
v_isSharedCheck_1292_ = !lean_is_exclusive(v___x_1285_);
if (v_isSharedCheck_1292_ == 0)
{
lean_object* v_unused_1293_; 
v_unused_1293_ = lean_ctor_get(v___x_1285_, 0);
lean_dec(v_unused_1293_);
v___x_1287_ = v___x_1285_;
v_isShared_1288_ = v_isSharedCheck_1292_;
goto v_resetjp_1286_;
}
else
{
lean_dec(v___x_1285_);
v___x_1287_ = lean_box(0);
v_isShared_1288_ = v_isSharedCheck_1292_;
goto v_resetjp_1286_;
}
v_resetjp_1286_:
{
lean_object* v___x_1290_; 
if (v_isShared_1288_ == 0)
{
lean_ctor_set_tag(v___x_1287_, 1);
lean_ctor_set(v___x_1287_, 0, v_a_1283_);
v___x_1290_ = v___x_1287_;
goto v_reusejp_1289_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v_a_1283_);
v___x_1290_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1289_;
}
v_reusejp_1289_:
{
return v___x_1290_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___boxed(lean_object* v_x_1299_, lean_object* v_isExporting_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
uint8_t v_isExporting_boxed_1304_; lean_object* v_res_1305_; 
v_isExporting_boxed_1304_ = lean_unbox(v_isExporting_1300_);
v_res_1305_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(v_x_1299_, v_isExporting_boxed_1304_, v___y_1301_, v___y_1302_);
lean_dec(v___y_1302_);
lean_dec_ref(v___y_1301_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2(lean_object* v_00_u03b1_1306_, lean_object* v_x_1307_, uint8_t v_isExporting_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_){
_start:
{
lean_object* v___x_1312_; 
v___x_1312_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(v_x_1307_, v_isExporting_1308_, v___y_1309_, v___y_1310_);
return v___x_1312_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___boxed(lean_object* v_00_u03b1_1313_, lean_object* v_x_1314_, lean_object* v_isExporting_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_){
_start:
{
uint8_t v_isExporting_boxed_1319_; lean_object* v_res_1320_; 
v_isExporting_boxed_1319_ = lean_unbox(v_isExporting_1315_);
v_res_1320_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2(v_00_u03b1_1313_, v_x_1314_, v_isExporting_boxed_1319_, v___y_1316_, v___y_1317_);
lean_dec(v___y_1317_);
lean_dec_ref(v___y_1316_);
return v_res_1320_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(lean_object* v_opts_1321_, lean_object* v_opt_1322_){
_start:
{
lean_object* v_name_1323_; lean_object* v_defValue_1324_; lean_object* v_map_1325_; lean_object* v___x_1326_; 
v_name_1323_ = lean_ctor_get(v_opt_1322_, 0);
v_defValue_1324_ = lean_ctor_get(v_opt_1322_, 1);
v_map_1325_ = lean_ctor_get(v_opts_1321_, 0);
v___x_1326_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1325_, v_name_1323_);
if (lean_obj_tag(v___x_1326_) == 0)
{
uint8_t v___x_1327_; 
v___x_1327_ = lean_unbox(v_defValue_1324_);
return v___x_1327_;
}
else
{
lean_object* v_val_1328_; 
v_val_1328_ = lean_ctor_get(v___x_1326_, 0);
lean_inc(v_val_1328_);
lean_dec_ref_known(v___x_1326_, 1);
if (lean_obj_tag(v_val_1328_) == 1)
{
uint8_t v_v_1329_; 
v_v_1329_ = lean_ctor_get_uint8(v_val_1328_, 0);
lean_dec_ref_known(v_val_1328_, 0);
return v_v_1329_;
}
else
{
uint8_t v___x_1330_; 
lean_dec(v_val_1328_);
v___x_1330_ = lean_unbox(v_defValue_1324_);
return v___x_1330_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3___boxed(lean_object* v_opts_1331_, lean_object* v_opt_1332_){
_start:
{
uint8_t v_res_1333_; lean_object* v_r_1334_; 
v_res_1333_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(v_opts_1331_, v_opt_1332_);
lean_dec_ref(v_opt_1332_);
lean_dec_ref(v_opts_1331_);
v_r_1334_ = lean_box(v_res_1333_);
return v_r_1334_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0(uint8_t v_suppressElabErrors_1342_, lean_object* v_x_1343_){
_start:
{
if (lean_obj_tag(v_x_1343_) == 1)
{
lean_object* v_pre_1344_; 
v_pre_1344_ = lean_ctor_get(v_x_1343_, 0);
switch(lean_obj_tag(v_pre_1344_))
{
case 1:
{
lean_object* v_pre_1345_; 
v_pre_1345_ = lean_ctor_get(v_pre_1344_, 0);
switch(lean_obj_tag(v_pre_1345_))
{
case 0:
{
lean_object* v_str_1346_; lean_object* v_str_1347_; lean_object* v___x_1348_; uint8_t v___x_1349_; 
v_str_1346_ = lean_ctor_get(v_x_1343_, 1);
v_str_1347_ = lean_ctor_get(v_pre_1344_, 1);
v___x_1348_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__0));
v___x_1349_ = lean_string_dec_eq(v_str_1347_, v___x_1348_);
if (v___x_1349_ == 0)
{
lean_object* v___x_1350_; uint8_t v___x_1351_; 
v___x_1350_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__2));
v___x_1351_ = lean_string_dec_eq(v_str_1347_, v___x_1350_);
if (v___x_1351_ == 0)
{
return v___x_1351_;
}
else
{
lean_object* v___x_1352_; uint8_t v___x_1353_; 
v___x_1352_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__1));
v___x_1353_ = lean_string_dec_eq(v_str_1346_, v___x_1352_);
if (v___x_1353_ == 0)
{
return v___x_1353_;
}
else
{
return v_suppressElabErrors_1342_;
}
}
}
else
{
lean_object* v___x_1354_; uint8_t v___x_1355_; 
v___x_1354_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__2));
v___x_1355_ = lean_string_dec_eq(v_str_1346_, v___x_1354_);
if (v___x_1355_ == 0)
{
return v___x_1355_;
}
else
{
return v_suppressElabErrors_1342_;
}
}
}
case 1:
{
lean_object* v_pre_1356_; 
v_pre_1356_ = lean_ctor_get(v_pre_1345_, 0);
if (lean_obj_tag(v_pre_1356_) == 0)
{
lean_object* v_str_1357_; lean_object* v_str_1358_; lean_object* v_str_1359_; lean_object* v___x_1360_; uint8_t v___x_1361_; 
v_str_1357_ = lean_ctor_get(v_x_1343_, 1);
v_str_1358_ = lean_ctor_get(v_pre_1344_, 1);
v_str_1359_ = lean_ctor_get(v_pre_1345_, 1);
v___x_1360_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__3));
v___x_1361_ = lean_string_dec_eq(v_str_1359_, v___x_1360_);
if (v___x_1361_ == 0)
{
return v___x_1361_;
}
else
{
lean_object* v___x_1362_; uint8_t v___x_1363_; 
v___x_1362_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__4));
v___x_1363_ = lean_string_dec_eq(v_str_1358_, v___x_1362_);
if (v___x_1363_ == 0)
{
return v___x_1363_;
}
else
{
lean_object* v___x_1364_; uint8_t v___x_1365_; 
v___x_1364_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__5));
v___x_1365_ = lean_string_dec_eq(v_str_1357_, v___x_1364_);
if (v___x_1365_ == 0)
{
return v___x_1365_;
}
else
{
return v_suppressElabErrors_1342_;
}
}
}
}
else
{
uint8_t v___x_1366_; 
v___x_1366_ = 0;
return v___x_1366_;
}
}
default: 
{
uint8_t v___x_1367_; 
v___x_1367_ = 0;
return v___x_1367_;
}
}
}
case 0:
{
lean_object* v_str_1368_; lean_object* v___x_1369_; uint8_t v___x_1370_; 
v_str_1368_ = lean_ctor_get(v_x_1343_, 1);
v___x_1369_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__6));
v___x_1370_ = lean_string_dec_eq(v_str_1368_, v___x_1369_);
if (v___x_1370_ == 0)
{
return v___x_1370_;
}
else
{
return v_suppressElabErrors_1342_;
}
}
default: 
{
uint8_t v___x_1371_; 
v___x_1371_ = 0;
return v___x_1371_;
}
}
}
else
{
uint8_t v___x_1372_; 
v___x_1372_ = 0;
return v___x_1372_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___boxed(lean_object* v_suppressElabErrors_1373_, lean_object* v_x_1374_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1375_; uint8_t v_res_1376_; lean_object* v_r_1377_; 
v_suppressElabErrors_boxed_1375_ = lean_unbox(v_suppressElabErrors_1373_);
v_res_1376_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0(v_suppressElabErrors_boxed_1375_, v_x_1374_);
lean_dec(v_x_1374_);
v_r_1377_ = lean_box(v_res_1376_);
return v_r_1377_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(lean_object* v_ref_1378_, lean_object* v_msgData_1379_, uint8_t v_severity_1380_, uint8_t v_isSilent_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_){
_start:
{
lean_object* v___y_1386_; uint8_t v___y_1387_; lean_object* v___y_1388_; uint8_t v___y_1389_; lean_object* v___y_1390_; lean_object* v___y_1391_; lean_object* v___y_1392_; lean_object* v_toCold_1393_; lean_object* v___y_1394_; lean_object* v___y_1423_; lean_object* v___y_1424_; uint8_t v___y_1425_; lean_object* v___y_1426_; uint8_t v___y_1427_; uint8_t v___y_1428_; lean_object* v___y_1429_; lean_object* v___y_1430_; lean_object* v___y_1450_; uint8_t v___y_1451_; lean_object* v___y_1452_; uint8_t v___y_1453_; uint8_t v___y_1454_; lean_object* v___y_1455_; lean_object* v___y_1456_; uint8_t v___y_1460_; uint8_t v___y_1461_; uint8_t v___x_1471_; uint8_t v___y_1473_; uint8_t v___x_1479_; 
v___x_1471_ = 2;
v___x_1479_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1380_, v___x_1471_);
if (v___x_1479_ == 0)
{
v___y_1473_ = v___x_1479_;
goto v___jp_1472_;
}
else
{
uint8_t v___x_1480_; 
lean_inc_ref(v_msgData_1379_);
v___x_1480_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1379_);
if (v___x_1480_ == 0)
{
v___y_1473_ = v___x_1480_;
goto v___jp_1472_;
}
else
{
lean_object* v___x_1481_; lean_object* v___x_1482_; 
lean_dec_ref(v_msgData_1379_);
v___x_1481_ = lean_box(0);
v___x_1482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1481_);
return v___x_1482_;
}
}
v___jp_1385_:
{
lean_object* v_currNamespace_1395_; lean_object* v_openDecls_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v_env_1401_; lean_object* v_nextMacroScope_1402_; lean_object* v_ngen_1403_; lean_object* v_auxDeclNGen_1404_; lean_object* v_traceState_1405_; lean_object* v_cache_1406_; lean_object* v_recordedDeps_1407_; lean_object* v_messages_1408_; lean_object* v_infoState_1409_; lean_object* v_snapshotTasks_1410_; lean_object* v___x_1412_; uint8_t v_isShared_1413_; uint8_t v_isSharedCheck_1421_; 
v_currNamespace_1395_ = lean_ctor_get(v_toCold_1393_, 4);
v_openDecls_1396_ = lean_ctor_get(v_toCold_1393_, 5);
lean_inc(v_openDecls_1396_);
lean_inc(v_currNamespace_1395_);
v___x_1397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1397_, 0, v_currNamespace_1395_);
lean_ctor_set(v___x_1397_, 1, v_openDecls_1396_);
v___x_1398_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1398_, 0, v___x_1397_);
lean_ctor_set(v___x_1398_, 1, v___y_1391_);
lean_inc_ref(v___y_1388_);
lean_inc_ref(v___y_1386_);
v___x_1399_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1399_, 0, v___y_1386_);
lean_ctor_set(v___x_1399_, 1, v___y_1390_);
lean_ctor_set(v___x_1399_, 2, v___y_1392_);
lean_ctor_set(v___x_1399_, 3, v___y_1388_);
lean_ctor_set(v___x_1399_, 4, v___x_1398_);
lean_ctor_set_uint8(v___x_1399_, sizeof(void*)*5, v___y_1387_);
lean_ctor_set_uint8(v___x_1399_, sizeof(void*)*5 + 1, v___y_1389_);
lean_ctor_set_uint8(v___x_1399_, sizeof(void*)*5 + 2, v_isSilent_1381_);
v___x_1400_ = lean_st_ref_take(v___y_1394_);
v_env_1401_ = lean_ctor_get(v___x_1400_, 0);
v_nextMacroScope_1402_ = lean_ctor_get(v___x_1400_, 1);
v_ngen_1403_ = lean_ctor_get(v___x_1400_, 2);
v_auxDeclNGen_1404_ = lean_ctor_get(v___x_1400_, 3);
v_traceState_1405_ = lean_ctor_get(v___x_1400_, 4);
v_cache_1406_ = lean_ctor_get(v___x_1400_, 5);
v_recordedDeps_1407_ = lean_ctor_get(v___x_1400_, 6);
v_messages_1408_ = lean_ctor_get(v___x_1400_, 7);
v_infoState_1409_ = lean_ctor_get(v___x_1400_, 8);
v_snapshotTasks_1410_ = lean_ctor_get(v___x_1400_, 9);
v_isSharedCheck_1421_ = !lean_is_exclusive(v___x_1400_);
if (v_isSharedCheck_1421_ == 0)
{
v___x_1412_ = v___x_1400_;
v_isShared_1413_ = v_isSharedCheck_1421_;
goto v_resetjp_1411_;
}
else
{
lean_inc(v_snapshotTasks_1410_);
lean_inc(v_infoState_1409_);
lean_inc(v_messages_1408_);
lean_inc(v_recordedDeps_1407_);
lean_inc(v_cache_1406_);
lean_inc(v_traceState_1405_);
lean_inc(v_auxDeclNGen_1404_);
lean_inc(v_ngen_1403_);
lean_inc(v_nextMacroScope_1402_);
lean_inc(v_env_1401_);
lean_dec(v___x_1400_);
v___x_1412_ = lean_box(0);
v_isShared_1413_ = v_isSharedCheck_1421_;
goto v_resetjp_1411_;
}
v_resetjp_1411_:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1417_; 
v___x_1414_ = lean_box(0);
v___x_1415_ = l_Lean_MessageLog_add(v___x_1399_, v_messages_1408_);
if (v_isShared_1413_ == 0)
{
lean_ctor_set(v___x_1412_, 7, v___x_1415_);
v___x_1417_ = v___x_1412_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1420_; 
v_reuseFailAlloc_1420_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1420_, 0, v_env_1401_);
lean_ctor_set(v_reuseFailAlloc_1420_, 1, v_nextMacroScope_1402_);
lean_ctor_set(v_reuseFailAlloc_1420_, 2, v_ngen_1403_);
lean_ctor_set(v_reuseFailAlloc_1420_, 3, v_auxDeclNGen_1404_);
lean_ctor_set(v_reuseFailAlloc_1420_, 4, v_traceState_1405_);
lean_ctor_set(v_reuseFailAlloc_1420_, 5, v_cache_1406_);
lean_ctor_set(v_reuseFailAlloc_1420_, 6, v_recordedDeps_1407_);
lean_ctor_set(v_reuseFailAlloc_1420_, 7, v___x_1415_);
lean_ctor_set(v_reuseFailAlloc_1420_, 8, v_infoState_1409_);
lean_ctor_set(v_reuseFailAlloc_1420_, 9, v_snapshotTasks_1410_);
v___x_1417_ = v_reuseFailAlloc_1420_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1418_ = lean_st_ref_put(v___y_1394_, v___x_1417_);
v___x_1419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1419_, 0, v___x_1414_);
return v___x_1419_;
}
}
}
v___jp_1422_:
{
lean_object* v_fileName_1431_; lean_object* v_fileMap_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v_a_1435_; lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1448_; 
v_fileName_1431_ = lean_ctor_get(v___y_1426_, 0);
v_fileMap_1432_ = lean_ctor_get(v___y_1426_, 1);
v___x_1433_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1379_);
v___x_1434_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(v___x_1433_, v___y_1382_, v___y_1383_);
v_a_1435_ = lean_ctor_get(v___x_1434_, 0);
v_isSharedCheck_1448_ = !lean_is_exclusive(v___x_1434_);
if (v_isSharedCheck_1448_ == 0)
{
v___x_1437_ = v___x_1434_;
v_isShared_1438_ = v_isSharedCheck_1448_;
goto v_resetjp_1436_;
}
else
{
lean_inc(v_a_1435_);
lean_dec(v___x_1434_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1448_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; 
lean_inc_ref_n(v_fileMap_1432_, 2);
v___x_1439_ = l_Lean_FileMap_toPosition(v_fileMap_1432_, v___y_1429_);
lean_dec(v___y_1429_);
v___x_1440_ = l_Lean_FileMap_toPosition(v_fileMap_1432_, v___y_1430_);
lean_dec(v___y_1430_);
v___x_1441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1441_, 0, v___x_1440_);
v___x_1442_ = ((lean_object*)(l_Lean_instInhabitedAttributeImplCore_default___closed__3));
if (v___y_1428_ == 0)
{
lean_del_object(v___x_1437_);
lean_dec_ref(v___y_1424_);
v___y_1386_ = v_fileName_1431_;
v___y_1387_ = v___y_1425_;
v___y_1388_ = v___x_1442_;
v___y_1389_ = v___y_1427_;
v___y_1390_ = v___x_1439_;
v___y_1391_ = v_a_1435_;
v___y_1392_ = v___x_1441_;
v_toCold_1393_ = v___y_1423_;
v___y_1394_ = v___y_1383_;
goto v___jp_1385_;
}
else
{
uint8_t v___x_1443_; 
lean_inc(v_a_1435_);
v___x_1443_ = l_Lean_MessageData_hasTag(v___y_1424_, v_a_1435_);
if (v___x_1443_ == 0)
{
lean_object* v___x_1444_; lean_object* v___x_1446_; 
lean_dec_ref_known(v___x_1441_, 1);
lean_dec_ref(v___x_1439_);
lean_dec(v_a_1435_);
v___x_1444_ = lean_box(0);
if (v_isShared_1438_ == 0)
{
lean_ctor_set(v___x_1437_, 0, v___x_1444_);
v___x_1446_ = v___x_1437_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1447_; 
v_reuseFailAlloc_1447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1447_, 0, v___x_1444_);
v___x_1446_ = v_reuseFailAlloc_1447_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
return v___x_1446_;
}
}
else
{
lean_del_object(v___x_1437_);
v___y_1386_ = v_fileName_1431_;
v___y_1387_ = v___y_1425_;
v___y_1388_ = v___x_1442_;
v___y_1389_ = v___y_1427_;
v___y_1390_ = v___x_1439_;
v___y_1391_ = v_a_1435_;
v___y_1392_ = v___x_1441_;
v_toCold_1393_ = v___y_1423_;
v___y_1394_ = v___y_1383_;
goto v___jp_1385_;
}
}
}
}
v___jp_1449_:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_Lean_Syntax_getTailPos_x3f(v___y_1455_, v___y_1453_);
lean_dec(v___y_1455_);
if (lean_obj_tag(v___x_1457_) == 0)
{
lean_inc(v___y_1456_);
v___y_1423_ = v___y_1450_;
v___y_1424_ = v___y_1452_;
v___y_1425_ = v___y_1453_;
v___y_1426_ = v___y_1450_;
v___y_1427_ = v___y_1454_;
v___y_1428_ = v___y_1451_;
v___y_1429_ = v___y_1456_;
v___y_1430_ = v___y_1456_;
goto v___jp_1422_;
}
else
{
lean_object* v_val_1458_; 
v_val_1458_ = lean_ctor_get(v___x_1457_, 0);
lean_inc(v_val_1458_);
lean_dec_ref_known(v___x_1457_, 1);
v___y_1423_ = v___y_1450_;
v___y_1424_ = v___y_1452_;
v___y_1425_ = v___y_1453_;
v___y_1426_ = v___y_1450_;
v___y_1427_ = v___y_1454_;
v___y_1428_ = v___y_1451_;
v___y_1429_ = v___y_1456_;
v___y_1430_ = v_val_1458_;
goto v___jp_1422_;
}
}
v___jp_1459_:
{
lean_object* v_toCold_1462_; lean_object* v_ref_1463_; uint8_t v_suppressElabErrors_1464_; lean_object* v___x_1465_; lean_object* v___f_1466_; lean_object* v_ref_1467_; lean_object* v___x_1468_; 
v_toCold_1462_ = lean_ctor_get(v___y_1382_, 0);
v_ref_1463_ = lean_ctor_get(v___y_1382_, 2);
v_suppressElabErrors_1464_ = lean_ctor_get_uint8(v___y_1382_, sizeof(void*)*3 + 2);
v___x_1465_ = lean_box(v_suppressElabErrors_1464_);
v___f_1466_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1466_, 0, v___x_1465_);
v_ref_1467_ = l_Lean_replaceRef(v_ref_1378_, v_ref_1463_);
v___x_1468_ = l_Lean_Syntax_getPos_x3f(v_ref_1467_, v___y_1460_);
if (lean_obj_tag(v___x_1468_) == 0)
{
lean_object* v___x_1469_; 
v___x_1469_ = lean_unsigned_to_nat(0u);
v___y_1450_ = v_toCold_1462_;
v___y_1451_ = v_suppressElabErrors_1464_;
v___y_1452_ = v___f_1466_;
v___y_1453_ = v___y_1460_;
v___y_1454_ = v___y_1461_;
v___y_1455_ = v_ref_1467_;
v___y_1456_ = v___x_1469_;
goto v___jp_1449_;
}
else
{
lean_object* v_val_1470_; 
v_val_1470_ = lean_ctor_get(v___x_1468_, 0);
lean_inc(v_val_1470_);
lean_dec_ref_known(v___x_1468_, 1);
v___y_1450_ = v_toCold_1462_;
v___y_1451_ = v_suppressElabErrors_1464_;
v___y_1452_ = v___f_1466_;
v___y_1453_ = v___y_1460_;
v___y_1454_ = v___y_1461_;
v___y_1455_ = v_ref_1467_;
v___y_1456_ = v_val_1470_;
goto v___jp_1449_;
}
}
v___jp_1472_:
{
uint8_t v___x_1474_; uint8_t v___x_1475_; 
v___x_1474_ = 1;
v___x_1475_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1380_, v___x_1474_);
if (v___x_1475_ == 0)
{
v___y_1460_ = v___y_1473_;
v___y_1461_ = v_severity_1380_;
goto v___jp_1459_;
}
else
{
lean_object* v___x_1476_; lean_object* v___x_1477_; uint8_t v___x_1478_; 
v___x_1476_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1382_);
v___x_1477_ = l_Lean_warningAsError;
v___x_1478_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(v___x_1476_, v___x_1477_);
lean_dec_ref(v___x_1476_);
if (v___x_1478_ == 0)
{
v___y_1460_ = v___y_1473_;
v___y_1461_ = v_severity_1380_;
goto v___jp_1459_;
}
else
{
v___y_1460_ = v___y_1473_;
v___y_1461_ = v___x_1471_;
goto v___jp_1459_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___boxed(lean_object* v_ref_1483_, lean_object* v_msgData_1484_, lean_object* v_severity_1485_, lean_object* v_isSilent_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_){
_start:
{
uint8_t v_severity_boxed_1490_; uint8_t v_isSilent_boxed_1491_; lean_object* v_res_1492_; 
v_severity_boxed_1490_ = lean_unbox(v_severity_1485_);
v_isSilent_boxed_1491_ = lean_unbox(v_isSilent_1486_);
v_res_1492_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(v_ref_1483_, v_msgData_1484_, v_severity_boxed_1490_, v_isSilent_boxed_1491_, v___y_1487_, v___y_1488_);
lean_dec(v___y_1488_);
lean_dec_ref(v___y_1487_);
lean_dec(v_ref_1483_);
return v_res_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(lean_object* v_msgData_1493_, uint8_t v_severity_1494_, uint8_t v_isSilent_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
lean_object* v_ref_1499_; lean_object* v___x_1500_; 
v_ref_1499_ = lean_ctor_get(v___y_1496_, 2);
v___x_1500_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(v_ref_1499_, v_msgData_1493_, v_severity_1494_, v_isSilent_1495_, v___y_1496_, v___y_1497_);
return v___x_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5___boxed(lean_object* v_msgData_1501_, lean_object* v_severity_1502_, lean_object* v_isSilent_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_){
_start:
{
uint8_t v_severity_boxed_1507_; uint8_t v_isSilent_boxed_1508_; lean_object* v_res_1509_; 
v_severity_boxed_1507_ = lean_unbox(v_severity_1502_);
v_isSilent_boxed_1508_ = lean_unbox(v_isSilent_1503_);
v_res_1509_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(v_msgData_1501_, v_severity_boxed_1507_, v_isSilent_boxed_1508_, v___y_1504_, v___y_1505_);
lean_dec(v___y_1505_);
lean_dec_ref(v___y_1504_);
return v_res_1509_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(lean_object* v_msgData_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_){
_start:
{
uint8_t v___x_1514_; uint8_t v___x_1515_; lean_object* v___x_1516_; 
v___x_1514_ = 1;
v___x_1515_ = 0;
v___x_1516_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(v_msgData_1510_, v___x_1514_, v___x_1515_, v___y_1511_, v___y_1512_);
return v___x_1516_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1___boxed(lean_object* v_msgData_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_){
_start:
{
lean_object* v_res_1521_; 
v_res_1521_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(v_msgData_1517_, v___y_1518_, v___y_1519_);
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
return v_res_1521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(lean_object* v_opt_1522_, lean_object* v___y_1523_){
_start:
{
lean_object* v___x_1525_; uint8_t v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1525_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1523_);
v___x_1526_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(v___x_1525_, v_opt_1522_);
lean_dec_ref(v___x_1525_);
v___x_1527_ = lean_box(v___x_1526_);
v___x_1528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1527_);
return v___x_1528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg___boxed(lean_object* v_opt_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_){
_start:
{
lean_object* v_res_1532_; 
v_res_1532_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(v_opt_1529_, v___y_1530_);
lean_dec_ref(v___y_1530_);
lean_dec_ref(v_opt_1529_);
return v_res_1532_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1534_; lean_object* v___x_1535_; 
v___x_1534_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__0));
v___x_1535_ = l_Lean_stringToMessageData(v___x_1534_);
return v___x_1535_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1537_; lean_object* v___x_1538_; 
v___x_1537_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__2));
v___x_1538_ = l_Lean_stringToMessageData(v___x_1537_);
return v___x_1538_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(lean_object* v_id_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_){
_start:
{
lean_object* v___x_1543_; lean_object* v_env_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v_a_1547_; lean_object* v___x_1549_; uint8_t v_isShared_1550_; uint8_t v_isSharedCheck_1566_; 
v___x_1543_ = lean_st_ref_get(v___y_1541_);
v_env_1544_ = lean_ctor_get(v___x_1543_, 0);
lean_inc_ref(v_env_1544_);
lean_dec(v___x_1543_);
v___x_1545_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1546_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(v___x_1545_, v___y_1540_);
v_a_1547_ = lean_ctor_get(v___x_1546_, 0);
v_isSharedCheck_1566_ = !lean_is_exclusive(v___x_1546_);
if (v_isSharedCheck_1566_ == 0)
{
v___x_1549_ = v___x_1546_;
v_isShared_1550_ = v_isSharedCheck_1566_;
goto v_resetjp_1548_;
}
else
{
lean_inc(v_a_1547_);
lean_dec(v___x_1546_);
v___x_1549_ = lean_box(0);
v_isShared_1550_ = v_isSharedCheck_1566_;
goto v_resetjp_1548_;
}
v_resetjp_1548_:
{
uint8_t v_isExporting_1556_; 
v_isExporting_1556_ = lean_ctor_get_uint8(v_env_1544_, sizeof(void*)*13);
lean_dec_ref(v_env_1544_);
if (v_isExporting_1556_ == 0)
{
lean_dec(v_a_1547_);
lean_dec(v_id_1539_);
goto v___jp_1551_;
}
else
{
uint8_t v___x_1557_; 
v___x_1557_ = l_Lean_isPrivateName(v_id_1539_);
if (v___x_1557_ == 0)
{
lean_dec(v_a_1547_);
lean_dec(v_id_1539_);
goto v___jp_1551_;
}
else
{
uint8_t v___x_1558_; 
v___x_1558_ = lean_unbox(v_a_1547_);
lean_dec(v_a_1547_);
if (v___x_1558_ == 0)
{
lean_dec(v_id_1539_);
goto v___jp_1551_;
}
else
{
lean_object* v___x_1559_; uint8_t v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; 
lean_del_object(v___x_1549_);
v___x_1559_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1);
v___x_1560_ = 0;
v___x_1561_ = l_Lean_MessageData_ofConstName(v_id_1539_, v___x_1560_);
v___x_1562_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1562_, 0, v___x_1559_);
lean_ctor_set(v___x_1562_, 1, v___x_1561_);
v___x_1563_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3);
v___x_1564_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1564_, 0, v___x_1562_);
lean_ctor_set(v___x_1564_, 1, v___x_1563_);
v___x_1565_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(v___x_1564_, v___y_1540_, v___y_1541_);
return v___x_1565_;
}
}
}
v___jp_1551_:
{
lean_object* v___x_1552_; lean_object* v___x_1554_; 
v___x_1552_ = lean_box(0);
if (v_isShared_1550_ == 0)
{
lean_ctor_set(v___x_1549_, 0, v___x_1552_);
v___x_1554_ = v___x_1549_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___x_1552_);
v___x_1554_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
return v___x_1554_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___boxed(lean_object* v_id_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_){
_start:
{
lean_object* v_res_1571_; 
v_res_1571_ = l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(v_id_1567_, v___y_1568_, v___y_1569_);
lean_dec(v___y_1569_);
lean_dec_ref(v___y_1568_);
return v_res_1571_;
}
}
static lean_object* _init_l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1573_; lean_object* v___x_1574_; 
v___x_1573_ = ((lean_object*)(l_Lean_ensureAttrDeclIsPublic___lam__0___closed__0));
v___x_1574_ = l_Lean_stringToMessageData(v___x_1573_);
return v___x_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0(lean_object* v_declName_1575_, uint8_t v_isModule_1576_, lean_object* v_attrName_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_){
_start:
{
lean_object* v___x_1581_; 
lean_inc(v_declName_1575_);
v___x_1581_ = l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(v_declName_1575_, v___y_1578_, v___y_1579_);
if (lean_obj_tag(v___x_1581_) == 0)
{
lean_object* v___x_1582_; lean_object* v_a_1583_; lean_object* v___x_1585_; uint8_t v_isShared_1586_; uint8_t v_isSharedCheck_1603_; 
lean_dec_ref_known(v___x_1581_, 1);
v___x_1582_ = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(v_declName_1575_, v_isModule_1576_, v___y_1579_);
v_a_1583_ = lean_ctor_get(v___x_1582_, 0);
v_isSharedCheck_1603_ = !lean_is_exclusive(v___x_1582_);
if (v_isSharedCheck_1603_ == 0)
{
v___x_1585_ = v___x_1582_;
v_isShared_1586_ = v_isSharedCheck_1603_;
goto v_resetjp_1584_;
}
else
{
lean_inc(v_a_1583_);
lean_dec(v___x_1582_);
v___x_1585_ = lean_box(0);
v_isShared_1586_ = v_isSharedCheck_1603_;
goto v_resetjp_1584_;
}
v_resetjp_1584_:
{
uint8_t v___x_1587_; 
v___x_1587_ = lean_unbox(v_a_1583_);
if (v___x_1587_ == 0)
{
lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; uint8_t v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
lean_del_object(v___x_1585_);
v___x_1588_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1589_ = l_Lean_MessageData_ofName(v_attrName_1577_);
v___x_1590_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1590_, 0, v___x_1588_);
lean_ctor_set(v___x_1590_, 1, v___x_1589_);
v___x_1591_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1592_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1590_);
lean_ctor_set(v___x_1592_, 1, v___x_1591_);
v___x_1593_ = lean_unbox(v_a_1583_);
lean_dec(v_a_1583_);
v___x_1594_ = l_Lean_MessageData_ofConstName(v_declName_1575_, v___x_1593_);
v___x_1595_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1595_, 0, v___x_1592_);
lean_ctor_set(v___x_1595_, 1, v___x_1594_);
v___x_1596_ = lean_obj_once(&l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1, &l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1_once, _init_l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1);
v___x_1597_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1597_, 0, v___x_1595_);
lean_ctor_set(v___x_1597_, 1, v___x_1596_);
v___x_1598_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1597_, v___y_1578_, v___y_1579_);
return v___x_1598_;
}
else
{
lean_object* v___x_1599_; lean_object* v___x_1601_; 
lean_dec(v_a_1583_);
lean_dec(v_attrName_1577_);
lean_dec(v_declName_1575_);
v___x_1599_ = lean_box(0);
if (v_isShared_1586_ == 0)
{
lean_ctor_set(v___x_1585_, 0, v___x_1599_);
v___x_1601_ = v___x_1585_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1602_; 
v_reuseFailAlloc_1602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1602_, 0, v___x_1599_);
v___x_1601_ = v_reuseFailAlloc_1602_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
return v___x_1601_;
}
}
}
}
else
{
lean_dec(v_attrName_1577_);
lean_dec(v_declName_1575_);
return v___x_1581_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0___boxed(lean_object* v_declName_1604_, lean_object* v_isModule_1605_, lean_object* v_attrName_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_){
_start:
{
uint8_t v_isModule_boxed_1610_; lean_object* v_res_1611_; 
v_isModule_boxed_1610_ = lean_unbox(v_isModule_1605_);
v_res_1611_ = l_Lean_ensureAttrDeclIsPublic___lam__0(v_declName_1604_, v_isModule_boxed_1610_, v_attrName_1606_, v___y_1607_, v___y_1608_);
lean_dec(v___y_1608_);
lean_dec_ref(v___y_1607_);
return v_res_1611_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic(lean_object* v_attrName_1612_, lean_object* v_declName_1613_, uint8_t v_attrKind_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_){
_start:
{
lean_object* v___x_1618_; lean_object* v_env_1622_; lean_object* v___x_1623_; uint8_t v_isModule_1624_; 
v___x_1618_ = lean_st_ref_get(v_a_1616_);
v_env_1622_ = lean_ctor_get(v___x_1618_, 0);
lean_inc_ref(v_env_1622_);
lean_dec(v___x_1618_);
v___x_1623_ = l_Lean_Environment_header(v_env_1622_);
lean_dec_ref(v_env_1622_);
v_isModule_1624_ = lean_ctor_get_uint8(v___x_1623_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1623_);
if (v_isModule_1624_ == 0)
{
lean_dec(v_declName_1613_);
lean_dec(v_attrName_1612_);
goto v___jp_1619_;
}
else
{
uint8_t v___x_1625_; uint8_t v___x_1626_; 
v___x_1625_ = 1;
v___x_1626_ = l_Lean_instBEqAttributeKind_beq(v_attrKind_1614_, v___x_1625_);
if (v___x_1626_ == 0)
{
lean_object* v___x_1627_; lean_object* v___f_1628_; lean_object* v___x_1629_; 
v___x_1627_ = lean_box(v_isModule_1624_);
v___f_1628_ = lean_alloc_closure((void*)(l_Lean_ensureAttrDeclIsPublic___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1628_, 0, v_declName_1613_);
lean_closure_set(v___f_1628_, 1, v___x_1627_);
lean_closure_set(v___f_1628_, 2, v_attrName_1612_);
v___x_1629_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(v___f_1628_, v_isModule_1624_, v_a_1615_, v_a_1616_);
return v___x_1629_;
}
else
{
lean_dec(v_declName_1613_);
lean_dec(v_attrName_1612_);
goto v___jp_1619_;
}
}
v___jp_1619_:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1620_ = lean_box(0);
v___x_1621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1621_, 0, v___x_1620_);
return v___x_1621_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___boxed(lean_object* v_attrName_1630_, lean_object* v_declName_1631_, lean_object* v_attrKind_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_){
_start:
{
uint8_t v_attrKind_boxed_1636_; lean_object* v_res_1637_; 
v_attrKind_boxed_1636_ = lean_unbox(v_attrKind_1632_);
v_res_1637_ = l_Lean_ensureAttrDeclIsPublic(v_attrName_1630_, v_declName_1631_, v_attrKind_boxed_1636_, v_a_1633_, v_a_1634_);
lean_dec(v_a_1634_);
lean_dec_ref(v_a_1633_);
return v_res_1637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0(lean_object* v_opt_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
lean_object* v___x_1642_; 
v___x_1642_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(v_opt_1638_, v___y_1639_);
return v___x_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___boxed(lean_object* v_opt_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_){
_start:
{
lean_object* v_res_1647_; 
v_res_1647_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0(v_opt_1643_, v___y_1644_, v___y_1645_);
lean_dec(v___y_1645_);
lean_dec_ref(v___y_1644_);
lean_dec_ref(v_opt_1643_);
return v_res_1647_;
}
}
static lean_object* _init_l_Lean_ensureAttrDeclIsMeta___closed__1(void){
_start:
{
lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1649_ = ((lean_object*)(l_Lean_ensureAttrDeclIsMeta___closed__0));
v___x_1650_ = l_Lean_stringToMessageData(v___x_1649_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsMeta(lean_object* v_attrName_1651_, lean_object* v_declName_1652_, uint8_t v_attrKind_1653_, lean_object* v_a_1654_, lean_object* v_a_1655_){
_start:
{
lean_object* v___x_1657_; lean_object* v_env_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; uint8_t v_isModule_1661_; 
v___x_1657_ = lean_st_ref_get(v_a_1655_);
v_env_1658_ = lean_ctor_get(v___x_1657_, 0);
lean_inc_ref(v_env_1658_);
lean_dec(v___x_1657_);
v___x_1659_ = lean_st_ref_get(v_a_1655_);
v___x_1660_ = l_Lean_Environment_header(v_env_1658_);
lean_dec_ref(v_env_1658_);
v_isModule_1661_ = lean_ctor_get_uint8(v___x_1660_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1660_);
if (v_isModule_1661_ == 0)
{
lean_object* v___x_1662_; 
lean_dec(v___x_1659_);
v___x_1662_ = l_Lean_ensureAttrDeclIsPublic(v_attrName_1651_, v_declName_1652_, v_attrKind_1653_, v_a_1654_, v_a_1655_);
return v___x_1662_;
}
else
{
lean_object* v_env_1663_; lean_object* v___x_1664_; uint8_t v___x_1665_; 
v_env_1663_ = lean_ctor_get(v___x_1659_, 0);
lean_inc_ref(v_env_1663_);
lean_dec(v___x_1659_);
v___x_1664_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1663_, v_declName_1652_);
lean_inc(v_declName_1652_);
v___x_1665_ = l_Lean_isMarkedMeta(v_env_1663_, v_declName_1652_, v___x_1664_);
lean_dec(v___x_1664_);
lean_dec_ref(v_env_1663_);
if (v___x_1665_ == 0)
{
lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; 
v___x_1666_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1667_ = l_Lean_MessageData_ofName(v_attrName_1651_);
v___x_1668_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1666_);
lean_ctor_set(v___x_1668_, 1, v___x_1667_);
v___x_1669_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1670_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1670_, 0, v___x_1668_);
lean_ctor_set(v___x_1670_, 1, v___x_1669_);
v___x_1671_ = l_Lean_MessageData_ofConstName(v_declName_1652_, v___x_1665_);
v___x_1672_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1672_, 0, v___x_1670_);
lean_ctor_set(v___x_1672_, 1, v___x_1671_);
v___x_1673_ = lean_obj_once(&l_Lean_ensureAttrDeclIsMeta___closed__1, &l_Lean_ensureAttrDeclIsMeta___closed__1_once, _init_l_Lean_ensureAttrDeclIsMeta___closed__1);
v___x_1674_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1674_, 0, v___x_1672_);
lean_ctor_set(v___x_1674_, 1, v___x_1673_);
v___x_1675_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1674_, v_a_1654_, v_a_1655_);
return v___x_1675_;
}
else
{
lean_object* v___x_1676_; 
v___x_1676_ = l_Lean_ensureAttrDeclIsPublic(v_attrName_1651_, v_declName_1652_, v_attrKind_1653_, v_a_1654_, v_a_1655_);
return v___x_1676_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsMeta___boxed(lean_object* v_attrName_1677_, lean_object* v_declName_1678_, lean_object* v_attrKind_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_){
_start:
{
uint8_t v_attrKind_boxed_1683_; lean_object* v_res_1684_; 
v_attrKind_boxed_1683_ = lean_unbox(v_attrKind_1679_);
v_res_1684_ = l_Lean_ensureAttrDeclIsMeta(v_attrName_1677_, v_declName_1678_, v_attrKind_boxed_1683_, v_a_1680_, v_a_1681_);
lean_dec(v_a_1681_);
lean_dec_ref(v_a_1680_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0(lean_object* v_x_1688_, lean_object* v___y_1689_){
_start:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1691_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_1692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1692_, 0, v___x_1691_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0___boxed(lean_object* v_x_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_){
_start:
{
lean_object* v_res_1696_; 
v_res_1696_ = l_Lean_instInhabitedTagAttribute_default___lam__0(v_x_1693_, v___y_1694_);
lean_dec_ref(v___y_1694_);
lean_dec_ref(v_x_1693_);
return v_res_1696_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__1(lean_object* v_s_1697_, lean_object* v_x_1698_){
_start:
{
lean_inc(v_s_1697_);
return v_s_1697_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__1___boxed(lean_object* v_s_1699_, lean_object* v_x_1700_){
_start:
{
lean_object* v_res_1701_; 
v_res_1701_ = l_Lean_instInhabitedTagAttribute_default___lam__1(v_s_1699_, v_x_1700_);
lean_dec(v_x_1700_);
lean_dec(v_s_1699_);
return v_res_1701_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2(lean_object* v_x_1706_, lean_object* v_x_1707_){
_start:
{
lean_object* v___x_1708_; 
v___x_1708_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__1));
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2___boxed(lean_object* v_x_1709_, lean_object* v_x_1710_){
_start:
{
lean_object* v_res_1711_; 
v_res_1711_ = l_Lean_instInhabitedTagAttribute_default___lam__2(v_x_1709_, v_x_1710_);
lean_dec(v_x_1710_);
lean_dec_ref(v_x_1709_);
return v_res_1711_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__3(lean_object* v_x_1712_){
_start:
{
lean_object* v___x_1713_; 
v___x_1713_ = lean_box(0);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__3___boxed(lean_object* v_x_1714_){
_start:
{
lean_object* v_res_1715_; 
v_res_1715_ = l_Lean_instInhabitedTagAttribute_default___lam__3(v_x_1714_);
lean_dec(v_x_1714_);
return v_res_1715_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__4(void){
_start:
{
lean_object* v___x_1720_; 
v___x_1720_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_1720_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__5(void){
_start:
{
lean_object* v___f_1721_; lean_object* v___f_1722_; lean_object* v___f_1723_; lean_object* v___f_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; 
v___f_1721_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__3));
v___f_1722_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__2));
v___f_1723_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__1));
v___f_1724_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__0));
v___x_1725_ = lean_box(0);
v___x_1726_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_1727_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1727_, 0, v___x_1726_);
lean_ctor_set(v___x_1727_, 1, v___x_1725_);
lean_ctor_set(v___x_1727_, 2, v___f_1724_);
lean_ctor_set(v___x_1727_, 3, v___f_1723_);
lean_ctor_set(v___x_1727_, 4, v___f_1722_);
lean_ctor_set(v___x_1727_, 5, v___f_1721_);
return v___x_1727_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__6(void){
_start:
{
lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; 
v___x_1728_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__5, &l_Lean_instInhabitedTagAttribute_default___closed__5_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__5);
v___x_1729_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default));
v___x_1730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1729_);
lean_ctor_set(v___x_1730_, 1, v___x_1728_);
return v___x_1730_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default(void){
_start:
{
lean_object* v___x_1731_; 
v___x_1731_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__6, &l_Lean_instInhabitedTagAttribute_default___closed__6_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__6);
return v___x_1731_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute(void){
_start:
{
lean_object* v___x_1732_; 
v___x_1732_ = l_Lean_instInhabitedTagAttribute_default;
return v___x_1732_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___auto__1(void){
_start:
{
lean_object* v___x_1733_; 
v___x_1733_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1(lean_object* v_x_1734_){
_start:
{
lean_object* v___x_1735_; 
v___x_1735_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0));
return v___x_1735_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1___boxed(lean_object* v_x_1736_){
_start:
{
lean_object* v_res_1737_; 
v_res_1737_ = l_Lean_registerTagAttribute___lam__1(v_x_1736_);
lean_dec(v_x_1736_);
return v_res_1737_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0(lean_object* v_newState_1738_, lean_object* v_x_1739_, lean_object* v_x_1740_){
_start:
{
if (lean_obj_tag(v_x_1740_) == 0)
{
return v_x_1739_;
}
else
{
lean_object* v_head_1741_; lean_object* v_tail_1742_; uint8_t v___x_1743_; 
v_head_1741_ = lean_ctor_get(v_x_1740_, 0);
lean_inc(v_head_1741_);
v_tail_1742_ = lean_ctor_get(v_x_1740_, 1);
lean_inc(v_tail_1742_);
lean_dec_ref_known(v_x_1740_, 2);
v___x_1743_ = l_Lean_NameSet_contains(v_newState_1738_, v_head_1741_);
if (v___x_1743_ == 0)
{
lean_dec(v_head_1741_);
v_x_1740_ = v_tail_1742_;
goto _start;
}
else
{
lean_object* v___x_1745_; 
v___x_1745_ = l_Lean_NameSet_insert(v_x_1739_, v_head_1741_);
v_x_1739_ = v___x_1745_;
v_x_1740_ = v_tail_1742_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0___boxed(lean_object* v_newState_1747_, lean_object* v_x_1748_, lean_object* v_x_1749_){
_start:
{
lean_object* v_res_1750_; 
v_res_1750_ = l_List_foldl___at___00Lean_registerTagAttribute_spec__0(v_newState_1747_, v_x_1748_, v_x_1749_);
lean_dec(v_newState_1747_);
return v_res_1750_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0(lean_object* v_x_1751_, lean_object* v_newState_1752_, lean_object* v_newConsts_1753_, lean_object* v_s_1754_){
_start:
{
lean_object* v___x_1755_; 
v___x_1755_ = l_List_foldl___at___00Lean_registerTagAttribute_spec__0(v_newState_1752_, v_s_1754_, v_newConsts_1753_);
return v___x_1755_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0___boxed(lean_object* v_x_1756_, lean_object* v_newState_1757_, lean_object* v_newConsts_1758_, lean_object* v_s_1759_){
_start:
{
lean_object* v_res_1760_; 
v_res_1760_ = l_Lean_registerTagAttribute___lam__0(v_x_1756_, v_newState_1757_, v_newConsts_1758_, v_s_1759_);
lean_dec(v_newState_1757_);
lean_dec(v_x_1756_);
return v_res_1760_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__2(lean_object* v_s_1773_){
_start:
{
lean_object* v___x_1774_; lean_object* v___y_1776_; 
v___x_1774_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__2___closed__5));
if (lean_obj_tag(v_s_1773_) == 0)
{
lean_object* v_size_1780_; 
v_size_1780_ = lean_ctor_get(v_s_1773_, 0);
v___y_1776_ = v_size_1780_;
goto v___jp_1775_;
}
else
{
lean_object* v___x_1781_; 
v___x_1781_ = lean_unsigned_to_nat(0u);
v___y_1776_ = v___x_1781_;
goto v___jp_1775_;
}
v___jp_1775_:
{
lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
v___x_1777_ = l_Nat_reprFast(v___y_1776_);
v___x_1778_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1777_);
v___x_1779_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1779_, 0, v___x_1774_);
lean_ctor_set(v___x_1779_, 1, v___x_1778_);
return v___x_1779_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__2___boxed(lean_object* v_s_1782_){
_start:
{
lean_object* v_res_1783_; 
v_res_1783_ = l_Lean_registerTagAttribute___lam__2(v_s_1782_);
lean_dec(v_s_1782_);
return v_res_1783_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(lean_object* v_hi_1784_, lean_object* v_pivot_1785_, lean_object* v_as_1786_, lean_object* v_i_1787_, lean_object* v_k_1788_){
_start:
{
uint8_t v___x_1789_; 
v___x_1789_ = lean_nat_dec_lt(v_k_1788_, v_hi_1784_);
if (v___x_1789_ == 0)
{
lean_object* v___x_1790_; lean_object* v___x_1791_; 
lean_dec(v_k_1788_);
v___x_1790_ = lean_array_fswap(v_as_1786_, v_i_1787_, v_hi_1784_);
v___x_1791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1791_, 0, v_i_1787_);
lean_ctor_set(v___x_1791_, 1, v___x_1790_);
return v___x_1791_;
}
else
{
lean_object* v___x_1792_; uint8_t v___x_1793_; 
v___x_1792_ = lean_array_fget_borrowed(v_as_1786_, v_k_1788_);
v___x_1793_ = l_Lean_Name_quickLt(v___x_1792_, v_pivot_1785_);
if (v___x_1793_ == 0)
{
lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___x_1794_ = lean_unsigned_to_nat(1u);
v___x_1795_ = lean_nat_add(v_k_1788_, v___x_1794_);
lean_dec(v_k_1788_);
v_k_1788_ = v___x_1795_;
goto _start;
}
else
{
lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; 
v___x_1797_ = lean_array_fswap(v_as_1786_, v_i_1787_, v_k_1788_);
v___x_1798_ = lean_unsigned_to_nat(1u);
v___x_1799_ = lean_nat_add(v_i_1787_, v___x_1798_);
lean_dec(v_i_1787_);
v___x_1800_ = lean_nat_add(v_k_1788_, v___x_1798_);
lean_dec(v_k_1788_);
v_as_1786_ = v___x_1797_;
v_i_1787_ = v___x_1799_;
v_k_1788_ = v___x_1800_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg___boxed(lean_object* v_hi_1802_, lean_object* v_pivot_1803_, lean_object* v_as_1804_, lean_object* v_i_1805_, lean_object* v_k_1806_){
_start:
{
lean_object* v_res_1807_; 
v_res_1807_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(v_hi_1802_, v_pivot_1803_, v_as_1804_, v_i_1805_, v_k_1806_);
lean_dec(v_pivot_1803_);
lean_dec(v_hi_1802_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(lean_object* v_n_1808_, lean_object* v_as_1809_, lean_object* v_lo_1810_, lean_object* v_hi_1811_){
_start:
{
lean_object* v___y_1813_; uint8_t v___x_1823_; 
v___x_1823_ = lean_nat_dec_lt(v_lo_1810_, v_hi_1811_);
if (v___x_1823_ == 0)
{
lean_dec(v_lo_1810_);
return v_as_1809_;
}
else
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v_mid_1826_; lean_object* v___y_1828_; lean_object* v___y_1834_; lean_object* v___x_1839_; lean_object* v___x_1840_; uint8_t v___x_1841_; 
v___x_1824_ = lean_nat_add(v_lo_1810_, v_hi_1811_);
v___x_1825_ = lean_unsigned_to_nat(1u);
v_mid_1826_ = lean_nat_shiftr(v___x_1824_, v___x_1825_);
lean_dec(v___x_1824_);
v___x_1839_ = lean_array_fget_borrowed(v_as_1809_, v_mid_1826_);
v___x_1840_ = lean_array_fget_borrowed(v_as_1809_, v_lo_1810_);
v___x_1841_ = l_Lean_Name_quickLt(v___x_1839_, v___x_1840_);
if (v___x_1841_ == 0)
{
v___y_1834_ = v_as_1809_;
goto v___jp_1833_;
}
else
{
lean_object* v___x_1842_; 
v___x_1842_ = lean_array_fswap(v_as_1809_, v_lo_1810_, v_mid_1826_);
v___y_1834_ = v___x_1842_;
goto v___jp_1833_;
}
v___jp_1827_:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; uint8_t v___x_1831_; 
v___x_1829_ = lean_array_fget_borrowed(v___y_1828_, v_mid_1826_);
v___x_1830_ = lean_array_fget_borrowed(v___y_1828_, v_hi_1811_);
v___x_1831_ = l_Lean_Name_quickLt(v___x_1829_, v___x_1830_);
if (v___x_1831_ == 0)
{
lean_dec(v_mid_1826_);
v___y_1813_ = v___y_1828_;
goto v___jp_1812_;
}
else
{
lean_object* v___x_1832_; 
v___x_1832_ = lean_array_fswap(v___y_1828_, v_mid_1826_, v_hi_1811_);
lean_dec(v_mid_1826_);
v___y_1813_ = v___x_1832_;
goto v___jp_1812_;
}
}
v___jp_1833_:
{
lean_object* v___x_1835_; lean_object* v___x_1836_; uint8_t v___x_1837_; 
v___x_1835_ = lean_array_fget_borrowed(v___y_1834_, v_hi_1811_);
v___x_1836_ = lean_array_fget_borrowed(v___y_1834_, v_lo_1810_);
v___x_1837_ = l_Lean_Name_quickLt(v___x_1835_, v___x_1836_);
if (v___x_1837_ == 0)
{
v___y_1828_ = v___y_1834_;
goto v___jp_1827_;
}
else
{
lean_object* v___x_1838_; 
v___x_1838_ = lean_array_fswap(v___y_1834_, v_lo_1810_, v_hi_1811_);
v___y_1828_ = v___x_1838_;
goto v___jp_1827_;
}
}
}
v___jp_1812_:
{
lean_object* v_pivot_1814_; lean_object* v___x_1815_; lean_object* v_fst_1816_; lean_object* v_snd_1817_; uint8_t v___x_1818_; 
v_pivot_1814_ = lean_array_fget(v___y_1813_, v_hi_1811_);
lean_inc_n(v_lo_1810_, 2);
v___x_1815_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(v_hi_1811_, v_pivot_1814_, v___y_1813_, v_lo_1810_, v_lo_1810_);
lean_dec(v_pivot_1814_);
v_fst_1816_ = lean_ctor_get(v___x_1815_, 0);
lean_inc(v_fst_1816_);
v_snd_1817_ = lean_ctor_get(v___x_1815_, 1);
lean_inc(v_snd_1817_);
lean_dec_ref(v___x_1815_);
v___x_1818_ = lean_nat_dec_le(v_hi_1811_, v_fst_1816_);
if (v___x_1818_ == 0)
{
lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___x_1819_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_n_1808_, v_snd_1817_, v_lo_1810_, v_fst_1816_);
v___x_1820_ = lean_unsigned_to_nat(1u);
v___x_1821_ = lean_nat_add(v_fst_1816_, v___x_1820_);
lean_dec(v_fst_1816_);
v_as_1809_ = v___x_1819_;
v_lo_1810_ = v___x_1821_;
goto _start;
}
else
{
lean_dec(v_fst_1816_);
lean_dec(v_lo_1810_);
return v_snd_1817_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg___boxed(lean_object* v_n_1843_, lean_object* v_as_1844_, lean_object* v_lo_1845_, lean_object* v_hi_1846_){
_start:
{
lean_object* v_res_1847_; 
v_res_1847_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_n_1843_, v_as_1844_, v_lo_1845_, v_hi_1846_);
lean_dec(v_hi_1846_);
lean_dec(v_n_1843_);
return v_res_1847_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(lean_object* v_env_1848_, lean_object* v_as_1849_, size_t v_i_1850_, size_t v_stop_1851_, lean_object* v_b_1852_){
_start:
{
lean_object* v___y_1854_; uint8_t v___x_1858_; 
v___x_1858_ = lean_usize_dec_eq(v_i_1850_, v_stop_1851_);
if (v___x_1858_ == 0)
{
lean_object* v___x_1859_; uint8_t v___x_1860_; lean_object* v___x_1861_; uint8_t v___x_1862_; 
v___x_1859_ = lean_array_uget_borrowed(v_as_1849_, v_i_1850_);
v___x_1860_ = 1;
lean_inc_ref(v_env_1848_);
v___x_1861_ = l_Lean_Environment_setExporting(v_env_1848_, v___x_1860_);
v___x_1862_ = l_Lean_Environment_contains(v___x_1861_, v___x_1859_, v___x_1860_);
lean_dec_ref(v___x_1861_);
if (v___x_1862_ == 0)
{
v___y_1854_ = v_b_1852_;
goto v___jp_1853_;
}
else
{
lean_object* v___x_1863_; 
lean_inc(v___x_1859_);
v___x_1863_ = lean_array_push(v_b_1852_, v___x_1859_);
v___y_1854_ = v___x_1863_;
goto v___jp_1853_;
}
}
else
{
lean_dec_ref(v_env_1848_);
return v_b_1852_;
}
v___jp_1853_:
{
size_t v___x_1855_; size_t v___x_1856_; 
v___x_1855_ = ((size_t)1ULL);
v___x_1856_ = lean_usize_add(v_i_1850_, v___x_1855_);
v_i_1850_ = v___x_1856_;
v_b_1852_ = v___y_1854_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2___boxed(lean_object* v_env_1864_, lean_object* v_as_1865_, lean_object* v_i_1866_, lean_object* v_stop_1867_, lean_object* v_b_1868_){
_start:
{
size_t v_i_boxed_1869_; size_t v_stop_boxed_1870_; lean_object* v_res_1871_; 
v_i_boxed_1869_ = lean_unbox_usize(v_i_1866_);
lean_dec(v_i_1866_);
v_stop_boxed_1870_ = lean_unbox_usize(v_stop_1867_);
lean_dec(v_stop_1867_);
v_res_1871_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(v_env_1864_, v_as_1865_, v_i_boxed_1869_, v_stop_boxed_1870_, v_b_1868_);
lean_dec_ref(v_as_1865_);
return v_res_1871_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(lean_object* v_init_1872_, lean_object* v_x_1873_){
_start:
{
if (lean_obj_tag(v_x_1873_) == 0)
{
lean_object* v_k_1874_; lean_object* v_l_1875_; lean_object* v_r_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
v_k_1874_ = lean_ctor_get(v_x_1873_, 1);
lean_inc(v_k_1874_);
v_l_1875_ = lean_ctor_get(v_x_1873_, 3);
lean_inc(v_l_1875_);
v_r_1876_ = lean_ctor_get(v_x_1873_, 4);
lean_inc(v_r_1876_);
lean_dec_ref_known(v_x_1873_, 5);
v___x_1877_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v_init_1872_, v_l_1875_);
v___x_1878_ = lean_array_push(v___x_1877_, v_k_1874_);
v_init_1872_ = v___x_1878_;
v_x_1873_ = v_r_1876_;
goto _start;
}
else
{
return v_init_1872_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__3(lean_object* v_env_1880_, lean_object* v_es_1881_){
_start:
{
lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___y_1885_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___y_1896_; lean_object* v___y_1897_; uint8_t v___x_1899_; 
v___x_1882_ = lean_unsigned_to_nat(0u);
v___x_1883_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0));
v___x_1893_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v___x_1883_, v_es_1881_);
v___x_1894_ = lean_array_get_size(v___x_1893_);
v___x_1899_ = lean_nat_dec_eq(v___x_1894_, v___x_1882_);
if (v___x_1899_ == 0)
{
lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___y_1903_; uint8_t v___x_1905_; 
v___x_1900_ = lean_unsigned_to_nat(1u);
v___x_1901_ = lean_nat_sub(v___x_1894_, v___x_1900_);
v___x_1905_ = lean_nat_dec_le(v___x_1882_, v___x_1901_);
if (v___x_1905_ == 0)
{
lean_inc(v___x_1901_);
v___y_1903_ = v___x_1901_;
goto v___jp_1902_;
}
else
{
v___y_1903_ = v___x_1882_;
goto v___jp_1902_;
}
v___jp_1902_:
{
uint8_t v___x_1904_; 
v___x_1904_ = lean_nat_dec_le(v___y_1903_, v___x_1901_);
if (v___x_1904_ == 0)
{
lean_dec(v___x_1901_);
lean_inc(v___y_1903_);
v___y_1896_ = v___y_1903_;
v___y_1897_ = v___y_1903_;
goto v___jp_1895_;
}
else
{
v___y_1896_ = v___y_1903_;
v___y_1897_ = v___x_1901_;
goto v___jp_1895_;
}
}
}
else
{
v___y_1885_ = v___x_1893_;
goto v___jp_1884_;
}
v___jp_1884_:
{
lean_object* v___x_1886_; uint8_t v___x_1887_; 
v___x_1886_ = lean_array_get_size(v___y_1885_);
v___x_1887_ = lean_nat_dec_lt(v___x_1882_, v___x_1886_);
if (v___x_1887_ == 0)
{
lean_object* v___x_1888_; 
lean_dec_ref(v_env_1880_);
v___x_1888_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1888_, 0, v___x_1883_);
lean_ctor_set(v___x_1888_, 1, v___x_1883_);
lean_ctor_set(v___x_1888_, 2, v___y_1885_);
return v___x_1888_;
}
else
{
size_t v___x_1889_; size_t v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; 
v___x_1889_ = ((size_t)0ULL);
v___x_1890_ = lean_usize_of_nat(v___x_1886_);
v___x_1891_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(v_env_1880_, v___y_1885_, v___x_1889_, v___x_1890_, v___x_1883_);
lean_inc_ref(v___x_1891_);
v___x_1892_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1892_, 0, v___x_1891_);
lean_ctor_set(v___x_1892_, 1, v___x_1891_);
lean_ctor_set(v___x_1892_, 2, v___y_1885_);
return v___x_1892_;
}
}
v___jp_1895_:
{
lean_object* v___x_1898_; 
v___x_1898_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v___x_1894_, v___x_1893_, v___y_1896_, v___y_1897_);
lean_dec(v___y_1897_);
v___y_1885_ = v___x_1898_;
goto v___jp_1884_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4(lean_object* v_name_1906_, lean_object* v_decl_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_){
_start:
{
lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1911_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_1912_ = l_Lean_MessageData_ofName(v_name_1906_);
v___x_1913_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1911_);
lean_ctor_set(v___x_1913_, 1, v___x_1912_);
v___x_1914_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_1915_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1915_, 0, v___x_1913_);
lean_ctor_set(v___x_1915_, 1, v___x_1914_);
v___x_1916_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1915_, v___y_1908_, v___y_1909_);
return v___x_1916_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4___boxed(lean_object* v_name_1917_, lean_object* v_decl_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_){
_start:
{
lean_object* v_res_1922_; 
v_res_1922_ = l_Lean_registerTagAttribute___lam__4(v_name_1917_, v_decl_1918_, v___y_1919_, v___y_1920_);
lean_dec(v___y_1920_);
lean_dec_ref(v___y_1919_);
lean_dec(v_decl_1918_);
return v_res_1922_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5(lean_object* v___x_1923_, lean_object* v_x_1924_, lean_object* v_x_1925_){
_start:
{
lean_object* v___x_1927_; 
v___x_1927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1923_);
return v___x_1927_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5___boxed(lean_object* v___x_1928_, lean_object* v_x_1929_, lean_object* v_x_1930_, lean_object* v___y_1931_){
_start:
{
lean_object* v_res_1932_; 
v_res_1932_ = l_Lean_registerTagAttribute___lam__5(v___x_1928_, v_x_1929_, v_x_1930_);
lean_dec_ref(v_x_1930_);
lean_dec_ref(v_x_1929_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6(lean_object* v___x_1933_){
_start:
{
lean_object* v___x_1935_; 
v___x_1935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1933_);
return v___x_1935_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6___boxed(lean_object* v___x_1936_, lean_object* v___y_1937_){
_start:
{
lean_object* v_res_1938_; 
v_res_1938_ = l_Lean_registerTagAttribute___lam__6(v___x_1936_);
return v_res_1938_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__7(lean_object* v_a_1939_, lean_object* v_decl_1940_, lean_object* v_s_1941_){
_start:
{
lean_object* v_addEntryFn_1942_; lean_object* v_importedEntries_1943_; lean_object* v_state_1944_; lean_object* v___x_1946_; uint8_t v_isShared_1947_; uint8_t v_isSharedCheck_1952_; 
v_addEntryFn_1942_ = lean_ctor_get(v_a_1939_, 3);
lean_inc(v_addEntryFn_1942_);
lean_dec_ref(v_a_1939_);
v_importedEntries_1943_ = lean_ctor_get(v_s_1941_, 0);
v_state_1944_ = lean_ctor_get(v_s_1941_, 1);
v_isSharedCheck_1952_ = !lean_is_exclusive(v_s_1941_);
if (v_isSharedCheck_1952_ == 0)
{
v___x_1946_ = v_s_1941_;
v_isShared_1947_ = v_isSharedCheck_1952_;
goto v_resetjp_1945_;
}
else
{
lean_inc(v_state_1944_);
lean_inc(v_importedEntries_1943_);
lean_dec(v_s_1941_);
v___x_1946_ = lean_box(0);
v_isShared_1947_ = v_isSharedCheck_1952_;
goto v_resetjp_1945_;
}
v_resetjp_1945_:
{
lean_object* v_state_1948_; lean_object* v___x_1950_; 
v_state_1948_ = lean_apply_2(v_addEntryFn_1942_, v_state_1944_, v_decl_1940_);
if (v_isShared_1947_ == 0)
{
lean_ctor_set(v___x_1946_, 1, v_state_1948_);
v___x_1950_ = v___x_1946_;
goto v_reusejp_1949_;
}
else
{
lean_object* v_reuseFailAlloc_1951_; 
v_reuseFailAlloc_1951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1951_, 0, v_importedEntries_1943_);
lean_ctor_set(v_reuseFailAlloc_1951_, 1, v_state_1948_);
v___x_1950_ = v_reuseFailAlloc_1951_;
goto v_reusejp_1949_;
}
v_reusejp_1949_:
{
return v___x_1950_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(lean_object* v_attrName_1953_, lean_object* v_declName_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_){
_start:
{
lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; uint8_t v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; 
v___x_1958_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1959_ = l_Lean_MessageData_ofName(v_attrName_1953_);
v___x_1960_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1958_);
lean_ctor_set(v___x_1960_, 1, v___x_1959_);
v___x_1961_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1962_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1962_, 0, v___x_1960_);
lean_ctor_set(v___x_1962_, 1, v___x_1961_);
v___x_1963_ = 0;
v___x_1964_ = l_Lean_MessageData_ofConstName(v_declName_1954_, v___x_1963_);
v___x_1965_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1965_, 0, v___x_1962_);
lean_ctor_set(v___x_1965_, 1, v___x_1964_);
v___x_1966_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5);
v___x_1967_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1967_, 0, v___x_1965_);
lean_ctor_set(v___x_1967_, 1, v___x_1966_);
v___x_1968_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1967_, v___y_1955_, v___y_1956_);
return v___x_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg___boxed(lean_object* v_attrName_1969_, lean_object* v_declName_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_){
_start:
{
lean_object* v_res_1974_; 
v_res_1974_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_attrName_1969_, v_declName_1970_, v___y_1971_, v___y_1972_);
lean_dec(v___y_1972_);
lean_dec_ref(v___y_1971_);
return v_res_1974_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(lean_object* v_attrName_1975_, lean_object* v_declName_1976_, lean_object* v_asyncPrefix_x3f_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_){
_start:
{
lean_object* v___y_1982_; 
if (lean_obj_tag(v_asyncPrefix_x3f_1977_) == 0)
{
lean_object* v___x_1995_; 
v___x_1995_ = l_Lean_MessageData_nil;
v___y_1982_ = v___x_1995_;
goto v___jp_1981_;
}
else
{
lean_object* v_val_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
v_val_1996_ = lean_ctor_get(v_asyncPrefix_x3f_1977_, 0);
lean_inc(v_val_1996_);
lean_dec_ref_known(v_asyncPrefix_x3f_1977_, 1);
v___x_1997_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3);
v___x_1998_ = l_Lean_MessageData_ofName(v_val_1996_);
v___x_1999_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1999_, 0, v___x_1997_);
lean_ctor_set(v___x_1999_, 1, v___x_1998_);
v___x_2000_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_2001_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2001_, 0, v___x_1999_);
lean_ctor_set(v___x_2001_, 1, v___x_2000_);
v___y_1982_ = v___x_2001_;
goto v___jp_1981_;
}
v___jp_1981_:
{
lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; uint8_t v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; 
v___x_1983_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1984_ = l_Lean_MessageData_ofName(v_attrName_1975_);
v___x_1985_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1985_, 0, v___x_1983_);
lean_ctor_set(v___x_1985_, 1, v___x_1984_);
v___x_1986_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1987_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1987_, 0, v___x_1985_);
lean_ctor_set(v___x_1987_, 1, v___x_1986_);
v___x_1988_ = 0;
v___x_1989_ = l_Lean_MessageData_ofConstName(v_declName_1976_, v___x_1988_);
v___x_1990_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1990_, 0, v___x_1987_);
lean_ctor_set(v___x_1990_, 1, v___x_1989_);
v___x_1991_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1);
v___x_1992_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1992_, 0, v___x_1990_);
lean_ctor_set(v___x_1992_, 1, v___x_1991_);
v___x_1993_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1993_, 0, v___x_1992_);
lean_ctor_set(v___x_1993_, 1, v___y_1982_);
v___x_1994_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1993_, v___y_1978_, v___y_1979_);
return v___x_1994_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg___boxed(lean_object* v_attrName_2002_, lean_object* v_declName_2003_, lean_object* v_asyncPrefix_x3f_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_){
_start:
{
lean_object* v_res_2008_; 
v_res_2008_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_attrName_2002_, v_declName_2003_, v_asyncPrefix_x3f_2004_, v___y_2005_, v___y_2006_);
lean_dec(v___y_2006_);
lean_dec_ref(v___y_2005_);
return v_res_2008_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(lean_object* v_name_2009_, uint8_t v_kind_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_){
_start:
{
lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___y_2020_; 
v___x_2014_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1);
v___x_2015_ = l_Lean_MessageData_ofName(v_name_2009_);
v___x_2016_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2016_, 0, v___x_2014_);
lean_ctor_set(v___x_2016_, 1, v___x_2015_);
v___x_2017_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3);
v___x_2018_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2018_, 0, v___x_2016_);
lean_ctor_set(v___x_2018_, 1, v___x_2017_);
switch(v_kind_2010_)
{
case 0:
{
lean_object* v___x_2027_; 
v___x_2027_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__0));
v___y_2020_ = v___x_2027_;
goto v___jp_2019_;
}
case 1:
{
lean_object* v___x_2028_; 
v___x_2028_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__1));
v___y_2020_ = v___x_2028_;
goto v___jp_2019_;
}
default: 
{
lean_object* v___x_2029_; 
v___x_2029_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
v___y_2020_ = v___x_2029_;
goto v___jp_2019_;
}
}
v___jp_2019_:
{
lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; 
lean_inc_ref(v___y_2020_);
v___x_2021_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2021_, 0, v___y_2020_);
v___x_2022_ = l_Lean_MessageData_ofFormat(v___x_2021_);
v___x_2023_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2023_, 0, v___x_2018_);
lean_ctor_set(v___x_2023_, 1, v___x_2022_);
v___x_2024_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_2025_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2025_, 0, v___x_2023_);
lean_ctor_set(v___x_2025_, 1, v___x_2024_);
v___x_2026_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_2025_, v___y_2011_, v___y_2012_);
return v___x_2026_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg___boxed(lean_object* v_name_2030_, lean_object* v_kind_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_){
_start:
{
uint8_t v_kind_boxed_2035_; lean_object* v_res_2036_; 
v_kind_boxed_2035_ = lean_unbox(v_kind_2031_);
v_res_2036_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2030_, v_kind_boxed_2035_, v___y_2032_, v___y_2033_);
lean_dec(v___y_2033_);
lean_dec_ref(v___y_2032_);
return v_res_2036_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8(lean_object* v_a_2037_, lean_object* v_validate_2038_, lean_object* v_name_2039_, lean_object* v_decl_2040_, lean_object* v_stx_2041_, uint8_t v_kind_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_){
_start:
{
lean_object* v_nextMacroScope_2047_; lean_object* v_ngen_2048_; lean_object* v_auxDeclNGen_2049_; lean_object* v_traceState_2050_; lean_object* v_recordedDeps_2051_; lean_object* v_messages_2052_; lean_object* v_infoState_2053_; lean_object* v_snapshotTasks_2054_; lean_object* v___y_2055_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___f_2062_; lean_object* v___y_2064_; lean_object* v___y_2065_; lean_object* v___y_2086_; lean_object* v___y_2087_; lean_object* v___y_2088_; lean_object* v___x_2099_; 
lean_inc(v_decl_2040_);
lean_inc_ref(v_a_2037_);
v___f_2062_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__7), 3, 2);
lean_closure_set(v___f_2062_, 0, v_a_2037_);
lean_closure_set(v___f_2062_, 1, v_decl_2040_);
v___x_2099_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_2041_, v___y_2043_, v___y_2044_);
if (lean_obj_tag(v___x_2099_) == 0)
{
uint8_t v___x_2100_; uint8_t v___x_2101_; 
lean_dec_ref_known(v___x_2099_, 1);
v___x_2100_ = 0;
v___x_2101_ = l_Lean_instBEqAttributeKind_beq(v_kind_2042_, v___x_2100_);
if (v___x_2101_ == 0)
{
lean_object* v___x_2102_; 
lean_dec_ref(v___f_2062_);
lean_dec(v_decl_2040_);
lean_dec_ref(v_validate_2038_);
lean_dec_ref(v_a_2037_);
v___x_2102_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2039_, v_kind_2042_, v___y_2043_, v___y_2044_);
return v___x_2102_;
}
else
{
goto v___jp_2094_;
}
}
else
{
lean_dec_ref(v___f_2062_);
lean_dec(v_decl_2040_);
lean_dec(v_name_2039_);
lean_dec_ref(v_validate_2038_);
lean_dec_ref(v_a_2037_);
return v___x_2099_;
}
v___jp_2046_:
{
lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; 
v___x_2058_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_2059_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2059_, 0, v___y_2057_);
lean_ctor_set(v___x_2059_, 1, v_nextMacroScope_2047_);
lean_ctor_set(v___x_2059_, 2, v_ngen_2048_);
lean_ctor_set(v___x_2059_, 3, v_auxDeclNGen_2049_);
lean_ctor_set(v___x_2059_, 4, v_traceState_2050_);
lean_ctor_set(v___x_2059_, 5, v___x_2058_);
lean_ctor_set(v___x_2059_, 6, v_recordedDeps_2051_);
lean_ctor_set(v___x_2059_, 7, v_messages_2052_);
lean_ctor_set(v___x_2059_, 8, v_infoState_2053_);
lean_ctor_set(v___x_2059_, 9, v_snapshotTasks_2054_);
v___x_2060_ = lean_st_ref_put(v___y_2055_, v___x_2059_);
v___x_2061_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2061_, 0, v___y_2056_);
return v___x_2061_;
}
v___jp_2063_:
{
lean_object* v___x_2066_; 
lean_inc(v___y_2065_);
lean_inc_ref(v___y_2064_);
lean_inc(v_decl_2040_);
v___x_2066_ = lean_apply_4(v_validate_2038_, v_decl_2040_, v___y_2064_, v___y_2065_, lean_box(0));
if (lean_obj_tag(v___x_2066_) == 0)
{
lean_object* v___x_2067_; lean_object* v_toEnvExtension_2068_; lean_object* v_env_2069_; lean_object* v_nextMacroScope_2070_; lean_object* v_ngen_2071_; lean_object* v_auxDeclNGen_2072_; lean_object* v_traceState_2073_; lean_object* v_recordedDeps_2074_; lean_object* v_messages_2075_; lean_object* v_infoState_2076_; lean_object* v_snapshotTasks_2077_; lean_object* v_asyncMode_2078_; uint8_t v_logWrites_2079_; lean_object* v___x_2080_; uint8_t v___x_2081_; 
lean_dec_ref_known(v___x_2066_, 1);
v___x_2067_ = lean_st_ref_take(v___y_2065_);
v_toEnvExtension_2068_ = lean_ctor_get(v_a_2037_, 0);
lean_inc_ref(v_toEnvExtension_2068_);
lean_dec_ref(v_a_2037_);
v_env_2069_ = lean_ctor_get(v___x_2067_, 0);
lean_inc_ref(v_env_2069_);
v_nextMacroScope_2070_ = lean_ctor_get(v___x_2067_, 1);
lean_inc(v_nextMacroScope_2070_);
v_ngen_2071_ = lean_ctor_get(v___x_2067_, 2);
lean_inc_ref(v_ngen_2071_);
v_auxDeclNGen_2072_ = lean_ctor_get(v___x_2067_, 3);
lean_inc_ref(v_auxDeclNGen_2072_);
v_traceState_2073_ = lean_ctor_get(v___x_2067_, 4);
lean_inc_ref(v_traceState_2073_);
v_recordedDeps_2074_ = lean_ctor_get(v___x_2067_, 6);
lean_inc_ref(v_recordedDeps_2074_);
v_messages_2075_ = lean_ctor_get(v___x_2067_, 7);
lean_inc_ref(v_messages_2075_);
v_infoState_2076_ = lean_ctor_get(v___x_2067_, 8);
lean_inc_ref(v_infoState_2076_);
v_snapshotTasks_2077_ = lean_ctor_get(v___x_2067_, 9);
lean_inc_ref(v_snapshotTasks_2077_);
lean_dec(v___x_2067_);
v_asyncMode_2078_ = lean_ctor_get(v_toEnvExtension_2068_, 2);
lean_inc(v_asyncMode_2078_);
v_logWrites_2079_ = lean_ctor_get_uint8(v_toEnvExtension_2068_, sizeof(void*)*6);
v___x_2080_ = lean_box(0);
v___x_2081_ = 1;
if (v_logWrites_2079_ == 0)
{
lean_object* v___x_2082_; 
v___x_2082_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2068_, v_env_2069_, v___f_2062_, v_asyncMode_2078_, v_decl_2040_, v___x_2081_);
lean_dec(v_asyncMode_2078_);
v_nextMacroScope_2047_ = v_nextMacroScope_2070_;
v_ngen_2048_ = v_ngen_2071_;
v_auxDeclNGen_2049_ = v_auxDeclNGen_2072_;
v_traceState_2050_ = v_traceState_2073_;
v_recordedDeps_2051_ = v_recordedDeps_2074_;
v_messages_2052_ = v_messages_2075_;
v_infoState_2053_ = v_infoState_2076_;
v_snapshotTasks_2054_ = v_snapshotTasks_2077_;
v___y_2055_ = v___y_2065_;
v___y_2056_ = v___x_2080_;
v___y_2057_ = v___x_2082_;
goto v___jp_2046_;
}
else
{
lean_object* v___x_2083_; lean_object* v___x_2084_; 
lean_inc(v_decl_2040_);
v___x_2083_ = l_Lean_Environment_logDeclChange(v_env_2069_, v_decl_2040_);
v___x_2084_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2068_, v___x_2083_, v___f_2062_, v_asyncMode_2078_, v_decl_2040_, v___x_2081_);
lean_dec(v_asyncMode_2078_);
v_nextMacroScope_2047_ = v_nextMacroScope_2070_;
v_ngen_2048_ = v_ngen_2071_;
v_auxDeclNGen_2049_ = v_auxDeclNGen_2072_;
v_traceState_2050_ = v_traceState_2073_;
v_recordedDeps_2051_ = v_recordedDeps_2074_;
v_messages_2052_ = v_messages_2075_;
v_infoState_2053_ = v_infoState_2076_;
v_snapshotTasks_2054_ = v_snapshotTasks_2077_;
v___y_2055_ = v___y_2065_;
v___y_2056_ = v___x_2080_;
v___y_2057_ = v___x_2084_;
goto v___jp_2046_;
}
}
else
{
lean_dec_ref(v___f_2062_);
lean_dec(v_decl_2040_);
lean_dec_ref(v_a_2037_);
return v___x_2066_;
}
}
v___jp_2085_:
{
lean_object* v_toEnvExtension_2089_; lean_object* v_asyncMode_2090_; uint8_t v___x_2091_; 
v_toEnvExtension_2089_ = lean_ctor_get(v_a_2037_, 0);
v_asyncMode_2090_ = lean_ctor_get(v_toEnvExtension_2089_, 2);
lean_inc(v_decl_2040_);
lean_inc_ref(v___y_2086_);
v___x_2091_ = l_Lean_EnvExtension_asyncMayModify___redArg(v___y_2086_, v_decl_2040_, v_asyncMode_2090_);
if (v___x_2091_ == 0)
{
lean_object* v___x_2092_; lean_object* v___x_2093_; 
lean_dec_ref(v___f_2062_);
lean_dec_ref(v_validate_2038_);
lean_dec_ref(v_a_2037_);
v___x_2092_ = l_Lean_Environment_asyncPrefix_x3f(v___y_2086_);
v___x_2093_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_name_2039_, v_decl_2040_, v___x_2092_, v___y_2087_, v___y_2088_);
return v___x_2093_;
}
else
{
lean_dec_ref(v___y_2086_);
lean_dec(v_name_2039_);
v___y_2064_ = v___y_2087_;
v___y_2065_ = v___y_2088_;
goto v___jp_2063_;
}
}
v___jp_2094_:
{
lean_object* v___x_2095_; lean_object* v_env_2096_; lean_object* v___x_2097_; 
v___x_2095_ = lean_st_ref_get(v___y_2044_);
v_env_2096_ = lean_ctor_get(v___x_2095_, 0);
lean_inc_ref(v_env_2096_);
lean_dec(v___x_2095_);
v___x_2097_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2096_, v_decl_2040_);
if (lean_obj_tag(v___x_2097_) == 0)
{
v___y_2086_ = v_env_2096_;
v___y_2087_ = v___y_2043_;
v___y_2088_ = v___y_2044_;
goto v___jp_2085_;
}
else
{
lean_object* v___x_2098_; 
lean_dec_ref_known(v___x_2097_, 1);
lean_dec_ref(v_env_2096_);
lean_dec_ref(v___f_2062_);
lean_dec_ref(v_validate_2038_);
lean_dec_ref(v_a_2037_);
v___x_2098_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_name_2039_, v_decl_2040_, v___y_2043_, v___y_2044_);
return v___x_2098_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8___boxed(lean_object* v_a_2103_, lean_object* v_validate_2104_, lean_object* v_name_2105_, lean_object* v_decl_2106_, lean_object* v_stx_2107_, lean_object* v_kind_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_){
_start:
{
uint8_t v_kind_boxed_2112_; lean_object* v_res_2113_; 
v_kind_boxed_2112_ = lean_unbox(v_kind_2108_);
v_res_2113_ = l_Lean_registerTagAttribute___lam__8(v_a_2103_, v_validate_2104_, v_name_2105_, v_decl_2106_, v_stx_2107_, v_kind_boxed_2112_, v___y_2109_, v___y_2110_);
lean_dec(v___y_2110_);
lean_dec_ref(v___y_2109_);
return v_res_2113_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___closed__5(void){
_start:
{
lean_object* v___x_2119_; lean_object* v___f_2120_; 
v___x_2119_ = l_Lean_NameSet_empty;
v___f_2120_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__5___boxed), 4, 1);
lean_closure_set(v___f_2120_, 0, v___x_2119_);
return v___f_2120_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___closed__6(void){
_start:
{
lean_object* v___x_2121_; lean_object* v___f_2122_; 
v___x_2121_ = l_Lean_NameSet_empty;
v___f_2122_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__6___boxed), 2, 1);
lean_closure_set(v___f_2122_, 0, v___x_2121_);
return v___f_2122_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute(lean_object* v_name_2125_, lean_object* v_descr_2126_, lean_object* v_validate_2127_, lean_object* v_ref_2128_, uint8_t v_applicationTime_2129_, lean_object* v_asyncMode_2130_, uint8_t v_logWrites_2131_){
_start:
{
lean_object* v___f_2133_; lean_object* v___f_2134_; lean_object* v___f_2135_; lean_object* v___f_2136_; lean_object* v___f_2137_; lean_object* v___f_2138_; lean_object* v___f_2139_; lean_object* v___f_2140_; lean_object* v___x_2141_; uint8_t v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; 
v___f_2133_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
v___f_2134_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__0));
v___f_2135_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__2));
v___f_2136_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__3));
v___f_2137_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__4));
lean_inc(v_name_2125_);
v___f_2138_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__4___boxed), 5, 1);
lean_closure_set(v___f_2138_, 0, v_name_2125_);
v___f_2139_ = lean_obj_once(&l_Lean_registerTagAttribute___closed__5, &l_Lean_registerTagAttribute___closed__5_once, _init_l_Lean_registerTagAttribute___closed__5);
v___f_2140_ = lean_obj_once(&l_Lean_registerTagAttribute___closed__6, &l_Lean_registerTagAttribute___closed__6_once, _init_l_Lean_registerTagAttribute___closed__6);
v___x_2141_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__7));
v___x_2142_ = 0;
lean_inc(v_ref_2128_);
v___x_2143_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_2143_, 0, v_ref_2128_);
lean_ctor_set(v___x_2143_, 1, v___f_2140_);
lean_ctor_set(v___x_2143_, 2, v___f_2139_);
lean_ctor_set(v___x_2143_, 3, v___f_2137_);
lean_ctor_set(v___x_2143_, 4, v___f_2136_);
lean_ctor_set(v___x_2143_, 5, v___f_2135_);
lean_ctor_set(v___x_2143_, 6, v_asyncMode_2130_);
lean_ctor_set(v___x_2143_, 7, v___x_2141_);
lean_ctor_set_uint8(v___x_2143_, sizeof(void*)*8, v___x_2142_);
lean_ctor_set_uint8(v___x_2143_, sizeof(void*)*8 + 1, v_logWrites_2131_);
v___x_2144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2144_, 0, v___x_2143_);
lean_ctor_set(v___x_2144_, 1, v___f_2134_);
v___x_2145_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2144_);
if (lean_obj_tag(v___x_2145_) == 0)
{
lean_object* v_a_2146_; lean_object* v___f_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; 
v_a_2146_ = lean_ctor_get(v___x_2145_, 0);
lean_inc_n(v_a_2146_, 2);
lean_dec_ref_known(v___x_2145_, 1);
lean_inc(v_name_2125_);
v___f_2147_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__8___boxed), 9, 3);
lean_closure_set(v___f_2147_, 0, v_a_2146_);
lean_closure_set(v___f_2147_, 1, v_validate_2127_);
lean_closure_set(v___f_2147_, 2, v_name_2125_);
v___x_2148_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2148_, 0, v_ref_2128_);
lean_ctor_set(v___x_2148_, 1, v_name_2125_);
lean_ctor_set(v___x_2148_, 2, v_descr_2126_);
lean_ctor_set_uint8(v___x_2148_, sizeof(void*)*3, v_applicationTime_2129_);
v___x_2149_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2149_, 0, v___x_2148_);
lean_ctor_set(v___x_2149_, 1, v___f_2147_);
lean_ctor_set(v___x_2149_, 2, v___f_2138_);
lean_ctor_set(v___x_2149_, 3, v___f_2133_);
lean_inc_ref(v___x_2149_);
v___x_2150_ = l_Lean_registerBuiltinAttribute(v___x_2149_);
if (lean_obj_tag(v___x_2150_) == 0)
{
lean_object* v___x_2152_; uint8_t v_isShared_2153_; uint8_t v_isSharedCheck_2158_; 
v_isSharedCheck_2158_ = !lean_is_exclusive(v___x_2150_);
if (v_isSharedCheck_2158_ == 0)
{
lean_object* v_unused_2159_; 
v_unused_2159_ = lean_ctor_get(v___x_2150_, 0);
lean_dec(v_unused_2159_);
v___x_2152_ = v___x_2150_;
v_isShared_2153_ = v_isSharedCheck_2158_;
goto v_resetjp_2151_;
}
else
{
lean_dec(v___x_2150_);
v___x_2152_ = lean_box(0);
v_isShared_2153_ = v_isSharedCheck_2158_;
goto v_resetjp_2151_;
}
v_resetjp_2151_:
{
lean_object* v___x_2154_; lean_object* v___x_2156_; 
v___x_2154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2154_, 0, v___x_2149_);
lean_ctor_set(v___x_2154_, 1, v_a_2146_);
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 0, v___x_2154_);
v___x_2156_ = v___x_2152_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v___x_2154_);
v___x_2156_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
return v___x_2156_;
}
}
}
else
{
lean_object* v_a_2160_; lean_object* v___x_2162_; uint8_t v_isShared_2163_; uint8_t v_isSharedCheck_2167_; 
lean_dec_ref_known(v___x_2149_, 4);
lean_dec(v_a_2146_);
v_a_2160_ = lean_ctor_get(v___x_2150_, 0);
v_isSharedCheck_2167_ = !lean_is_exclusive(v___x_2150_);
if (v_isSharedCheck_2167_ == 0)
{
v___x_2162_ = v___x_2150_;
v_isShared_2163_ = v_isSharedCheck_2167_;
goto v_resetjp_2161_;
}
else
{
lean_inc(v_a_2160_);
lean_dec(v___x_2150_);
v___x_2162_ = lean_box(0);
v_isShared_2163_ = v_isSharedCheck_2167_;
goto v_resetjp_2161_;
}
v_resetjp_2161_:
{
lean_object* v___x_2165_; 
if (v_isShared_2163_ == 0)
{
v___x_2165_ = v___x_2162_;
goto v_reusejp_2164_;
}
else
{
lean_object* v_reuseFailAlloc_2166_; 
v_reuseFailAlloc_2166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2166_, 0, v_a_2160_);
v___x_2165_ = v_reuseFailAlloc_2166_;
goto v_reusejp_2164_;
}
v_reusejp_2164_:
{
return v___x_2165_;
}
}
}
}
else
{
lean_object* v_a_2168_; lean_object* v___x_2170_; uint8_t v_isShared_2171_; uint8_t v_isSharedCheck_2175_; 
lean_dec_ref(v___f_2138_);
lean_dec(v_ref_2128_);
lean_dec_ref(v_validate_2127_);
lean_dec_ref(v_descr_2126_);
lean_dec(v_name_2125_);
v_a_2168_ = lean_ctor_get(v___x_2145_, 0);
v_isSharedCheck_2175_ = !lean_is_exclusive(v___x_2145_);
if (v_isSharedCheck_2175_ == 0)
{
v___x_2170_ = v___x_2145_;
v_isShared_2171_ = v_isSharedCheck_2175_;
goto v_resetjp_2169_;
}
else
{
lean_inc(v_a_2168_);
lean_dec(v___x_2145_);
v___x_2170_ = lean_box(0);
v_isShared_2171_ = v_isSharedCheck_2175_;
goto v_resetjp_2169_;
}
v_resetjp_2169_:
{
lean_object* v___x_2173_; 
if (v_isShared_2171_ == 0)
{
v___x_2173_ = v___x_2170_;
goto v_reusejp_2172_;
}
else
{
lean_object* v_reuseFailAlloc_2174_; 
v_reuseFailAlloc_2174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2174_, 0, v_a_2168_);
v___x_2173_ = v_reuseFailAlloc_2174_;
goto v_reusejp_2172_;
}
v_reusejp_2172_:
{
return v___x_2173_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___boxed(lean_object* v_name_2176_, lean_object* v_descr_2177_, lean_object* v_validate_2178_, lean_object* v_ref_2179_, lean_object* v_applicationTime_2180_, lean_object* v_asyncMode_2181_, lean_object* v_logWrites_2182_, lean_object* v_a_2183_){
_start:
{
uint8_t v_applicationTime_boxed_2184_; uint8_t v_logWrites_boxed_2185_; lean_object* v_res_2186_; 
v_applicationTime_boxed_2184_ = lean_unbox(v_applicationTime_2180_);
v_logWrites_boxed_2185_ = lean_unbox(v_logWrites_2182_);
v_res_2186_ = l_Lean_registerTagAttribute(v_name_2176_, v_descr_2177_, v_validate_2178_, v_ref_2179_, v_applicationTime_boxed_2184_, v_asyncMode_2181_, v_logWrites_boxed_2185_);
return v_res_2186_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1(lean_object* v_init_2187_, lean_object* v_t_2188_){
_start:
{
lean_object* v___x_2189_; 
v___x_2189_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v_init_2187_, v_t_2188_);
return v___x_2189_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3(lean_object* v_n_2190_, lean_object* v_as_2191_, lean_object* v_lo_2192_, lean_object* v_hi_2193_, lean_object* v_w_2194_, lean_object* v_hlo_2195_, lean_object* v_hhi_2196_){
_start:
{
lean_object* v___x_2197_; 
v___x_2197_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_n_2190_, v_as_2191_, v_lo_2192_, v_hi_2193_);
return v___x_2197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___boxed(lean_object* v_n_2198_, lean_object* v_as_2199_, lean_object* v_lo_2200_, lean_object* v_hi_2201_, lean_object* v_w_2202_, lean_object* v_hlo_2203_, lean_object* v_hhi_2204_){
_start:
{
lean_object* v_res_2205_; 
v_res_2205_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3(v_n_2198_, v_as_2199_, v_lo_2200_, v_hi_2201_, v_w_2202_, v_hlo_2203_, v_hhi_2204_);
lean_dec(v_hi_2201_);
lean_dec(v_n_2198_);
return v_res_2205_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(lean_object* v_00_u03b1_2206_, lean_object* v_attrName_2207_, lean_object* v_declName_2208_, lean_object* v_asyncPrefix_x3f_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_){
_start:
{
lean_object* v___x_2213_; 
v___x_2213_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_attrName_2207_, v_declName_2208_, v_asyncPrefix_x3f_2209_, v___y_2210_, v___y_2211_);
return v___x_2213_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___boxed(lean_object* v_00_u03b1_2214_, lean_object* v_attrName_2215_, lean_object* v_declName_2216_, lean_object* v_asyncPrefix_x3f_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_){
_start:
{
lean_object* v_res_2221_; 
v_res_2221_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(v_00_u03b1_2214_, v_attrName_2215_, v_declName_2216_, v_asyncPrefix_x3f_2217_, v___y_2218_, v___y_2219_);
lean_dec(v___y_2219_);
lean_dec_ref(v___y_2218_);
return v_res_2221_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(lean_object* v_00_u03b1_2222_, lean_object* v_attrName_2223_, lean_object* v_declName_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_){
_start:
{
lean_object* v___x_2228_; 
v___x_2228_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_attrName_2223_, v_declName_2224_, v___y_2225_, v___y_2226_);
return v___x_2228_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___boxed(lean_object* v_00_u03b1_2229_, lean_object* v_attrName_2230_, lean_object* v_declName_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_){
_start:
{
lean_object* v_res_2235_; 
v_res_2235_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(v_00_u03b1_2229_, v_attrName_2230_, v_declName_2231_, v___y_2232_, v___y_2233_);
lean_dec(v___y_2233_);
lean_dec_ref(v___y_2232_);
return v_res_2235_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(lean_object* v_00_u03b1_2236_, lean_object* v_name_2237_, uint8_t v_kind_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_){
_start:
{
lean_object* v___x_2242_; 
v___x_2242_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2237_, v_kind_2238_, v___y_2239_, v___y_2240_);
return v___x_2242_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___boxed(lean_object* v_00_u03b1_2243_, lean_object* v_name_2244_, lean_object* v_kind_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_){
_start:
{
uint8_t v_kind_boxed_2249_; lean_object* v_res_2250_; 
v_kind_boxed_2249_ = lean_unbox(v_kind_2245_);
v_res_2250_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(v_00_u03b1_2243_, v_name_2244_, v_kind_boxed_2249_, v___y_2246_, v___y_2247_);
lean_dec(v___y_2247_);
lean_dec_ref(v___y_2246_);
return v_res_2250_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4(lean_object* v_n_2251_, lean_object* v_lo_2252_, lean_object* v_hi_2253_, lean_object* v_hhi_2254_, lean_object* v_pivot_2255_, lean_object* v_as_2256_, lean_object* v_i_2257_, lean_object* v_k_2258_, lean_object* v_ilo_2259_, lean_object* v_ik_2260_, lean_object* v_w_2261_){
_start:
{
lean_object* v___x_2262_; 
v___x_2262_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(v_hi_2253_, v_pivot_2255_, v_as_2256_, v_i_2257_, v_k_2258_);
return v___x_2262_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___boxed(lean_object* v_n_2263_, lean_object* v_lo_2264_, lean_object* v_hi_2265_, lean_object* v_hhi_2266_, lean_object* v_pivot_2267_, lean_object* v_as_2268_, lean_object* v_i_2269_, lean_object* v_k_2270_, lean_object* v_ilo_2271_, lean_object* v_ik_2272_, lean_object* v_w_2273_){
_start:
{
lean_object* v_res_2274_; 
v_res_2274_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4(v_n_2263_, v_lo_2264_, v_hi_2265_, v_hhi_2266_, v_pivot_2267_, v_as_2268_, v_i_2269_, v_k_2270_, v_ilo_2271_, v_ik_2272_, v_w_2273_);
lean_dec(v_pivot_2267_);
lean_dec(v_hi_2265_);
lean_dec(v_lo_2264_);
lean_dec(v_n_2263_);
return v_res_2274_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__0(lean_object* v_addEntryFn_2275_, lean_object* v_decl_2276_, lean_object* v_s_2277_){
_start:
{
lean_object* v_importedEntries_2278_; lean_object* v_state_2279_; lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2287_; 
v_importedEntries_2278_ = lean_ctor_get(v_s_2277_, 0);
v_state_2279_ = lean_ctor_get(v_s_2277_, 1);
v_isSharedCheck_2287_ = !lean_is_exclusive(v_s_2277_);
if (v_isSharedCheck_2287_ == 0)
{
v___x_2281_ = v_s_2277_;
v_isShared_2282_ = v_isSharedCheck_2287_;
goto v_resetjp_2280_;
}
else
{
lean_inc(v_state_2279_);
lean_inc(v_importedEntries_2278_);
lean_dec(v_s_2277_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2287_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
lean_object* v_state_2283_; lean_object* v___x_2285_; 
v_state_2283_ = lean_apply_2(v_addEntryFn_2275_, v_state_2279_, v_decl_2276_);
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 1, v_state_2283_);
v___x_2285_ = v___x_2281_;
goto v_reusejp_2284_;
}
else
{
lean_object* v_reuseFailAlloc_2286_; 
v_reuseFailAlloc_2286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2286_, 0, v_importedEntries_2278_);
lean_ctor_set(v_reuseFailAlloc_2286_, 1, v_state_2283_);
v___x_2285_ = v_reuseFailAlloc_2286_;
goto v_reusejp_2284_;
}
v_reusejp_2284_:
{
return v___x_2285_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__1(lean_object* v_attr_2288_, lean_object* v_decl_2289_, lean_object* v_env_2290_){
_start:
{
lean_object* v_ext_2291_; lean_object* v_toEnvExtension_2292_; lean_object* v_addEntryFn_2293_; lean_object* v_asyncMode_2294_; uint8_t v_logWrites_2295_; lean_object* v___f_2296_; uint8_t v___x_2297_; 
v_ext_2291_ = lean_ctor_get(v_attr_2288_, 1);
lean_inc_ref(v_ext_2291_);
lean_dec_ref(v_attr_2288_);
v_toEnvExtension_2292_ = lean_ctor_get(v_ext_2291_, 0);
lean_inc_ref(v_toEnvExtension_2292_);
v_addEntryFn_2293_ = lean_ctor_get(v_ext_2291_, 3);
lean_inc(v_addEntryFn_2293_);
lean_dec_ref(v_ext_2291_);
v_asyncMode_2294_ = lean_ctor_get(v_toEnvExtension_2292_, 2);
lean_inc(v_asyncMode_2294_);
v_logWrites_2295_ = lean_ctor_get_uint8(v_toEnvExtension_2292_, sizeof(void*)*6);
lean_inc(v_decl_2289_);
v___f_2296_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2296_, 0, v_addEntryFn_2293_);
lean_closure_set(v___f_2296_, 1, v_decl_2289_);
v___x_2297_ = 1;
if (v_logWrites_2295_ == 0)
{
lean_object* v___x_2298_; 
v___x_2298_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2292_, v_env_2290_, v___f_2296_, v_asyncMode_2294_, v_decl_2289_, v___x_2297_);
lean_dec(v_asyncMode_2294_);
return v___x_2298_;
}
else
{
lean_object* v___x_2299_; lean_object* v___x_2300_; 
lean_inc_ref(v_toEnvExtension_2292_);
v___x_2299_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2292_, v_env_2290_);
lean_dec_ref(v_env_2290_);
v___x_2300_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2292_, v___x_2299_, v___f_2296_, v_asyncMode_2294_, v_decl_2289_, v___x_2297_);
lean_dec(v_asyncMode_2294_);
return v___x_2300_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__2(lean_object* v_modifyEnv_2301_, lean_object* v___f_2302_, lean_object* v_____r_2303_){
_start:
{
lean_object* v___x_2304_; 
v___x_2304_ = lean_apply_1(v_modifyEnv_2301_, v___f_2302_);
return v___x_2304_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__3(lean_object* v_attr_2305_, lean_object* v_env_2306_, lean_object* v_decl_2307_, lean_object* v_inst_2308_, lean_object* v_inst_2309_, lean_object* v_toBind_2310_, lean_object* v___f_2311_, lean_object* v_modifyEnv_2312_, lean_object* v___f_2313_, lean_object* v_____r_2314_){
_start:
{
lean_object* v_ext_2315_; lean_object* v_toEnvExtension_2316_; lean_object* v_attr_2317_; lean_object* v_asyncMode_2318_; uint8_t v___x_2319_; 
v_ext_2315_ = lean_ctor_get(v_attr_2305_, 1);
v_toEnvExtension_2316_ = lean_ctor_get(v_ext_2315_, 0);
lean_inc_ref(v_toEnvExtension_2316_);
v_attr_2317_ = lean_ctor_get(v_attr_2305_, 0);
lean_inc_ref(v_attr_2317_);
lean_dec_ref(v_attr_2305_);
v_asyncMode_2318_ = lean_ctor_get(v_toEnvExtension_2316_, 2);
lean_inc(v_asyncMode_2318_);
lean_dec_ref(v_toEnvExtension_2316_);
lean_inc(v_decl_2307_);
lean_inc_ref(v_env_2306_);
v___x_2319_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_2306_, v_decl_2307_, v_asyncMode_2318_);
lean_dec(v_asyncMode_2318_);
if (v___x_2319_ == 0)
{
lean_object* v_toAttributeImplCore_2320_; lean_object* v_name_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; 
lean_dec_ref(v___f_2313_);
lean_dec(v_modifyEnv_2312_);
v_toAttributeImplCore_2320_ = lean_ctor_get(v_attr_2317_, 0);
lean_inc_ref(v_toAttributeImplCore_2320_);
lean_dec_ref(v_attr_2317_);
v_name_2321_ = lean_ctor_get(v_toAttributeImplCore_2320_, 1);
lean_inc(v_name_2321_);
lean_dec_ref(v_toAttributeImplCore_2320_);
v___x_2322_ = l_Lean_Environment_asyncPrefix_x3f(v_env_2306_);
v___x_2323_ = l_Lean_throwAttrNotInAsyncCtx___redArg(v_inst_2308_, v_inst_2309_, v_name_2321_, v_decl_2307_, v___x_2322_);
v___x_2324_ = lean_apply_4(v_toBind_2310_, lean_box(0), lean_box(0), v___x_2323_, v___f_2311_);
return v___x_2324_;
}
else
{
lean_object* v___x_2325_; 
lean_dec_ref(v_attr_2317_);
lean_dec(v___f_2311_);
lean_dec(v_toBind_2310_);
lean_dec_ref(v_inst_2309_);
lean_dec_ref(v_inst_2308_);
lean_dec(v_decl_2307_);
lean_dec_ref(v_env_2306_);
v___x_2325_ = lean_apply_1(v_modifyEnv_2312_, v___f_2313_);
return v___x_2325_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__4(lean_object* v___f_2326_, lean_object* v_____r_2327_){
_start:
{
lean_object* v___x_2328_; 
v___x_2328_ = lean_apply_1(v___f_2326_, v_____r_2327_);
return v___x_2328_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__5(lean_object* v_attr_2329_, lean_object* v_decl_2330_, lean_object* v_inst_2331_, lean_object* v_inst_2332_, lean_object* v_toBind_2333_, lean_object* v___f_2334_, lean_object* v_modifyEnv_2335_, lean_object* v___f_2336_, lean_object* v_env_2337_){
_start:
{
lean_object* v___f_2338_; lean_object* v___x_2339_; 
lean_inc_ref(v___f_2336_);
lean_inc(v_modifyEnv_2335_);
lean_inc(v___f_2334_);
lean_inc(v_toBind_2333_);
lean_inc_ref(v_inst_2332_);
lean_inc_ref(v_inst_2331_);
lean_inc(v_decl_2330_);
lean_inc_ref(v_env_2337_);
lean_inc_ref(v_attr_2329_);
v___f_2338_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__3), 10, 9);
lean_closure_set(v___f_2338_, 0, v_attr_2329_);
lean_closure_set(v___f_2338_, 1, v_env_2337_);
lean_closure_set(v___f_2338_, 2, v_decl_2330_);
lean_closure_set(v___f_2338_, 3, v_inst_2331_);
lean_closure_set(v___f_2338_, 4, v_inst_2332_);
lean_closure_set(v___f_2338_, 5, v_toBind_2333_);
lean_closure_set(v___f_2338_, 6, v___f_2334_);
lean_closure_set(v___f_2338_, 7, v_modifyEnv_2335_);
lean_closure_set(v___f_2338_, 8, v___f_2336_);
v___x_2339_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2337_, v_decl_2330_);
if (lean_obj_tag(v___x_2339_) == 0)
{
lean_object* v___x_2340_; lean_object* v___x_2341_; 
lean_dec_ref(v___f_2338_);
v___x_2340_ = lean_box(0);
v___x_2341_ = l_Lean_TagAttribute_setTag___redArg___lam__3(v_attr_2329_, v_env_2337_, v_decl_2330_, v_inst_2331_, v_inst_2332_, v_toBind_2333_, v___f_2334_, v_modifyEnv_2335_, v___f_2336_, v___x_2340_);
return v___x_2341_;
}
else
{
lean_object* v_attr_2342_; lean_object* v_toAttributeImplCore_2343_; lean_object* v_name_2344_; lean_object* v___f_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; 
lean_dec_ref_known(v___x_2339_, 1);
lean_dec_ref(v_env_2337_);
lean_dec_ref(v___f_2336_);
lean_dec(v_modifyEnv_2335_);
lean_dec(v___f_2334_);
v_attr_2342_ = lean_ctor_get(v_attr_2329_, 0);
lean_inc_ref(v_attr_2342_);
lean_dec_ref(v_attr_2329_);
v_toAttributeImplCore_2343_ = lean_ctor_get(v_attr_2342_, 0);
lean_inc_ref(v_toAttributeImplCore_2343_);
lean_dec_ref(v_attr_2342_);
v_name_2344_ = lean_ctor_get(v_toAttributeImplCore_2343_, 1);
lean_inc(v_name_2344_);
lean_dec_ref(v_toAttributeImplCore_2343_);
v___f_2345_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__4), 2, 1);
lean_closure_set(v___f_2345_, 0, v___f_2338_);
v___x_2346_ = l_Lean_throwAttrDeclInImportedModule___redArg(v_inst_2331_, v_inst_2332_, v_name_2344_, v_decl_2330_);
v___x_2347_ = lean_apply_4(v_toBind_2333_, lean_box(0), lean_box(0), v___x_2346_, v___f_2345_);
return v___x_2347_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg(lean_object* v_inst_2348_, lean_object* v_inst_2349_, lean_object* v_inst_2350_, lean_object* v_attr_2351_, lean_object* v_decl_2352_){
_start:
{
lean_object* v_toBind_2353_; lean_object* v_getEnv_2354_; lean_object* v_modifyEnv_2355_; lean_object* v___f_2356_; lean_object* v___f_2357_; lean_object* v___f_2358_; lean_object* v___x_2359_; 
v_toBind_2353_ = lean_ctor_get(v_inst_2348_, 1);
lean_inc_n(v_toBind_2353_, 2);
v_getEnv_2354_ = lean_ctor_get(v_inst_2350_, 0);
lean_inc(v_getEnv_2354_);
v_modifyEnv_2355_ = lean_ctor_get(v_inst_2350_, 1);
lean_inc_n(v_modifyEnv_2355_, 2);
lean_dec_ref(v_inst_2350_);
lean_inc(v_decl_2352_);
lean_inc_ref(v_attr_2351_);
v___f_2356_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2356_, 0, v_attr_2351_);
lean_closure_set(v___f_2356_, 1, v_decl_2352_);
lean_inc_ref(v___f_2356_);
v___f_2357_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2357_, 0, v_modifyEnv_2355_);
lean_closure_set(v___f_2357_, 1, v___f_2356_);
v___f_2358_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__5), 9, 8);
lean_closure_set(v___f_2358_, 0, v_attr_2351_);
lean_closure_set(v___f_2358_, 1, v_decl_2352_);
lean_closure_set(v___f_2358_, 2, v_inst_2348_);
lean_closure_set(v___f_2358_, 3, v_inst_2349_);
lean_closure_set(v___f_2358_, 4, v_toBind_2353_);
lean_closure_set(v___f_2358_, 5, v___f_2357_);
lean_closure_set(v___f_2358_, 6, v_modifyEnv_2355_);
lean_closure_set(v___f_2358_, 7, v___f_2356_);
v___x_2359_ = lean_apply_4(v_toBind_2353_, lean_box(0), lean_box(0), v_getEnv_2354_, v___f_2358_);
return v___x_2359_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag(lean_object* v_m_2360_, lean_object* v_inst_2361_, lean_object* v_inst_2362_, lean_object* v_inst_2363_, lean_object* v_attr_2364_, lean_object* v_decl_2365_){
_start:
{
lean_object* v___x_2366_; 
v___x_2366_ = l_Lean_TagAttribute_setTag___redArg(v_inst_2361_, v_inst_2362_, v_inst_2363_, v_attr_2364_, v_decl_2365_);
return v___x_2366_;
}
}
static lean_object* _init_l_Lean_TagAttribute_hasTag___closed__0(void){
_start:
{
lean_object* v___x_2367_; lean_object* v___x_2368_; 
v___x_2367_ = lean_box(1);
v___x_2368_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2367_);
return v___x_2368_;
}
}
LEAN_EXPORT uint8_t l_Lean_TagAttribute_hasTag(lean_object* v_attr_2369_, lean_object* v_env_2370_, lean_object* v_decl_2371_){
_start:
{
lean_object* v___x_2372_; lean_object* v___x_2373_; 
v___x_2372_ = lean_box(1);
v___x_2373_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2370_, v_decl_2371_);
if (lean_obj_tag(v___x_2373_) == 0)
{
lean_object* v_ext_2374_; lean_object* v_toEnvExtension_2375_; lean_object* v_asyncMode_2376_; uint8_t v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v_state_2380_; uint8_t v___x_2381_; 
v_ext_2374_ = lean_ctor_get(v_attr_2369_, 1);
v_toEnvExtension_2375_ = lean_ctor_get(v_ext_2374_, 0);
v_asyncMode_2376_ = lean_ctor_get(v_toEnvExtension_2375_, 2);
v___x_2377_ = 0;
v___x_2378_ = lean_obj_once(&l_Lean_TagAttribute_hasTag___closed__0, &l_Lean_TagAttribute_hasTag___closed__0_once, _init_l_Lean_TagAttribute_hasTag___closed__0);
lean_inc(v_decl_2371_);
v___x_2379_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2378_, v_toEnvExtension_2375_, v_env_2370_, v_asyncMode_2376_, v_decl_2371_, v___x_2377_);
v_state_2380_ = lean_ctor_get(v___x_2379_, 1);
lean_inc(v_state_2380_);
lean_dec(v___x_2379_);
v___x_2381_ = l_Lean_NameSet_contains(v_state_2380_, v_decl_2371_);
lean_dec(v_decl_2371_);
lean_dec(v_state_2380_);
return v___x_2381_;
}
else
{
lean_object* v_val_2382_; lean_object* v_ext_2383_; uint8_t v___x_2384_; lean_object* v___x_2385_; uint8_t v___x_2386_; 
v_val_2382_ = lean_ctor_get(v___x_2373_, 0);
lean_inc(v_val_2382_);
lean_dec_ref_known(v___x_2373_, 1);
v_ext_2383_ = lean_ctor_get(v_attr_2369_, 1);
v___x_2384_ = 0;
v___x_2385_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2372_, v_ext_2383_, v_env_2370_, v_val_2382_, v___x_2384_);
lean_dec(v_val_2382_);
v___x_2386_ = l_Lean_containsSortedName(v___x_2385_, v_decl_2371_);
lean_dec(v_decl_2371_);
lean_dec_ref(v___x_2385_);
return v___x_2386_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_hasTag___boxed(lean_object* v_attr_2387_, lean_object* v_env_2388_, lean_object* v_decl_2389_){
_start:
{
uint8_t v_res_2390_; lean_object* v_r_2391_; 
v_res_2390_ = l_Lean_TagAttribute_hasTag(v_attr_2387_, v_env_2388_, v_decl_2389_);
lean_dec_ref(v_env_2388_);
lean_dec_ref(v_attr_2387_);
v_r_2391_ = lean_box(v_res_2390_);
return v_r_2391_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(lean_object* v_x_2392_, lean_object* v___y_2393_){
_start:
{
lean_object* v___x_2395_; lean_object* v___x_2396_; 
v___x_2395_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_2396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2396_, 0, v___x_2395_);
return v___x_2396_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0___boxed(lean_object* v_x_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_){
_start:
{
lean_object* v_res_2400_; 
v_res_2400_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(v_x_2397_, v___y_2398_);
lean_dec_ref(v___y_2398_);
lean_dec_ref(v_x_2397_);
return v_res_2400_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(lean_object* v_s_2401_, lean_object* v_x_2402_){
_start:
{
lean_inc_ref(v_s_2401_);
return v_s_2401_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1___boxed(lean_object* v_s_2403_, lean_object* v_x_2404_){
_start:
{
lean_object* v_res_2405_; 
v_res_2405_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(v_s_2403_, v_x_2404_);
lean_dec_ref(v_x_2404_);
lean_dec_ref(v_s_2403_);
return v_res_2405_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(lean_object* v_x_2410_, lean_object* v_x_2411_){
_start:
{
lean_object* v___x_2412_; 
v___x_2412_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1));
return v___x_2412_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___boxed(lean_object* v_x_2413_, lean_object* v_x_2414_){
_start:
{
lean_object* v_res_2415_; 
v_res_2415_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(v_x_2413_, v_x_2414_);
lean_dec_ref(v_x_2414_);
lean_dec_ref(v_x_2413_);
return v_res_2415_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(lean_object* v_x_2416_){
_start:
{
lean_object* v___x_2417_; 
v___x_2417_ = lean_box(0);
return v___x_2417_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3___boxed(lean_object* v_x_2418_){
_start:
{
lean_object* v_res_2419_; 
v_res_2419_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(v_x_2418_);
lean_dec_ref(v_x_2418_);
return v_res_2419_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4(void){
_start:
{
lean_object* v___f_2424_; lean_object* v___f_2425_; lean_object* v___f_2426_; lean_object* v___f_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; 
v___f_2424_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__3));
v___f_2425_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__2));
v___f_2426_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__1));
v___f_2427_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__0));
v___x_2428_ = lean_box(0);
v___x_2429_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_2430_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2429_);
lean_ctor_set(v___x_2430_, 1, v___x_2428_);
lean_ctor_set(v___x_2430_, 2, v___f_2427_);
lean_ctor_set(v___x_2430_, 3, v___f_2426_);
lean_ctor_set(v___x_2430_, 4, v___f_2425_);
lean_ctor_set(v___x_2430_, 5, v___f_2424_);
return v___x_2430_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5(void){
_start:
{
uint8_t v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; 
v___x_2431_ = 0;
v___x_2432_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4, &l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4_once, _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4);
v___x_2433_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default));
v___x_2434_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2434_, 0, v___x_2433_);
lean_ctor_set(v___x_2434_, 1, v___x_2432_);
lean_ctor_set_uint8(v___x_2434_, sizeof(void*)*2, v___x_2431_);
return v___x_2434_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg(){
_start:
{
lean_object* v___x_2436_; 
v___x_2436_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5, &l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5_once, _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5);
return v___x_2436_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___boxed(lean_object* v___dummy_2437_){
_start:
{
lean_object* v_res_2438_; 
v_res_2438_ = l_Lean_instInhabitedParametricAttribute_default___redArg();
return v_res_2438_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___closed__0(void){
_start:
{
lean_object* v___x_2439_; 
v___x_2439_ = l_Lean_instInhabitedParametricAttribute_default___redArg();
return v___x_2439_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default(lean_object* v_00_u03b1_2440_){
_start:
{
lean_object* v___x_2441_; 
v___x_2441_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2441_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg(){
_start:
{
lean_object* v___x_2443_; 
v___x_2443_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2443_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg___boxed(lean_object* v___dummy_2444_){
_start:
{
lean_object* v_res_2445_; 
v_res_2445_ = l_Lean_instInhabitedParametricAttribute___redArg();
return v_res_2445_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute(lean_object* v_a_2446_){
_start:
{
lean_object* v___x_2447_; 
v___x_2447_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2447_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__0(lean_object* v_x_2448_, lean_object* v_p_2449_){
_start:
{
lean_object* v_fst_2450_; lean_object* v_snd_2451_; lean_object* v___x_2453_; uint8_t v_isShared_2454_; uint8_t v_isSharedCheck_2468_; 
v_fst_2450_ = lean_ctor_get(v_x_2448_, 0);
v_snd_2451_ = lean_ctor_get(v_x_2448_, 1);
v_isSharedCheck_2468_ = !lean_is_exclusive(v_x_2448_);
if (v_isSharedCheck_2468_ == 0)
{
v___x_2453_ = v_x_2448_;
v_isShared_2454_ = v_isSharedCheck_2468_;
goto v_resetjp_2452_;
}
else
{
lean_inc(v_snd_2451_);
lean_inc(v_fst_2450_);
lean_dec(v_x_2448_);
v___x_2453_ = lean_box(0);
v_isShared_2454_ = v_isSharedCheck_2468_;
goto v_resetjp_2452_;
}
v_resetjp_2452_:
{
lean_object* v_fst_2455_; lean_object* v_snd_2456_; lean_object* v___x_2458_; uint8_t v_isShared_2459_; uint8_t v_isSharedCheck_2467_; 
v_fst_2455_ = lean_ctor_get(v_p_2449_, 0);
v_snd_2456_ = lean_ctor_get(v_p_2449_, 1);
v_isSharedCheck_2467_ = !lean_is_exclusive(v_p_2449_);
if (v_isSharedCheck_2467_ == 0)
{
v___x_2458_ = v_p_2449_;
v_isShared_2459_ = v_isSharedCheck_2467_;
goto v_resetjp_2457_;
}
else
{
lean_inc(v_snd_2456_);
lean_inc(v_fst_2455_);
lean_dec(v_p_2449_);
v___x_2458_ = lean_box(0);
v_isShared_2459_ = v_isSharedCheck_2467_;
goto v_resetjp_2457_;
}
v_resetjp_2457_:
{
lean_object* v___x_2461_; 
lean_inc(v_fst_2455_);
if (v_isShared_2454_ == 0)
{
lean_ctor_set_tag(v___x_2453_, 1);
lean_ctor_set(v___x_2453_, 1, v_fst_2450_);
lean_ctor_set(v___x_2453_, 0, v_fst_2455_);
v___x_2461_ = v___x_2453_;
goto v_reusejp_2460_;
}
else
{
lean_object* v_reuseFailAlloc_2466_; 
v_reuseFailAlloc_2466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2466_, 0, v_fst_2455_);
lean_ctor_set(v_reuseFailAlloc_2466_, 1, v_fst_2450_);
v___x_2461_ = v_reuseFailAlloc_2466_;
goto v_reusejp_2460_;
}
v_reusejp_2460_:
{
lean_object* v___x_2462_; lean_object* v___x_2464_; 
v___x_2462_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_2455_, v_snd_2456_, v_snd_2451_);
if (v_isShared_2459_ == 0)
{
lean_ctor_set(v___x_2458_, 1, v___x_2462_);
lean_ctor_set(v___x_2458_, 0, v___x_2461_);
v___x_2464_ = v___x_2458_;
goto v_reusejp_2463_;
}
else
{
lean_object* v_reuseFailAlloc_2465_; 
v_reuseFailAlloc_2465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2465_, 0, v___x_2461_);
lean_ctor_set(v_reuseFailAlloc_2465_, 1, v___x_2462_);
v___x_2464_ = v_reuseFailAlloc_2465_;
goto v_reusejp_2463_;
}
v_reusejp_2463_:
{
return v___x_2464_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(lean_object* v_init_2469_, lean_object* v_x_2470_){
_start:
{
if (lean_obj_tag(v_x_2470_) == 0)
{
lean_object* v_k_2471_; lean_object* v_v_2472_; lean_object* v_l_2473_; lean_object* v_r_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; 
v_k_2471_ = lean_ctor_get(v_x_2470_, 1);
v_v_2472_ = lean_ctor_get(v_x_2470_, 2);
v_l_2473_ = lean_ctor_get(v_x_2470_, 3);
v_r_2474_ = lean_ctor_get(v_x_2470_, 4);
v___x_2475_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2469_, v_l_2473_);
lean_inc(v_v_2472_);
lean_inc(v_k_2471_);
v___x_2476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2476_, 0, v_k_2471_);
lean_ctor_set(v___x_2476_, 1, v_v_2472_);
v___x_2477_ = lean_array_push(v___x_2475_, v___x_2476_);
v_init_2469_ = v___x_2477_;
v_x_2470_ = v_r_2474_;
goto _start;
}
else
{
return v_init_2469_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg___boxed(lean_object* v_init_2479_, lean_object* v_x_2480_){
_start:
{
lean_object* v_res_2481_; 
v_res_2481_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2479_, v_x_2480_);
lean_dec(v_x_2480_);
return v_res_2481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(lean_object* v_snd_2482_, lean_object* v_as_2483_, size_t v_i_2484_, size_t v_stop_2485_, lean_object* v_b_2486_){
_start:
{
lean_object* v___y_2488_; uint8_t v___x_2492_; 
v___x_2492_ = lean_usize_dec_eq(v_i_2484_, v_stop_2485_);
if (v___x_2492_ == 0)
{
lean_object* v___x_2493_; lean_object* v___x_2494_; 
v___x_2493_ = lean_array_uget_borrowed(v_as_2483_, v_i_2484_);
v___x_2494_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_2482_, v___x_2493_);
if (lean_obj_tag(v___x_2494_) == 0)
{
v___y_2488_ = v_b_2486_;
goto v___jp_2487_;
}
else
{
lean_object* v_val_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; 
v_val_2495_ = lean_ctor_get(v___x_2494_, 0);
lean_inc(v_val_2495_);
lean_dec_ref_known(v___x_2494_, 1);
lean_inc(v___x_2493_);
v___x_2496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2496_, 0, v___x_2493_);
lean_ctor_set(v___x_2496_, 1, v_val_2495_);
v___x_2497_ = lean_array_push(v_b_2486_, v___x_2496_);
v___y_2488_ = v___x_2497_;
goto v___jp_2487_;
}
}
else
{
return v_b_2486_;
}
v___jp_2487_:
{
size_t v___x_2489_; size_t v___x_2490_; 
v___x_2489_ = ((size_t)1ULL);
v___x_2490_ = lean_usize_add(v_i_2484_, v___x_2489_);
v_i_2484_ = v___x_2490_;
v_b_2486_ = v___y_2488_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg___boxed(lean_object* v_snd_2498_, lean_object* v_as_2499_, lean_object* v_i_2500_, lean_object* v_stop_2501_, lean_object* v_b_2502_){
_start:
{
size_t v_i_boxed_2503_; size_t v_stop_boxed_2504_; lean_object* v_res_2505_; 
v_i_boxed_2503_ = lean_unbox_usize(v_i_2500_);
lean_dec(v_i_2500_);
v_stop_boxed_2504_ = lean_unbox_usize(v_stop_2501_);
lean_dec(v_stop_2501_);
v_res_2505_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2498_, v_as_2499_, v_i_boxed_2503_, v_stop_boxed_2504_, v_b_2502_);
lean_dec_ref(v_as_2499_);
lean_dec(v_snd_2498_);
return v_res_2505_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(lean_object* v_snd_2506_, lean_object* v_as_2507_, lean_object* v_start_2508_, lean_object* v_stop_2509_){
_start:
{
lean_object* v___x_2510_; uint8_t v___x_2511_; 
v___x_2510_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_2511_ = lean_nat_dec_lt(v_start_2508_, v_stop_2509_);
if (v___x_2511_ == 0)
{
return v___x_2510_;
}
else
{
lean_object* v___x_2512_; uint8_t v___x_2513_; 
v___x_2512_ = lean_array_get_size(v_as_2507_);
v___x_2513_ = lean_nat_dec_le(v_stop_2509_, v___x_2512_);
if (v___x_2513_ == 0)
{
uint8_t v___x_2514_; 
v___x_2514_ = lean_nat_dec_lt(v_start_2508_, v___x_2512_);
if (v___x_2514_ == 0)
{
return v___x_2510_;
}
else
{
size_t v___x_2515_; size_t v___x_2516_; lean_object* v___x_2517_; 
v___x_2515_ = lean_usize_of_nat(v_start_2508_);
v___x_2516_ = lean_usize_of_nat(v___x_2512_);
v___x_2517_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2506_, v_as_2507_, v___x_2515_, v___x_2516_, v___x_2510_);
return v___x_2517_;
}
}
else
{
size_t v___x_2518_; size_t v___x_2519_; lean_object* v___x_2520_; 
v___x_2518_ = lean_usize_of_nat(v_start_2508_);
v___x_2519_ = lean_usize_of_nat(v_stop_2509_);
v___x_2520_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2506_, v_as_2507_, v___x_2518_, v___x_2519_, v___x_2510_);
return v___x_2520_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg___boxed(lean_object* v_snd_2521_, lean_object* v_as_2522_, lean_object* v_start_2523_, lean_object* v_stop_2524_){
_start:
{
lean_object* v_res_2525_; 
v_res_2525_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2521_, v_as_2522_, v_start_2523_, v_stop_2524_);
lean_dec(v_stop_2524_);
lean_dec(v_start_2523_);
lean_dec_ref(v_as_2522_);
lean_dec(v_snd_2521_);
return v_res_2525_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(lean_object* v_hi_2526_, lean_object* v_pivot_2527_, lean_object* v_as_2528_, lean_object* v_i_2529_, lean_object* v_k_2530_){
_start:
{
uint8_t v___x_2531_; 
v___x_2531_ = lean_nat_dec_lt(v_k_2530_, v_hi_2526_);
if (v___x_2531_ == 0)
{
lean_object* v___x_2532_; lean_object* v___x_2533_; 
lean_dec(v_k_2530_);
v___x_2532_ = lean_array_fswap(v_as_2528_, v_i_2529_, v_hi_2526_);
v___x_2533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2533_, 0, v_i_2529_);
lean_ctor_set(v___x_2533_, 1, v___x_2532_);
return v___x_2533_;
}
else
{
lean_object* v___x_2534_; lean_object* v_fst_2535_; lean_object* v_fst_2536_; uint8_t v___x_2537_; 
v___x_2534_ = lean_array_fget_borrowed(v_as_2528_, v_k_2530_);
v_fst_2535_ = lean_ctor_get(v___x_2534_, 0);
v_fst_2536_ = lean_ctor_get(v_pivot_2527_, 0);
v___x_2537_ = l_Lean_Name_quickLt(v_fst_2535_, v_fst_2536_);
if (v___x_2537_ == 0)
{
lean_object* v___x_2538_; lean_object* v___x_2539_; 
v___x_2538_ = lean_unsigned_to_nat(1u);
v___x_2539_ = lean_nat_add(v_k_2530_, v___x_2538_);
lean_dec(v_k_2530_);
v_k_2530_ = v___x_2539_;
goto _start;
}
else
{
lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___x_2541_ = lean_array_fswap(v_as_2528_, v_i_2529_, v_k_2530_);
v___x_2542_ = lean_unsigned_to_nat(1u);
v___x_2543_ = lean_nat_add(v_i_2529_, v___x_2542_);
lean_dec(v_i_2529_);
v___x_2544_ = lean_nat_add(v_k_2530_, v___x_2542_);
lean_dec(v_k_2530_);
v_as_2528_ = v___x_2541_;
v_i_2529_ = v___x_2543_;
v_k_2530_ = v___x_2544_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg___boxed(lean_object* v_hi_2546_, lean_object* v_pivot_2547_, lean_object* v_as_2548_, lean_object* v_i_2549_, lean_object* v_k_2550_){
_start:
{
lean_object* v_res_2551_; 
v_res_2551_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(v_hi_2546_, v_pivot_2547_, v_as_2548_, v_i_2549_, v_k_2550_);
lean_dec_ref(v_pivot_2547_);
lean_dec(v_hi_2546_);
return v_res_2551_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(lean_object* v_a_2552_, lean_object* v_b_2553_){
_start:
{
lean_object* v_fst_2554_; lean_object* v_fst_2555_; uint8_t v___x_2556_; 
v_fst_2554_ = lean_ctor_get(v_a_2552_, 0);
v_fst_2555_ = lean_ctor_get(v_b_2553_, 0);
v___x_2556_ = l_Lean_Name_quickLt(v_fst_2554_, v_fst_2555_);
return v___x_2556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0___boxed(lean_object* v_a_2557_, lean_object* v_b_2558_){
_start:
{
uint8_t v_res_2559_; lean_object* v_r_2560_; 
v_res_2559_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v_a_2557_, v_b_2558_);
lean_dec_ref(v_b_2558_);
lean_dec_ref(v_a_2557_);
v_r_2560_ = lean_box(v_res_2559_);
return v_r_2560_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(lean_object* v_n_2561_, lean_object* v_as_2562_, lean_object* v_lo_2563_, lean_object* v_hi_2564_){
_start:
{
lean_object* v___y_2566_; uint8_t v___x_2576_; 
v___x_2576_ = lean_nat_dec_lt(v_lo_2563_, v_hi_2564_);
if (v___x_2576_ == 0)
{
lean_dec(v_lo_2563_);
return v_as_2562_;
}
else
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v_mid_2579_; lean_object* v___y_2581_; lean_object* v___y_2587_; lean_object* v___x_2592_; lean_object* v___x_2593_; uint8_t v___x_2594_; 
v___x_2577_ = lean_nat_add(v_lo_2563_, v_hi_2564_);
v___x_2578_ = lean_unsigned_to_nat(1u);
v_mid_2579_ = lean_nat_shiftr(v___x_2577_, v___x_2578_);
lean_dec(v___x_2577_);
v___x_2592_ = lean_array_fget_borrowed(v_as_2562_, v_mid_2579_);
v___x_2593_ = lean_array_fget_borrowed(v_as_2562_, v_lo_2563_);
v___x_2594_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v___x_2592_, v___x_2593_);
if (v___x_2594_ == 0)
{
v___y_2587_ = v_as_2562_;
goto v___jp_2586_;
}
else
{
lean_object* v___x_2595_; 
v___x_2595_ = lean_array_fswap(v_as_2562_, v_lo_2563_, v_mid_2579_);
v___y_2587_ = v___x_2595_;
goto v___jp_2586_;
}
v___jp_2580_:
{
lean_object* v___x_2582_; lean_object* v___x_2583_; uint8_t v___x_2584_; 
v___x_2582_ = lean_array_fget_borrowed(v___y_2581_, v_mid_2579_);
v___x_2583_ = lean_array_fget_borrowed(v___y_2581_, v_hi_2564_);
v___x_2584_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v___x_2582_, v___x_2583_);
if (v___x_2584_ == 0)
{
lean_dec(v_mid_2579_);
v___y_2566_ = v___y_2581_;
goto v___jp_2565_;
}
else
{
lean_object* v___x_2585_; 
v___x_2585_ = lean_array_fswap(v___y_2581_, v_mid_2579_, v_hi_2564_);
lean_dec(v_mid_2579_);
v___y_2566_ = v___x_2585_;
goto v___jp_2565_;
}
}
v___jp_2586_:
{
lean_object* v___x_2588_; lean_object* v___x_2589_; uint8_t v___x_2590_; 
v___x_2588_ = lean_array_fget_borrowed(v___y_2587_, v_hi_2564_);
v___x_2589_ = lean_array_fget_borrowed(v___y_2587_, v_lo_2563_);
v___x_2590_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v___x_2588_, v___x_2589_);
if (v___x_2590_ == 0)
{
v___y_2581_ = v___y_2587_;
goto v___jp_2580_;
}
else
{
lean_object* v___x_2591_; 
v___x_2591_ = lean_array_fswap(v___y_2587_, v_lo_2563_, v_hi_2564_);
v___y_2581_ = v___x_2591_;
goto v___jp_2580_;
}
}
}
v___jp_2565_:
{
lean_object* v_pivot_2567_; lean_object* v___x_2568_; lean_object* v_fst_2569_; lean_object* v_snd_2570_; uint8_t v___x_2571_; 
v_pivot_2567_ = lean_array_fget(v___y_2566_, v_hi_2564_);
lean_inc_n(v_lo_2563_, 2);
v___x_2568_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(v_hi_2564_, v_pivot_2567_, v___y_2566_, v_lo_2563_, v_lo_2563_);
lean_dec(v_pivot_2567_);
v_fst_2569_ = lean_ctor_get(v___x_2568_, 0);
lean_inc(v_fst_2569_);
v_snd_2570_ = lean_ctor_get(v___x_2568_, 1);
lean_inc(v_snd_2570_);
lean_dec_ref(v___x_2568_);
v___x_2571_ = lean_nat_dec_le(v_hi_2564_, v_fst_2569_);
if (v___x_2571_ == 0)
{
lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; 
v___x_2572_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_n_2561_, v_snd_2570_, v_lo_2563_, v_fst_2569_);
v___x_2573_ = lean_unsigned_to_nat(1u);
v___x_2574_ = lean_nat_add(v_fst_2569_, v___x_2573_);
lean_dec(v_fst_2569_);
v_as_2562_ = v___x_2572_;
v_lo_2563_ = v___x_2574_;
goto _start;
}
else
{
lean_dec(v_fst_2569_);
lean_dec(v_lo_2563_);
return v_snd_2570_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___boxed(lean_object* v_n_2596_, lean_object* v_as_2597_, lean_object* v_lo_2598_, lean_object* v_hi_2599_){
_start:
{
lean_object* v_res_2600_; 
v_res_2600_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_n_2596_, v_as_2597_, v_lo_2598_, v_hi_2599_);
lean_dec(v_hi_2599_);
lean_dec(v_n_2596_);
return v_res_2600_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(lean_object* v_filterExport_2601_, lean_object* v_env_2602_, lean_object* v_as_2603_, size_t v_i_2604_, size_t v_stop_2605_, lean_object* v_b_2606_){
_start:
{
lean_object* v___y_2608_; uint8_t v___x_2612_; 
v___x_2612_ = lean_usize_dec_eq(v_i_2604_, v_stop_2605_);
if (v___x_2612_ == 0)
{
lean_object* v___x_2613_; lean_object* v_fst_2614_; lean_object* v_snd_2615_; lean_object* v___x_2616_; uint8_t v___x_2617_; 
v___x_2613_ = lean_array_uget_borrowed(v_as_2603_, v_i_2604_);
v_fst_2614_ = lean_ctor_get(v___x_2613_, 0);
v_snd_2615_ = lean_ctor_get(v___x_2613_, 1);
lean_inc_ref(v_filterExport_2601_);
lean_inc(v_snd_2615_);
lean_inc(v_fst_2614_);
lean_inc_ref(v_env_2602_);
v___x_2616_ = lean_apply_3(v_filterExport_2601_, v_env_2602_, v_fst_2614_, v_snd_2615_);
v___x_2617_ = lean_unbox(v___x_2616_);
if (v___x_2617_ == 0)
{
v___y_2608_ = v_b_2606_;
goto v___jp_2607_;
}
else
{
lean_object* v___x_2618_; 
lean_inc(v___x_2613_);
v___x_2618_ = lean_array_push(v_b_2606_, v___x_2613_);
v___y_2608_ = v___x_2618_;
goto v___jp_2607_;
}
}
else
{
lean_dec_ref(v_env_2602_);
lean_dec_ref(v_filterExport_2601_);
return v_b_2606_;
}
v___jp_2607_:
{
size_t v___x_2609_; size_t v___x_2610_; 
v___x_2609_ = ((size_t)1ULL);
v___x_2610_ = lean_usize_add(v_i_2604_, v___x_2609_);
v_i_2604_ = v___x_2610_;
v_b_2606_ = v___y_2608_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg___boxed(lean_object* v_filterExport_2619_, lean_object* v_env_2620_, lean_object* v_as_2621_, lean_object* v_i_2622_, lean_object* v_stop_2623_, lean_object* v_b_2624_){
_start:
{
size_t v_i_boxed_2625_; size_t v_stop_boxed_2626_; lean_object* v_res_2627_; 
v_i_boxed_2625_ = lean_unbox_usize(v_i_2622_);
lean_dec(v_i_2622_);
v_stop_boxed_2626_ = lean_unbox_usize(v_stop_2623_);
lean_dec(v_stop_2623_);
v_res_2627_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2619_, v_env_2620_, v_as_2621_, v_i_boxed_2625_, v_stop_boxed_2626_, v_b_2624_);
lean_dec_ref(v_as_2621_);
return v_res_2627_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1(lean_object* v_filterExport_2628_, uint8_t v_preserveOrder_2629_, lean_object* v_env_2630_, lean_object* v_x_2631_){
_start:
{
lean_object* v___y_2633_; 
if (v_preserveOrder_2629_ == 0)
{
lean_object* v_snd_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v_r_2646_; lean_object* v___x_2647_; lean_object* v___y_2649_; lean_object* v___y_2650_; uint8_t v___x_2652_; 
v_snd_2643_ = lean_ctor_get(v_x_2631_, 1);
lean_inc(v_snd_2643_);
lean_dec_ref(v_x_2631_);
v___x_2644_ = lean_unsigned_to_nat(0u);
v___x_2645_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v_r_2646_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v___x_2645_, v_snd_2643_);
lean_dec(v_snd_2643_);
v___x_2647_ = lean_array_get_size(v_r_2646_);
v___x_2652_ = lean_nat_dec_eq(v___x_2647_, v___x_2644_);
if (v___x_2652_ == 0)
{
lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___y_2656_; uint8_t v___x_2658_; 
v___x_2653_ = lean_unsigned_to_nat(1u);
v___x_2654_ = lean_nat_sub(v___x_2647_, v___x_2653_);
v___x_2658_ = lean_nat_dec_le(v___x_2644_, v___x_2654_);
if (v___x_2658_ == 0)
{
lean_inc(v___x_2654_);
v___y_2656_ = v___x_2654_;
goto v___jp_2655_;
}
else
{
v___y_2656_ = v___x_2644_;
goto v___jp_2655_;
}
v___jp_2655_:
{
uint8_t v___x_2657_; 
v___x_2657_ = lean_nat_dec_le(v___y_2656_, v___x_2654_);
if (v___x_2657_ == 0)
{
lean_dec(v___x_2654_);
lean_inc(v___y_2656_);
v___y_2649_ = v___y_2656_;
v___y_2650_ = v___y_2656_;
goto v___jp_2648_;
}
else
{
v___y_2649_ = v___y_2656_;
v___y_2650_ = v___x_2654_;
goto v___jp_2648_;
}
}
}
else
{
v___y_2633_ = v_r_2646_;
goto v___jp_2632_;
}
v___jp_2648_:
{
lean_object* v___x_2651_; 
v___x_2651_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v___x_2647_, v_r_2646_, v___y_2649_, v___y_2650_);
lean_dec(v___y_2650_);
v___y_2633_ = v___x_2651_;
goto v___jp_2632_;
}
}
else
{
lean_object* v_fst_2659_; lean_object* v_snd_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; 
v_fst_2659_ = lean_ctor_get(v_x_2631_, 0);
lean_inc(v_fst_2659_);
v_snd_2660_ = lean_ctor_get(v_x_2631_, 1);
lean_inc(v_snd_2660_);
lean_dec_ref(v_x_2631_);
v___x_2661_ = lean_array_mk(v_fst_2659_);
v___x_2662_ = l_Array_reverse___redArg(v___x_2661_);
v___x_2663_ = lean_unsigned_to_nat(0u);
v___x_2664_ = lean_array_get_size(v___x_2662_);
v___x_2665_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2660_, v___x_2662_, v___x_2663_, v___x_2664_);
lean_dec_ref(v___x_2662_);
lean_dec(v_snd_2660_);
v___y_2633_ = v___x_2665_;
goto v___jp_2632_;
}
v___jp_2632_:
{
lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; uint8_t v___x_2637_; 
v___x_2634_ = lean_unsigned_to_nat(0u);
v___x_2635_ = lean_array_get_size(v___y_2633_);
v___x_2636_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_2637_ = lean_nat_dec_lt(v___x_2634_, v___x_2635_);
if (v___x_2637_ == 0)
{
lean_object* v___x_2638_; 
lean_dec_ref(v_env_2630_);
lean_dec_ref(v_filterExport_2628_);
v___x_2638_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2638_, 0, v___x_2636_);
lean_ctor_set(v___x_2638_, 1, v___x_2636_);
lean_ctor_set(v___x_2638_, 2, v___y_2633_);
return v___x_2638_;
}
else
{
size_t v___x_2639_; size_t v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; 
v___x_2639_ = ((size_t)0ULL);
v___x_2640_ = lean_usize_of_nat(v___x_2635_);
v___x_2641_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2628_, v_env_2630_, v___y_2633_, v___x_2639_, v___x_2640_, v___x_2636_);
lean_inc_ref(v___x_2641_);
v___x_2642_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2641_);
lean_ctor_set(v___x_2642_, 1, v___x_2641_);
lean_ctor_set(v___x_2642_, 2, v___y_2633_);
return v___x_2642_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed(lean_object* v_filterExport_2666_, lean_object* v_preserveOrder_2667_, lean_object* v_env_2668_, lean_object* v_x_2669_){
_start:
{
uint8_t v_preserveOrder_boxed_2670_; lean_object* v_res_2671_; 
v_preserveOrder_boxed_2670_ = lean_unbox(v_preserveOrder_2667_);
v_res_2671_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v_filterExport_2666_, v_preserveOrder_boxed_2670_, v_env_2668_, v_x_2669_);
return v_res_2671_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2(lean_object* v_x_2681_){
_start:
{
lean_object* v_snd_2682_; lean_object* v___x_2684_; uint8_t v_isShared_2685_; uint8_t v_isSharedCheck_2696_; 
v_snd_2682_ = lean_ctor_get(v_x_2681_, 1);
v_isSharedCheck_2696_ = !lean_is_exclusive(v_x_2681_);
if (v_isSharedCheck_2696_ == 0)
{
lean_object* v_unused_2697_; 
v_unused_2697_ = lean_ctor_get(v_x_2681_, 0);
lean_dec(v_unused_2697_);
v___x_2684_ = v_x_2681_;
v_isShared_2685_ = v_isSharedCheck_2696_;
goto v_resetjp_2683_;
}
else
{
lean_inc(v_snd_2682_);
lean_dec(v_x_2681_);
v___x_2684_ = lean_box(0);
v_isShared_2685_ = v_isSharedCheck_2696_;
goto v_resetjp_2683_;
}
v_resetjp_2683_:
{
lean_object* v___x_2686_; lean_object* v___y_2688_; 
v___x_2686_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__3));
if (lean_obj_tag(v_snd_2682_) == 0)
{
lean_object* v_size_2694_; 
v_size_2694_ = lean_ctor_get(v_snd_2682_, 0);
lean_inc(v_size_2694_);
lean_dec_ref_known(v_snd_2682_, 5);
v___y_2688_ = v_size_2694_;
goto v___jp_2687_;
}
else
{
lean_object* v___x_2695_; 
v___x_2695_ = lean_unsigned_to_nat(0u);
v___y_2688_ = v___x_2695_;
goto v___jp_2687_;
}
v___jp_2687_:
{
lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2692_; 
v___x_2689_ = l_Nat_reprFast(v___y_2688_);
lean_dec(v___y_2688_);
v___x_2690_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2690_, 0, v___x_2689_);
if (v_isShared_2685_ == 0)
{
lean_ctor_set_tag(v___x_2684_, 5);
lean_ctor_set(v___x_2684_, 1, v___x_2690_);
lean_ctor_set(v___x_2684_, 0, v___x_2686_);
v___x_2692_ = v___x_2684_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2693_; 
v_reuseFailAlloc_2693_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2693_, 0, v___x_2686_);
lean_ctor_set(v_reuseFailAlloc_2693_, 1, v___x_2690_);
v___x_2692_ = v_reuseFailAlloc_2693_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
return v___x_2692_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3(lean_object* v_x_2698_){
_start:
{
lean_object* v___x_2699_; 
v___x_2699_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
return v___x_2699_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3___boxed(lean_object* v_x_2700_){
_start:
{
lean_object* v_res_2701_; 
v_res_2701_ = l_Lean_registerParametricAttributeExt___redArg___lam__3(v_x_2700_);
lean_dec_ref(v_x_2700_);
return v_res_2701_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4(lean_object* v___x_2702_){
_start:
{
lean_object* v___x_2704_; 
v___x_2704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2704_, 0, v___x_2702_);
return v___x_2704_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4___boxed(lean_object* v___x_2705_, lean_object* v___y_2706_){
_start:
{
lean_object* v_res_2707_; 
v_res_2707_ = l_Lean_registerParametricAttributeExt___redArg___lam__4(v___x_2705_);
return v_res_2707_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5(lean_object* v___x_2708_, lean_object* v_x_2709_, lean_object* v___y_2710_){
_start:
{
lean_object* v___x_2712_; 
v___x_2712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2712_, 0, v___x_2708_);
return v___x_2712_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5___boxed(lean_object* v___x_2713_, lean_object* v_x_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_){
_start:
{
lean_object* v_res_2717_; 
v_res_2717_ = l_Lean_registerParametricAttributeExt___redArg___lam__5(v___x_2713_, v_x_2714_, v___y_2715_);
lean_dec_ref(v___y_2715_);
lean_dec_ref(v_x_2714_);
return v_res_2717_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg(lean_object* v_ref_2728_, uint8_t v_preserveOrder_2729_, lean_object* v_filterExport_2730_, uint8_t v_logWrites_2731_){
_start:
{
lean_object* v___f_2733_; lean_object* v___x_2734_; lean_object* v___f_2735_; lean_object* v___f_2736_; lean_object* v___f_2737_; lean_object* v___f_2738_; lean_object* v___f_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; uint8_t v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; 
v___f_2733_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__0));
v___x_2734_ = lean_box(v_preserveOrder_2729_);
v___f_2735_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2735_, 0, v_filterExport_2730_);
lean_closure_set(v___f_2735_, 1, v___x_2734_);
v___f_2736_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__1));
v___f_2737_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__2));
v___f_2738_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__4));
v___f_2739_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__5));
v___x_2740_ = lean_box(2);
v___x_2741_ = lean_box(0);
v___x_2742_ = 0;
v___x_2743_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_2743_, 0, v_ref_2728_);
lean_ctor_set(v___x_2743_, 1, v___f_2738_);
lean_ctor_set(v___x_2743_, 2, v___f_2739_);
lean_ctor_set(v___x_2743_, 3, v___f_2733_);
lean_ctor_set(v___x_2743_, 4, v___f_2735_);
lean_ctor_set(v___x_2743_, 5, v___f_2736_);
lean_ctor_set(v___x_2743_, 6, v___x_2740_);
lean_ctor_set(v___x_2743_, 7, v___x_2741_);
lean_ctor_set_uint8(v___x_2743_, sizeof(void*)*8, v___x_2742_);
lean_ctor_set_uint8(v___x_2743_, sizeof(void*)*8 + 1, v_logWrites_2731_);
v___x_2744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2744_, 0, v___x_2743_);
lean_ctor_set(v___x_2744_, 1, v___f_2737_);
v___x_2745_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2744_);
return v___x_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___boxed(lean_object* v_ref_2746_, lean_object* v_preserveOrder_2747_, lean_object* v_filterExport_2748_, lean_object* v_logWrites_2749_, lean_object* v_a_2750_){
_start:
{
uint8_t v_preserveOrder_boxed_2751_; uint8_t v_logWrites_boxed_2752_; lean_object* v_res_2753_; 
v_preserveOrder_boxed_2751_ = lean_unbox(v_preserveOrder_2747_);
v_logWrites_boxed_2752_ = lean_unbox(v_logWrites_2749_);
v_res_2753_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_2746_, v_preserveOrder_boxed_2751_, v_filterExport_2748_, v_logWrites_boxed_2752_);
return v_res_2753_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt(lean_object* v_00_u03b1_2754_, lean_object* v_ref_2755_, uint8_t v_preserveOrder_2756_, lean_object* v_filterExport_2757_, uint8_t v_logWrites_2758_){
_start:
{
lean_object* v___x_2760_; 
v___x_2760_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_2755_, v_preserveOrder_2756_, v_filterExport_2757_, v_logWrites_2758_);
return v___x_2760_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___boxed(lean_object* v_00_u03b1_2761_, lean_object* v_ref_2762_, lean_object* v_preserveOrder_2763_, lean_object* v_filterExport_2764_, lean_object* v_logWrites_2765_, lean_object* v_a_2766_){
_start:
{
uint8_t v_preserveOrder_boxed_2767_; uint8_t v_logWrites_boxed_2768_; lean_object* v_res_2769_; 
v_preserveOrder_boxed_2767_ = lean_unbox(v_preserveOrder_2763_);
v_logWrites_boxed_2768_ = lean_unbox(v_logWrites_2765_);
v_res_2769_ = l_Lean_registerParametricAttributeExt(v_00_u03b1_2761_, v_ref_2762_, v_preserveOrder_boxed_2767_, v_filterExport_2764_, v_logWrites_boxed_2768_);
return v_res_2769_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0(lean_object* v_00_u03b1_2770_, lean_object* v_filterExport_2771_, lean_object* v_env_2772_, lean_object* v_as_2773_, size_t v_i_2774_, size_t v_stop_2775_, lean_object* v_b_2776_){
_start:
{
lean_object* v___x_2777_; 
v___x_2777_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2771_, v_env_2772_, v_as_2773_, v_i_2774_, v_stop_2775_, v_b_2776_);
return v___x_2777_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___boxed(lean_object* v_00_u03b1_2778_, lean_object* v_filterExport_2779_, lean_object* v_env_2780_, lean_object* v_as_2781_, lean_object* v_i_2782_, lean_object* v_stop_2783_, lean_object* v_b_2784_){
_start:
{
size_t v_i_boxed_2785_; size_t v_stop_boxed_2786_; lean_object* v_res_2787_; 
v_i_boxed_2785_ = lean_unbox_usize(v_i_2782_);
lean_dec(v_i_2782_);
v_stop_boxed_2786_ = lean_unbox_usize(v_stop_2783_);
lean_dec(v_stop_2783_);
v_res_2787_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0(v_00_u03b1_2778_, v_filterExport_2779_, v_env_2780_, v_as_2781_, v_i_boxed_2785_, v_stop_boxed_2786_, v_b_2784_);
lean_dec_ref(v_as_2781_);
return v_res_2787_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg(lean_object* v_init_2788_, lean_object* v_t_2789_){
_start:
{
lean_object* v___x_2790_; 
v___x_2790_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2788_, v_t_2789_);
return v___x_2790_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg___boxed(lean_object* v_init_2791_, lean_object* v_t_2792_){
_start:
{
lean_object* v_res_2793_; 
v_res_2793_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg(v_init_2791_, v_t_2792_);
lean_dec(v_t_2792_);
return v_res_2793_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1(lean_object* v_00_u03b1_2794_, lean_object* v_init_2795_, lean_object* v_t_2796_){
_start:
{
lean_object* v___x_2797_; 
v___x_2797_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2795_, v_t_2796_);
return v___x_2797_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___boxed(lean_object* v_00_u03b1_2798_, lean_object* v_init_2799_, lean_object* v_t_2800_){
_start:
{
lean_object* v_res_2801_; 
v_res_2801_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1(v_00_u03b1_2798_, v_init_2799_, v_t_2800_);
lean_dec(v_t_2800_);
return v_res_2801_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2(lean_object* v_00_u03b1_2802_, lean_object* v_n_2803_, lean_object* v_as_2804_, lean_object* v_lo_2805_, lean_object* v_hi_2806_, lean_object* v_w_2807_, lean_object* v_hlo_2808_, lean_object* v_hhi_2809_){
_start:
{
lean_object* v___x_2810_; 
v___x_2810_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_n_2803_, v_as_2804_, v_lo_2805_, v_hi_2806_);
return v___x_2810_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___boxed(lean_object* v_00_u03b1_2811_, lean_object* v_n_2812_, lean_object* v_as_2813_, lean_object* v_lo_2814_, lean_object* v_hi_2815_, lean_object* v_w_2816_, lean_object* v_hlo_2817_, lean_object* v_hhi_2818_){
_start:
{
lean_object* v_res_2819_; 
v_res_2819_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2(v_00_u03b1_2811_, v_n_2812_, v_as_2813_, v_lo_2814_, v_hi_2815_, v_w_2816_, v_hlo_2817_, v_hhi_2818_);
lean_dec(v_hi_2815_);
lean_dec(v_n_2812_);
return v_res_2819_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(lean_object* v_00_u03b1_2820_, lean_object* v_snd_2821_, lean_object* v_as_2822_, lean_object* v_start_2823_, lean_object* v_stop_2824_){
_start:
{
lean_object* v___x_2825_; 
v___x_2825_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2821_, v_as_2822_, v_start_2823_, v_stop_2824_);
return v___x_2825_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___boxed(lean_object* v_00_u03b1_2826_, lean_object* v_snd_2827_, lean_object* v_as_2828_, lean_object* v_start_2829_, lean_object* v_stop_2830_){
_start:
{
lean_object* v_res_2831_; 
v_res_2831_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(v_00_u03b1_2826_, v_snd_2827_, v_as_2828_, v_start_2829_, v_stop_2830_);
lean_dec(v_stop_2830_);
lean_dec(v_start_2829_);
lean_dec_ref(v_as_2828_);
lean_dec(v_snd_2827_);
return v_res_2831_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(lean_object* v_00_u03b1_2832_, lean_object* v_init_2833_, lean_object* v_x_2834_){
_start:
{
lean_object* v___x_2835_; 
v___x_2835_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2833_, v_x_2834_);
return v___x_2835_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2836_, lean_object* v_init_2837_, lean_object* v_x_2838_){
_start:
{
lean_object* v_res_2839_; 
v_res_2839_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(v_00_u03b1_2836_, v_init_2837_, v_x_2838_);
lean_dec(v_x_2838_);
return v_res_2839_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3(lean_object* v_00_u03b1_2840_, lean_object* v_n_2841_, lean_object* v_lo_2842_, lean_object* v_hi_2843_, lean_object* v_hhi_2844_, lean_object* v_pivot_2845_, lean_object* v_as_2846_, lean_object* v_i_2847_, lean_object* v_k_2848_, lean_object* v_ilo_2849_, lean_object* v_ik_2850_, lean_object* v_w_2851_){
_start:
{
lean_object* v___x_2852_; 
v___x_2852_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(v_hi_2843_, v_pivot_2845_, v_as_2846_, v_i_2847_, v_k_2848_);
return v___x_2852_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___boxed(lean_object* v_00_u03b1_2853_, lean_object* v_n_2854_, lean_object* v_lo_2855_, lean_object* v_hi_2856_, lean_object* v_hhi_2857_, lean_object* v_pivot_2858_, lean_object* v_as_2859_, lean_object* v_i_2860_, lean_object* v_k_2861_, lean_object* v_ilo_2862_, lean_object* v_ik_2863_, lean_object* v_w_2864_){
_start:
{
lean_object* v_res_2865_; 
v_res_2865_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3(v_00_u03b1_2853_, v_n_2854_, v_lo_2855_, v_hi_2856_, v_hhi_2857_, v_pivot_2858_, v_as_2859_, v_i_2860_, v_k_2861_, v_ilo_2862_, v_ik_2863_, v_w_2864_);
lean_dec_ref(v_pivot_2858_);
lean_dec(v_hi_2856_);
lean_dec(v_lo_2855_);
lean_dec(v_n_2854_);
return v_res_2865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5(lean_object* v_00_u03b1_2866_, lean_object* v_snd_2867_, lean_object* v_as_2868_, size_t v_i_2869_, size_t v_stop_2870_, lean_object* v_b_2871_){
_start:
{
lean_object* v___x_2872_; 
v___x_2872_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2867_, v_as_2868_, v_i_2869_, v_stop_2870_, v_b_2871_);
return v___x_2872_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___boxed(lean_object* v_00_u03b1_2873_, lean_object* v_snd_2874_, lean_object* v_as_2875_, lean_object* v_i_2876_, lean_object* v_stop_2877_, lean_object* v_b_2878_){
_start:
{
size_t v_i_boxed_2879_; size_t v_stop_boxed_2880_; lean_object* v_res_2881_; 
v_i_boxed_2879_ = lean_unbox_usize(v_i_2876_);
lean_dec(v_i_2876_);
v_stop_boxed_2880_ = lean_unbox_usize(v_stop_2877_);
lean_dec(v_stop_2877_);
v_res_2881_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5(v_00_u03b1_2873_, v_snd_2874_, v_as_2875_, v_i_boxed_2879_, v_stop_boxed_2880_, v_b_2878_);
lean_dec_ref(v_as_2875_);
lean_dec(v_snd_2874_);
return v_res_2881_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(lean_object* v_env_2882_, lean_object* v___y_2883_){
_start:
{
lean_object* v___x_2885_; lean_object* v_nextMacroScope_2886_; lean_object* v_ngen_2887_; lean_object* v_auxDeclNGen_2888_; lean_object* v_traceState_2889_; lean_object* v_recordedDeps_2890_; lean_object* v_messages_2891_; lean_object* v_infoState_2892_; lean_object* v_snapshotTasks_2893_; lean_object* v___x_2895_; uint8_t v_isShared_2896_; uint8_t v_isSharedCheck_2904_; 
v___x_2885_ = lean_st_ref_take(v___y_2883_);
v_nextMacroScope_2886_ = lean_ctor_get(v___x_2885_, 1);
v_ngen_2887_ = lean_ctor_get(v___x_2885_, 2);
v_auxDeclNGen_2888_ = lean_ctor_get(v___x_2885_, 3);
v_traceState_2889_ = lean_ctor_get(v___x_2885_, 4);
v_recordedDeps_2890_ = lean_ctor_get(v___x_2885_, 6);
v_messages_2891_ = lean_ctor_get(v___x_2885_, 7);
v_infoState_2892_ = lean_ctor_get(v___x_2885_, 8);
v_snapshotTasks_2893_ = lean_ctor_get(v___x_2885_, 9);
v_isSharedCheck_2904_ = !lean_is_exclusive(v___x_2885_);
if (v_isSharedCheck_2904_ == 0)
{
lean_object* v_unused_2905_; lean_object* v_unused_2906_; 
v_unused_2905_ = lean_ctor_get(v___x_2885_, 5);
lean_dec(v_unused_2905_);
v_unused_2906_ = lean_ctor_get(v___x_2885_, 0);
lean_dec(v_unused_2906_);
v___x_2895_ = v___x_2885_;
v_isShared_2896_ = v_isSharedCheck_2904_;
goto v_resetjp_2894_;
}
else
{
lean_inc(v_snapshotTasks_2893_);
lean_inc(v_infoState_2892_);
lean_inc(v_messages_2891_);
lean_inc(v_recordedDeps_2890_);
lean_inc(v_traceState_2889_);
lean_inc(v_auxDeclNGen_2888_);
lean_inc(v_ngen_2887_);
lean_inc(v_nextMacroScope_2886_);
lean_dec(v___x_2885_);
v___x_2895_ = lean_box(0);
v_isShared_2896_ = v_isSharedCheck_2904_;
goto v_resetjp_2894_;
}
v_resetjp_2894_:
{
lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2900_; 
v___x_2897_ = lean_box(0);
v___x_2898_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
if (v_isShared_2896_ == 0)
{
lean_ctor_set(v___x_2895_, 5, v___x_2898_);
lean_ctor_set(v___x_2895_, 0, v_env_2882_);
v___x_2900_ = v___x_2895_;
goto v_reusejp_2899_;
}
else
{
lean_object* v_reuseFailAlloc_2903_; 
v_reuseFailAlloc_2903_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2903_, 0, v_env_2882_);
lean_ctor_set(v_reuseFailAlloc_2903_, 1, v_nextMacroScope_2886_);
lean_ctor_set(v_reuseFailAlloc_2903_, 2, v_ngen_2887_);
lean_ctor_set(v_reuseFailAlloc_2903_, 3, v_auxDeclNGen_2888_);
lean_ctor_set(v_reuseFailAlloc_2903_, 4, v_traceState_2889_);
lean_ctor_set(v_reuseFailAlloc_2903_, 5, v___x_2898_);
lean_ctor_set(v_reuseFailAlloc_2903_, 6, v_recordedDeps_2890_);
lean_ctor_set(v_reuseFailAlloc_2903_, 7, v_messages_2891_);
lean_ctor_set(v_reuseFailAlloc_2903_, 8, v_infoState_2892_);
lean_ctor_set(v_reuseFailAlloc_2903_, 9, v_snapshotTasks_2893_);
v___x_2900_ = v_reuseFailAlloc_2903_;
goto v_reusejp_2899_;
}
v_reusejp_2899_:
{
lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___x_2901_ = lean_st_ref_put(v___y_2883_, v___x_2900_);
v___x_2902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2902_, 0, v___x_2897_);
return v___x_2902_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg___boxed(lean_object* v_env_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_){
_start:
{
lean_object* v_res_2910_; 
v_res_2910_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v_env_2907_, v___y_2908_);
lean_dec(v___y_2908_);
return v_res_2910_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(lean_object* v_env_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_){
_start:
{
lean_object* v___x_2915_; 
v___x_2915_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v_env_2911_, v___y_2913_);
return v___x_2915_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___boxed(lean_object* v_env_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_){
_start:
{
lean_object* v_res_2920_; 
v_res_2920_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(v_env_2916_, v___y_2917_, v___y_2918_);
lean_dec(v___y_2918_);
lean_dec_ref(v___y_2917_);
return v_res_2920_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__1(lean_object* v_addEntryFn_2921_, lean_object* v___x_2922_, lean_object* v_s_2923_){
_start:
{
lean_object* v_importedEntries_2924_; lean_object* v_state_2925_; lean_object* v___x_2927_; uint8_t v_isShared_2928_; uint8_t v_isSharedCheck_2933_; 
v_importedEntries_2924_ = lean_ctor_get(v_s_2923_, 0);
v_state_2925_ = lean_ctor_get(v_s_2923_, 1);
v_isSharedCheck_2933_ = !lean_is_exclusive(v_s_2923_);
if (v_isSharedCheck_2933_ == 0)
{
v___x_2927_ = v_s_2923_;
v_isShared_2928_ = v_isSharedCheck_2933_;
goto v_resetjp_2926_;
}
else
{
lean_inc(v_state_2925_);
lean_inc(v_importedEntries_2924_);
lean_dec(v_s_2923_);
v___x_2927_ = lean_box(0);
v_isShared_2928_ = v_isSharedCheck_2933_;
goto v_resetjp_2926_;
}
v_resetjp_2926_:
{
lean_object* v_state_2929_; lean_object* v___x_2931_; 
v_state_2929_ = lean_apply_2(v_addEntryFn_2921_, v_state_2925_, v___x_2922_);
if (v_isShared_2928_ == 0)
{
lean_ctor_set(v___x_2927_, 1, v_state_2929_);
v___x_2931_ = v___x_2927_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v_importedEntries_2924_);
lean_ctor_set(v_reuseFailAlloc_2932_, 1, v_state_2929_);
v___x_2931_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
return v___x_2931_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0(lean_object* v_afterSet_2934_, lean_object* v_getParam_2935_, lean_object* v_ext_2936_, lean_object* v_toAttributeImplCore_2937_, lean_object* v_decl_2938_, lean_object* v_stx_2939_, uint8_t v_kind_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_){
_start:
{
lean_object* v___y_2945_; lean_object* v___y_2946_; lean_object* v_nextMacroScope_2947_; lean_object* v_ngen_2948_; lean_object* v_auxDeclNGen_2949_; lean_object* v_traceState_2950_; lean_object* v_recordedDeps_2951_; lean_object* v_messages_2952_; lean_object* v_infoState_2953_; lean_object* v_snapshotTasks_2954_; lean_object* v___y_2955_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2967_; lean_object* v___y_2968_; lean_object* v___y_2969_; uint8_t v___x_3006_; uint8_t v___x_3007_; 
v___x_3006_ = 0;
v___x_3007_ = l_Lean_instBEqAttributeKind_beq(v_kind_2940_, v___x_3006_);
if (v___x_3007_ == 0)
{
lean_object* v_name_3008_; lean_object* v___x_3009_; 
lean_dec(v_stx_2939_);
lean_dec(v_decl_2938_);
lean_dec_ref(v_ext_2936_);
lean_dec_ref(v_getParam_2935_);
lean_dec_ref(v_afterSet_2934_);
v_name_3008_ = lean_ctor_get(v_toAttributeImplCore_2937_, 1);
lean_inc(v_name_3008_);
lean_dec_ref(v_toAttributeImplCore_2937_);
v___x_3009_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_3008_, v_kind_2940_, v___y_2941_, v___y_2942_);
return v___x_3009_;
}
else
{
goto v___jp_3000_;
}
v___jp_2944_:
{
lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; 
v___x_2958_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_2959_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2959_, 0, v___y_2957_);
lean_ctor_set(v___x_2959_, 1, v_nextMacroScope_2947_);
lean_ctor_set(v___x_2959_, 2, v_ngen_2948_);
lean_ctor_set(v___x_2959_, 3, v_auxDeclNGen_2949_);
lean_ctor_set(v___x_2959_, 4, v_traceState_2950_);
lean_ctor_set(v___x_2959_, 5, v___x_2958_);
lean_ctor_set(v___x_2959_, 6, v_recordedDeps_2951_);
lean_ctor_set(v___x_2959_, 7, v_messages_2952_);
lean_ctor_set(v___x_2959_, 8, v_infoState_2953_);
lean_ctor_set(v___x_2959_, 9, v_snapshotTasks_2954_);
v___x_2960_ = lean_st_ref_put(v___y_2955_, v___x_2959_);
lean_inc(v___y_2955_);
lean_inc_ref(v___y_2956_);
v___x_2961_ = lean_apply_5(v_afterSet_2934_, v_decl_2938_, v___y_2946_, v___y_2956_, v___y_2955_, lean_box(0));
if (lean_obj_tag(v___x_2961_) == 0)
{
lean_dec_ref(v___y_2945_);
return v___x_2961_;
}
else
{
lean_object* v_a_2962_; uint8_t v___x_2963_; 
v_a_2962_ = lean_ctor_get(v___x_2961_, 0);
lean_inc(v_a_2962_);
v___x_2963_ = l_Lean_Exception_isInterrupt(v_a_2962_);
if (v___x_2963_ == 0)
{
uint8_t v___x_2964_; 
v___x_2964_ = l_Lean_Exception_isRuntime(v_a_2962_);
if (v___x_2964_ == 0)
{
lean_object* v___x_2965_; 
lean_dec_ref_known(v___x_2961_, 1);
v___x_2965_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v___y_2945_, v___y_2955_);
return v___x_2965_;
}
else
{
lean_dec_ref(v___y_2945_);
return v___x_2961_;
}
}
else
{
lean_dec(v_a_2962_);
lean_dec_ref(v___y_2945_);
return v___x_2961_;
}
}
}
v___jp_2966_:
{
lean_object* v___x_2970_; 
lean_inc(v___y_2969_);
lean_inc_ref(v___y_2968_);
lean_inc(v_decl_2938_);
v___x_2970_ = lean_apply_5(v_getParam_2935_, v_decl_2938_, v_stx_2939_, v___y_2968_, v___y_2969_, lean_box(0));
if (lean_obj_tag(v___x_2970_) == 0)
{
lean_object* v_a_2971_; lean_object* v___x_2972_; lean_object* v_toEnvExtension_2973_; lean_object* v_env_2974_; lean_object* v_nextMacroScope_2975_; lean_object* v_ngen_2976_; lean_object* v_auxDeclNGen_2977_; lean_object* v_traceState_2978_; lean_object* v_recordedDeps_2979_; lean_object* v_messages_2980_; lean_object* v_infoState_2981_; lean_object* v_snapshotTasks_2982_; lean_object* v_addEntryFn_2983_; lean_object* v_asyncMode_2984_; uint8_t v_logWrites_2985_; lean_object* v___x_2986_; lean_object* v___f_2987_; uint8_t v___x_2988_; 
v_a_2971_ = lean_ctor_get(v___x_2970_, 0);
lean_inc_n(v_a_2971_, 2);
lean_dec_ref_known(v___x_2970_, 1);
v___x_2972_ = lean_st_ref_take(v___y_2969_);
v_toEnvExtension_2973_ = lean_ctor_get(v_ext_2936_, 0);
lean_inc_ref(v_toEnvExtension_2973_);
v_env_2974_ = lean_ctor_get(v___x_2972_, 0);
lean_inc_ref(v_env_2974_);
v_nextMacroScope_2975_ = lean_ctor_get(v___x_2972_, 1);
lean_inc(v_nextMacroScope_2975_);
v_ngen_2976_ = lean_ctor_get(v___x_2972_, 2);
lean_inc_ref(v_ngen_2976_);
v_auxDeclNGen_2977_ = lean_ctor_get(v___x_2972_, 3);
lean_inc_ref(v_auxDeclNGen_2977_);
v_traceState_2978_ = lean_ctor_get(v___x_2972_, 4);
lean_inc_ref(v_traceState_2978_);
v_recordedDeps_2979_ = lean_ctor_get(v___x_2972_, 6);
lean_inc_ref(v_recordedDeps_2979_);
v_messages_2980_ = lean_ctor_get(v___x_2972_, 7);
lean_inc_ref(v_messages_2980_);
v_infoState_2981_ = lean_ctor_get(v___x_2972_, 8);
lean_inc_ref(v_infoState_2981_);
v_snapshotTasks_2982_ = lean_ctor_get(v___x_2972_, 9);
lean_inc_ref(v_snapshotTasks_2982_);
lean_dec(v___x_2972_);
v_addEntryFn_2983_ = lean_ctor_get(v_ext_2936_, 3);
lean_inc(v_addEntryFn_2983_);
lean_dec_ref(v_ext_2936_);
v_asyncMode_2984_ = lean_ctor_get(v_toEnvExtension_2973_, 2);
lean_inc(v_asyncMode_2984_);
v_logWrites_2985_ = lean_ctor_get_uint8(v_toEnvExtension_2973_, sizeof(void*)*6);
lean_inc(v_decl_2938_);
v___x_2986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2986_, 0, v_decl_2938_);
lean_ctor_set(v___x_2986_, 1, v_a_2971_);
v___f_2987_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2987_, 0, v_addEntryFn_2983_);
lean_closure_set(v___f_2987_, 1, v___x_2986_);
v___x_2988_ = 1;
if (v_logWrites_2985_ == 0)
{
lean_object* v___x_2989_; 
lean_inc(v_decl_2938_);
v___x_2989_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2973_, v_env_2974_, v___f_2987_, v_asyncMode_2984_, v_decl_2938_, v___x_2988_);
lean_dec(v_asyncMode_2984_);
v___y_2945_ = v___y_2967_;
v___y_2946_ = v_a_2971_;
v_nextMacroScope_2947_ = v_nextMacroScope_2975_;
v_ngen_2948_ = v_ngen_2976_;
v_auxDeclNGen_2949_ = v_auxDeclNGen_2977_;
v_traceState_2950_ = v_traceState_2978_;
v_recordedDeps_2951_ = v_recordedDeps_2979_;
v_messages_2952_ = v_messages_2980_;
v_infoState_2953_ = v_infoState_2981_;
v_snapshotTasks_2954_ = v_snapshotTasks_2982_;
v___y_2955_ = v___y_2969_;
v___y_2956_ = v___y_2968_;
v___y_2957_ = v___x_2989_;
goto v___jp_2944_;
}
else
{
lean_object* v___x_2990_; lean_object* v___x_2991_; 
lean_inc_n(v_decl_2938_, 2);
v___x_2990_ = l_Lean_Environment_logDeclChange(v_env_2974_, v_decl_2938_);
v___x_2991_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2973_, v___x_2990_, v___f_2987_, v_asyncMode_2984_, v_decl_2938_, v___x_2988_);
lean_dec(v_asyncMode_2984_);
v___y_2945_ = v___y_2967_;
v___y_2946_ = v_a_2971_;
v_nextMacroScope_2947_ = v_nextMacroScope_2975_;
v_ngen_2948_ = v_ngen_2976_;
v_auxDeclNGen_2949_ = v_auxDeclNGen_2977_;
v_traceState_2950_ = v_traceState_2978_;
v_recordedDeps_2951_ = v_recordedDeps_2979_;
v_messages_2952_ = v_messages_2980_;
v_infoState_2953_ = v_infoState_2981_;
v_snapshotTasks_2954_ = v_snapshotTasks_2982_;
v___y_2955_ = v___y_2969_;
v___y_2956_ = v___y_2968_;
v___y_2957_ = v___x_2991_;
goto v___jp_2944_;
}
}
else
{
lean_object* v_a_2992_; lean_object* v___x_2994_; uint8_t v_isShared_2995_; uint8_t v_isSharedCheck_2999_; 
lean_dec_ref(v___y_2967_);
lean_dec(v_decl_2938_);
lean_dec_ref(v_ext_2936_);
lean_dec_ref(v_afterSet_2934_);
v_a_2992_ = lean_ctor_get(v___x_2970_, 0);
v_isSharedCheck_2999_ = !lean_is_exclusive(v___x_2970_);
if (v_isSharedCheck_2999_ == 0)
{
v___x_2994_ = v___x_2970_;
v_isShared_2995_ = v_isSharedCheck_2999_;
goto v_resetjp_2993_;
}
else
{
lean_inc(v_a_2992_);
lean_dec(v___x_2970_);
v___x_2994_ = lean_box(0);
v_isShared_2995_ = v_isSharedCheck_2999_;
goto v_resetjp_2993_;
}
v_resetjp_2993_:
{
lean_object* v___x_2997_; 
if (v_isShared_2995_ == 0)
{
v___x_2997_ = v___x_2994_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v_a_2992_);
v___x_2997_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
return v___x_2997_;
}
}
}
}
v___jp_3000_:
{
lean_object* v___x_3001_; lean_object* v_env_3002_; lean_object* v___x_3003_; 
v___x_3001_ = lean_st_ref_get(v___y_2942_);
v_env_3002_ = lean_ctor_get(v___x_3001_, 0);
lean_inc_ref(v_env_3002_);
lean_dec(v___x_3001_);
v___x_3003_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3002_, v_decl_2938_);
if (lean_obj_tag(v___x_3003_) == 0)
{
lean_dec_ref(v_toAttributeImplCore_2937_);
v___y_2967_ = v_env_3002_;
v___y_2968_ = v___y_2941_;
v___y_2969_ = v___y_2942_;
goto v___jp_2966_;
}
else
{
lean_object* v_name_3004_; lean_object* v___x_3005_; 
lean_dec_ref_known(v___x_3003_, 1);
lean_dec_ref(v_env_3002_);
lean_dec(v_stx_2939_);
lean_dec_ref(v_ext_2936_);
lean_dec_ref(v_getParam_2935_);
lean_dec_ref(v_afterSet_2934_);
v_name_3004_ = lean_ctor_get(v_toAttributeImplCore_2937_, 1);
lean_inc(v_name_3004_);
lean_dec_ref(v_toAttributeImplCore_2937_);
v___x_3005_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_name_3004_, v_decl_2938_, v___y_2941_, v___y_2942_);
return v___x_3005_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed(lean_object* v_afterSet_3010_, lean_object* v_getParam_3011_, lean_object* v_ext_3012_, lean_object* v_toAttributeImplCore_3013_, lean_object* v_decl_3014_, lean_object* v_stx_3015_, lean_object* v_kind_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_){
_start:
{
uint8_t v_kind_boxed_3020_; lean_object* v_res_3021_; 
v_kind_boxed_3020_ = lean_unbox(v_kind_3016_);
v_res_3021_ = l_Lean_registerParametricAttributeForExt___redArg___lam__0(v_afterSet_3010_, v_getParam_3011_, v_ext_3012_, v_toAttributeImplCore_3013_, v_decl_3014_, v_stx_3015_, v_kind_boxed_3020_, v___y_3017_, v___y_3018_);
lean_dec(v___y_3018_);
lean_dec_ref(v___y_3017_);
return v_res_3021_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2(lean_object* v_toAttributeImplCore_3022_, lean_object* v_decl_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_){
_start:
{
lean_object* v_name_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; 
v_name_3027_ = lean_ctor_get(v_toAttributeImplCore_3022_, 1);
lean_inc(v_name_3027_);
lean_dec_ref(v_toAttributeImplCore_3022_);
v___x_3028_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_3029_ = l_Lean_MessageData_ofName(v_name_3027_);
v___x_3030_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3030_, 0, v___x_3028_);
lean_ctor_set(v___x_3030_, 1, v___x_3029_);
v___x_3031_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_3032_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3032_, 0, v___x_3030_);
lean_ctor_set(v___x_3032_, 1, v___x_3031_);
v___x_3033_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_3032_, v___y_3024_, v___y_3025_);
return v___x_3033_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed(lean_object* v_toAttributeImplCore_3034_, lean_object* v_decl_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_){
_start:
{
lean_object* v_res_3039_; 
v_res_3039_ = l_Lean_registerParametricAttributeForExt___redArg___lam__2(v_toAttributeImplCore_3034_, v_decl_3035_, v___y_3036_, v___y_3037_);
lean_dec(v___y_3037_);
lean_dec_ref(v___y_3036_);
lean_dec(v_decl_3035_);
return v_res_3039_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg(lean_object* v_impl_3040_, lean_object* v_ext_3041_){
_start:
{
lean_object* v_toAttributeImplCore_3043_; lean_object* v_getParam_3044_; lean_object* v_afterSet_3045_; uint8_t v_preserveOrder_3046_; lean_object* v___f_3047_; lean_object* v___f_3048_; lean_object* v___f_3049_; lean_object* v_attrImpl_3050_; lean_object* v___x_3051_; 
v_toAttributeImplCore_3043_ = lean_ctor_get(v_impl_3040_, 0);
lean_inc_ref_n(v_toAttributeImplCore_3043_, 3);
v_getParam_3044_ = lean_ctor_get(v_impl_3040_, 1);
lean_inc_ref(v_getParam_3044_);
v_afterSet_3045_ = lean_ctor_get(v_impl_3040_, 2);
lean_inc_ref(v_afterSet_3045_);
v_preserveOrder_3046_ = lean_ctor_get_uint8(v_impl_3040_, sizeof(void*)*4);
lean_dec_ref(v_impl_3040_);
v___f_3047_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
lean_inc_ref(v_ext_3041_);
v___f_3048_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_3048_, 0, v_afterSet_3045_);
lean_closure_set(v___f_3048_, 1, v_getParam_3044_);
lean_closure_set(v___f_3048_, 2, v_ext_3041_);
lean_closure_set(v___f_3048_, 3, v_toAttributeImplCore_3043_);
v___f_3049_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed), 5, 1);
lean_closure_set(v___f_3049_, 0, v_toAttributeImplCore_3043_);
v_attrImpl_3050_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_attrImpl_3050_, 0, v_toAttributeImplCore_3043_);
lean_ctor_set(v_attrImpl_3050_, 1, v___f_3048_);
lean_ctor_set(v_attrImpl_3050_, 2, v___f_3049_);
lean_ctor_set(v_attrImpl_3050_, 3, v___f_3047_);
lean_inc_ref(v_attrImpl_3050_);
v___x_3051_ = l_Lean_registerBuiltinAttribute(v_attrImpl_3050_);
if (lean_obj_tag(v___x_3051_) == 0)
{
lean_object* v___x_3053_; uint8_t v_isShared_3054_; uint8_t v_isSharedCheck_3059_; 
v_isSharedCheck_3059_ = !lean_is_exclusive(v___x_3051_);
if (v_isSharedCheck_3059_ == 0)
{
lean_object* v_unused_3060_; 
v_unused_3060_ = lean_ctor_get(v___x_3051_, 0);
lean_dec(v_unused_3060_);
v___x_3053_ = v___x_3051_;
v_isShared_3054_ = v_isSharedCheck_3059_;
goto v_resetjp_3052_;
}
else
{
lean_dec(v___x_3051_);
v___x_3053_ = lean_box(0);
v_isShared_3054_ = v_isSharedCheck_3059_;
goto v_resetjp_3052_;
}
v_resetjp_3052_:
{
lean_object* v___x_3055_; lean_object* v___x_3057_; 
v___x_3055_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3055_, 0, v_attrImpl_3050_);
lean_ctor_set(v___x_3055_, 1, v_ext_3041_);
lean_ctor_set_uint8(v___x_3055_, sizeof(void*)*2, v_preserveOrder_3046_);
if (v_isShared_3054_ == 0)
{
lean_ctor_set(v___x_3053_, 0, v___x_3055_);
v___x_3057_ = v___x_3053_;
goto v_reusejp_3056_;
}
else
{
lean_object* v_reuseFailAlloc_3058_; 
v_reuseFailAlloc_3058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3058_, 0, v___x_3055_);
v___x_3057_ = v_reuseFailAlloc_3058_;
goto v_reusejp_3056_;
}
v_reusejp_3056_:
{
return v___x_3057_;
}
}
}
else
{
lean_object* v_a_3061_; lean_object* v___x_3063_; uint8_t v_isShared_3064_; uint8_t v_isSharedCheck_3068_; 
lean_dec_ref_known(v_attrImpl_3050_, 4);
lean_dec_ref(v_ext_3041_);
v_a_3061_ = lean_ctor_get(v___x_3051_, 0);
v_isSharedCheck_3068_ = !lean_is_exclusive(v___x_3051_);
if (v_isSharedCheck_3068_ == 0)
{
v___x_3063_ = v___x_3051_;
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
else
{
lean_inc(v_a_3061_);
lean_dec(v___x_3051_);
v___x_3063_ = lean_box(0);
v_isShared_3064_ = v_isSharedCheck_3068_;
goto v_resetjp_3062_;
}
v_resetjp_3062_:
{
lean_object* v___x_3066_; 
if (v_isShared_3064_ == 0)
{
v___x_3066_ = v___x_3063_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v_a_3061_);
v___x_3066_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
return v___x_3066_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___boxed(lean_object* v_impl_3069_, lean_object* v_ext_3070_, lean_object* v_a_3071_){
_start:
{
lean_object* v_res_3072_; 
v_res_3072_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3069_, v_ext_3070_);
return v_res_3072_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt(lean_object* v_00_u03b1_3073_, lean_object* v_impl_3074_, lean_object* v_ext_3075_){
_start:
{
lean_object* v___x_3077_; 
v___x_3077_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3074_, v_ext_3075_);
return v___x_3077_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___boxed(lean_object* v_00_u03b1_3078_, lean_object* v_impl_3079_, lean_object* v_ext_3080_, lean_object* v_a_3081_){
_start:
{
lean_object* v_res_3082_; 
v_res_3082_ = l_Lean_registerParametricAttributeForExt(v_00_u03b1_3078_, v_impl_3079_, v_ext_3080_);
return v_res_3082_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg(lean_object* v_impl_3083_){
_start:
{
lean_object* v_toAttributeImplCore_3085_; uint8_t v_preserveOrder_3086_; lean_object* v_filterExport_3087_; lean_object* v_ref_3088_; uint8_t v___x_3089_; lean_object* v___x_3090_; 
v_toAttributeImplCore_3085_ = lean_ctor_get(v_impl_3083_, 0);
v_preserveOrder_3086_ = lean_ctor_get_uint8(v_impl_3083_, sizeof(void*)*4);
v_filterExport_3087_ = lean_ctor_get(v_impl_3083_, 3);
v_ref_3088_ = lean_ctor_get(v_toAttributeImplCore_3085_, 0);
v___x_3089_ = 0;
lean_inc_ref(v_filterExport_3087_);
lean_inc(v_ref_3088_);
v___x_3090_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_3088_, v_preserveOrder_3086_, v_filterExport_3087_, v___x_3089_);
if (lean_obj_tag(v___x_3090_) == 0)
{
lean_object* v_a_3091_; lean_object* v___x_3092_; 
v_a_3091_ = lean_ctor_get(v___x_3090_, 0);
lean_inc(v_a_3091_);
lean_dec_ref_known(v___x_3090_, 1);
v___x_3092_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3083_, v_a_3091_);
return v___x_3092_;
}
else
{
lean_object* v_a_3093_; lean_object* v___x_3095_; uint8_t v_isShared_3096_; uint8_t v_isSharedCheck_3100_; 
lean_dec_ref(v_impl_3083_);
v_a_3093_ = lean_ctor_get(v___x_3090_, 0);
v_isSharedCheck_3100_ = !lean_is_exclusive(v___x_3090_);
if (v_isSharedCheck_3100_ == 0)
{
v___x_3095_ = v___x_3090_;
v_isShared_3096_ = v_isSharedCheck_3100_;
goto v_resetjp_3094_;
}
else
{
lean_inc(v_a_3093_);
lean_dec(v___x_3090_);
v___x_3095_ = lean_box(0);
v_isShared_3096_ = v_isSharedCheck_3100_;
goto v_resetjp_3094_;
}
v_resetjp_3094_:
{
lean_object* v___x_3098_; 
if (v_isShared_3096_ == 0)
{
v___x_3098_ = v___x_3095_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3099_; 
v_reuseFailAlloc_3099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3099_, 0, v_a_3093_);
v___x_3098_ = v_reuseFailAlloc_3099_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
return v___x_3098_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg___boxed(lean_object* v_impl_3101_, lean_object* v_a_3102_){
_start:
{
lean_object* v_res_3103_; 
v_res_3103_ = l_Lean_registerParametricAttribute___redArg(v_impl_3101_);
return v_res_3103_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute(lean_object* v_00_u03b1_3104_, lean_object* v_impl_3105_){
_start:
{
lean_object* v___x_3107_; 
v___x_3107_ = l_Lean_registerParametricAttribute___redArg(v_impl_3105_);
return v___x_3107_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___boxed(lean_object* v_00_u03b1_3108_, lean_object* v_impl_3109_, lean_object* v_a_3110_){
_start:
{
lean_object* v_res_3111_; 
v_res_3111_ = l_Lean_registerParametricAttribute(v_00_u03b1_3108_, v_impl_3109_);
return v_res_3111_;
}
}
static lean_object* _init_l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1(void){
_start:
{
lean_object* v___x_3115_; lean_object* v___x_3116_; 
v___x_3115_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0));
v___x_3116_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_3115_);
return v___x_3116_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(lean_object* v_inst_3119_, lean_object* v_ext_3120_, uint8_t v_preserveOrder_3121_, lean_object* v_env_3122_, lean_object* v_decl_3123_, lean_object* v_modIdx_x3f_3124_){
_start:
{
lean_object* v___y_3126_; lean_object* v___x_3137_; 
v___x_3137_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0));
if (lean_obj_tag(v_modIdx_x3f_3124_) == 0)
{
lean_object* v_toEnvExtension_3138_; lean_object* v_asyncMode_3139_; lean_object* v___x_3140_; uint8_t v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v_state_3144_; lean_object* v_snd_3145_; lean_object* v___x_3146_; 
lean_dec(v_inst_3119_);
v_toEnvExtension_3138_ = lean_ctor_get(v_ext_3120_, 0);
v_asyncMode_3139_ = lean_ctor_get(v_toEnvExtension_3138_, 2);
v___x_3140_ = lean_box(0);
v___x_3141_ = 0;
v___x_3142_ = lean_obj_once(&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1, &l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1_once, _init_l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1);
v___x_3143_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3142_, v_toEnvExtension_3138_, v_env_3122_, v_asyncMode_3139_, v___x_3140_, v___x_3141_);
v_state_3144_ = lean_ctor_get(v___x_3143_, 1);
lean_inc(v_state_3144_);
lean_dec(v___x_3143_);
v_snd_3145_ = lean_ctor_get(v_state_3144_, 1);
lean_inc(v_snd_3145_);
lean_dec(v_state_3144_);
v___x_3146_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_3145_, v_decl_3123_);
lean_dec(v_decl_3123_);
lean_dec(v_snd_3145_);
return v___x_3146_;
}
else
{
if (v_preserveOrder_3121_ == 0)
{
lean_object* v_val_3147_; uint8_t v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; uint8_t v___x_3152_; 
v_val_3147_ = lean_ctor_get(v_modIdx_x3f_3124_, 0);
v___x_3148_ = 0;
v___x_3149_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3137_, v_ext_3120_, v_env_3122_, v_val_3147_, v___x_3148_);
v___x_3150_ = lean_unsigned_to_nat(0u);
v___x_3151_ = lean_array_get_size(v___x_3149_);
v___x_3152_ = lean_nat_dec_lt(v___x_3150_, v___x_3151_);
if (v___x_3152_ == 0)
{
lean_object* v___x_3153_; 
lean_dec_ref(v___x_3149_);
lean_dec(v_decl_3123_);
lean_dec(v_inst_3119_);
v___x_3153_ = lean_box(0);
return v___x_3153_;
}
else
{
lean_object* v___x_3154_; lean_object* v___x_3155_; uint8_t v___x_3156_; 
v___x_3154_ = lean_unsigned_to_nat(1u);
v___x_3155_ = lean_nat_sub(v___x_3151_, v___x_3154_);
v___x_3156_ = lean_nat_dec_le(v___x_3150_, v___x_3155_);
if (v___x_3156_ == 0)
{
lean_object* v___x_3157_; 
lean_dec(v___x_3155_);
lean_dec_ref(v___x_3149_);
lean_dec(v_decl_3123_);
lean_dec(v_inst_3119_);
v___x_3157_ = lean_box(0);
return v___x_3157_;
}
else
{
lean_object* v___f_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; 
v___f_3158_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2));
v___x_3159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3159_, 0, v_decl_3123_);
lean_ctor_set(v___x_3159_, 1, v_inst_3119_);
v___x_3160_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__3));
v___x_3161_ = l_Array_binSearchAux___redArg(v___f_3158_, v___x_3160_, v___x_3149_, v___x_3159_, v___x_3150_, v___x_3155_);
lean_dec_ref(v___x_3149_);
v___y_3126_ = v___x_3161_;
goto v___jp_3125_;
}
}
}
else
{
lean_object* v_val_3162_; uint8_t v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; 
lean_dec(v_inst_3119_);
v_val_3162_ = lean_ctor_get(v_modIdx_x3f_3124_, 0);
v___x_3163_ = 0;
v___x_3164_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3137_, v_ext_3120_, v_env_3122_, v_val_3162_, v___x_3163_);
v___x_3165_ = l_Lean_findByName_x3f___redArg(v___x_3164_, v_decl_3123_);
lean_dec(v_decl_3123_);
lean_dec_ref(v___x_3164_);
v___y_3126_ = v___x_3165_;
goto v___jp_3125_;
}
}
v___jp_3125_:
{
if (lean_obj_tag(v___y_3126_) == 0)
{
lean_object* v___x_3127_; 
v___x_3127_ = lean_box(0);
return v___x_3127_;
}
else
{
lean_object* v_val_3128_; lean_object* v___x_3130_; uint8_t v_isShared_3131_; uint8_t v_isSharedCheck_3136_; 
v_val_3128_ = lean_ctor_get(v___y_3126_, 0);
v_isSharedCheck_3136_ = !lean_is_exclusive(v___y_3126_);
if (v_isSharedCheck_3136_ == 0)
{
v___x_3130_ = v___y_3126_;
v_isShared_3131_ = v_isSharedCheck_3136_;
goto v_resetjp_3129_;
}
else
{
lean_inc(v_val_3128_);
lean_dec(v___y_3126_);
v___x_3130_ = lean_box(0);
v_isShared_3131_ = v_isSharedCheck_3136_;
goto v_resetjp_3129_;
}
v_resetjp_3129_:
{
lean_object* v_snd_3132_; lean_object* v___x_3134_; 
v_snd_3132_ = lean_ctor_get(v_val_3128_, 1);
lean_inc(v_snd_3132_);
lean_dec(v_val_3128_);
if (v_isShared_3131_ == 0)
{
lean_ctor_set(v___x_3130_, 0, v_snd_3132_);
v___x_3134_ = v___x_3130_;
goto v_reusejp_3133_;
}
else
{
lean_object* v_reuseFailAlloc_3135_; 
v_reuseFailAlloc_3135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3135_, 0, v_snd_3132_);
v___x_3134_ = v_reuseFailAlloc_3135_;
goto v_reusejp_3133_;
}
v_reusejp_3133_:
{
return v___x_3134_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___boxed(lean_object* v_inst_3166_, lean_object* v_ext_3167_, lean_object* v_preserveOrder_3168_, lean_object* v_env_3169_, lean_object* v_decl_3170_, lean_object* v_modIdx_x3f_3171_){
_start:
{
uint8_t v_preserveOrder_boxed_3172_; lean_object* v_res_3173_; 
v_preserveOrder_boxed_3172_ = lean_unbox(v_preserveOrder_3168_);
v_res_3173_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3166_, v_ext_3167_, v_preserveOrder_boxed_3172_, v_env_3169_, v_decl_3170_, v_modIdx_x3f_3171_);
lean_dec(v_modIdx_x3f_3171_);
lean_dec_ref(v_env_3169_);
lean_dec_ref(v_ext_3167_);
return v_res_3173_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f(lean_object* v_00_u03b1_3174_, lean_object* v_inst_3175_, lean_object* v_ext_3176_, uint8_t v_preserveOrder_3177_, lean_object* v_env_3178_, lean_object* v_decl_3179_, lean_object* v_modIdx_x3f_3180_){
_start:
{
lean_object* v___x_3181_; 
v___x_3181_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3175_, v_ext_3176_, v_preserveOrder_3177_, v_env_3178_, v_decl_3179_, v_modIdx_x3f_3180_);
return v___x_3181_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___boxed(lean_object* v_00_u03b1_3182_, lean_object* v_inst_3183_, lean_object* v_ext_3184_, lean_object* v_preserveOrder_3185_, lean_object* v_env_3186_, lean_object* v_decl_3187_, lean_object* v_modIdx_x3f_3188_){
_start:
{
uint8_t v_preserveOrder_boxed_3189_; lean_object* v_res_3190_; 
v_preserveOrder_boxed_3189_ = lean_unbox(v_preserveOrder_3185_);
v_res_3190_ = l_Lean_ParametricAttribute_getParamFromExt_x3f(v_00_u03b1_3182_, v_inst_3183_, v_ext_3184_, v_preserveOrder_boxed_3189_, v_env_3186_, v_decl_3187_, v_modIdx_x3f_3188_);
lean_dec(v_modIdx_x3f_3188_);
lean_dec_ref(v_env_3186_);
lean_dec_ref(v_ext_3184_);
return v_res_3190_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object* v_inst_3191_, lean_object* v_attr_3192_, lean_object* v_env_3193_, lean_object* v_decl_3194_, lean_object* v_modIdx_x3f_3195_){
_start:
{
lean_object* v_ext_3196_; uint8_t v_preserveOrder_3197_; lean_object* v___x_3198_; 
v_ext_3196_ = lean_ctor_get(v_attr_3192_, 1);
v_preserveOrder_3197_ = lean_ctor_get_uint8(v_attr_3192_, sizeof(void*)*2);
v___x_3198_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3191_, v_ext_3196_, v_preserveOrder_3197_, v_env_3193_, v_decl_3194_, v_modIdx_x3f_3195_);
return v___x_3198_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg___boxed(lean_object* v_inst_3199_, lean_object* v_attr_3200_, lean_object* v_env_3201_, lean_object* v_decl_3202_, lean_object* v_modIdx_x3f_3203_){
_start:
{
lean_object* v_res_3204_; 
v_res_3204_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v_inst_3199_, v_attr_3200_, v_env_3201_, v_decl_3202_, v_modIdx_x3f_3203_);
lean_dec(v_modIdx_x3f_3203_);
lean_dec_ref(v_env_3201_);
lean_dec_ref(v_attr_3200_);
return v_res_3204_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f(lean_object* v_00_u03b1_3205_, lean_object* v_inst_3206_, lean_object* v_attr_3207_, lean_object* v_env_3208_, lean_object* v_decl_3209_, lean_object* v_modIdx_x3f_3210_){
_start:
{
lean_object* v___x_3211_; 
v___x_3211_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v_inst_3206_, v_attr_3207_, v_env_3208_, v_decl_3209_, v_modIdx_x3f_3210_);
return v___x_3211_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___boxed(lean_object* v_00_u03b1_3212_, lean_object* v_inst_3213_, lean_object* v_attr_3214_, lean_object* v_env_3215_, lean_object* v_decl_3216_, lean_object* v_modIdx_x3f_3217_){
_start:
{
lean_object* v_res_3218_; 
v_res_3218_ = l_Lean_ParametricAttribute_getParam_x3f(v_00_u03b1_3212_, v_inst_3213_, v_attr_3214_, v_env_3215_, v_decl_3216_, v_modIdx_x3f_3217_);
lean_dec(v_modIdx_x3f_3217_);
lean_dec_ref(v_env_3215_);
lean_dec_ref(v_attr_3214_);
return v_res_3218_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt___redArg(lean_object* v_ext_3223_, lean_object* v_attr_3224_, lean_object* v_env_3225_, lean_object* v_decl_3226_, lean_object* v_param_3227_){
_start:
{
lean_object* v___x_3228_; 
v___x_3228_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3225_, v_decl_3226_);
if (lean_obj_tag(v___x_3228_) == 0)
{
lean_object* v_toEnvExtension_3229_; lean_object* v_addEntryFn_3230_; lean_object* v_asyncMode_3231_; uint8_t v_logWrites_3232_; uint8_t v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v_state_3237_; lean_object* v_snd_3238_; lean_object* v___x_3240_; uint8_t v_isShared_3241_; uint8_t v_isSharedCheck_3273_; 
v_toEnvExtension_3229_ = lean_ctor_get(v_ext_3223_, 0);
lean_inc_ref(v_toEnvExtension_3229_);
v_addEntryFn_3230_ = lean_ctor_get(v_ext_3223_, 3);
lean_inc(v_addEntryFn_3230_);
lean_dec_ref(v_ext_3223_);
v_asyncMode_3231_ = lean_ctor_get(v_toEnvExtension_3229_, 2);
lean_inc(v_asyncMode_3231_);
v_logWrites_3232_ = lean_ctor_get_uint8(v_toEnvExtension_3229_, sizeof(void*)*6);
v___x_3233_ = 0;
v___x_3234_ = lean_box(0);
v___x_3235_ = lean_obj_once(&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1, &l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1_once, _init_l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1);
v___x_3236_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3235_, v_toEnvExtension_3229_, v_env_3225_, v_asyncMode_3231_, v___x_3234_, v___x_3233_);
v_state_3237_ = lean_ctor_get(v___x_3236_, 1);
lean_inc(v_state_3237_);
lean_dec(v___x_3236_);
v_snd_3238_ = lean_ctor_get(v_state_3237_, 1);
v_isSharedCheck_3273_ = !lean_is_exclusive(v_state_3237_);
if (v_isSharedCheck_3273_ == 0)
{
lean_object* v_unused_3274_; 
v_unused_3274_ = lean_ctor_get(v_state_3237_, 0);
lean_dec(v_unused_3274_);
v___x_3240_ = v_state_3237_;
v_isShared_3241_ = v_isSharedCheck_3273_;
goto v_resetjp_3239_;
}
else
{
lean_inc(v_snd_3238_);
lean_dec(v_state_3237_);
v___x_3240_ = lean_box(0);
v_isShared_3241_ = v_isSharedCheck_3273_;
goto v_resetjp_3239_;
}
v_resetjp_3239_:
{
lean_object* v___x_3242_; 
v___x_3242_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_3238_, v_decl_3226_);
lean_dec(v_snd_3238_);
if (lean_obj_tag(v___x_3242_) == 0)
{
lean_object* v___x_3244_; 
lean_dec_ref(v_attr_3224_);
if (v_isShared_3241_ == 0)
{
lean_ctor_set(v___x_3240_, 1, v_param_3227_);
lean_ctor_set(v___x_3240_, 0, v_decl_3226_);
v___x_3244_ = v___x_3240_;
goto v_reusejp_3243_;
}
else
{
lean_object* v_reuseFailAlloc_3252_; 
v_reuseFailAlloc_3252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3252_, 0, v_decl_3226_);
lean_ctor_set(v_reuseFailAlloc_3252_, 1, v_param_3227_);
v___x_3244_ = v_reuseFailAlloc_3252_;
goto v_reusejp_3243_;
}
v_reusejp_3243_:
{
lean_object* v___f_3245_; uint8_t v___x_3246_; 
v___f_3245_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3245_, 0, v_addEntryFn_3230_);
lean_closure_set(v___f_3245_, 1, v___x_3244_);
v___x_3246_ = 1;
if (v_logWrites_3232_ == 0)
{
lean_object* v___x_3247_; lean_object* v___x_3248_; 
v___x_3247_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3229_, v_env_3225_, v___f_3245_, v_asyncMode_3231_, v___x_3234_, v___x_3246_);
lean_dec(v_asyncMode_3231_);
v___x_3248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3248_, 0, v___x_3247_);
return v___x_3248_;
}
else
{
lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; 
lean_inc_ref(v_toEnvExtension_3229_);
v___x_3249_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3229_, v_env_3225_);
lean_dec_ref(v_env_3225_);
v___x_3250_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3229_, v___x_3249_, v___f_3245_, v_asyncMode_3231_, v___x_3234_, v___x_3246_);
lean_dec(v_asyncMode_3231_);
v___x_3251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3251_, 0, v___x_3250_);
return v___x_3251_;
}
}
}
else
{
lean_object* v___x_3254_; uint8_t v_isShared_3255_; uint8_t v_isSharedCheck_3271_; 
lean_del_object(v___x_3240_);
lean_dec(v_asyncMode_3231_);
lean_dec(v_addEntryFn_3230_);
lean_dec_ref(v_toEnvExtension_3229_);
lean_dec(v_param_3227_);
lean_dec_ref(v_env_3225_);
v_isSharedCheck_3271_ = !lean_is_exclusive(v___x_3242_);
if (v_isSharedCheck_3271_ == 0)
{
lean_object* v_unused_3272_; 
v_unused_3272_ = lean_ctor_get(v___x_3242_, 0);
lean_dec(v_unused_3272_);
v___x_3254_ = v___x_3242_;
v_isShared_3255_ = v_isSharedCheck_3271_;
goto v_resetjp_3253_;
}
else
{
lean_dec(v___x_3242_);
v___x_3254_ = lean_box(0);
v_isShared_3255_ = v_isSharedCheck_3271_;
goto v_resetjp_3253_;
}
v_resetjp_3253_:
{
lean_object* v_toAttributeImplCore_3256_; lean_object* v_name_3257_; uint8_t v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3269_; 
v_toAttributeImplCore_3256_ = lean_ctor_get(v_attr_3224_, 0);
lean_inc_ref(v_toAttributeImplCore_3256_);
lean_dec_ref(v_attr_3224_);
v_name_3257_ = lean_ctor_get(v_toAttributeImplCore_3256_, 1);
lean_inc(v_name_3257_);
lean_dec_ref(v_toAttributeImplCore_3256_);
v___x_3258_ = 1;
v___x_3259_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0));
v___x_3260_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3257_, v___x_3258_);
v___x_3261_ = lean_string_append(v___x_3259_, v___x_3260_);
lean_dec_ref(v___x_3260_);
v___x_3262_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1));
v___x_3263_ = lean_string_append(v___x_3261_, v___x_3262_);
v___x_3264_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3226_, v___x_3258_);
v___x_3265_ = lean_string_append(v___x_3263_, v___x_3264_);
lean_dec_ref(v___x_3264_);
v___x_3266_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__2));
v___x_3267_ = lean_string_append(v___x_3265_, v___x_3266_);
if (v_isShared_3255_ == 0)
{
lean_ctor_set_tag(v___x_3254_, 0);
lean_ctor_set(v___x_3254_, 0, v___x_3267_);
v___x_3269_ = v___x_3254_;
goto v_reusejp_3268_;
}
else
{
lean_object* v_reuseFailAlloc_3270_; 
v_reuseFailAlloc_3270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3270_, 0, v___x_3267_);
v___x_3269_ = v_reuseFailAlloc_3270_;
goto v_reusejp_3268_;
}
v_reusejp_3268_:
{
return v___x_3269_;
}
}
}
}
}
else
{
lean_object* v___x_3276_; uint8_t v_isShared_3277_; uint8_t v_isSharedCheck_3293_; 
lean_dec(v_param_3227_);
lean_dec_ref(v_env_3225_);
lean_dec_ref(v_ext_3223_);
v_isSharedCheck_3293_ = !lean_is_exclusive(v___x_3228_);
if (v_isSharedCheck_3293_ == 0)
{
lean_object* v_unused_3294_; 
v_unused_3294_ = lean_ctor_get(v___x_3228_, 0);
lean_dec(v_unused_3294_);
v___x_3276_ = v___x_3228_;
v_isShared_3277_ = v_isSharedCheck_3293_;
goto v_resetjp_3275_;
}
else
{
lean_dec(v___x_3228_);
v___x_3276_ = lean_box(0);
v_isShared_3277_ = v_isSharedCheck_3293_;
goto v_resetjp_3275_;
}
v_resetjp_3275_:
{
lean_object* v_toAttributeImplCore_3278_; lean_object* v_name_3279_; uint8_t v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; lean_object* v___x_3291_; 
v_toAttributeImplCore_3278_ = lean_ctor_get(v_attr_3224_, 0);
lean_inc_ref(v_toAttributeImplCore_3278_);
lean_dec_ref(v_attr_3224_);
v_name_3279_ = lean_ctor_get(v_toAttributeImplCore_3278_, 1);
lean_inc(v_name_3279_);
lean_dec_ref(v_toAttributeImplCore_3278_);
v___x_3280_ = 1;
v___x_3281_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0));
v___x_3282_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3279_, v___x_3280_);
v___x_3283_ = lean_string_append(v___x_3281_, v___x_3282_);
lean_dec_ref(v___x_3282_);
v___x_3284_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1));
v___x_3285_ = lean_string_append(v___x_3283_, v___x_3284_);
v___x_3286_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3226_, v___x_3280_);
v___x_3287_ = lean_string_append(v___x_3285_, v___x_3286_);
lean_dec_ref(v___x_3286_);
v___x_3288_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__3));
v___x_3289_ = lean_string_append(v___x_3287_, v___x_3288_);
if (v_isShared_3277_ == 0)
{
lean_ctor_set_tag(v___x_3276_, 0);
lean_ctor_set(v___x_3276_, 0, v___x_3289_);
v___x_3291_ = v___x_3276_;
goto v_reusejp_3290_;
}
else
{
lean_object* v_reuseFailAlloc_3292_; 
v_reuseFailAlloc_3292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3292_, 0, v___x_3289_);
v___x_3291_ = v_reuseFailAlloc_3292_;
goto v_reusejp_3290_;
}
v_reusejp_3290_:
{
return v___x_3291_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt(lean_object* v_00_u03b1_3295_, lean_object* v_ext_3296_, lean_object* v_attr_3297_, lean_object* v_env_3298_, lean_object* v_decl_3299_, lean_object* v_param_3300_){
_start:
{
lean_object* v___x_3301_; 
v___x_3301_ = l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3296_, v_attr_3297_, v_env_3298_, v_decl_3299_, v_param_3300_);
return v___x_3301_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam___redArg(lean_object* v_attr_3302_, lean_object* v_env_3303_, lean_object* v_decl_3304_, lean_object* v_param_3305_){
_start:
{
lean_object* v_attr_3306_; lean_object* v_ext_3307_; lean_object* v___x_3308_; 
v_attr_3306_ = lean_ctor_get(v_attr_3302_, 0);
lean_inc_ref(v_attr_3306_);
v_ext_3307_ = lean_ctor_get(v_attr_3302_, 1);
lean_inc_ref(v_ext_3307_);
lean_dec_ref(v_attr_3302_);
v___x_3308_ = l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3307_, v_attr_3306_, v_env_3303_, v_decl_3304_, v_param_3305_);
return v___x_3308_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam(lean_object* v_00_u03b1_3309_, lean_object* v_attr_3310_, lean_object* v_env_3311_, lean_object* v_decl_3312_, lean_object* v_param_3313_){
_start:
{
lean_object* v___x_3314_; 
v___x_3314_ = l_Lean_ParametricAttribute_setParam___redArg(v_attr_3310_, v_env_3311_, v_decl_3312_, v_param_3313_);
return v___x_3314_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(lean_object* v_x_3315_, lean_object* v___y_3316_){
_start:
{
lean_object* v___x_3318_; lean_object* v___x_3319_; 
v___x_3318_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_3319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3319_, 0, v___x_3318_);
return v___x_3319_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0___boxed(lean_object* v_x_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_){
_start:
{
lean_object* v_res_3323_; 
v_res_3323_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(v_x_3320_, v___y_3321_);
lean_dec_ref(v___y_3321_);
lean_dec_ref(v_x_3320_);
return v_res_3323_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(lean_object* v_s_3324_, lean_object* v_x_3325_){
_start:
{
lean_inc(v_s_3324_);
return v_s_3324_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1___boxed(lean_object* v_s_3326_, lean_object* v_x_3327_){
_start:
{
lean_object* v_res_3328_; 
v_res_3328_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(v_s_3326_, v_x_3327_);
lean_dec_ref(v_x_3327_);
lean_dec(v_s_3326_);
return v_res_3328_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(lean_object* v_x_3329_, lean_object* v_x_3330_){
_start:
{
lean_object* v___x_3331_; 
v___x_3331_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1));
return v___x_3331_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2___boxed(lean_object* v_x_3332_, lean_object* v_x_3333_){
_start:
{
lean_object* v_res_3334_; 
v_res_3334_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(v_x_3332_, v_x_3333_);
lean_dec(v_x_3333_);
lean_dec_ref(v_x_3332_);
return v_res_3334_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3(void){
_start:
{
lean_object* v___f_3338_; lean_object* v___f_3339_; lean_object* v___f_3340_; lean_object* v___f_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; 
v___f_3338_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__3));
v___f_3339_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__2));
v___f_3340_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__1));
v___f_3341_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__0));
v___x_3342_ = lean_box(0);
v___x_3343_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_3344_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3344_, 0, v___x_3343_);
lean_ctor_set(v___x_3344_, 1, v___x_3342_);
lean_ctor_set(v___x_3344_, 2, v___f_3341_);
lean_ctor_set(v___x_3344_, 3, v___f_3340_);
lean_ctor_set(v___x_3344_, 4, v___f_3339_);
lean_ctor_set(v___x_3344_, 5, v___f_3338_);
return v___x_3344_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; 
v___x_3345_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3, &l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3_once, _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3);
v___x_3346_ = lean_box(0);
v___x_3347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3347_, 0, v___x_3346_);
lean_ctor_set(v___x_3347_, 1, v___x_3345_);
return v___x_3347_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg(){
_start:
{
lean_object* v___x_3349_; 
v___x_3349_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4, &l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4_once, _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4);
return v___x_3349_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___boxed(lean_object* v___dummy_3350_){
_start:
{
lean_object* v_res_3351_; 
v_res_3351_ = l_Lean_instInhabitedEnumAttributes_default___redArg();
return v_res_3351_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___closed__0(void){
_start:
{
lean_object* v___x_3352_; 
v___x_3352_ = l_Lean_instInhabitedEnumAttributes_default___redArg();
return v___x_3352_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default(lean_object* v_00_u03b1_3353_){
_start:
{
lean_object* v___x_3354_; 
v___x_3354_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3354_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg(){
_start:
{
lean_object* v___x_3356_; 
v___x_3356_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3356_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg___boxed(lean_object* v___dummy_3357_){
_start:
{
lean_object* v_res_3358_; 
v_res_3358_ = l_Lean_instInhabitedEnumAttributes___redArg();
return v_res_3358_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes(lean_object* v_a_3359_){
_start:
{
lean_object* v___x_3360_; 
v___x_3360_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3360_;
}
}
static lean_object* _init_l_Lean_registerEnumAttributes___auto__1(void){
_start:
{
lean_object* v___x_3361_; 
v___x_3361_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_3361_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0(lean_object* v_x_3362_){
_start:
{
lean_object* v___x_3363_; 
v___x_3363_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
return v___x_3363_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0___boxed(lean_object* v_x_3364_){
_start:
{
lean_object* v_res_3365_; 
v_res_3365_ = l_Lean_registerEnumAttributes___redArg___lam__0(v_x_3364_);
lean_dec(v_x_3364_);
return v_res_3365_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(lean_object* v_newState_3366_, lean_object* v_x_3367_, lean_object* v_x_3368_){
_start:
{
if (lean_obj_tag(v_x_3368_) == 0)
{
return v_x_3367_;
}
else
{
lean_object* v_head_3369_; lean_object* v_tail_3370_; lean_object* v___x_3371_; 
v_head_3369_ = lean_ctor_get(v_x_3368_, 0);
lean_inc(v_head_3369_);
v_tail_3370_ = lean_ctor_get(v_x_3368_, 1);
lean_inc(v_tail_3370_);
lean_dec_ref_known(v_x_3368_, 2);
v___x_3371_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_newState_3366_, v_head_3369_);
if (lean_obj_tag(v___x_3371_) == 1)
{
lean_object* v_val_3372_; lean_object* v___x_3373_; 
v_val_3372_ = lean_ctor_get(v___x_3371_, 0);
lean_inc(v_val_3372_);
lean_dec_ref_known(v___x_3371_, 1);
v___x_3373_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_head_3369_, v_val_3372_, v_x_3367_);
v_x_3367_ = v___x_3373_;
v_x_3368_ = v_tail_3370_;
goto _start;
}
else
{
lean_dec(v___x_3371_);
lean_dec(v_head_3369_);
v_x_3368_ = v_tail_3370_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg___boxed(lean_object* v_newState_3376_, lean_object* v_x_3377_, lean_object* v_x_3378_){
_start:
{
lean_object* v_res_3379_; 
v_res_3379_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3376_, v_x_3377_, v_x_3378_);
lean_dec(v_newState_3376_);
return v_res_3379_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1(lean_object* v_x_3380_, lean_object* v_newState_3381_, lean_object* v_consts_3382_, lean_object* v_st_3383_){
_start:
{
lean_object* v___x_3384_; 
v___x_3384_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3381_, v_st_3383_, v_consts_3382_);
return v___x_3384_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1___boxed(lean_object* v_x_3385_, lean_object* v_newState_3386_, lean_object* v_consts_3387_, lean_object* v_st_3388_){
_start:
{
lean_object* v_res_3389_; 
v_res_3389_ = l_Lean_registerEnumAttributes___redArg___lam__1(v_x_3385_, v_newState_3386_, v_consts_3387_, v_st_3388_);
lean_dec(v_newState_3386_);
lean_dec(v_x_3385_);
return v_res_3389_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2(lean_object* v_s_3399_){
_start:
{
lean_object* v___x_3400_; lean_object* v___y_3402_; 
v___x_3400_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___lam__2___closed__3));
if (lean_obj_tag(v_s_3399_) == 0)
{
lean_object* v_size_3406_; 
v_size_3406_ = lean_ctor_get(v_s_3399_, 0);
v___y_3402_ = v_size_3406_;
goto v___jp_3401_;
}
else
{
lean_object* v___x_3407_; 
v___x_3407_ = lean_unsigned_to_nat(0u);
v___y_3402_ = v___x_3407_;
goto v___jp_3401_;
}
v___jp_3401_:
{
lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; 
v___x_3403_ = l_Nat_reprFast(v___y_3402_);
v___x_3404_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3404_, 0, v___x_3403_);
v___x_3405_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3405_, 0, v___x_3400_);
lean_ctor_set(v___x_3405_, 1, v___x_3404_);
return v___x_3405_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2___boxed(lean_object* v_s_3408_){
_start:
{
lean_object* v_res_3409_; 
v_res_3409_ = l_Lean_registerEnumAttributes___redArg___lam__2(v_s_3408_);
lean_dec(v_s_3408_);
return v_res_3409_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(lean_object* v_env_3410_, lean_object* v_as_3411_, size_t v_i_3412_, size_t v_stop_3413_, lean_object* v_b_3414_){
_start:
{
lean_object* v___y_3416_; uint8_t v___x_3420_; 
v___x_3420_ = lean_usize_dec_eq(v_i_3412_, v_stop_3413_);
if (v___x_3420_ == 0)
{
lean_object* v___x_3421_; lean_object* v_fst_3422_; uint8_t v___x_3423_; lean_object* v___x_3424_; uint8_t v___x_3425_; 
v___x_3421_ = lean_array_uget_borrowed(v_as_3411_, v_i_3412_);
v_fst_3422_ = lean_ctor_get(v___x_3421_, 0);
v___x_3423_ = 1;
lean_inc_ref(v_env_3410_);
v___x_3424_ = l_Lean_Environment_setExporting(v_env_3410_, v___x_3423_);
v___x_3425_ = l_Lean_Environment_contains(v___x_3424_, v_fst_3422_, v___x_3423_);
lean_dec_ref(v___x_3424_);
if (v___x_3425_ == 0)
{
v___y_3416_ = v_b_3414_;
goto v___jp_3415_;
}
else
{
lean_object* v___x_3426_; 
lean_inc(v___x_3421_);
v___x_3426_ = lean_array_push(v_b_3414_, v___x_3421_);
v___y_3416_ = v___x_3426_;
goto v___jp_3415_;
}
}
else
{
lean_dec_ref(v_env_3410_);
return v_b_3414_;
}
v___jp_3415_:
{
size_t v___x_3417_; size_t v___x_3418_; 
v___x_3417_ = ((size_t)1ULL);
v___x_3418_ = lean_usize_add(v_i_3412_, v___x_3417_);
v_i_3412_ = v___x_3418_;
v_b_3414_ = v___y_3416_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg___boxed(lean_object* v_env_3427_, lean_object* v_as_3428_, lean_object* v_i_3429_, lean_object* v_stop_3430_, lean_object* v_b_3431_){
_start:
{
size_t v_i_boxed_3432_; size_t v_stop_boxed_3433_; lean_object* v_res_3434_; 
v_i_boxed_3432_ = lean_unbox_usize(v_i_3429_);
lean_dec(v_i_3429_);
v_stop_boxed_3433_ = lean_unbox_usize(v_stop_3430_);
lean_dec(v_stop_3430_);
v_res_3434_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3427_, v_as_3428_, v_i_boxed_3432_, v_stop_boxed_3433_, v_b_3431_);
lean_dec_ref(v_as_3428_);
return v_res_3434_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3(lean_object* v_env_3435_, lean_object* v_m_3436_){
_start:
{
lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___y_3440_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___y_3451_; lean_object* v___y_3452_; uint8_t v___x_3454_; 
v___x_3437_ = lean_unsigned_to_nat(0u);
v___x_3438_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_3448_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v___x_3438_, v_m_3436_);
v___x_3449_ = lean_array_get_size(v___x_3448_);
v___x_3454_ = lean_nat_dec_eq(v___x_3449_, v___x_3437_);
if (v___x_3454_ == 0)
{
lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___y_3458_; uint8_t v___x_3460_; 
v___x_3455_ = lean_unsigned_to_nat(1u);
v___x_3456_ = lean_nat_sub(v___x_3449_, v___x_3455_);
v___x_3460_ = lean_nat_dec_le(v___x_3437_, v___x_3456_);
if (v___x_3460_ == 0)
{
lean_inc(v___x_3456_);
v___y_3458_ = v___x_3456_;
goto v___jp_3457_;
}
else
{
v___y_3458_ = v___x_3437_;
goto v___jp_3457_;
}
v___jp_3457_:
{
uint8_t v___x_3459_; 
v___x_3459_ = lean_nat_dec_le(v___y_3458_, v___x_3456_);
if (v___x_3459_ == 0)
{
lean_dec(v___x_3456_);
lean_inc(v___y_3458_);
v___y_3451_ = v___y_3458_;
v___y_3452_ = v___y_3458_;
goto v___jp_3450_;
}
else
{
v___y_3451_ = v___y_3458_;
v___y_3452_ = v___x_3456_;
goto v___jp_3450_;
}
}
}
else
{
v___y_3440_ = v___x_3448_;
goto v___jp_3439_;
}
v___jp_3439_:
{
lean_object* v___x_3441_; uint8_t v___x_3442_; 
v___x_3441_ = lean_array_get_size(v___y_3440_);
v___x_3442_ = lean_nat_dec_lt(v___x_3437_, v___x_3441_);
if (v___x_3442_ == 0)
{
lean_object* v___x_3443_; 
lean_dec_ref(v_env_3435_);
v___x_3443_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3443_, 0, v___x_3438_);
lean_ctor_set(v___x_3443_, 1, v___x_3438_);
lean_ctor_set(v___x_3443_, 2, v___y_3440_);
return v___x_3443_;
}
else
{
size_t v___x_3444_; size_t v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; 
v___x_3444_ = ((size_t)0ULL);
v___x_3445_ = lean_usize_of_nat(v___x_3441_);
v___x_3446_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3435_, v___y_3440_, v___x_3444_, v___x_3445_, v___x_3438_);
lean_inc_ref(v___x_3446_);
v___x_3447_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3447_, 0, v___x_3446_);
lean_ctor_set(v___x_3447_, 1, v___x_3446_);
lean_ctor_set(v___x_3447_, 2, v___y_3440_);
return v___x_3447_;
}
}
v___jp_3450_:
{
lean_object* v___x_3453_; 
v___x_3453_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v___x_3449_, v___x_3448_, v___y_3451_, v___y_3452_);
lean_dec(v___y_3452_);
v___y_3440_ = v___x_3453_;
goto v___jp_3439_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3___boxed(lean_object* v_env_3461_, lean_object* v_m_3462_){
_start:
{
lean_object* v_res_3463_; 
v_res_3463_ = l_Lean_registerEnumAttributes___redArg___lam__3(v_env_3461_, v_m_3462_);
lean_dec(v_m_3462_);
return v_res_3463_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__4(lean_object* v_s_3464_, lean_object* v_p_3465_){
_start:
{
lean_object* v_fst_3466_; lean_object* v_snd_3467_; lean_object* v___x_3468_; 
v_fst_3466_ = lean_ctor_get(v_p_3465_, 0);
lean_inc(v_fst_3466_);
v_snd_3467_ = lean_ctor_get(v_p_3465_, 1);
lean_inc(v_snd_3467_);
lean_dec_ref(v_p_3465_);
v___x_3468_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_3466_, v_snd_3467_, v_s_3464_);
return v___x_3468_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6(lean_object* v___x_3469_, lean_object* v_x_3470_, lean_object* v_x_3471_){
_start:
{
lean_object* v___x_3473_; 
v___x_3473_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3473_, 0, v___x_3469_);
return v___x_3473_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6___boxed(lean_object* v___x_3474_, lean_object* v_x_3475_, lean_object* v_x_3476_, lean_object* v___y_3477_){
_start:
{
lean_object* v_res_3478_; 
v_res_3478_ = l_Lean_registerEnumAttributes___redArg___lam__6(v___x_3474_, v_x_3475_, v_x_3476_);
lean_dec_ref(v_x_3476_);
lean_dec_ref(v_x_3475_);
return v_res_3478_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3(lean_object* v_as_3479_){
_start:
{
if (lean_obj_tag(v_as_3479_) == 0)
{
lean_object* v___x_3481_; lean_object* v___x_3482_; 
v___x_3481_ = lean_box(0);
v___x_3482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3482_, 0, v___x_3481_);
return v___x_3482_;
}
else
{
lean_object* v_head_3483_; lean_object* v_tail_3484_; lean_object* v___x_3485_; 
v_head_3483_ = lean_ctor_get(v_as_3479_, 0);
lean_inc(v_head_3483_);
v_tail_3484_ = lean_ctor_get(v_as_3479_, 1);
lean_inc(v_tail_3484_);
lean_dec_ref_known(v_as_3479_, 2);
v___x_3485_ = l_Lean_registerBuiltinAttribute(v_head_3483_);
if (lean_obj_tag(v___x_3485_) == 0)
{
lean_dec_ref_known(v___x_3485_, 1);
v_as_3479_ = v_tail_3484_;
goto _start;
}
else
{
lean_dec(v_tail_3484_);
return v___x_3485_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3___boxed(lean_object* v_as_3487_, lean_object* v___y_3488_){
_start:
{
lean_object* v_res_3489_; 
v_res_3489_ = l_List_forM___at___00Lean_registerEnumAttributes_spec__3(v_as_3487_);
return v_res_3489_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0(lean_object* v_addEntryFn_3490_, lean_object* v___x_3491_, lean_object* v_s_3492_){
_start:
{
lean_object* v_importedEntries_3493_; lean_object* v_state_3494_; lean_object* v___x_3496_; uint8_t v_isShared_3497_; uint8_t v_isSharedCheck_3502_; 
v_importedEntries_3493_ = lean_ctor_get(v_s_3492_, 0);
v_state_3494_ = lean_ctor_get(v_s_3492_, 1);
v_isSharedCheck_3502_ = !lean_is_exclusive(v_s_3492_);
if (v_isSharedCheck_3502_ == 0)
{
v___x_3496_ = v_s_3492_;
v_isShared_3497_ = v_isSharedCheck_3502_;
goto v_resetjp_3495_;
}
else
{
lean_inc(v_state_3494_);
lean_inc(v_importedEntries_3493_);
lean_dec(v_s_3492_);
v___x_3496_ = lean_box(0);
v_isShared_3497_ = v_isSharedCheck_3502_;
goto v_resetjp_3495_;
}
v_resetjp_3495_:
{
lean_object* v_state_3498_; lean_object* v___x_3500_; 
v_state_3498_ = lean_apply_2(v_addEntryFn_3490_, v_state_3494_, v___x_3491_);
if (v_isShared_3497_ == 0)
{
lean_ctor_set(v___x_3496_, 1, v_state_3498_);
v___x_3500_ = v___x_3496_;
goto v_reusejp_3499_;
}
else
{
lean_object* v_reuseFailAlloc_3501_; 
v_reuseFailAlloc_3501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3501_, 0, v_importedEntries_3493_);
lean_ctor_set(v_reuseFailAlloc_3501_, 1, v_state_3498_);
v___x_3500_ = v_reuseFailAlloc_3501_;
goto v_reusejp_3499_;
}
v_reusejp_3499_:
{
return v___x_3500_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(lean_object* v_validate_3503_, lean_object* v_snd_3504_, lean_object* v_a_3505_, lean_object* v_fst_3506_, lean_object* v_decl_3507_, lean_object* v_stx_3508_, uint8_t v_kind_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_){
_start:
{
lean_object* v_nextMacroScope_3514_; lean_object* v_ngen_3515_; lean_object* v_auxDeclNGen_3516_; lean_object* v_traceState_3517_; lean_object* v_recordedDeps_3518_; lean_object* v_messages_3519_; lean_object* v_infoState_3520_; lean_object* v_snapshotTasks_3521_; lean_object* v___y_3522_; lean_object* v___y_3523_; lean_object* v___y_3524_; lean_object* v___y_3530_; lean_object* v___y_3531_; lean_object* v___x_3559_; 
v___x_3559_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_3508_, v___y_3510_, v___y_3511_);
if (lean_obj_tag(v___x_3559_) == 0)
{
uint8_t v___x_3560_; uint8_t v___x_3561_; 
lean_dec_ref_known(v___x_3559_, 1);
v___x_3560_ = 0;
v___x_3561_ = l_Lean_instBEqAttributeKind_beq(v_kind_3509_, v___x_3560_);
if (v___x_3561_ == 0)
{
lean_object* v___x_3562_; 
lean_dec(v_decl_3507_);
lean_dec_ref(v_a_3505_);
lean_dec(v_snd_3504_);
lean_dec_ref(v_validate_3503_);
v___x_3562_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_fst_3506_, v_kind_3509_, v___y_3510_, v___y_3511_);
return v___x_3562_;
}
else
{
goto v___jp_3554_;
}
}
else
{
lean_dec(v_decl_3507_);
lean_dec(v_fst_3506_);
lean_dec_ref(v_a_3505_);
lean_dec(v_snd_3504_);
lean_dec_ref(v_validate_3503_);
return v___x_3559_;
}
v___jp_3513_:
{
lean_object* v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; 
v___x_3525_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_3526_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3526_, 0, v___y_3524_);
lean_ctor_set(v___x_3526_, 1, v_nextMacroScope_3514_);
lean_ctor_set(v___x_3526_, 2, v_ngen_3515_);
lean_ctor_set(v___x_3526_, 3, v_auxDeclNGen_3516_);
lean_ctor_set(v___x_3526_, 4, v_traceState_3517_);
lean_ctor_set(v___x_3526_, 5, v___x_3525_);
lean_ctor_set(v___x_3526_, 6, v_recordedDeps_3518_);
lean_ctor_set(v___x_3526_, 7, v_messages_3519_);
lean_ctor_set(v___x_3526_, 8, v_infoState_3520_);
lean_ctor_set(v___x_3526_, 9, v_snapshotTasks_3521_);
v___x_3527_ = lean_st_ref_put(v___y_3522_, v___x_3526_);
v___x_3528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3528_, 0, v___y_3523_);
return v___x_3528_;
}
v___jp_3529_:
{
lean_object* v___x_3532_; 
lean_inc(v___y_3531_);
lean_inc_ref(v___y_3530_);
lean_inc(v_snd_3504_);
lean_inc(v_decl_3507_);
v___x_3532_ = lean_apply_5(v_validate_3503_, v_decl_3507_, v_snd_3504_, v___y_3530_, v___y_3531_, lean_box(0));
if (lean_obj_tag(v___x_3532_) == 0)
{
lean_object* v___x_3533_; lean_object* v_toEnvExtension_3534_; lean_object* v_env_3535_; lean_object* v_nextMacroScope_3536_; lean_object* v_ngen_3537_; lean_object* v_auxDeclNGen_3538_; lean_object* v_traceState_3539_; lean_object* v_recordedDeps_3540_; lean_object* v_messages_3541_; lean_object* v_infoState_3542_; lean_object* v_snapshotTasks_3543_; lean_object* v_addEntryFn_3544_; lean_object* v_asyncMode_3545_; uint8_t v_logWrites_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v___f_3549_; uint8_t v___x_3550_; 
lean_dec_ref_known(v___x_3532_, 1);
v___x_3533_ = lean_st_ref_take(v___y_3531_);
v_toEnvExtension_3534_ = lean_ctor_get(v_a_3505_, 0);
lean_inc_ref(v_toEnvExtension_3534_);
v_env_3535_ = lean_ctor_get(v___x_3533_, 0);
lean_inc_ref(v_env_3535_);
v_nextMacroScope_3536_ = lean_ctor_get(v___x_3533_, 1);
lean_inc(v_nextMacroScope_3536_);
v_ngen_3537_ = lean_ctor_get(v___x_3533_, 2);
lean_inc_ref(v_ngen_3537_);
v_auxDeclNGen_3538_ = lean_ctor_get(v___x_3533_, 3);
lean_inc_ref(v_auxDeclNGen_3538_);
v_traceState_3539_ = lean_ctor_get(v___x_3533_, 4);
lean_inc_ref(v_traceState_3539_);
v_recordedDeps_3540_ = lean_ctor_get(v___x_3533_, 6);
lean_inc_ref(v_recordedDeps_3540_);
v_messages_3541_ = lean_ctor_get(v___x_3533_, 7);
lean_inc_ref(v_messages_3541_);
v_infoState_3542_ = lean_ctor_get(v___x_3533_, 8);
lean_inc_ref(v_infoState_3542_);
v_snapshotTasks_3543_ = lean_ctor_get(v___x_3533_, 9);
lean_inc_ref(v_snapshotTasks_3543_);
lean_dec(v___x_3533_);
v_addEntryFn_3544_ = lean_ctor_get(v_a_3505_, 3);
lean_inc(v_addEntryFn_3544_);
lean_dec_ref(v_a_3505_);
v_asyncMode_3545_ = lean_ctor_get(v_toEnvExtension_3534_, 2);
lean_inc(v_asyncMode_3545_);
v_logWrites_3546_ = lean_ctor_get_uint8(v_toEnvExtension_3534_, sizeof(void*)*6);
v___x_3547_ = lean_box(0);
lean_inc(v_decl_3507_);
v___x_3548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3548_, 0, v_decl_3507_);
lean_ctor_set(v___x_3548_, 1, v_snd_3504_);
v___f_3549_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3549_, 0, v_addEntryFn_3544_);
lean_closure_set(v___f_3549_, 1, v___x_3548_);
v___x_3550_ = 1;
if (v_logWrites_3546_ == 0)
{
lean_object* v___x_3551_; 
v___x_3551_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3534_, v_env_3535_, v___f_3549_, v_asyncMode_3545_, v_decl_3507_, v___x_3550_);
lean_dec(v_asyncMode_3545_);
v_nextMacroScope_3514_ = v_nextMacroScope_3536_;
v_ngen_3515_ = v_ngen_3537_;
v_auxDeclNGen_3516_ = v_auxDeclNGen_3538_;
v_traceState_3517_ = v_traceState_3539_;
v_recordedDeps_3518_ = v_recordedDeps_3540_;
v_messages_3519_ = v_messages_3541_;
v_infoState_3520_ = v_infoState_3542_;
v_snapshotTasks_3521_ = v_snapshotTasks_3543_;
v___y_3522_ = v___y_3531_;
v___y_3523_ = v___x_3547_;
v___y_3524_ = v___x_3551_;
goto v___jp_3513_;
}
else
{
lean_object* v___x_3552_; lean_object* v___x_3553_; 
lean_inc_ref(v_toEnvExtension_3534_);
v___x_3552_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3534_, v_env_3535_);
lean_dec_ref(v_env_3535_);
v___x_3553_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3534_, v___x_3552_, v___f_3549_, v_asyncMode_3545_, v_decl_3507_, v___x_3550_);
lean_dec(v_asyncMode_3545_);
v_nextMacroScope_3514_ = v_nextMacroScope_3536_;
v_ngen_3515_ = v_ngen_3537_;
v_auxDeclNGen_3516_ = v_auxDeclNGen_3538_;
v_traceState_3517_ = v_traceState_3539_;
v_recordedDeps_3518_ = v_recordedDeps_3540_;
v_messages_3519_ = v_messages_3541_;
v_infoState_3520_ = v_infoState_3542_;
v_snapshotTasks_3521_ = v_snapshotTasks_3543_;
v___y_3522_ = v___y_3531_;
v___y_3523_ = v___x_3547_;
v___y_3524_ = v___x_3553_;
goto v___jp_3513_;
}
}
else
{
lean_dec(v_decl_3507_);
lean_dec_ref(v_a_3505_);
lean_dec(v_snd_3504_);
return v___x_3532_;
}
}
v___jp_3554_:
{
lean_object* v___x_3555_; lean_object* v_env_3556_; lean_object* v___x_3557_; 
v___x_3555_ = lean_st_ref_get(v___y_3511_);
v_env_3556_ = lean_ctor_get(v___x_3555_, 0);
lean_inc_ref(v_env_3556_);
lean_dec(v___x_3555_);
v___x_3557_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3556_, v_decl_3507_);
lean_dec_ref(v_env_3556_);
if (lean_obj_tag(v___x_3557_) == 0)
{
lean_dec(v_fst_3506_);
v___y_3530_ = v___y_3510_;
v___y_3531_ = v___y_3511_;
goto v___jp_3529_;
}
else
{
lean_object* v___x_3558_; 
lean_dec_ref_known(v___x_3557_, 1);
lean_dec_ref(v_a_3505_);
lean_dec(v_snd_3504_);
lean_dec_ref(v_validate_3503_);
v___x_3558_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_fst_3506_, v_decl_3507_, v___y_3510_, v___y_3511_);
return v___x_3558_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed(lean_object* v_validate_3563_, lean_object* v_snd_3564_, lean_object* v_a_3565_, lean_object* v_fst_3566_, lean_object* v_decl_3567_, lean_object* v_stx_3568_, lean_object* v_kind_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_){
_start:
{
uint8_t v_kind_boxed_3573_; lean_object* v_res_3574_; 
v_kind_boxed_3573_ = lean_unbox(v_kind_3569_);
v_res_3574_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(v_validate_3563_, v_snd_3564_, v_a_3565_, v_fst_3566_, v_decl_3567_, v_stx_3568_, v_kind_boxed_3573_, v___y_3570_, v___y_3571_);
lean_dec(v___y_3571_);
lean_dec_ref(v___y_3570_);
return v_res_3574_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(lean_object* v_fst_3575_, lean_object* v_decl_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_){
_start:
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; 
v___x_3580_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_3581_ = l_Lean_MessageData_ofName(v_fst_3575_);
v___x_3582_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3582_, 0, v___x_3580_);
lean_ctor_set(v___x_3582_, 1, v___x_3581_);
v___x_3583_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_3584_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3584_, 0, v___x_3582_);
lean_ctor_set(v___x_3584_, 1, v___x_3583_);
v___x_3585_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_3584_, v___y_3577_, v___y_3578_);
return v___x_3585_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1___boxed(lean_object* v_fst_3586_, lean_object* v_decl_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_){
_start:
{
lean_object* v_res_3591_; 
v_res_3591_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(v_fst_3586_, v_decl_3587_, v___y_3588_, v___y_3589_);
lean_dec(v___y_3589_);
lean_dec_ref(v___y_3588_);
lean_dec(v_decl_3587_);
return v_res_3591_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(lean_object* v_validate_3592_, lean_object* v_a_3593_, lean_object* v_ref_3594_, uint8_t v_applicationTime_3595_, lean_object* v_a_3596_, lean_object* v_a_3597_){
_start:
{
if (lean_obj_tag(v_a_3596_) == 0)
{
lean_object* v___x_3598_; 
lean_dec(v_ref_3594_);
lean_dec_ref(v_a_3593_);
lean_dec_ref(v_validate_3592_);
v___x_3598_ = l_List_reverse___redArg(v_a_3597_);
return v___x_3598_;
}
else
{
lean_object* v_head_3599_; lean_object* v_snd_3600_; lean_object* v_tail_3601_; lean_object* v___x_3603_; uint8_t v_isShared_3604_; uint8_t v_isSharedCheck_3617_; 
v_head_3599_ = lean_ctor_get(v_a_3596_, 0);
lean_inc(v_head_3599_);
v_snd_3600_ = lean_ctor_get(v_head_3599_, 1);
lean_inc(v_snd_3600_);
v_tail_3601_ = lean_ctor_get(v_a_3596_, 1);
v_isSharedCheck_3617_ = !lean_is_exclusive(v_a_3596_);
if (v_isSharedCheck_3617_ == 0)
{
lean_object* v_unused_3618_; 
v_unused_3618_ = lean_ctor_get(v_a_3596_, 0);
lean_dec(v_unused_3618_);
v___x_3603_ = v_a_3596_;
v_isShared_3604_ = v_isSharedCheck_3617_;
goto v_resetjp_3602_;
}
else
{
lean_inc(v_tail_3601_);
lean_dec(v_a_3596_);
v___x_3603_ = lean_box(0);
v_isShared_3604_ = v_isSharedCheck_3617_;
goto v_resetjp_3602_;
}
v_resetjp_3602_:
{
lean_object* v_fst_3605_; lean_object* v_fst_3606_; lean_object* v_snd_3607_; lean_object* v___f_3608_; lean_object* v___f_3609_; lean_object* v___f_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3614_; 
v_fst_3605_ = lean_ctor_get(v_head_3599_, 0);
lean_inc_n(v_fst_3605_, 3);
lean_dec(v_head_3599_);
v_fst_3606_ = lean_ctor_get(v_snd_3600_, 0);
lean_inc(v_fst_3606_);
v_snd_3607_ = lean_ctor_get(v_snd_3600_, 1);
lean_inc(v_snd_3607_);
lean_dec(v_snd_3600_);
v___f_3608_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
v___f_3609_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_3609_, 0, v_fst_3605_);
lean_inc_ref(v_a_3593_);
lean_inc_ref(v_validate_3592_);
v___f_3610_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed), 10, 4);
lean_closure_set(v___f_3610_, 0, v_validate_3592_);
lean_closure_set(v___f_3610_, 1, v_snd_3607_);
lean_closure_set(v___f_3610_, 2, v_a_3593_);
lean_closure_set(v___f_3610_, 3, v_fst_3605_);
lean_inc(v_ref_3594_);
v___x_3611_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3611_, 0, v_ref_3594_);
lean_ctor_set(v___x_3611_, 1, v_fst_3605_);
lean_ctor_set(v___x_3611_, 2, v_fst_3606_);
lean_ctor_set_uint8(v___x_3611_, sizeof(void*)*3, v_applicationTime_3595_);
v___x_3612_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3612_, 0, v___x_3611_);
lean_ctor_set(v___x_3612_, 1, v___f_3610_);
lean_ctor_set(v___x_3612_, 2, v___f_3609_);
lean_ctor_set(v___x_3612_, 3, v___f_3608_);
if (v_isShared_3604_ == 0)
{
lean_ctor_set(v___x_3603_, 1, v_a_3597_);
lean_ctor_set(v___x_3603_, 0, v___x_3612_);
v___x_3614_ = v___x_3603_;
goto v_reusejp_3613_;
}
else
{
lean_object* v_reuseFailAlloc_3616_; 
v_reuseFailAlloc_3616_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3616_, 0, v___x_3612_);
lean_ctor_set(v_reuseFailAlloc_3616_, 1, v_a_3597_);
v___x_3614_ = v_reuseFailAlloc_3616_;
goto v_reusejp_3613_;
}
v_reusejp_3613_:
{
v_a_3596_ = v_tail_3601_;
v_a_3597_ = v___x_3614_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___boxed(lean_object* v_validate_3619_, lean_object* v_a_3620_, lean_object* v_ref_3621_, lean_object* v_applicationTime_3622_, lean_object* v_a_3623_, lean_object* v_a_3624_){
_start:
{
uint8_t v_applicationTime_boxed_3625_; lean_object* v_res_3626_; 
v_applicationTime_boxed_3625_ = lean_unbox(v_applicationTime_3622_);
v_res_3626_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3619_, v_a_3620_, v_ref_3621_, v_applicationTime_boxed_3625_, v_a_3623_, v_a_3624_);
return v_res_3626_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg(lean_object* v_attrDescrs_3640_, lean_object* v_validate_3641_, uint8_t v_applicationTime_3642_, lean_object* v_ref_3643_){
_start:
{
lean_object* v___f_3645_; lean_object* v___f_3646_; lean_object* v___f_3647_; lean_object* v___f_3648_; lean_object* v___f_3649_; lean_object* v___f_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; uint8_t v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; 
v___f_3645_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__0));
v___f_3646_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__2));
v___f_3647_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__3));
v___f_3648_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__4));
v___f_3649_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__5));
v___f_3650_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__6));
v___x_3651_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__7));
v___x_3652_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__8));
v___x_3653_ = 0;
lean_inc(v_ref_3643_);
v___x_3654_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_3654_, 0, v_ref_3643_);
lean_ctor_set(v___x_3654_, 1, v___f_3649_);
lean_ctor_set(v___x_3654_, 2, v___f_3650_);
lean_ctor_set(v___x_3654_, 3, v___f_3648_);
lean_ctor_set(v___x_3654_, 4, v___f_3647_);
lean_ctor_set(v___x_3654_, 5, v___f_3646_);
lean_ctor_set(v___x_3654_, 6, v___x_3651_);
lean_ctor_set(v___x_3654_, 7, v___x_3652_);
lean_ctor_set_uint8(v___x_3654_, sizeof(void*)*8, v___x_3653_);
lean_ctor_set_uint8(v___x_3654_, sizeof(void*)*8 + 1, v___x_3653_);
v___x_3655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3655_, 0, v___x_3654_);
lean_ctor_set(v___x_3655_, 1, v___f_3645_);
v___x_3656_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_3655_);
if (lean_obj_tag(v___x_3656_) == 0)
{
lean_object* v_a_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; 
v_a_3657_ = lean_ctor_get(v___x_3656_, 0);
lean_inc_n(v_a_3657_, 2);
lean_dec_ref_known(v___x_3656_, 1);
v___x_3658_ = lean_box(0);
v___x_3659_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3641_, v_a_3657_, v_ref_3643_, v_applicationTime_3642_, v_attrDescrs_3640_, v___x_3658_);
lean_inc(v___x_3659_);
v___x_3660_ = l_List_forM___at___00Lean_registerEnumAttributes_spec__3(v___x_3659_);
if (lean_obj_tag(v___x_3660_) == 0)
{
lean_object* v___x_3662_; uint8_t v_isShared_3663_; uint8_t v_isSharedCheck_3668_; 
v_isSharedCheck_3668_ = !lean_is_exclusive(v___x_3660_);
if (v_isSharedCheck_3668_ == 0)
{
lean_object* v_unused_3669_; 
v_unused_3669_ = lean_ctor_get(v___x_3660_, 0);
lean_dec(v_unused_3669_);
v___x_3662_ = v___x_3660_;
v_isShared_3663_ = v_isSharedCheck_3668_;
goto v_resetjp_3661_;
}
else
{
lean_dec(v___x_3660_);
v___x_3662_ = lean_box(0);
v_isShared_3663_ = v_isSharedCheck_3668_;
goto v_resetjp_3661_;
}
v_resetjp_3661_:
{
lean_object* v___x_3664_; lean_object* v___x_3666_; 
v___x_3664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3664_, 0, v___x_3659_);
lean_ctor_set(v___x_3664_, 1, v_a_3657_);
if (v_isShared_3663_ == 0)
{
lean_ctor_set(v___x_3662_, 0, v___x_3664_);
v___x_3666_ = v___x_3662_;
goto v_reusejp_3665_;
}
else
{
lean_object* v_reuseFailAlloc_3667_; 
v_reuseFailAlloc_3667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3667_, 0, v___x_3664_);
v___x_3666_ = v_reuseFailAlloc_3667_;
goto v_reusejp_3665_;
}
v_reusejp_3665_:
{
return v___x_3666_;
}
}
}
else
{
lean_object* v_a_3670_; lean_object* v___x_3672_; uint8_t v_isShared_3673_; uint8_t v_isSharedCheck_3677_; 
lean_dec(v___x_3659_);
lean_dec(v_a_3657_);
v_a_3670_ = lean_ctor_get(v___x_3660_, 0);
v_isSharedCheck_3677_ = !lean_is_exclusive(v___x_3660_);
if (v_isSharedCheck_3677_ == 0)
{
v___x_3672_ = v___x_3660_;
v_isShared_3673_ = v_isSharedCheck_3677_;
goto v_resetjp_3671_;
}
else
{
lean_inc(v_a_3670_);
lean_dec(v___x_3660_);
v___x_3672_ = lean_box(0);
v_isShared_3673_ = v_isSharedCheck_3677_;
goto v_resetjp_3671_;
}
v_resetjp_3671_:
{
lean_object* v___x_3675_; 
if (v_isShared_3673_ == 0)
{
v___x_3675_ = v___x_3672_;
goto v_reusejp_3674_;
}
else
{
lean_object* v_reuseFailAlloc_3676_; 
v_reuseFailAlloc_3676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3676_, 0, v_a_3670_);
v___x_3675_ = v_reuseFailAlloc_3676_;
goto v_reusejp_3674_;
}
v_reusejp_3674_:
{
return v___x_3675_;
}
}
}
}
else
{
lean_object* v_a_3678_; lean_object* v___x_3680_; uint8_t v_isShared_3681_; uint8_t v_isSharedCheck_3685_; 
lean_dec(v_ref_3643_);
lean_dec_ref(v_validate_3641_);
lean_dec(v_attrDescrs_3640_);
v_a_3678_ = lean_ctor_get(v___x_3656_, 0);
v_isSharedCheck_3685_ = !lean_is_exclusive(v___x_3656_);
if (v_isSharedCheck_3685_ == 0)
{
v___x_3680_ = v___x_3656_;
v_isShared_3681_ = v_isSharedCheck_3685_;
goto v_resetjp_3679_;
}
else
{
lean_inc(v_a_3678_);
lean_dec(v___x_3656_);
v___x_3680_ = lean_box(0);
v_isShared_3681_ = v_isSharedCheck_3685_;
goto v_resetjp_3679_;
}
v_resetjp_3679_:
{
lean_object* v___x_3683_; 
if (v_isShared_3681_ == 0)
{
v___x_3683_ = v___x_3680_;
goto v_reusejp_3682_;
}
else
{
lean_object* v_reuseFailAlloc_3684_; 
v_reuseFailAlloc_3684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3684_, 0, v_a_3678_);
v___x_3683_ = v_reuseFailAlloc_3684_;
goto v_reusejp_3682_;
}
v_reusejp_3682_:
{
return v___x_3683_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___boxed(lean_object* v_attrDescrs_3686_, lean_object* v_validate_3687_, lean_object* v_applicationTime_3688_, lean_object* v_ref_3689_, lean_object* v_a_3690_){
_start:
{
uint8_t v_applicationTime_boxed_3691_; lean_object* v_res_3692_; 
v_applicationTime_boxed_3691_ = lean_unbox(v_applicationTime_3688_);
v_res_3692_ = l_Lean_registerEnumAttributes___redArg(v_attrDescrs_3686_, v_validate_3687_, v_applicationTime_boxed_3691_, v_ref_3689_);
return v_res_3692_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes(lean_object* v_00_u03b1_3693_, lean_object* v_attrDescrs_3694_, lean_object* v_validate_3695_, uint8_t v_applicationTime_3696_, lean_object* v_ref_3697_){
_start:
{
lean_object* v___x_3699_; 
v___x_3699_ = l_Lean_registerEnumAttributes___redArg(v_attrDescrs_3694_, v_validate_3695_, v_applicationTime_3696_, v_ref_3697_);
return v___x_3699_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___boxed(lean_object* v_00_u03b1_3700_, lean_object* v_attrDescrs_3701_, lean_object* v_validate_3702_, lean_object* v_applicationTime_3703_, lean_object* v_ref_3704_, lean_object* v_a_3705_){
_start:
{
uint8_t v_applicationTime_boxed_3706_; lean_object* v_res_3707_; 
v_applicationTime_boxed_3706_ = lean_unbox(v_applicationTime_3703_);
v_res_3707_ = l_Lean_registerEnumAttributes(v_00_u03b1_3700_, v_attrDescrs_3701_, v_validate_3702_, v_applicationTime_boxed_3706_, v_ref_3704_);
return v_res_3707_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(lean_object* v_00_u03b1_3708_, lean_object* v_env_3709_, lean_object* v_as_3710_, size_t v_i_3711_, size_t v_stop_3712_, lean_object* v_b_3713_){
_start:
{
lean_object* v___x_3714_; 
v___x_3714_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3709_, v_as_3710_, v_i_3711_, v_stop_3712_, v_b_3713_);
return v___x_3714_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___boxed(lean_object* v_00_u03b1_3715_, lean_object* v_env_3716_, lean_object* v_as_3717_, lean_object* v_i_3718_, lean_object* v_stop_3719_, lean_object* v_b_3720_){
_start:
{
size_t v_i_boxed_3721_; size_t v_stop_boxed_3722_; lean_object* v_res_3723_; 
v_i_boxed_3721_ = lean_unbox_usize(v_i_3718_);
lean_dec(v_i_3718_);
v_stop_boxed_3722_ = lean_unbox_usize(v_stop_3719_);
lean_dec(v_stop_3719_);
v_res_3723_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(v_00_u03b1_3715_, v_env_3716_, v_as_3717_, v_i_boxed_3721_, v_stop_boxed_3722_, v_b_3720_);
lean_dec_ref(v_as_3717_);
return v_res_3723_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(lean_object* v_00_u03b1_3724_, lean_object* v_newState_3725_, lean_object* v_x_3726_, lean_object* v_x_3727_){
_start:
{
lean_object* v___x_3728_; 
v___x_3728_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3725_, v_x_3726_, v_x_3727_);
return v___x_3728_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___boxed(lean_object* v_00_u03b1_3729_, lean_object* v_newState_3730_, lean_object* v_x_3731_, lean_object* v_x_3732_){
_start:
{
lean_object* v_res_3733_; 
v_res_3733_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(v_00_u03b1_3729_, v_newState_3730_, v_x_3731_, v_x_3732_);
lean_dec(v_newState_3730_);
return v_res_3733_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(lean_object* v_00_u03b1_3734_, lean_object* v_validate_3735_, lean_object* v_a_3736_, lean_object* v_ref_3737_, uint8_t v_applicationTime_3738_, lean_object* v_a_3739_, lean_object* v_a_3740_){
_start:
{
lean_object* v___x_3741_; 
v___x_3741_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3735_, v_a_3736_, v_ref_3737_, v_applicationTime_3738_, v_a_3739_, v_a_3740_);
return v___x_3741_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___boxed(lean_object* v_00_u03b1_3742_, lean_object* v_validate_3743_, lean_object* v_a_3744_, lean_object* v_ref_3745_, lean_object* v_applicationTime_3746_, lean_object* v_a_3747_, lean_object* v_a_3748_){
_start:
{
uint8_t v_applicationTime_boxed_3749_; lean_object* v_res_3750_; 
v_applicationTime_boxed_3749_ = lean_unbox(v_applicationTime_3746_);
v_res_3750_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(v_00_u03b1_3742_, v_validate_3743_, v_a_3744_, v_ref_3745_, v_applicationTime_boxed_3749_, v_a_3747_, v_a_3748_);
return v_res_3750_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___redArg(lean_object* v_inst_3751_, lean_object* v_attr_3752_, lean_object* v_env_3753_, lean_object* v_decl_3754_){
_start:
{
lean_object* v___x_3755_; lean_object* v___x_3756_; 
v___x_3755_ = lean_box(1);
v___x_3756_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3753_, v_decl_3754_);
if (lean_obj_tag(v___x_3756_) == 0)
{
lean_object* v_ext_3757_; lean_object* v_toEnvExtension_3758_; lean_object* v_asyncMode_3759_; uint8_t v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v_state_3763_; lean_object* v___x_3764_; 
lean_dec(v_inst_3751_);
v_ext_3757_ = lean_ctor_get(v_attr_3752_, 1);
lean_inc_ref(v_ext_3757_);
lean_dec_ref(v_attr_3752_);
v_toEnvExtension_3758_ = lean_ctor_get(v_ext_3757_, 0);
lean_inc_ref(v_toEnvExtension_3758_);
lean_dec_ref(v_ext_3757_);
v_asyncMode_3759_ = lean_ctor_get(v_toEnvExtension_3758_, 2);
lean_inc(v_asyncMode_3759_);
v___x_3760_ = 0;
v___x_3761_ = lean_obj_once(&l_Lean_TagAttribute_hasTag___closed__0, &l_Lean_TagAttribute_hasTag___closed__0_once, _init_l_Lean_TagAttribute_hasTag___closed__0);
lean_inc(v_decl_3754_);
v___x_3762_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3761_, v_toEnvExtension_3758_, v_env_3753_, v_asyncMode_3759_, v_decl_3754_, v___x_3760_);
lean_dec(v_asyncMode_3759_);
lean_dec_ref(v_toEnvExtension_3758_);
v_state_3763_ = lean_ctor_get(v___x_3762_, 1);
lean_inc(v_state_3763_);
lean_dec(v___x_3762_);
v___x_3764_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_state_3763_, v_decl_3754_);
lean_dec(v_decl_3754_);
lean_dec(v_state_3763_);
return v___x_3764_;
}
else
{
lean_object* v_val_3765_; lean_object* v_ext_3766_; lean_object* v___x_3768_; uint8_t v_isShared_3769_; uint8_t v_isSharedCheck_3796_; 
v_val_3765_ = lean_ctor_get(v___x_3756_, 0);
lean_inc(v_val_3765_);
lean_dec_ref_known(v___x_3756_, 1);
v_ext_3766_ = lean_ctor_get(v_attr_3752_, 1);
v_isSharedCheck_3796_ = !lean_is_exclusive(v_attr_3752_);
if (v_isSharedCheck_3796_ == 0)
{
lean_object* v_unused_3797_; 
v_unused_3797_ = lean_ctor_get(v_attr_3752_, 0);
lean_dec(v_unused_3797_);
v___x_3768_ = v_attr_3752_;
v_isShared_3769_ = v_isSharedCheck_3796_;
goto v_resetjp_3767_;
}
else
{
lean_inc(v_ext_3766_);
lean_dec(v_attr_3752_);
v___x_3768_ = lean_box(0);
v_isShared_3769_ = v_isSharedCheck_3796_;
goto v_resetjp_3767_;
}
v_resetjp_3767_:
{
uint8_t v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; uint8_t v___x_3774_; 
v___x_3770_ = 0;
v___x_3771_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3755_, v_ext_3766_, v_env_3753_, v_val_3765_, v___x_3770_);
lean_dec(v_val_3765_);
lean_dec_ref(v_ext_3766_);
v___x_3772_ = lean_unsigned_to_nat(0u);
v___x_3773_ = lean_array_get_size(v___x_3771_);
v___x_3774_ = lean_nat_dec_lt(v___x_3772_, v___x_3773_);
if (v___x_3774_ == 0)
{
lean_object* v___x_3775_; 
lean_dec_ref(v___x_3771_);
lean_del_object(v___x_3768_);
lean_dec(v_decl_3754_);
lean_dec(v_inst_3751_);
v___x_3775_ = lean_box(0);
return v___x_3775_;
}
else
{
lean_object* v___x_3776_; lean_object* v___x_3777_; uint8_t v___x_3778_; 
v___x_3776_ = lean_unsigned_to_nat(1u);
v___x_3777_ = lean_nat_sub(v___x_3773_, v___x_3776_);
v___x_3778_ = lean_nat_dec_le(v___x_3772_, v___x_3777_);
if (v___x_3778_ == 0)
{
lean_object* v___x_3779_; 
lean_dec(v___x_3777_);
lean_dec_ref(v___x_3771_);
lean_del_object(v___x_3768_);
lean_dec(v_decl_3754_);
lean_dec(v_inst_3751_);
v___x_3779_ = lean_box(0);
return v___x_3779_;
}
else
{
lean_object* v___f_3780_; lean_object* v___x_3782_; 
v___f_3780_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2));
if (v_isShared_3769_ == 0)
{
lean_ctor_set(v___x_3768_, 1, v_inst_3751_);
lean_ctor_set(v___x_3768_, 0, v_decl_3754_);
v___x_3782_ = v___x_3768_;
goto v_reusejp_3781_;
}
else
{
lean_object* v_reuseFailAlloc_3795_; 
v_reuseFailAlloc_3795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3795_, 0, v_decl_3754_);
lean_ctor_set(v_reuseFailAlloc_3795_, 1, v_inst_3751_);
v___x_3782_ = v_reuseFailAlloc_3795_;
goto v_reusejp_3781_;
}
v_reusejp_3781_:
{
lean_object* v___x_3783_; lean_object* v___x_3784_; 
v___x_3783_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__3));
v___x_3784_ = l_Array_binSearchAux___redArg(v___f_3780_, v___x_3783_, v___x_3771_, v___x_3782_, v___x_3772_, v___x_3777_);
lean_dec_ref(v___x_3771_);
if (lean_obj_tag(v___x_3784_) == 0)
{
lean_object* v___x_3785_; 
v___x_3785_ = lean_box(0);
return v___x_3785_;
}
else
{
lean_object* v_val_3786_; lean_object* v___x_3788_; uint8_t v_isShared_3789_; uint8_t v_isSharedCheck_3794_; 
v_val_3786_ = lean_ctor_get(v___x_3784_, 0);
v_isSharedCheck_3794_ = !lean_is_exclusive(v___x_3784_);
if (v_isSharedCheck_3794_ == 0)
{
v___x_3788_ = v___x_3784_;
v_isShared_3789_ = v_isSharedCheck_3794_;
goto v_resetjp_3787_;
}
else
{
lean_inc(v_val_3786_);
lean_dec(v___x_3784_);
v___x_3788_ = lean_box(0);
v_isShared_3789_ = v_isSharedCheck_3794_;
goto v_resetjp_3787_;
}
v_resetjp_3787_:
{
lean_object* v_snd_3790_; lean_object* v___x_3792_; 
v_snd_3790_ = lean_ctor_get(v_val_3786_, 1);
lean_inc(v_snd_3790_);
lean_dec(v_val_3786_);
if (v_isShared_3789_ == 0)
{
lean_ctor_set(v___x_3788_, 0, v_snd_3790_);
v___x_3792_ = v___x_3788_;
goto v_reusejp_3791_;
}
else
{
lean_object* v_reuseFailAlloc_3793_; 
v_reuseFailAlloc_3793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3793_, 0, v_snd_3790_);
v___x_3792_ = v_reuseFailAlloc_3793_;
goto v_reusejp_3791_;
}
v_reusejp_3791_:
{
return v___x_3792_;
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
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___redArg___boxed(lean_object* v_inst_3798_, lean_object* v_attr_3799_, lean_object* v_env_3800_, lean_object* v_decl_3801_){
_start:
{
lean_object* v_res_3802_; 
v_res_3802_ = l_Lean_EnumAttributes_getValue___redArg(v_inst_3798_, v_attr_3799_, v_env_3800_, v_decl_3801_);
lean_dec_ref(v_env_3800_);
return v_res_3802_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue(lean_object* v_00_u03b1_3803_, lean_object* v_inst_3804_, lean_object* v_attr_3805_, lean_object* v_env_3806_, lean_object* v_decl_3807_){
_start:
{
lean_object* v___x_3808_; 
v___x_3808_ = l_Lean_EnumAttributes_getValue___redArg(v_inst_3804_, v_attr_3805_, v_env_3806_, v_decl_3807_);
return v___x_3808_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___boxed(lean_object* v_00_u03b1_3809_, lean_object* v_inst_3810_, lean_object* v_attr_3811_, lean_object* v_env_3812_, lean_object* v_decl_3813_){
_start:
{
lean_object* v_res_3814_; 
v_res_3814_ = l_Lean_EnumAttributes_getValue(v_00_u03b1_3809_, v_inst_3810_, v_attr_3811_, v_env_3812_, v_decl_3813_);
lean_dec_ref(v_env_3812_);
return v_res_3814_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue___redArg(lean_object* v_attrs_3823_, lean_object* v_env_3824_, lean_object* v_decl_3825_, lean_object* v_val_3826_){
_start:
{
lean_object* v_ext_3827_; lean_object* v_toEnvExtension_3828_; lean_object* v_name_3829_; lean_object* v_addEntryFn_3830_; lean_object* v___x_3831_; uint8_t v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v_pfx_3840_; lean_object* v___x_3841_; 
v_ext_3827_ = lean_ctor_get(v_attrs_3823_, 1);
lean_inc_ref(v_ext_3827_);
lean_dec_ref(v_attrs_3823_);
v_toEnvExtension_3828_ = lean_ctor_get(v_ext_3827_, 0);
lean_inc_ref(v_toEnvExtension_3828_);
v_name_3829_ = lean_ctor_get(v_ext_3827_, 1);
lean_inc(v_name_3829_);
v_addEntryFn_3830_ = lean_ctor_get(v_ext_3827_, 3);
lean_inc(v_addEntryFn_3830_);
lean_dec_ref(v_ext_3827_);
v___x_3831_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__0));
v___x_3832_ = 1;
v___x_3833_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3829_, v___x_3832_);
v___x_3834_ = lean_string_append(v___x_3831_, v___x_3833_);
lean_dec_ref(v___x_3833_);
v___x_3835_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__1));
v___x_3836_ = lean_string_append(v___x_3834_, v___x_3835_);
lean_inc(v_decl_3825_);
v___x_3837_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3825_, v___x_3832_);
v___x_3838_ = lean_string_append(v___x_3836_, v___x_3837_);
lean_dec_ref(v___x_3837_);
v___x_3839_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v_pfx_3840_ = lean_string_append(v___x_3838_, v___x_3839_);
v___x_3841_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3824_, v_decl_3825_);
if (lean_obj_tag(v___x_3841_) == 0)
{
lean_object* v_asyncMode_3842_; uint8_t v_logWrites_3843_; uint8_t v___x_3844_; 
v_asyncMode_3842_ = lean_ctor_get(v_toEnvExtension_3828_, 2);
lean_inc(v_asyncMode_3842_);
v_logWrites_3843_ = lean_ctor_get_uint8(v_toEnvExtension_3828_, sizeof(void*)*6);
lean_inc(v_decl_3825_);
lean_inc_ref(v_env_3824_);
v___x_3844_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_3824_, v_decl_3825_, v_asyncMode_3842_);
if (v___x_3844_ == 0)
{
lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___y_3848_; lean_object* v___x_3852_; 
lean_dec(v_asyncMode_3842_);
lean_dec(v_addEntryFn_3830_);
lean_dec_ref(v_toEnvExtension_3828_);
lean_dec(v_val_3826_);
lean_dec(v_decl_3825_);
v___x_3845_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__2));
v___x_3846_ = lean_string_append(v_pfx_3840_, v___x_3845_);
v___x_3852_ = l_Lean_Environment_asyncPrefix_x3f(v_env_3824_);
if (lean_obj_tag(v___x_3852_) == 0)
{
lean_object* v___x_3853_; 
v___x_3853_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__3));
v___y_3848_ = v___x_3853_;
goto v___jp_3847_;
}
else
{
lean_object* v_val_3854_; lean_object* v___x_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; 
v_val_3854_ = lean_ctor_get(v___x_3852_, 0);
lean_inc(v_val_3854_);
lean_dec_ref_known(v___x_3852_, 1);
v___x_3855_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__4));
v___x_3856_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_3854_, v___x_3832_);
v___x_3857_ = l_addParenHeuristic(v___x_3856_);
v___x_3858_ = lean_string_append(v___x_3855_, v___x_3857_);
lean_dec_ref(v___x_3857_);
v___x_3859_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__5));
v___x_3860_ = lean_string_append(v___x_3858_, v___x_3859_);
v___y_3848_ = v___x_3860_;
goto v___jp_3847_;
}
v___jp_3847_:
{
lean_object* v___x_3849_; lean_object* v___x_3850_; lean_object* v___x_3851_; 
v___x_3849_ = lean_string_append(v___x_3846_, v___y_3848_);
lean_dec_ref(v___y_3848_);
v___x_3850_ = lean_string_append(v___x_3849_, v___x_3839_);
v___x_3851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3851_, 0, v___x_3850_);
return v___x_3851_;
}
}
else
{
uint8_t v___x_3861_; lean_object* v___x_3862_; lean_object* v___x_3863_; lean_object* v_state_3864_; lean_object* v___x_3866_; uint8_t v_isShared_3867_; uint8_t v_isSharedCheck_3888_; 
v___x_3861_ = 0;
v___x_3862_ = lean_obj_once(&l_Lean_TagAttribute_hasTag___closed__0, &l_Lean_TagAttribute_hasTag___closed__0_once, _init_l_Lean_TagAttribute_hasTag___closed__0);
lean_inc(v_decl_3825_);
v___x_3863_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_3862_, v_toEnvExtension_3828_, v_env_3824_, v_asyncMode_3842_, v_decl_3825_, v___x_3861_);
v_state_3864_ = lean_ctor_get(v___x_3863_, 1);
v_isSharedCheck_3888_ = !lean_is_exclusive(v___x_3863_);
if (v_isSharedCheck_3888_ == 0)
{
lean_object* v_unused_3889_; 
v_unused_3889_ = lean_ctor_get(v___x_3863_, 0);
lean_dec(v_unused_3889_);
v___x_3866_ = v___x_3863_;
v_isShared_3867_ = v_isSharedCheck_3888_;
goto v_resetjp_3865_;
}
else
{
lean_inc(v_state_3864_);
lean_dec(v___x_3863_);
v___x_3866_ = lean_box(0);
v_isShared_3867_ = v_isSharedCheck_3888_;
goto v_resetjp_3865_;
}
v_resetjp_3865_:
{
lean_object* v___x_3868_; 
v___x_3868_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_state_3864_, v_decl_3825_);
lean_dec(v_state_3864_);
if (lean_obj_tag(v___x_3868_) == 0)
{
lean_object* v___x_3870_; 
lean_dec_ref(v_pfx_3840_);
lean_inc(v_decl_3825_);
if (v_isShared_3867_ == 0)
{
lean_ctor_set(v___x_3866_, 1, v_val_3826_);
lean_ctor_set(v___x_3866_, 0, v_decl_3825_);
v___x_3870_ = v___x_3866_;
goto v_reusejp_3869_;
}
else
{
lean_object* v_reuseFailAlloc_3877_; 
v_reuseFailAlloc_3877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3877_, 0, v_decl_3825_);
lean_ctor_set(v_reuseFailAlloc_3877_, 1, v_val_3826_);
v___x_3870_ = v_reuseFailAlloc_3877_;
goto v_reusejp_3869_;
}
v_reusejp_3869_:
{
lean_object* v___f_3871_; 
v___f_3871_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3871_, 0, v_addEntryFn_3830_);
lean_closure_set(v___f_3871_, 1, v___x_3870_);
if (v_logWrites_3843_ == 0)
{
lean_object* v___x_3872_; lean_object* v___x_3873_; 
v___x_3872_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3828_, v_env_3824_, v___f_3871_, v_asyncMode_3842_, v_decl_3825_, v___x_3844_);
lean_dec(v_asyncMode_3842_);
v___x_3873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3873_, 0, v___x_3872_);
return v___x_3873_;
}
else
{
lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; 
lean_inc_ref(v_toEnvExtension_3828_);
v___x_3874_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3828_, v_env_3824_);
lean_dec_ref(v_env_3824_);
v___x_3875_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3828_, v___x_3874_, v___f_3871_, v_asyncMode_3842_, v_decl_3825_, v___x_3844_);
lean_dec(v_asyncMode_3842_);
v___x_3876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3876_, 0, v___x_3875_);
return v___x_3876_;
}
}
}
else
{
lean_object* v___x_3879_; uint8_t v_isShared_3880_; uint8_t v_isSharedCheck_3886_; 
lean_del_object(v___x_3866_);
lean_dec(v_asyncMode_3842_);
lean_dec(v_addEntryFn_3830_);
lean_dec_ref(v_toEnvExtension_3828_);
lean_dec(v_val_3826_);
lean_dec(v_decl_3825_);
lean_dec_ref(v_env_3824_);
v_isSharedCheck_3886_ = !lean_is_exclusive(v___x_3868_);
if (v_isSharedCheck_3886_ == 0)
{
lean_object* v_unused_3887_; 
v_unused_3887_ = lean_ctor_get(v___x_3868_, 0);
lean_dec(v_unused_3887_);
v___x_3879_ = v___x_3868_;
v_isShared_3880_ = v_isSharedCheck_3886_;
goto v_resetjp_3878_;
}
else
{
lean_dec(v___x_3868_);
v___x_3879_ = lean_box(0);
v_isShared_3880_ = v_isSharedCheck_3886_;
goto v_resetjp_3878_;
}
v_resetjp_3878_:
{
lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3884_; 
v___x_3881_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__6));
v___x_3882_ = lean_string_append(v_pfx_3840_, v___x_3881_);
if (v_isShared_3880_ == 0)
{
lean_ctor_set_tag(v___x_3879_, 0);
lean_ctor_set(v___x_3879_, 0, v___x_3882_);
v___x_3884_ = v___x_3879_;
goto v_reusejp_3883_;
}
else
{
lean_object* v_reuseFailAlloc_3885_; 
v_reuseFailAlloc_3885_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3885_, 0, v___x_3882_);
v___x_3884_ = v_reuseFailAlloc_3885_;
goto v_reusejp_3883_;
}
v_reusejp_3883_:
{
return v___x_3884_;
}
}
}
}
}
}
else
{
lean_object* v___x_3891_; uint8_t v_isShared_3892_; uint8_t v_isSharedCheck_3898_; 
lean_dec(v_addEntryFn_3830_);
lean_dec_ref(v_toEnvExtension_3828_);
lean_dec(v_val_3826_);
lean_dec(v_decl_3825_);
lean_dec_ref(v_env_3824_);
v_isSharedCheck_3898_ = !lean_is_exclusive(v___x_3841_);
if (v_isSharedCheck_3898_ == 0)
{
lean_object* v_unused_3899_; 
v_unused_3899_ = lean_ctor_get(v___x_3841_, 0);
lean_dec(v_unused_3899_);
v___x_3891_ = v___x_3841_;
v_isShared_3892_ = v_isSharedCheck_3898_;
goto v_resetjp_3890_;
}
else
{
lean_dec(v___x_3841_);
v___x_3891_ = lean_box(0);
v_isShared_3892_ = v_isSharedCheck_3898_;
goto v_resetjp_3890_;
}
v_resetjp_3890_:
{
lean_object* v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3896_; 
v___x_3893_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__7));
v___x_3894_ = lean_string_append(v_pfx_3840_, v___x_3893_);
if (v_isShared_3892_ == 0)
{
lean_ctor_set_tag(v___x_3891_, 0);
lean_ctor_set(v___x_3891_, 0, v___x_3894_);
v___x_3896_ = v___x_3891_;
goto v_reusejp_3895_;
}
else
{
lean_object* v_reuseFailAlloc_3897_; 
v_reuseFailAlloc_3897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3897_, 0, v___x_3894_);
v___x_3896_ = v_reuseFailAlloc_3897_;
goto v_reusejp_3895_;
}
v_reusejp_3895_:
{
return v___x_3896_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue(lean_object* v_00_u03b1_3900_, lean_object* v_attrs_3901_, lean_object* v_env_3902_, lean_object* v_decl_3903_, lean_object* v_val_3904_){
_start:
{
lean_object* v___x_3905_; 
v___x_3905_ = l_Lean_EnumAttributes_setValue___redArg(v_attrs_3901_, v_env_3902_, v_decl_3903_, v_val_3904_);
return v___x_3905_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; 
v___x_3907_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_3908_ = lean_st_mk_ref(v___x_3907_);
v___x_3909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3909_, 0, v___x_3908_);
return v___x_3909_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2____boxed(lean_object* v_a_3910_){
_start:
{
lean_object* v_res_3911_; 
v_res_3911_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_();
return v_res_3911_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder(lean_object* v_builderId_3914_, lean_object* v_builder_3915_){
_start:
{
lean_object* v___x_3917_; lean_object* v___x_3918_; uint8_t v___x_3919_; 
v___x_3917_ = l_Lean_attributeImplBuilderTableRef;
v___x_3918_ = lean_st_ref_get(v___x_3917_);
v___x_3919_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_3918_, v_builderId_3914_);
lean_dec(v___x_3918_);
if (v___x_3919_ == 0)
{
lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; 
v___x_3920_ = lean_st_ref_take(v___x_3917_);
v___x_3921_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v___x_3920_, v_builderId_3914_, v_builder_3915_);
v___x_3922_ = lean_st_ref_put(v___x_3917_, v___x_3921_);
v___x_3923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3923_, 0, v___x_3922_);
return v___x_3923_;
}
else
{
lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; 
lean_dec_ref(v_builder_3915_);
v___x_3924_ = ((lean_object*)(l_Lean_registerAttributeImplBuilder___closed__0));
v___x_3925_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_builderId_3914_, v___x_3919_);
v___x_3926_ = lean_string_append(v___x_3924_, v___x_3925_);
lean_dec_ref(v___x_3925_);
v___x_3927_ = ((lean_object*)(l_Lean_registerAttributeImplBuilder___closed__1));
v___x_3928_ = lean_string_append(v___x_3926_, v___x_3927_);
v___x_3929_ = lean_mk_io_user_error(v___x_3928_);
v___x_3930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3930_, 0, v___x_3929_);
return v___x_3930_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder___boxed(lean_object* v_builderId_3931_, lean_object* v_builder_3932_, lean_object* v_a_3933_){
_start:
{
lean_object* v_res_3934_; 
v_res_3934_ = l_Lean_registerAttributeImplBuilder(v_builderId_3931_, v_builder_3932_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(lean_object* v_e_3935_){
_start:
{
if (lean_obj_tag(v_e_3935_) == 0)
{
lean_object* v_a_3937_; lean_object* v___x_3939_; uint8_t v_isShared_3940_; uint8_t v_isSharedCheck_3945_; 
v_a_3937_ = lean_ctor_get(v_e_3935_, 0);
v_isSharedCheck_3945_ = !lean_is_exclusive(v_e_3935_);
if (v_isSharedCheck_3945_ == 0)
{
v___x_3939_ = v_e_3935_;
v_isShared_3940_ = v_isSharedCheck_3945_;
goto v_resetjp_3938_;
}
else
{
lean_inc(v_a_3937_);
lean_dec(v_e_3935_);
v___x_3939_ = lean_box(0);
v_isShared_3940_ = v_isSharedCheck_3945_;
goto v_resetjp_3938_;
}
v_resetjp_3938_:
{
lean_object* v___x_3941_; lean_object* v___x_3943_; 
v___x_3941_ = lean_mk_io_user_error(v_a_3937_);
if (v_isShared_3940_ == 0)
{
lean_ctor_set_tag(v___x_3939_, 1);
lean_ctor_set(v___x_3939_, 0, v___x_3941_);
v___x_3943_ = v___x_3939_;
goto v_reusejp_3942_;
}
else
{
lean_object* v_reuseFailAlloc_3944_; 
v_reuseFailAlloc_3944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3944_, 0, v___x_3941_);
v___x_3943_ = v_reuseFailAlloc_3944_;
goto v_reusejp_3942_;
}
v_reusejp_3942_:
{
return v___x_3943_;
}
}
}
else
{
lean_object* v_a_3946_; lean_object* v___x_3948_; uint8_t v_isShared_3949_; uint8_t v_isSharedCheck_3953_; 
v_a_3946_ = lean_ctor_get(v_e_3935_, 0);
v_isSharedCheck_3953_ = !lean_is_exclusive(v_e_3935_);
if (v_isSharedCheck_3953_ == 0)
{
v___x_3948_ = v_e_3935_;
v_isShared_3949_ = v_isSharedCheck_3953_;
goto v_resetjp_3947_;
}
else
{
lean_inc(v_a_3946_);
lean_dec(v_e_3935_);
v___x_3948_ = lean_box(0);
v_isShared_3949_ = v_isSharedCheck_3953_;
goto v_resetjp_3947_;
}
v_resetjp_3947_:
{
lean_object* v___x_3951_; 
if (v_isShared_3949_ == 0)
{
lean_ctor_set_tag(v___x_3948_, 0);
v___x_3951_ = v___x_3948_;
goto v_reusejp_3950_;
}
else
{
lean_object* v_reuseFailAlloc_3952_; 
v_reuseFailAlloc_3952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3952_, 0, v_a_3946_);
v___x_3951_ = v_reuseFailAlloc_3952_;
goto v_reusejp_3950_;
}
v_reusejp_3950_:
{
return v___x_3951_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg___boxed(lean_object* v_e_3954_, lean_object* v_a_3955_){
_start:
{
lean_object* v_res_3956_; 
v_res_3956_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v_e_3954_);
return v_res_3956_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(lean_object* v_00_u03b1_3957_, lean_object* v_e_3958_){
_start:
{
lean_object* v___x_3960_; 
v___x_3960_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v_e_3958_);
return v___x_3960_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___boxed(lean_object* v_00_u03b1_3961_, lean_object* v_e_3962_, lean_object* v_a_3963_){
_start:
{
lean_object* v_res_3964_; 
v_res_3964_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(v_00_u03b1_3961_, v_e_3962_);
return v_res_3964_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(lean_object* v_a_3965_, lean_object* v_x_3966_){
_start:
{
if (lean_obj_tag(v_x_3966_) == 0)
{
lean_object* v___x_3967_; 
v___x_3967_ = lean_box(0);
return v___x_3967_;
}
else
{
lean_object* v_key_3968_; lean_object* v_value_3969_; lean_object* v_tail_3970_; uint8_t v___x_3971_; 
v_key_3968_ = lean_ctor_get(v_x_3966_, 0);
v_value_3969_ = lean_ctor_get(v_x_3966_, 1);
v_tail_3970_ = lean_ctor_get(v_x_3966_, 2);
v___x_3971_ = lean_name_eq(v_key_3968_, v_a_3965_);
if (v___x_3971_ == 0)
{
v_x_3966_ = v_tail_3970_;
goto _start;
}
else
{
lean_object* v___x_3973_; 
lean_inc(v_value_3969_);
v___x_3973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3973_, 0, v_value_3969_);
return v___x_3973_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg___boxed(lean_object* v_a_3974_, lean_object* v_x_3975_){
_start:
{
lean_object* v_res_3976_; 
v_res_3976_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3974_, v_x_3975_);
lean_dec(v_x_3975_);
lean_dec(v_a_3974_);
return v_res_3976_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(lean_object* v_m_3977_, lean_object* v_a_3978_){
_start:
{
lean_object* v_buckets_3979_; lean_object* v___x_3980_; uint64_t v___y_3982_; 
v_buckets_3979_ = lean_ctor_get(v_m_3977_, 1);
v___x_3980_ = lean_array_get_size(v_buckets_3979_);
if (lean_obj_tag(v_a_3978_) == 0)
{
uint64_t v___x_3996_; 
v___x_3996_ = 1723ULL;
v___y_3982_ = v___x_3996_;
goto v___jp_3981_;
}
else
{
uint64_t v_hash_3997_; 
v_hash_3997_ = lean_ctor_get_uint64(v_a_3978_, sizeof(void*)*2);
v___y_3982_ = v_hash_3997_;
goto v___jp_3981_;
}
v___jp_3981_:
{
uint64_t v___x_3983_; uint64_t v___x_3984_; uint64_t v_fold_3985_; uint64_t v___x_3986_; uint64_t v___x_3987_; uint64_t v___x_3988_; size_t v___x_3989_; size_t v___x_3990_; size_t v___x_3991_; size_t v___x_3992_; size_t v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; 
v___x_3983_ = 32ULL;
v___x_3984_ = lean_uint64_shift_right(v___y_3982_, v___x_3983_);
v_fold_3985_ = lean_uint64_xor(v___y_3982_, v___x_3984_);
v___x_3986_ = 16ULL;
v___x_3987_ = lean_uint64_shift_right(v_fold_3985_, v___x_3986_);
v___x_3988_ = lean_uint64_xor(v_fold_3985_, v___x_3987_);
v___x_3989_ = lean_uint64_to_usize(v___x_3988_);
v___x_3990_ = lean_usize_of_nat(v___x_3980_);
v___x_3991_ = ((size_t)1ULL);
v___x_3992_ = lean_usize_sub(v___x_3990_, v___x_3991_);
v___x_3993_ = lean_usize_land(v___x_3989_, v___x_3992_);
v___x_3994_ = lean_array_uget_borrowed(v_buckets_3979_, v___x_3993_);
v___x_3995_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3978_, v___x_3994_);
return v___x_3995_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg___boxed(lean_object* v_m_3998_, lean_object* v_a_3999_){
_start:
{
lean_object* v_res_4000_; 
v_res_4000_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_m_3998_, v_a_3999_);
lean_dec(v_a_3999_);
lean_dec_ref(v_m_3998_);
return v_res_4000_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry(lean_object* v_e_4002_){
_start:
{
lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v_builderId_4006_; lean_object* v_ref_4007_; lean_object* v_args_4008_; lean_object* v___x_4009_; 
v___x_4004_ = l_Lean_attributeImplBuilderTableRef;
v___x_4005_ = lean_st_ref_get(v___x_4004_);
v_builderId_4006_ = lean_ctor_get(v_e_4002_, 0);
lean_inc(v_builderId_4006_);
v_ref_4007_ = lean_ctor_get(v_e_4002_, 1);
lean_inc(v_ref_4007_);
v_args_4008_ = lean_ctor_get(v_e_4002_, 2);
lean_inc(v_args_4008_);
lean_dec_ref(v_e_4002_);
v___x_4009_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v___x_4005_, v_builderId_4006_);
lean_dec(v___x_4005_);
if (lean_obj_tag(v___x_4009_) == 0)
{
lean_object* v___x_4010_; uint8_t v___x_4011_; lean_object* v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; 
lean_dec(v_args_4008_);
lean_dec(v_ref_4007_);
v___x_4010_ = ((lean_object*)(l_Lean_mkAttributeImplOfEntry___closed__0));
v___x_4011_ = 1;
v___x_4012_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_builderId_4006_, v___x_4011_);
v___x_4013_ = lean_string_append(v___x_4010_, v___x_4012_);
lean_dec_ref(v___x_4012_);
v___x_4014_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4015_ = lean_string_append(v___x_4013_, v___x_4014_);
v___x_4016_ = lean_mk_io_user_error(v___x_4015_);
v___x_4017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4017_, 0, v___x_4016_);
return v___x_4017_;
}
else
{
lean_object* v_val_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; 
lean_dec(v_builderId_4006_);
v_val_4018_ = lean_ctor_get(v___x_4009_, 0);
lean_inc(v_val_4018_);
lean_dec_ref_known(v___x_4009_, 1);
v___x_4019_ = lean_apply_2(v_val_4018_, v_ref_4007_, v_args_4008_);
v___x_4020_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v___x_4019_);
return v___x_4020_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry___boxed(lean_object* v_e_4021_, lean_object* v_a_4022_){
_start:
{
lean_object* v_res_4023_; 
v_res_4023_ = l_Lean_mkAttributeImplOfEntry(v_e_4021_);
return v_res_4023_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(lean_object* v_00_u03b2_4024_, lean_object* v_m_4025_, lean_object* v_a_4026_){
_start:
{
lean_object* v___x_4027_; 
v___x_4027_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_m_4025_, v_a_4026_);
return v___x_4027_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___boxed(lean_object* v_00_u03b2_4028_, lean_object* v_m_4029_, lean_object* v_a_4030_){
_start:
{
lean_object* v_res_4031_; 
v_res_4031_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(v_00_u03b2_4028_, v_m_4029_, v_a_4030_);
lean_dec(v_a_4030_);
lean_dec_ref(v_m_4029_);
return v_res_4031_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(lean_object* v_00_u03b2_4032_, lean_object* v_a_4033_, lean_object* v_x_4034_){
_start:
{
lean_object* v___x_4035_; 
v___x_4035_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_4033_, v_x_4034_);
return v___x_4035_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4036_, lean_object* v_a_4037_, lean_object* v_x_4038_){
_start:
{
lean_object* v_res_4039_; 
v_res_4039_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(v_00_u03b2_4036_, v_a_4037_, v_x_4038_);
lean_dec(v_x_4038_);
lean_dec(v_a_4037_);
return v_res_4039_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState_default___closed__0(void){
_start:
{
lean_object* v___x_4040_; lean_object* v___x_4041_; lean_object* v___x_4042_; 
v___x_4040_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_4041_ = lean_box(0);
v___x_4042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4042_, 0, v___x_4041_);
lean_ctor_set(v___x_4042_, 1, v___x_4040_);
return v___x_4042_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState_default(void){
_start:
{
lean_object* v___x_4043_; 
v___x_4043_ = lean_obj_once(&l_Lean_instInhabitedAttributeExtensionState_default___closed__0, &l_Lean_instInhabitedAttributeExtensionState_default___closed__0_once, _init_l_Lean_instInhabitedAttributeExtensionState_default___closed__0);
return v___x_4043_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState(void){
_start:
{
lean_object* v___x_4044_; 
v___x_4044_ = l_Lean_instInhabitedAttributeExtensionState_default;
return v___x_4044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial(){
_start:
{
lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; 
v___x_4046_ = l_Lean_attributeMapRef;
v___x_4047_ = lean_st_ref_get(v___x_4046_);
v___x_4048_ = lean_box(0);
v___x_4049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4049_, 0, v___x_4048_);
lean_ctor_set(v___x_4049_, 1, v___x_4047_);
v___x_4050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4050_, 0, v___x_4049_);
return v___x_4050_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed(lean_object* v_a_4051_){
_start:
{
lean_object* v_res_4052_; 
v_res_4052_ = l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial();
return v_res_4052_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe(lean_object* v_env_4058_, lean_object* v_opts_4059_, lean_object* v_declName_4060_){
_start:
{
uint8_t v___x_4063_; lean_object* v___x_4064_; 
v___x_4063_ = 0;
v___x_4064_ = l_Lean_Environment_find_x3f(v_env_4058_, v_declName_4060_, v___x_4063_);
if (lean_obj_tag(v___x_4064_) == 0)
{
lean_object* v___x_4065_; uint8_t v___x_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; 
v___x_4065_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__2));
v___x_4066_ = 1;
v___x_4067_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_4060_, v___x_4066_);
v___x_4068_ = lean_string_append(v___x_4065_, v___x_4067_);
lean_dec_ref(v___x_4067_);
v___x_4069_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4070_ = lean_string_append(v___x_4068_, v___x_4069_);
v___x_4071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4071_, 0, v___x_4070_);
return v___x_4071_;
}
else
{
lean_object* v_val_4072_; lean_object* v___x_4073_; 
v_val_4072_ = lean_ctor_get(v___x_4064_, 0);
lean_inc(v_val_4072_);
lean_dec_ref_known(v___x_4064_, 1);
v___x_4073_ = l_Lean_ConstantInfo_type(v_val_4072_);
lean_dec(v_val_4072_);
if (lean_obj_tag(v___x_4073_) == 4)
{
lean_object* v_declName_4074_; 
v_declName_4074_ = lean_ctor_get(v___x_4073_, 0);
lean_inc(v_declName_4074_);
lean_dec_ref_known(v___x_4073_, 2);
if (lean_obj_tag(v_declName_4074_) == 1)
{
lean_object* v_pre_4075_; 
v_pre_4075_ = lean_ctor_get(v_declName_4074_, 0);
lean_inc(v_pre_4075_);
if (lean_obj_tag(v_pre_4075_) == 1)
{
lean_object* v_pre_4076_; 
v_pre_4076_ = lean_ctor_get(v_pre_4075_, 0);
if (lean_obj_tag(v_pre_4076_) == 0)
{
lean_object* v_str_4077_; lean_object* v_str_4078_; lean_object* v___x_4079_; uint8_t v___x_4080_; 
v_str_4077_ = lean_ctor_get(v_declName_4074_, 1);
lean_inc_ref(v_str_4077_);
lean_dec_ref_known(v_declName_4074_, 2);
v_str_4078_ = lean_ctor_get(v_pre_4075_, 1);
lean_inc_ref(v_str_4078_);
lean_dec_ref_known(v_pre_4075_, 2);
v___x_4079_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__0));
v___x_4080_ = lean_string_dec_eq(v_str_4078_, v___x_4079_);
lean_dec_ref(v_str_4078_);
if (v___x_4080_ == 0)
{
lean_dec_ref(v_str_4077_);
lean_dec(v_declName_4060_);
goto v___jp_4061_;
}
else
{
lean_object* v___x_4081_; uint8_t v___x_4082_; 
v___x_4081_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__3));
v___x_4082_ = lean_string_dec_eq(v_str_4077_, v___x_4081_);
lean_dec_ref(v_str_4077_);
if (v___x_4082_ == 0)
{
lean_dec(v_declName_4060_);
goto v___jp_4061_;
}
else
{
lean_object* v___x_4083_; 
v___x_4083_ = l_Lean_Environment_evalConst___redArg(v_env_4058_, v_opts_4059_, v_declName_4060_, v___x_4082_);
lean_dec(v_declName_4060_);
return v___x_4083_;
}
}
}
else
{
lean_dec_ref_known(v_pre_4075_, 2);
lean_dec_ref_known(v_declName_4074_, 2);
lean_dec(v_declName_4060_);
goto v___jp_4061_;
}
}
else
{
lean_dec_ref_known(v_declName_4074_, 2);
lean_dec(v_pre_4075_);
lean_dec(v_declName_4060_);
goto v___jp_4061_;
}
}
else
{
lean_dec(v_declName_4074_);
lean_dec(v_declName_4060_);
goto v___jp_4061_;
}
}
else
{
lean_dec_ref(v___x_4073_);
lean_dec(v_declName_4060_);
goto v___jp_4061_;
}
}
v___jp_4061_:
{
lean_object* v___x_4062_; 
v___x_4062_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__1));
return v___x_4062_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___boxed(lean_object* v_env_4084_, lean_object* v_opts_4085_, lean_object* v_declName_4086_){
_start:
{
lean_object* v_res_4087_; 
v_res_4087_ = l_Lean_mkAttributeImplOfConstantUnsafe(v_env_4084_, v_opts_4085_, v_declName_4086_);
lean_dec_ref(v_opts_4085_);
lean_dec_ref(v_env_4084_);
return v_res_4087_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(lean_object* v_as_4088_, size_t v_i_4089_, size_t v_stop_4090_, lean_object* v_b_4091_){
_start:
{
uint8_t v___x_4093_; 
v___x_4093_ = lean_usize_dec_eq(v_i_4089_, v_stop_4090_);
if (v___x_4093_ == 0)
{
lean_object* v___x_4094_; lean_object* v___x_4095_; 
v___x_4094_ = lean_array_uget_borrowed(v_as_4088_, v_i_4089_);
lean_inc(v___x_4094_);
v___x_4095_ = l_Lean_mkAttributeImplOfEntry(v___x_4094_);
if (lean_obj_tag(v___x_4095_) == 0)
{
lean_object* v_a_4096_; lean_object* v_toAttributeImplCore_4097_; lean_object* v_name_4098_; lean_object* v___x_4099_; size_t v___x_4100_; size_t v___x_4101_; 
v_a_4096_ = lean_ctor_get(v___x_4095_, 0);
lean_inc(v_a_4096_);
lean_dec_ref_known(v___x_4095_, 1);
v_toAttributeImplCore_4097_ = lean_ctor_get(v_a_4096_, 0);
v_name_4098_ = lean_ctor_get(v_toAttributeImplCore_4097_, 1);
lean_inc(v_name_4098_);
v___x_4099_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_b_4091_, v_name_4098_, v_a_4096_);
v___x_4100_ = ((size_t)1ULL);
v___x_4101_ = lean_usize_add(v_i_4089_, v___x_4100_);
v_i_4089_ = v___x_4101_;
v_b_4091_ = v___x_4099_;
goto _start;
}
else
{
lean_object* v_a_4103_; lean_object* v___x_4105_; uint8_t v_isShared_4106_; uint8_t v_isSharedCheck_4110_; 
lean_dec_ref(v_b_4091_);
v_a_4103_ = lean_ctor_get(v___x_4095_, 0);
v_isSharedCheck_4110_ = !lean_is_exclusive(v___x_4095_);
if (v_isSharedCheck_4110_ == 0)
{
v___x_4105_ = v___x_4095_;
v_isShared_4106_ = v_isSharedCheck_4110_;
goto v_resetjp_4104_;
}
else
{
lean_inc(v_a_4103_);
lean_dec(v___x_4095_);
v___x_4105_ = lean_box(0);
v_isShared_4106_ = v_isSharedCheck_4110_;
goto v_resetjp_4104_;
}
v_resetjp_4104_:
{
lean_object* v___x_4108_; 
if (v_isShared_4106_ == 0)
{
v___x_4108_ = v___x_4105_;
goto v_reusejp_4107_;
}
else
{
lean_object* v_reuseFailAlloc_4109_; 
v_reuseFailAlloc_4109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4109_, 0, v_a_4103_);
v___x_4108_ = v_reuseFailAlloc_4109_;
goto v_reusejp_4107_;
}
v_reusejp_4107_:
{
return v___x_4108_;
}
}
}
}
else
{
lean_object* v___x_4111_; 
v___x_4111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4111_, 0, v_b_4091_);
return v___x_4111_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg___boxed(lean_object* v_as_4112_, lean_object* v_i_4113_, lean_object* v_stop_4114_, lean_object* v_b_4115_, lean_object* v___y_4116_){
_start:
{
size_t v_i_boxed_4117_; size_t v_stop_boxed_4118_; lean_object* v_res_4119_; 
v_i_boxed_4117_ = lean_unbox_usize(v_i_4113_);
lean_dec(v_i_4113_);
v_stop_boxed_4118_ = lean_unbox_usize(v_stop_4114_);
lean_dec(v_stop_4114_);
v_res_4119_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v_as_4112_, v_i_boxed_4117_, v_stop_boxed_4118_, v_b_4115_);
lean_dec_ref(v_as_4112_);
return v_res_4119_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(lean_object* v_as_4120_, size_t v_i_4121_, size_t v_stop_4122_, lean_object* v_b_4123_, lean_object* v___y_4124_){
_start:
{
lean_object* v_a_4127_; uint8_t v___x_4131_; 
v___x_4131_ = lean_usize_dec_eq(v_i_4121_, v_stop_4122_);
if (v___x_4131_ == 0)
{
lean_object* v___x_4132_; lean_object* v___x_4133_; lean_object* v___x_4134_; uint8_t v___x_4135_; 
v___x_4132_ = lean_array_uget_borrowed(v_as_4120_, v_i_4121_);
v___x_4133_ = lean_unsigned_to_nat(0u);
v___x_4134_ = lean_array_get_size(v___x_4132_);
v___x_4135_ = lean_nat_dec_lt(v___x_4133_, v___x_4134_);
if (v___x_4135_ == 0)
{
v_a_4127_ = v_b_4123_;
goto v___jp_4126_;
}
else
{
size_t v___x_4136_; size_t v___x_4137_; lean_object* v___x_4138_; 
v___x_4136_ = ((size_t)0ULL);
v___x_4137_ = lean_usize_of_nat(v___x_4134_);
v___x_4138_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v___x_4132_, v___x_4136_, v___x_4137_, v_b_4123_);
if (lean_obj_tag(v___x_4138_) == 0)
{
lean_object* v_a_4139_; 
v_a_4139_ = lean_ctor_get(v___x_4138_, 0);
lean_inc(v_a_4139_);
lean_dec_ref_known(v___x_4138_, 1);
v_a_4127_ = v_a_4139_;
goto v___jp_4126_;
}
else
{
return v___x_4138_;
}
}
}
else
{
lean_object* v___x_4140_; 
v___x_4140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4140_, 0, v_b_4123_);
return v___x_4140_;
}
v___jp_4126_:
{
size_t v___x_4128_; size_t v___x_4129_; 
v___x_4128_ = ((size_t)1ULL);
v___x_4129_ = lean_usize_add(v_i_4121_, v___x_4128_);
v_i_4121_ = v___x_4129_;
v_b_4123_ = v_a_4127_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1___boxed(lean_object* v_as_4141_, lean_object* v_i_4142_, lean_object* v_stop_4143_, lean_object* v_b_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_){
_start:
{
size_t v_i_boxed_4147_; size_t v_stop_boxed_4148_; lean_object* v_res_4149_; 
v_i_boxed_4147_ = lean_unbox_usize(v_i_4142_);
lean_dec(v_i_4142_);
v_stop_boxed_4148_ = lean_unbox_usize(v_stop_4143_);
lean_dec(v_stop_4143_);
v_res_4149_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(v_as_4141_, v_i_boxed_4147_, v_stop_boxed_4148_, v_b_4144_, v___y_4145_);
lean_dec_ref(v___y_4145_);
lean_dec_ref(v_as_4141_);
return v_res_4149_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(lean_object* v_es_4150_, lean_object* v_a_4151_){
_start:
{
lean_object* v_a_4154_; lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; uint8_t v___x_4162_; 
v___x_4158_ = l_Lean_attributeMapRef;
v___x_4159_ = lean_st_ref_get(v___x_4158_);
v___x_4160_ = lean_unsigned_to_nat(0u);
v___x_4161_ = lean_array_get_size(v_es_4150_);
v___x_4162_ = lean_nat_dec_lt(v___x_4160_, v___x_4161_);
if (v___x_4162_ == 0)
{
v_a_4154_ = v___x_4159_;
goto v___jp_4153_;
}
else
{
size_t v___x_4163_; size_t v___x_4164_; lean_object* v___x_4165_; 
v___x_4163_ = ((size_t)0ULL);
v___x_4164_ = lean_usize_of_nat(v___x_4161_);
v___x_4165_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(v_es_4150_, v___x_4163_, v___x_4164_, v___x_4159_, v_a_4151_);
if (lean_obj_tag(v___x_4165_) == 0)
{
lean_object* v_a_4166_; 
v_a_4166_ = lean_ctor_get(v___x_4165_, 0);
lean_inc(v_a_4166_);
lean_dec_ref_known(v___x_4165_, 1);
v_a_4154_ = v_a_4166_;
goto v___jp_4153_;
}
else
{
lean_object* v_a_4167_; lean_object* v___x_4169_; uint8_t v_isShared_4170_; uint8_t v_isSharedCheck_4174_; 
v_a_4167_ = lean_ctor_get(v___x_4165_, 0);
v_isSharedCheck_4174_ = !lean_is_exclusive(v___x_4165_);
if (v_isSharedCheck_4174_ == 0)
{
v___x_4169_ = v___x_4165_;
v_isShared_4170_ = v_isSharedCheck_4174_;
goto v_resetjp_4168_;
}
else
{
lean_inc(v_a_4167_);
lean_dec(v___x_4165_);
v___x_4169_ = lean_box(0);
v_isShared_4170_ = v_isSharedCheck_4174_;
goto v_resetjp_4168_;
}
v_resetjp_4168_:
{
lean_object* v___x_4172_; 
if (v_isShared_4170_ == 0)
{
v___x_4172_ = v___x_4169_;
goto v_reusejp_4171_;
}
else
{
lean_object* v_reuseFailAlloc_4173_; 
v_reuseFailAlloc_4173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4173_, 0, v_a_4167_);
v___x_4172_ = v_reuseFailAlloc_4173_;
goto v_reusejp_4171_;
}
v_reusejp_4171_:
{
return v___x_4172_;
}
}
}
}
v___jp_4153_:
{
lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; 
v___x_4155_ = lean_box(0);
v___x_4156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4156_, 0, v___x_4155_);
lean_ctor_set(v___x_4156_, 1, v_a_4154_);
v___x_4157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4157_, 0, v___x_4156_);
return v___x_4157_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported___boxed(lean_object* v_es_4175_, lean_object* v_a_4176_, lean_object* v_a_4177_){
_start:
{
lean_object* v_res_4178_; 
v_res_4178_ = l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(v_es_4175_, v_a_4176_);
lean_dec_ref(v_a_4176_);
lean_dec_ref(v_es_4175_);
return v_res_4178_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(lean_object* v_as_4179_, size_t v_i_4180_, size_t v_stop_4181_, lean_object* v_b_4182_, lean_object* v___y_4183_){
_start:
{
lean_object* v___x_4185_; 
v___x_4185_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v_as_4179_, v_i_4180_, v_stop_4181_, v_b_4182_);
return v___x_4185_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___boxed(lean_object* v_as_4186_, lean_object* v_i_4187_, lean_object* v_stop_4188_, lean_object* v_b_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_){
_start:
{
size_t v_i_boxed_4192_; size_t v_stop_boxed_4193_; lean_object* v_res_4194_; 
v_i_boxed_4192_ = lean_unbox_usize(v_i_4187_);
lean_dec(v_i_4187_);
v_stop_boxed_4193_ = lean_unbox_usize(v_stop_4188_);
lean_dec(v_stop_4188_);
v_res_4194_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(v_as_4186_, v_i_boxed_4192_, v_stop_boxed_4193_, v_b_4189_, v___y_4190_);
lean_dec_ref(v___y_4190_);
lean_dec_ref(v_as_4186_);
return v_res_4194_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_addAttrEntry(lean_object* v_s_4195_, lean_object* v_e_4196_){
_start:
{
lean_object* v_snd_4197_; lean_object* v_toAttributeImplCore_4198_; lean_object* v_fst_4199_; lean_object* v___x_4201_; uint8_t v_isShared_4202_; uint8_t v_isSharedCheck_4217_; 
v_snd_4197_ = lean_ctor_get(v_e_4196_, 1);
lean_inc(v_snd_4197_);
v_toAttributeImplCore_4198_ = lean_ctor_get(v_snd_4197_, 0);
v_fst_4199_ = lean_ctor_get(v_e_4196_, 0);
v_isSharedCheck_4217_ = !lean_is_exclusive(v_e_4196_);
if (v_isSharedCheck_4217_ == 0)
{
lean_object* v_unused_4218_; 
v_unused_4218_ = lean_ctor_get(v_e_4196_, 1);
lean_dec(v_unused_4218_);
v___x_4201_ = v_e_4196_;
v_isShared_4202_ = v_isSharedCheck_4217_;
goto v_resetjp_4200_;
}
else
{
lean_inc(v_fst_4199_);
lean_dec(v_e_4196_);
v___x_4201_ = lean_box(0);
v_isShared_4202_ = v_isSharedCheck_4217_;
goto v_resetjp_4200_;
}
v_resetjp_4200_:
{
lean_object* v_newEntries_4203_; lean_object* v_map_4204_; lean_object* v___x_4206_; uint8_t v_isShared_4207_; uint8_t v_isSharedCheck_4216_; 
v_newEntries_4203_ = lean_ctor_get(v_s_4195_, 0);
v_map_4204_ = lean_ctor_get(v_s_4195_, 1);
v_isSharedCheck_4216_ = !lean_is_exclusive(v_s_4195_);
if (v_isSharedCheck_4216_ == 0)
{
v___x_4206_ = v_s_4195_;
v_isShared_4207_ = v_isSharedCheck_4216_;
goto v_resetjp_4205_;
}
else
{
lean_inc(v_map_4204_);
lean_inc(v_newEntries_4203_);
lean_dec(v_s_4195_);
v___x_4206_ = lean_box(0);
v_isShared_4207_ = v_isSharedCheck_4216_;
goto v_resetjp_4205_;
}
v_resetjp_4205_:
{
lean_object* v_name_4208_; lean_object* v___x_4210_; 
v_name_4208_ = lean_ctor_get(v_toAttributeImplCore_4198_, 1);
lean_inc(v_name_4208_);
if (v_isShared_4202_ == 0)
{
lean_ctor_set_tag(v___x_4201_, 1);
lean_ctor_set(v___x_4201_, 1, v_newEntries_4203_);
v___x_4210_ = v___x_4201_;
goto v_reusejp_4209_;
}
else
{
lean_object* v_reuseFailAlloc_4215_; 
v_reuseFailAlloc_4215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4215_, 0, v_fst_4199_);
lean_ctor_set(v_reuseFailAlloc_4215_, 1, v_newEntries_4203_);
v___x_4210_ = v_reuseFailAlloc_4215_;
goto v_reusejp_4209_;
}
v_reusejp_4209_:
{
lean_object* v___x_4211_; lean_object* v___x_4213_; 
v___x_4211_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_map_4204_, v_name_4208_, v_snd_4197_);
if (v_isShared_4207_ == 0)
{
lean_ctor_set(v___x_4206_, 1, v___x_4211_);
lean_ctor_set(v___x_4206_, 0, v___x_4210_);
v___x_4213_ = v___x_4206_;
goto v_reusejp_4212_;
}
else
{
lean_object* v_reuseFailAlloc_4214_; 
v_reuseFailAlloc_4214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4214_, 0, v___x_4210_);
lean_ctor_set(v_reuseFailAlloc_4214_, 1, v___x_4211_);
v___x_4213_ = v_reuseFailAlloc_4214_;
goto v_reusejp_4212_;
}
v_reusejp_4212_:
{
return v___x_4213_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_x_4219_, lean_object* v_s_4220_){
_start:
{
lean_object* v_newEntries_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; 
v_newEntries_4221_ = lean_ctor_get(v_s_4220_, 0);
lean_inc(v_newEntries_4221_);
lean_dec_ref(v_s_4220_);
v___x_4222_ = l_List_reverse___redArg(v_newEntries_4221_);
v___x_4223_ = lean_array_mk(v___x_4222_);
lean_inc_ref_n(v___x_4223_, 2);
v___x_4224_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4224_, 0, v___x_4223_);
lean_ctor_set(v___x_4224_, 1, v___x_4223_);
lean_ctor_set(v___x_4224_, 2, v___x_4223_);
return v___x_4224_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object* v_x_4225_, lean_object* v_s_4226_){
_start:
{
lean_object* v_res_4227_; 
v_res_4227_ = l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(v_x_4225_, v_s_4226_);
lean_dec_ref(v_x_4225_);
return v_res_4227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_s_4228_){
_start:
{
lean_object* v_newEntries_4229_; lean_object* v___x_4231_; uint8_t v_isShared_4232_; uint8_t v_isSharedCheck_4240_; 
v_newEntries_4229_ = lean_ctor_get(v_s_4228_, 0);
v_isSharedCheck_4240_ = !lean_is_exclusive(v_s_4228_);
if (v_isSharedCheck_4240_ == 0)
{
lean_object* v_unused_4241_; 
v_unused_4241_ = lean_ctor_get(v_s_4228_, 1);
lean_dec(v_unused_4241_);
v___x_4231_ = v_s_4228_;
v_isShared_4232_ = v_isSharedCheck_4240_;
goto v_resetjp_4230_;
}
else
{
lean_inc(v_newEntries_4229_);
lean_dec(v_s_4228_);
v___x_4231_ = lean_box(0);
v_isShared_4232_ = v_isSharedCheck_4240_;
goto v_resetjp_4230_;
}
v_resetjp_4230_:
{
lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4238_; 
v___x_4233_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__2___closed__4));
v___x_4234_ = l_List_lengthTR___redArg(v_newEntries_4229_);
lean_dec(v_newEntries_4229_);
v___x_4235_ = l_Nat_reprFast(v___x_4234_);
lean_dec(v___x_4234_);
v___x_4236_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4236_, 0, v___x_4235_);
if (v_isShared_4232_ == 0)
{
lean_ctor_set_tag(v___x_4231_, 5);
lean_ctor_set(v___x_4231_, 1, v___x_4236_);
lean_ctor_set(v___x_4231_, 0, v___x_4233_);
v___x_4238_ = v___x_4231_;
goto v_reusejp_4237_;
}
else
{
lean_object* v_reuseFailAlloc_4239_; 
v_reuseFailAlloc_4239_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4239_, 0, v___x_4233_);
lean_ctor_set(v_reuseFailAlloc_4239_, 1, v___x_4236_);
v___x_4238_ = v_reuseFailAlloc_4239_;
goto v_reusejp_4237_;
}
v_reusejp_4237_:
{
return v___x_4238_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_s_4242_){
_start:
{
lean_object* v_newEntries_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; 
v_newEntries_4243_ = lean_ctor_get(v_s_4242_, 0);
lean_inc(v_newEntries_4243_);
lean_dec_ref(v_s_4242_);
v___x_4244_ = l_List_reverse___redArg(v_newEntries_4243_);
v___x_4245_ = lean_array_mk(v___x_4244_);
return v___x_4245_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_4255_; lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v___f_4258_; lean_object* v___f_4259_; lean_object* v___x_4260_; lean_object* v___x_4261_; lean_object* v___x_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; 
v___x_4255_ = 0;
v___x_4256_ = lean_box(0);
v___x_4257_ = lean_box(2);
v___f_4258_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___f_4259_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4260_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__6_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4261_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__5_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4262_ = lean_alloc_closure((void*)(l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed), 1, 0);
v___x_4263_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__4_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4264_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_4264_, 0, v___x_4263_);
lean_ctor_set(v___x_4264_, 1, v___x_4262_);
lean_ctor_set(v___x_4264_, 2, v___x_4261_);
lean_ctor_set(v___x_4264_, 3, v___x_4260_);
lean_ctor_set(v___x_4264_, 4, v___f_4259_);
lean_ctor_set(v___x_4264_, 5, v___f_4258_);
lean_ctor_set(v___x_4264_, 6, v___x_4257_);
lean_ctor_set(v___x_4264_, 7, v___x_4256_);
lean_ctor_set_uint8(v___x_4264_, sizeof(void*)*8, v___x_4255_);
lean_ctor_set_uint8(v___x_4264_, sizeof(void*)*8 + 1, v___x_4255_);
return v___x_4264_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_4265_; lean_object* v___x_4266_; lean_object* v___x_4267_; 
v___f_4265_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4266_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_);
v___x_4267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4267_, 0, v___x_4266_);
lean_ctor_set(v___x_4267_, 1, v___f_4265_);
return v___x_4267_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4269_; lean_object* v___x_4270_; 
v___x_4269_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_);
v___x_4270_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_4269_);
return v___x_4270_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object* v_a_4271_){
_start:
{
lean_object* v_res_4272_; 
v_res_4272_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_();
return v_res_4272_;
}
}
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute(lean_object* v_n_4273_){
_start:
{
lean_object* v___x_4275_; lean_object* v___x_4276_; uint8_t v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; 
v___x_4275_ = l_Lean_attributeMapRef;
v___x_4276_ = lean_st_ref_get(v___x_4275_);
v___x_4277_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_4276_, v_n_4273_);
lean_dec(v___x_4276_);
v___x_4278_ = lean_box(v___x_4277_);
v___x_4279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4279_, 0, v___x_4278_);
return v___x_4279_;
}
}
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute___boxed(lean_object* v_n_4280_, lean_object* v_a_4281_){
_start:
{
lean_object* v_res_4282_; 
v_res_4282_ = l_Lean_isBuiltinAttribute(v_n_4280_);
lean_dec(v_n_4280_);
return v_res_4282_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(lean_object* v_x_4283_, lean_object* v_x_4284_){
_start:
{
if (lean_obj_tag(v_x_4284_) == 0)
{
return v_x_4283_;
}
else
{
lean_object* v_key_4285_; lean_object* v_tail_4286_; lean_object* v___x_4287_; 
v_key_4285_ = lean_ctor_get(v_x_4284_, 0);
v_tail_4286_ = lean_ctor_get(v_x_4284_, 2);
lean_inc(v_key_4285_);
v___x_4287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4287_, 0, v_key_4285_);
lean_ctor_set(v___x_4287_, 1, v_x_4283_);
v_x_4283_ = v___x_4287_;
v_x_4284_ = v_tail_4286_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0___boxed(lean_object* v_x_4289_, lean_object* v_x_4290_){
_start:
{
lean_object* v_res_4291_; 
v_res_4291_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(v_x_4289_, v_x_4290_);
lean_dec(v_x_4290_);
return v_res_4291_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(lean_object* v_as_4292_, size_t v_i_4293_, size_t v_stop_4294_, lean_object* v_b_4295_){
_start:
{
uint8_t v___x_4296_; 
v___x_4296_ = lean_usize_dec_eq(v_i_4293_, v_stop_4294_);
if (v___x_4296_ == 0)
{
lean_object* v___x_4297_; lean_object* v___x_4298_; size_t v___x_4299_; size_t v___x_4300_; 
v___x_4297_ = lean_array_uget_borrowed(v_as_4292_, v_i_4293_);
v___x_4298_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(v_b_4295_, v___x_4297_);
v___x_4299_ = ((size_t)1ULL);
v___x_4300_ = lean_usize_add(v_i_4293_, v___x_4299_);
v_i_4293_ = v___x_4300_;
v_b_4295_ = v___x_4298_;
goto _start;
}
else
{
return v_b_4295_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1___boxed(lean_object* v_as_4302_, lean_object* v_i_4303_, lean_object* v_stop_4304_, lean_object* v_b_4305_){
_start:
{
size_t v_i_boxed_4306_; size_t v_stop_boxed_4307_; lean_object* v_res_4308_; 
v_i_boxed_4306_ = lean_unbox_usize(v_i_4303_);
lean_dec(v_i_4303_);
v_stop_boxed_4307_ = lean_unbox_usize(v_stop_4304_);
lean_dec(v_stop_4304_);
v_res_4308_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_as_4302_, v_i_boxed_4306_, v_stop_boxed_4307_, v_b_4305_);
lean_dec_ref(v_as_4302_);
return v_res_4308_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames(){
_start:
{
lean_object* v___x_4310_; lean_object* v___x_4311_; lean_object* v_buckets_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; uint8_t v___x_4316_; 
v___x_4310_ = l_Lean_attributeMapRef;
v___x_4311_ = lean_st_ref_get(v___x_4310_);
v_buckets_4312_ = lean_ctor_get(v___x_4311_, 1);
lean_inc_ref(v_buckets_4312_);
lean_dec(v___x_4311_);
v___x_4313_ = lean_box(0);
v___x_4314_ = lean_unsigned_to_nat(0u);
v___x_4315_ = lean_array_get_size(v_buckets_4312_);
v___x_4316_ = lean_nat_dec_lt(v___x_4314_, v___x_4315_);
if (v___x_4316_ == 0)
{
lean_object* v___x_4317_; 
lean_dec_ref(v_buckets_4312_);
v___x_4317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4317_, 0, v___x_4313_);
return v___x_4317_;
}
else
{
size_t v___x_4318_; size_t v___x_4319_; lean_object* v___x_4320_; lean_object* v___x_4321_; 
v___x_4318_ = ((size_t)0ULL);
v___x_4319_ = lean_usize_of_nat(v___x_4315_);
v___x_4320_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_buckets_4312_, v___x_4318_, v___x_4319_, v___x_4313_);
lean_dec_ref(v_buckets_4312_);
v___x_4321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4321_, 0, v___x_4320_);
return v___x_4321_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames___boxed(lean_object* v_a_4322_){
_start:
{
lean_object* v_res_4323_; 
v_res_4323_ = l_Lean_getBuiltinAttributeNames();
return v_res_4323_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl(lean_object* v_attrName_4325_){
_start:
{
lean_object* v___x_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; 
v___x_4327_ = l_Lean_attributeMapRef;
v___x_4328_ = lean_st_ref_get(v___x_4327_);
v___x_4329_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v___x_4328_, v_attrName_4325_);
lean_dec(v___x_4328_);
if (lean_obj_tag(v___x_4329_) == 0)
{
lean_object* v___x_4330_; uint8_t v___x_4331_; lean_object* v___x_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; 
v___x_4330_ = ((lean_object*)(l_Lean_getBuiltinAttributeImpl___closed__0));
v___x_4331_ = 1;
v___x_4332_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4325_, v___x_4331_);
v___x_4333_ = lean_string_append(v___x_4330_, v___x_4332_);
lean_dec_ref(v___x_4332_);
v___x_4334_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4335_ = lean_string_append(v___x_4333_, v___x_4334_);
v___x_4336_ = lean_mk_io_user_error(v___x_4335_);
v___x_4337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4337_, 0, v___x_4336_);
return v___x_4337_;
}
else
{
lean_object* v_val_4338_; lean_object* v___x_4340_; uint8_t v_isShared_4341_; uint8_t v_isSharedCheck_4345_; 
lean_dec(v_attrName_4325_);
v_val_4338_ = lean_ctor_get(v___x_4329_, 0);
v_isSharedCheck_4345_ = !lean_is_exclusive(v___x_4329_);
if (v_isSharedCheck_4345_ == 0)
{
v___x_4340_ = v___x_4329_;
v_isShared_4341_ = v_isSharedCheck_4345_;
goto v_resetjp_4339_;
}
else
{
lean_inc(v_val_4338_);
lean_dec(v___x_4329_);
v___x_4340_ = lean_box(0);
v_isShared_4341_ = v_isSharedCheck_4345_;
goto v_resetjp_4339_;
}
v_resetjp_4339_:
{
lean_object* v___x_4343_; 
if (v_isShared_4341_ == 0)
{
lean_ctor_set_tag(v___x_4340_, 0);
v___x_4343_ = v___x_4340_;
goto v_reusejp_4342_;
}
else
{
lean_object* v_reuseFailAlloc_4344_; 
v_reuseFailAlloc_4344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4344_, 0, v_val_4338_);
v___x_4343_ = v_reuseFailAlloc_4344_;
goto v_reusejp_4342_;
}
v_reusejp_4342_:
{
return v___x_4343_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl___boxed(lean_object* v_attrName_4346_, lean_object* v_a_4347_){
_start:
{
lean_object* v_res_4348_; 
v_res_4348_ = l_Lean_getBuiltinAttributeImpl(v_attrName_4346_);
return v_res_4348_;
}
}
static lean_object* _init_l_Lean_isAttribute___closed__0(void){
_start:
{
lean_object* v___x_4349_; lean_object* v___x_4350_; 
v___x_4349_ = l_Lean_instInhabitedAttributeExtensionState_default;
v___x_4350_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_4349_);
return v___x_4350_;
}
}
LEAN_EXPORT uint8_t l_Lean_isAttribute(lean_object* v_env_4351_, lean_object* v_attrName_4352_){
_start:
{
lean_object* v___x_4353_; lean_object* v_toEnvExtension_4354_; lean_object* v_asyncMode_4355_; lean_object* v___x_4356_; uint8_t v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v_state_4360_; lean_object* v_map_4361_; uint8_t v___x_4362_; 
v___x_4353_ = l_Lean_attributeExtension;
v_toEnvExtension_4354_ = lean_ctor_get(v___x_4353_, 0);
v_asyncMode_4355_ = lean_ctor_get(v_toEnvExtension_4354_, 2);
v___x_4356_ = lean_box(0);
v___x_4357_ = 0;
v___x_4358_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4359_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4358_, v_toEnvExtension_4354_, v_env_4351_, v_asyncMode_4355_, v___x_4356_, v___x_4357_);
v_state_4360_ = lean_ctor_get(v___x_4359_, 1);
lean_inc(v_state_4360_);
lean_dec(v___x_4359_);
v_map_4361_ = lean_ctor_get(v_state_4360_, 1);
lean_inc_ref(v_map_4361_);
lean_dec(v_state_4360_);
v___x_4362_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_map_4361_, v_attrName_4352_);
lean_dec_ref(v_map_4361_);
return v___x_4362_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAttribute___boxed(lean_object* v_env_4363_, lean_object* v_attrName_4364_){
_start:
{
uint8_t v_res_4365_; lean_object* v_r_4366_; 
v_res_4365_ = l_Lean_isAttribute(v_env_4363_, v_attrName_4364_);
lean_dec(v_attrName_4364_);
lean_dec_ref(v_env_4363_);
v_r_4366_ = lean_box(v_res_4365_);
return v_r_4366_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeNames(lean_object* v_env_4367_){
_start:
{
lean_object* v___x_4368_; lean_object* v_toEnvExtension_4369_; lean_object* v_asyncMode_4370_; lean_object* v___x_4371_; uint8_t v___x_4372_; lean_object* v___x_4373_; lean_object* v___x_4374_; lean_object* v_state_4375_; lean_object* v_map_4376_; lean_object* v_buckets_4377_; lean_object* v___x_4378_; lean_object* v___x_4379_; lean_object* v___x_4380_; uint8_t v___x_4381_; 
v___x_4368_ = l_Lean_attributeExtension;
v_toEnvExtension_4369_ = lean_ctor_get(v___x_4368_, 0);
v_asyncMode_4370_ = lean_ctor_get(v_toEnvExtension_4369_, 2);
v___x_4371_ = lean_box(0);
v___x_4372_ = 0;
v___x_4373_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4374_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4373_, v_toEnvExtension_4369_, v_env_4367_, v_asyncMode_4370_, v___x_4371_, v___x_4372_);
v_state_4375_ = lean_ctor_get(v___x_4374_, 1);
lean_inc(v_state_4375_);
lean_dec(v___x_4374_);
v_map_4376_ = lean_ctor_get(v_state_4375_, 1);
lean_inc_ref(v_map_4376_);
lean_dec(v_state_4375_);
v_buckets_4377_ = lean_ctor_get(v_map_4376_, 1);
lean_inc_ref(v_buckets_4377_);
lean_dec_ref(v_map_4376_);
v___x_4378_ = lean_box(0);
v___x_4379_ = lean_unsigned_to_nat(0u);
v___x_4380_ = lean_array_get_size(v_buckets_4377_);
v___x_4381_ = lean_nat_dec_lt(v___x_4379_, v___x_4380_);
if (v___x_4381_ == 0)
{
lean_dec_ref(v_buckets_4377_);
return v___x_4378_;
}
else
{
size_t v___x_4382_; size_t v___x_4383_; lean_object* v___x_4384_; 
v___x_4382_ = ((size_t)0ULL);
v___x_4383_ = lean_usize_of_nat(v___x_4380_);
v___x_4384_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_buckets_4377_, v___x_4382_, v___x_4383_, v___x_4378_);
lean_dec_ref(v_buckets_4377_);
return v___x_4384_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeNames___boxed(lean_object* v_env_4385_){
_start:
{
lean_object* v_res_4386_; 
v_res_4386_ = l_Lean_getAttributeNames(v_env_4385_);
lean_dec_ref(v_env_4385_);
return v_res_4386_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl(lean_object* v_env_4387_, lean_object* v_attrName_4388_){
_start:
{
lean_object* v___x_4389_; lean_object* v_toEnvExtension_4390_; lean_object* v_asyncMode_4391_; lean_object* v___x_4392_; uint8_t v___x_4393_; lean_object* v___x_4394_; lean_object* v___x_4395_; lean_object* v_state_4396_; lean_object* v_map_4397_; lean_object* v___x_4398_; 
v___x_4389_ = l_Lean_attributeExtension;
v_toEnvExtension_4390_ = lean_ctor_get(v___x_4389_, 0);
v_asyncMode_4391_ = lean_ctor_get(v_toEnvExtension_4390_, 2);
v___x_4392_ = lean_box(0);
v___x_4393_ = 0;
v___x_4394_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4395_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4394_, v_toEnvExtension_4390_, v_env_4387_, v_asyncMode_4391_, v___x_4392_, v___x_4393_);
v_state_4396_ = lean_ctor_get(v___x_4395_, 1);
lean_inc(v_state_4396_);
lean_dec(v___x_4395_);
v_map_4397_ = lean_ctor_get(v_state_4396_, 1);
lean_inc_ref(v_map_4397_);
lean_dec(v_state_4396_);
v___x_4398_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_map_4397_, v_attrName_4388_);
lean_dec_ref(v_map_4397_);
if (lean_obj_tag(v___x_4398_) == 0)
{
lean_object* v___x_4399_; uint8_t v___x_4400_; lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; lean_object* v___x_4405_; 
v___x_4399_ = ((lean_object*)(l_Lean_getBuiltinAttributeImpl___closed__0));
v___x_4400_ = 1;
v___x_4401_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4388_, v___x_4400_);
v___x_4402_ = lean_string_append(v___x_4399_, v___x_4401_);
lean_dec_ref(v___x_4401_);
v___x_4403_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4404_ = lean_string_append(v___x_4402_, v___x_4403_);
v___x_4405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4405_, 0, v___x_4404_);
return v___x_4405_;
}
else
{
lean_object* v_val_4406_; lean_object* v___x_4408_; uint8_t v_isShared_4409_; uint8_t v_isSharedCheck_4413_; 
lean_dec(v_attrName_4388_);
v_val_4406_ = lean_ctor_get(v___x_4398_, 0);
v_isSharedCheck_4413_ = !lean_is_exclusive(v___x_4398_);
if (v_isSharedCheck_4413_ == 0)
{
v___x_4408_ = v___x_4398_;
v_isShared_4409_ = v_isSharedCheck_4413_;
goto v_resetjp_4407_;
}
else
{
lean_inc(v_val_4406_);
lean_dec(v___x_4398_);
v___x_4408_ = lean_box(0);
v_isShared_4409_ = v_isSharedCheck_4413_;
goto v_resetjp_4407_;
}
v_resetjp_4407_:
{
lean_object* v___x_4411_; 
if (v_isShared_4409_ == 0)
{
v___x_4411_ = v___x_4408_;
goto v_reusejp_4410_;
}
else
{
lean_object* v_reuseFailAlloc_4412_; 
v_reuseFailAlloc_4412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4412_, 0, v_val_4406_);
v___x_4411_ = v_reuseFailAlloc_4412_;
goto v_reusejp_4410_;
}
v_reusejp_4410_:
{
return v___x_4411_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl___boxed(lean_object* v_env_4414_, lean_object* v_attrName_4415_){
_start:
{
lean_object* v_res_4416_; 
v_res_4416_ = l_Lean_getAttributeImpl(v_env_4414_, v_attrName_4415_);
lean_dec_ref(v_env_4414_);
return v_res_4416_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___lam__0(lean_object* v_addEntryFn_4417_, lean_object* v___x_4418_, lean_object* v_s_4419_){
_start:
{
lean_object* v_importedEntries_4420_; lean_object* v_state_4421_; lean_object* v___x_4423_; uint8_t v_isShared_4424_; uint8_t v_isSharedCheck_4429_; 
v_importedEntries_4420_ = lean_ctor_get(v_s_4419_, 0);
v_state_4421_ = lean_ctor_get(v_s_4419_, 1);
v_isSharedCheck_4429_ = !lean_is_exclusive(v_s_4419_);
if (v_isSharedCheck_4429_ == 0)
{
v___x_4423_ = v_s_4419_;
v_isShared_4424_ = v_isSharedCheck_4429_;
goto v_resetjp_4422_;
}
else
{
lean_inc(v_state_4421_);
lean_inc(v_importedEntries_4420_);
lean_dec(v_s_4419_);
v___x_4423_ = lean_box(0);
v_isShared_4424_ = v_isSharedCheck_4429_;
goto v_resetjp_4422_;
}
v_resetjp_4422_:
{
lean_object* v_state_4425_; lean_object* v___x_4427_; 
v_state_4425_ = lean_apply_2(v_addEntryFn_4417_, v_state_4421_, v___x_4418_);
if (v_isShared_4424_ == 0)
{
lean_ctor_set(v___x_4423_, 1, v_state_4425_);
v___x_4427_ = v___x_4423_;
goto v_reusejp_4426_;
}
else
{
lean_object* v_reuseFailAlloc_4428_; 
v_reuseFailAlloc_4428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4428_, 0, v_importedEntries_4420_);
lean_ctor_set(v_reuseFailAlloc_4428_, 1, v_state_4425_);
v___x_4427_ = v_reuseFailAlloc_4428_;
goto v_reusejp_4426_;
}
v_reusejp_4426_:
{
return v___x_4427_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder(lean_object* v_env_4430_, lean_object* v_builderId_4431_, lean_object* v_ref_4432_, lean_object* v_args_4433_){
_start:
{
lean_object* v_entry_4435_; lean_object* v___x_4436_; 
v_entry_4435_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_entry_4435_, 0, v_builderId_4431_);
lean_ctor_set(v_entry_4435_, 1, v_ref_4432_);
lean_ctor_set(v_entry_4435_, 2, v_args_4433_);
lean_inc_ref(v_entry_4435_);
v___x_4436_ = l_Lean_mkAttributeImplOfEntry(v_entry_4435_);
if (lean_obj_tag(v___x_4436_) == 0)
{
lean_object* v_a_4437_; lean_object* v___x_4439_; uint8_t v_isShared_4440_; uint8_t v_isSharedCheck_4471_; 
v_a_4437_ = lean_ctor_get(v___x_4436_, 0);
v_isSharedCheck_4471_ = !lean_is_exclusive(v___x_4436_);
if (v_isSharedCheck_4471_ == 0)
{
v___x_4439_ = v___x_4436_;
v_isShared_4440_ = v_isSharedCheck_4471_;
goto v_resetjp_4438_;
}
else
{
lean_inc(v_a_4437_);
lean_dec(v___x_4436_);
v___x_4439_ = lean_box(0);
v_isShared_4440_ = v_isSharedCheck_4471_;
goto v_resetjp_4438_;
}
v_resetjp_4438_:
{
lean_object* v_toAttributeImplCore_4441_; lean_object* v_name_4442_; uint8_t v___x_4443_; 
v_toAttributeImplCore_4441_ = lean_ctor_get(v_a_4437_, 0);
v_name_4442_ = lean_ctor_get(v_toAttributeImplCore_4441_, 1);
v___x_4443_ = l_Lean_isAttribute(v_env_4430_, v_name_4442_);
if (v___x_4443_ == 0)
{
lean_object* v___x_4444_; lean_object* v_toEnvExtension_4445_; lean_object* v_addEntryFn_4446_; lean_object* v_asyncMode_4447_; uint8_t v_logWrites_4448_; lean_object* v___x_4449_; lean_object* v___f_4450_; lean_object* v___x_4451_; uint8_t v___x_4452_; 
v___x_4444_ = l_Lean_attributeExtension;
v_toEnvExtension_4445_ = lean_ctor_get(v___x_4444_, 0);
v_addEntryFn_4446_ = lean_ctor_get(v___x_4444_, 3);
v_asyncMode_4447_ = lean_ctor_get(v_toEnvExtension_4445_, 2);
v_logWrites_4448_ = lean_ctor_get_uint8(v_toEnvExtension_4445_, sizeof(void*)*6);
v___x_4449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4449_, 0, v_entry_4435_);
lean_ctor_set(v___x_4449_, 1, v_a_4437_);
lean_inc(v_addEntryFn_4446_);
v___f_4450_ = lean_alloc_closure((void*)(l_Lean_registerAttributeOfBuilder___lam__0), 3, 2);
lean_closure_set(v___f_4450_, 0, v_addEntryFn_4446_);
lean_closure_set(v___f_4450_, 1, v___x_4449_);
v___x_4451_ = lean_box(0);
v___x_4452_ = 1;
if (v_logWrites_4448_ == 0)
{
lean_object* v___x_4453_; lean_object* v___x_4455_; 
lean_inc_ref(v_toEnvExtension_4445_);
v___x_4453_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4445_, v_env_4430_, v___f_4450_, v_asyncMode_4447_, v___x_4451_, v___x_4452_);
if (v_isShared_4440_ == 0)
{
lean_ctor_set(v___x_4439_, 0, v___x_4453_);
v___x_4455_ = v___x_4439_;
goto v_reusejp_4454_;
}
else
{
lean_object* v_reuseFailAlloc_4456_; 
v_reuseFailAlloc_4456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4456_, 0, v___x_4453_);
v___x_4455_ = v_reuseFailAlloc_4456_;
goto v_reusejp_4454_;
}
v_reusejp_4454_:
{
return v___x_4455_;
}
}
else
{
lean_object* v___x_4457_; lean_object* v___x_4458_; lean_object* v___x_4460_; 
lean_inc_ref_n(v_toEnvExtension_4445_, 2);
v___x_4457_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4445_, v_env_4430_);
lean_dec_ref(v_env_4430_);
v___x_4458_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4445_, v___x_4457_, v___f_4450_, v_asyncMode_4447_, v___x_4451_, v___x_4452_);
if (v_isShared_4440_ == 0)
{
lean_ctor_set(v___x_4439_, 0, v___x_4458_);
v___x_4460_ = v___x_4439_;
goto v_reusejp_4459_;
}
else
{
lean_object* v_reuseFailAlloc_4461_; 
v_reuseFailAlloc_4461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4461_, 0, v___x_4458_);
v___x_4460_ = v_reuseFailAlloc_4461_;
goto v_reusejp_4459_;
}
v_reusejp_4459_:
{
return v___x_4460_;
}
}
}
else
{
lean_object* v___x_4462_; lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v___x_4467_; lean_object* v___x_4469_; 
lean_inc(v_name_4442_);
lean_dec(v_a_4437_);
lean_dec_ref_known(v_entry_4435_, 3);
lean_dec_ref(v_env_4430_);
v___x_4462_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__2));
v___x_4463_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4442_, v___x_4443_);
v___x_4464_ = lean_string_append(v___x_4462_, v___x_4463_);
lean_dec_ref(v___x_4463_);
v___x_4465_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__3));
v___x_4466_ = lean_string_append(v___x_4464_, v___x_4465_);
v___x_4467_ = lean_mk_io_user_error(v___x_4466_);
if (v_isShared_4440_ == 0)
{
lean_ctor_set_tag(v___x_4439_, 1);
lean_ctor_set(v___x_4439_, 0, v___x_4467_);
v___x_4469_ = v___x_4439_;
goto v_reusejp_4468_;
}
else
{
lean_object* v_reuseFailAlloc_4470_; 
v_reuseFailAlloc_4470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4470_, 0, v___x_4467_);
v___x_4469_ = v_reuseFailAlloc_4470_;
goto v_reusejp_4468_;
}
v_reusejp_4468_:
{
return v___x_4469_;
}
}
}
}
else
{
lean_object* v_a_4472_; lean_object* v___x_4474_; uint8_t v_isShared_4475_; uint8_t v_isSharedCheck_4479_; 
lean_dec_ref_known(v_entry_4435_, 3);
lean_dec_ref(v_env_4430_);
v_a_4472_ = lean_ctor_get(v___x_4436_, 0);
v_isSharedCheck_4479_ = !lean_is_exclusive(v___x_4436_);
if (v_isSharedCheck_4479_ == 0)
{
v___x_4474_ = v___x_4436_;
v_isShared_4475_ = v_isSharedCheck_4479_;
goto v_resetjp_4473_;
}
else
{
lean_inc(v_a_4472_);
lean_dec(v___x_4436_);
v___x_4474_ = lean_box(0);
v_isShared_4475_ = v_isSharedCheck_4479_;
goto v_resetjp_4473_;
}
v_resetjp_4473_:
{
lean_object* v___x_4477_; 
if (v_isShared_4475_ == 0)
{
v___x_4477_ = v___x_4474_;
goto v_reusejp_4476_;
}
else
{
lean_object* v_reuseFailAlloc_4478_; 
v_reuseFailAlloc_4478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4478_, 0, v_a_4472_);
v___x_4477_ = v_reuseFailAlloc_4478_;
goto v_reusejp_4476_;
}
v_reusejp_4476_:
{
return v___x_4477_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___boxed(lean_object* v_env_4480_, lean_object* v_builderId_4481_, lean_object* v_ref_4482_, lean_object* v_args_4483_, lean_object* v_a_4484_){
_start:
{
lean_object* v_res_4485_; 
v_res_4485_ = l_Lean_registerAttributeOfBuilder(v_env_4480_, v_builderId_4481_, v_ref_4482_, v_args_4483_);
return v_res_4485_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(lean_object* v_x_4486_, lean_object* v___y_4487_, lean_object* v___y_4488_){
_start:
{
if (lean_obj_tag(v_x_4486_) == 0)
{
lean_object* v_a_4490_; lean_object* v___x_4491_; lean_object* v___x_4492_; 
v_a_4490_ = lean_ctor_get(v_x_4486_, 0);
lean_inc(v_a_4490_);
lean_dec_ref_known(v_x_4486_, 1);
v___x_4491_ = l_Lean_stringToMessageData(v_a_4490_);
v___x_4492_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_4491_, v___y_4487_, v___y_4488_);
return v___x_4492_;
}
else
{
lean_object* v_a_4493_; lean_object* v___x_4495_; uint8_t v_isShared_4496_; uint8_t v_isSharedCheck_4500_; 
v_a_4493_ = lean_ctor_get(v_x_4486_, 0);
v_isSharedCheck_4500_ = !lean_is_exclusive(v_x_4486_);
if (v_isSharedCheck_4500_ == 0)
{
v___x_4495_ = v_x_4486_;
v_isShared_4496_ = v_isSharedCheck_4500_;
goto v_resetjp_4494_;
}
else
{
lean_inc(v_a_4493_);
lean_dec(v_x_4486_);
v___x_4495_ = lean_box(0);
v_isShared_4496_ = v_isSharedCheck_4500_;
goto v_resetjp_4494_;
}
v_resetjp_4494_:
{
lean_object* v___x_4498_; 
if (v_isShared_4496_ == 0)
{
lean_ctor_set_tag(v___x_4495_, 0);
v___x_4498_ = v___x_4495_;
goto v_reusejp_4497_;
}
else
{
lean_object* v_reuseFailAlloc_4499_; 
v_reuseFailAlloc_4499_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4499_, 0, v_a_4493_);
v___x_4498_ = v_reuseFailAlloc_4499_;
goto v_reusejp_4497_;
}
v_reusejp_4497_:
{
return v___x_4498_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg___boxed(lean_object* v_x_4501_, lean_object* v___y_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_){
_start:
{
lean_object* v_res_4505_; 
v_res_4505_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v_x_4501_, v___y_4502_, v___y_4503_);
lean_dec(v___y_4503_);
lean_dec_ref(v___y_4502_);
return v_res_4505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_add(lean_object* v_declName_4506_, lean_object* v_attrName_4507_, lean_object* v_stx_4508_, uint8_t v_kind_4509_, lean_object* v_a_4510_, lean_object* v_a_4511_){
_start:
{
lean_object* v___x_4513_; lean_object* v_env_4514_; lean_object* v___x_4515_; lean_object* v___x_4516_; 
v___x_4513_ = lean_st_ref_get(v_a_4511_);
v_env_4514_ = lean_ctor_get(v___x_4513_, 0);
lean_inc_ref(v_env_4514_);
lean_dec(v___x_4513_);
v___x_4515_ = l_Lean_getAttributeImpl(v_env_4514_, v_attrName_4507_);
lean_dec_ref(v_env_4514_);
v___x_4516_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v___x_4515_, v_a_4510_, v_a_4511_);
if (lean_obj_tag(v___x_4516_) == 0)
{
lean_object* v_a_4517_; lean_object* v_add_4518_; lean_object* v___x_4519_; lean_object* v___x_4520_; 
v_a_4517_ = lean_ctor_get(v___x_4516_, 0);
lean_inc(v_a_4517_);
lean_dec_ref_known(v___x_4516_, 1);
v_add_4518_ = lean_ctor_get(v_a_4517_, 1);
lean_inc_ref(v_add_4518_);
lean_dec(v_a_4517_);
v___x_4519_ = lean_box(v_kind_4509_);
lean_inc(v_a_4511_);
lean_inc_ref(v_a_4510_);
v___x_4520_ = lean_apply_6(v_add_4518_, v_declName_4506_, v_stx_4508_, v___x_4519_, v_a_4510_, v_a_4511_, lean_box(0));
return v___x_4520_;
}
else
{
lean_object* v_a_4521_; lean_object* v___x_4523_; uint8_t v_isShared_4524_; uint8_t v_isSharedCheck_4528_; 
lean_dec(v_stx_4508_);
lean_dec(v_declName_4506_);
v_a_4521_ = lean_ctor_get(v___x_4516_, 0);
v_isSharedCheck_4528_ = !lean_is_exclusive(v___x_4516_);
if (v_isSharedCheck_4528_ == 0)
{
v___x_4523_ = v___x_4516_;
v_isShared_4524_ = v_isSharedCheck_4528_;
goto v_resetjp_4522_;
}
else
{
lean_inc(v_a_4521_);
lean_dec(v___x_4516_);
v___x_4523_ = lean_box(0);
v_isShared_4524_ = v_isSharedCheck_4528_;
goto v_resetjp_4522_;
}
v_resetjp_4522_:
{
lean_object* v___x_4526_; 
if (v_isShared_4524_ == 0)
{
v___x_4526_ = v___x_4523_;
goto v_reusejp_4525_;
}
else
{
lean_object* v_reuseFailAlloc_4527_; 
v_reuseFailAlloc_4527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4527_, 0, v_a_4521_);
v___x_4526_ = v_reuseFailAlloc_4527_;
goto v_reusejp_4525_;
}
v_reusejp_4525_:
{
return v___x_4526_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_add___boxed(lean_object* v_declName_4529_, lean_object* v_attrName_4530_, lean_object* v_stx_4531_, lean_object* v_kind_4532_, lean_object* v_a_4533_, lean_object* v_a_4534_, lean_object* v_a_4535_){
_start:
{
uint8_t v_kind_boxed_4536_; lean_object* v_res_4537_; 
v_kind_boxed_4536_ = lean_unbox(v_kind_4532_);
v_res_4537_ = l_Lean_Attribute_add(v_declName_4529_, v_attrName_4530_, v_stx_4531_, v_kind_boxed_4536_, v_a_4533_, v_a_4534_);
lean_dec(v_a_4534_);
lean_dec_ref(v_a_4533_);
return v_res_4537_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(lean_object* v_00_u03b1_4538_, lean_object* v_x_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_){
_start:
{
lean_object* v___x_4543_; 
v___x_4543_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v_x_4539_, v___y_4540_, v___y_4541_);
return v___x_4543_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___boxed(lean_object* v_00_u03b1_4544_, lean_object* v_x_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_, lean_object* v___y_4548_){
_start:
{
lean_object* v_res_4549_; 
v_res_4549_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(v_00_u03b1_4544_, v_x_4545_, v___y_4546_, v___y_4547_);
lean_dec(v___y_4547_);
lean_dec_ref(v___y_4546_);
return v_res_4549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_erase(lean_object* v_declName_4550_, lean_object* v_attrName_4551_, lean_object* v_a_4552_, lean_object* v_a_4553_){
_start:
{
lean_object* v___x_4555_; lean_object* v_env_4556_; lean_object* v___x_4557_; lean_object* v___x_4558_; 
v___x_4555_ = lean_st_ref_get(v_a_4553_);
v_env_4556_ = lean_ctor_get(v___x_4555_, 0);
lean_inc_ref(v_env_4556_);
lean_dec(v___x_4555_);
v___x_4557_ = l_Lean_getAttributeImpl(v_env_4556_, v_attrName_4551_);
lean_dec_ref(v_env_4556_);
v___x_4558_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v___x_4557_, v_a_4552_, v_a_4553_);
if (lean_obj_tag(v___x_4558_) == 0)
{
lean_object* v_a_4559_; lean_object* v_erase_4560_; lean_object* v___x_4561_; 
v_a_4559_ = lean_ctor_get(v___x_4558_, 0);
lean_inc(v_a_4559_);
lean_dec_ref_known(v___x_4558_, 1);
v_erase_4560_ = lean_ctor_get(v_a_4559_, 2);
lean_inc_ref(v_erase_4560_);
lean_dec(v_a_4559_);
lean_inc(v_a_4553_);
lean_inc_ref(v_a_4552_);
v___x_4561_ = lean_apply_4(v_erase_4560_, v_declName_4550_, v_a_4552_, v_a_4553_, lean_box(0));
return v___x_4561_;
}
else
{
lean_object* v_a_4562_; lean_object* v___x_4564_; uint8_t v_isShared_4565_; uint8_t v_isSharedCheck_4569_; 
lean_dec(v_declName_4550_);
v_a_4562_ = lean_ctor_get(v___x_4558_, 0);
v_isSharedCheck_4569_ = !lean_is_exclusive(v___x_4558_);
if (v_isSharedCheck_4569_ == 0)
{
v___x_4564_ = v___x_4558_;
v_isShared_4565_ = v_isSharedCheck_4569_;
goto v_resetjp_4563_;
}
else
{
lean_inc(v_a_4562_);
lean_dec(v___x_4558_);
v___x_4564_ = lean_box(0);
v_isShared_4565_ = v_isSharedCheck_4569_;
goto v_resetjp_4563_;
}
v_resetjp_4563_:
{
lean_object* v___x_4567_; 
if (v_isShared_4565_ == 0)
{
v___x_4567_ = v___x_4564_;
goto v_reusejp_4566_;
}
else
{
lean_object* v_reuseFailAlloc_4568_; 
v_reuseFailAlloc_4568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4568_, 0, v_a_4562_);
v___x_4567_ = v_reuseFailAlloc_4568_;
goto v_reusejp_4566_;
}
v_reusejp_4566_:
{
return v___x_4567_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_erase___boxed(lean_object* v_declName_4570_, lean_object* v_attrName_4571_, lean_object* v_a_4572_, lean_object* v_a_4573_, lean_object* v_a_4574_){
_start:
{
lean_object* v_res_4575_; 
v_res_4575_ = l_Lean_Attribute_erase(v_declName_4570_, v_attrName_4571_, v_a_4572_, v_a_4573_);
lean_dec(v_a_4573_);
lean_dec_ref(v_a_4572_);
return v_res_4575_;
}
}
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___lam__0(lean_object* v___y_4576_, lean_object* v_ps_4577_){
_start:
{
lean_object* v_importedEntries_4578_; lean_object* v___x_4580_; uint8_t v_isShared_4581_; uint8_t v_isSharedCheck_4585_; 
v_importedEntries_4578_ = lean_ctor_get(v_ps_4577_, 0);
v_isSharedCheck_4585_ = !lean_is_exclusive(v_ps_4577_);
if (v_isSharedCheck_4585_ == 0)
{
lean_object* v_unused_4586_; 
v_unused_4586_ = lean_ctor_get(v_ps_4577_, 1);
lean_dec(v_unused_4586_);
v___x_4580_ = v_ps_4577_;
v_isShared_4581_ = v_isSharedCheck_4585_;
goto v_resetjp_4579_;
}
else
{
lean_inc(v_importedEntries_4578_);
lean_dec(v_ps_4577_);
v___x_4580_ = lean_box(0);
v_isShared_4581_ = v_isSharedCheck_4585_;
goto v_resetjp_4579_;
}
v_resetjp_4579_:
{
lean_object* v___x_4583_; 
if (v_isShared_4581_ == 0)
{
lean_ctor_set(v___x_4580_, 1, v___y_4576_);
v___x_4583_ = v___x_4580_;
goto v_reusejp_4582_;
}
else
{
lean_object* v_reuseFailAlloc_4584_; 
v_reuseFailAlloc_4584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4584_, 0, v_importedEntries_4578_);
lean_ctor_set(v_reuseFailAlloc_4584_, 1, v___y_4576_);
v___x_4583_ = v_reuseFailAlloc_4584_;
goto v_reusejp_4582_;
}
v_reusejp_4582_:
{
return v___x_4583_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(lean_object* v_x_4587_, lean_object* v_x_4588_){
_start:
{
if (lean_obj_tag(v_x_4588_) == 0)
{
return v_x_4587_;
}
else
{
lean_object* v_key_4589_; lean_object* v_value_4590_; lean_object* v_tail_4591_; lean_object* v_newEntries_4592_; lean_object* v_map_4593_; uint8_t v___x_4594_; 
v_key_4589_ = lean_ctor_get(v_x_4588_, 0);
lean_inc(v_key_4589_);
v_value_4590_ = lean_ctor_get(v_x_4588_, 1);
lean_inc(v_value_4590_);
v_tail_4591_ = lean_ctor_get(v_x_4588_, 2);
lean_inc(v_tail_4591_);
lean_dec_ref_known(v_x_4588_, 3);
v_newEntries_4592_ = lean_ctor_get(v_x_4587_, 0);
v_map_4593_ = lean_ctor_get(v_x_4587_, 1);
v___x_4594_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_map_4593_, v_key_4589_);
if (v___x_4594_ == 0)
{
lean_object* v___x_4596_; uint8_t v_isShared_4597_; uint8_t v_isSharedCheck_4603_; 
lean_inc_ref(v_map_4593_);
lean_inc(v_newEntries_4592_);
v_isSharedCheck_4603_ = !lean_is_exclusive(v_x_4587_);
if (v_isSharedCheck_4603_ == 0)
{
lean_object* v_unused_4604_; lean_object* v_unused_4605_; 
v_unused_4604_ = lean_ctor_get(v_x_4587_, 1);
lean_dec(v_unused_4604_);
v_unused_4605_ = lean_ctor_get(v_x_4587_, 0);
lean_dec(v_unused_4605_);
v___x_4596_ = v_x_4587_;
v_isShared_4597_ = v_isSharedCheck_4603_;
goto v_resetjp_4595_;
}
else
{
lean_dec(v_x_4587_);
v___x_4596_ = lean_box(0);
v_isShared_4597_ = v_isSharedCheck_4603_;
goto v_resetjp_4595_;
}
v_resetjp_4595_:
{
lean_object* v___x_4598_; lean_object* v___x_4600_; 
v___x_4598_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_map_4593_, v_key_4589_, v_value_4590_);
if (v_isShared_4597_ == 0)
{
lean_ctor_set(v___x_4596_, 1, v___x_4598_);
v___x_4600_ = v___x_4596_;
goto v_reusejp_4599_;
}
else
{
lean_object* v_reuseFailAlloc_4602_; 
v_reuseFailAlloc_4602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4602_, 0, v_newEntries_4592_);
lean_ctor_set(v_reuseFailAlloc_4602_, 1, v___x_4598_);
v___x_4600_ = v_reuseFailAlloc_4602_;
goto v_reusejp_4599_;
}
v_reusejp_4599_:
{
v_x_4587_ = v___x_4600_;
v_x_4588_ = v_tail_4591_;
goto _start;
}
}
}
else
{
lean_dec(v_value_4590_);
lean_dec(v_key_4589_);
v_x_4588_ = v_tail_4591_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(lean_object* v_as_4607_, size_t v_i_4608_, size_t v_stop_4609_, lean_object* v_b_4610_){
_start:
{
uint8_t v___x_4611_; 
v___x_4611_ = lean_usize_dec_eq(v_i_4608_, v_stop_4609_);
if (v___x_4611_ == 0)
{
lean_object* v___x_4612_; lean_object* v___x_4613_; size_t v___x_4614_; size_t v___x_4615_; 
v___x_4612_ = lean_array_uget_borrowed(v_as_4607_, v_i_4608_);
lean_inc(v___x_4612_);
v___x_4613_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(v_b_4610_, v___x_4612_);
v___x_4614_ = ((size_t)1ULL);
v___x_4615_ = lean_usize_add(v_i_4608_, v___x_4614_);
v_i_4608_ = v___x_4615_;
v_b_4610_ = v___x_4613_;
goto _start;
}
else
{
return v_b_4610_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1___boxed(lean_object* v_as_4617_, lean_object* v_i_4618_, lean_object* v_stop_4619_, lean_object* v_b_4620_){
_start:
{
size_t v_i_boxed_4621_; size_t v_stop_boxed_4622_; lean_object* v_res_4623_; 
v_i_boxed_4621_ = lean_unbox_usize(v_i_4618_);
lean_dec(v_i_4618_);
v_stop_boxed_4622_ = lean_unbox_usize(v_stop_4619_);
lean_dec(v_stop_4619_);
v_res_4623_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(v_as_4617_, v_i_boxed_4621_, v_stop_boxed_4622_, v_b_4620_);
lean_dec_ref(v_as_4617_);
return v_res_4623_;
}
}
LEAN_EXPORT lean_object* lean_update_env_attributes(lean_object* v_env_4624_){
_start:
{
lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___x_4628_; lean_object* v_toEnvExtension_4629_; lean_object* v_asyncMode_4630_; uint8_t v_logWrites_4631_; lean_object* v___y_4633_; lean_object* v___x_4642_; uint8_t v___x_4643_; lean_object* v___x_4644_; lean_object* v___x_4645_; lean_object* v_state_4646_; lean_object* v_buckets_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; uint8_t v___x_4650_; 
v___x_4626_ = l_Lean_attributeMapRef;
v___x_4627_ = lean_st_ref_get(v___x_4626_);
v___x_4628_ = l_Lean_attributeExtension;
v_toEnvExtension_4629_ = lean_ctor_get(v___x_4628_, 0);
v_asyncMode_4630_ = lean_ctor_get(v_toEnvExtension_4629_, 2);
v_logWrites_4631_ = lean_ctor_get_uint8(v_toEnvExtension_4629_, sizeof(void*)*6);
v___x_4642_ = lean_box(0);
v___x_4643_ = 0;
v___x_4644_ = lean_obj_once(&l_Lean_isAttribute___closed__0, &l_Lean_isAttribute___closed__0_once, _init_l_Lean_isAttribute___closed__0);
v___x_4645_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4644_, v_toEnvExtension_4629_, v_env_4624_, v_asyncMode_4630_, v___x_4642_, v___x_4643_);
v_state_4646_ = lean_ctor_get(v___x_4645_, 1);
lean_inc(v_state_4646_);
lean_dec(v___x_4645_);
v_buckets_4647_ = lean_ctor_get(v___x_4627_, 1);
lean_inc_ref(v_buckets_4647_);
lean_dec(v___x_4627_);
v___x_4648_ = lean_unsigned_to_nat(0u);
v___x_4649_ = lean_array_get_size(v_buckets_4647_);
v___x_4650_ = lean_nat_dec_lt(v___x_4648_, v___x_4649_);
if (v___x_4650_ == 0)
{
lean_dec_ref(v_buckets_4647_);
v___y_4633_ = v_state_4646_;
goto v___jp_4632_;
}
else
{
size_t v___x_4651_; size_t v___x_4652_; lean_object* v___x_4653_; 
v___x_4651_ = ((size_t)0ULL);
v___x_4652_ = lean_usize_of_nat(v___x_4649_);
v___x_4653_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(v_buckets_4647_, v___x_4651_, v___x_4652_, v_state_4646_);
lean_dec_ref(v_buckets_4647_);
v___y_4633_ = v___x_4653_;
goto v___jp_4632_;
}
v___jp_4632_:
{
lean_object* v___f_4634_; lean_object* v___x_4635_; uint8_t v___x_4636_; 
v___f_4634_ = lean_alloc_closure((void*)(l_Lean_updateEnvAttributesImpl___lam__0), 2, 1);
lean_closure_set(v___f_4634_, 0, v___y_4633_);
v___x_4635_ = lean_box(0);
v___x_4636_ = 1;
if (v_logWrites_4631_ == 0)
{
lean_object* v___x_4637_; lean_object* v___x_4638_; 
lean_inc_ref(v_toEnvExtension_4629_);
v___x_4637_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4629_, v_env_4624_, v___f_4634_, v_asyncMode_4630_, v___x_4635_, v___x_4636_);
v___x_4638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4638_, 0, v___x_4637_);
return v___x_4638_;
}
else
{
lean_object* v___x_4639_; lean_object* v___x_4640_; lean_object* v___x_4641_; 
lean_inc_ref_n(v_toEnvExtension_4629_, 2);
v___x_4639_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4629_, v_env_4624_);
lean_dec_ref(v_env_4624_);
v___x_4640_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4629_, v___x_4639_, v___f_4634_, v_asyncMode_4630_, v___x_4635_, v___x_4636_);
v___x_4641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4641_, 0, v___x_4640_);
return v___x_4641_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___boxed(lean_object* v_env_4654_, lean_object* v_a_4655_){
_start:
{
lean_object* v_res_4656_; 
v_res_4656_ = lean_update_env_attributes(v_env_4654_);
return v_res_4656_;
}
}
LEAN_EXPORT lean_object* lean_get_num_attributes(){
_start:
{
lean_object* v___x_4658_; lean_object* v___x_4659_; lean_object* v_size_4660_; lean_object* v___x_4661_; 
v___x_4658_ = l_Lean_attributeMapRef;
v___x_4659_ = lean_st_ref_get(v___x_4658_);
v_size_4660_ = lean_ctor_get(v___x_4659_, 0);
lean_inc(v_size_4660_);
lean_dec(v___x_4659_);
v___x_4661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4661_, 0, v_size_4660_);
return v___x_4661_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNumBuiltinAttributesImpl___boxed(lean_object* v_a_4662_){
_start:
{
lean_object* v_res_4663_; 
v_res_4663_ = lean_get_num_attributes();
return v_res_4663_;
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
