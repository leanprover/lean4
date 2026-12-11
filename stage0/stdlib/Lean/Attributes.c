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
lean_object* l_Lean_PersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_instInhabitedEnvExtension_default___redArg();
extern lean_object* l_Lean_instInhabitedMessageData_default;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_isIdent(lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Array_binSearchAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_findByName_x3f___redArg(lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Environment_logDeclChange(lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Array_reverse___redArg(lean_object*);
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
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*);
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
static const lean_string_object l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Attribute `["};
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__0 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1;
static const lean_string_object l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` cannot be erased"};
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__2 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3;
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_instInhabitedAttributeImpl_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedAttributeImpl_default___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__0_value;
static const lean_closure_object l_Lean_instInhabitedAttributeImpl_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instInhabitedAttributeImpl_default___lam__1___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__4_value)} };
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__1_value;
static const lean_ctor_object l_Lean_instInhabitedAttributeImpl_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedAttributeImplCore_default___closed__4_value),((lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__0_value),((lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__1_value)}};
static const lean_object* l_Lean_instInhabitedAttributeImpl_default___closed__2 = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedAttributeImpl_default = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT const lean_object* l_Lean_instInhabitedAttributeImpl = (const lean_object*)&l_Lean_instInhabitedAttributeImpl_default___closed__2_value;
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
static const lean_string_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "Unexpected attribute argument: This attribute takes no arguments"};
static const lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__0 = (const lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__0_value;
static lean_once_cell_t l_Lean_Attribute_Builtin_ensureNoArgs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__1;
static const lean_string_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__2 = (const lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value;
static const lean_string_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "class"};
static const lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__3 = (const lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__3_value;
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__4_value_aux_0),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__4_value_aux_1),((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__4_value_aux_2),((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__3_value),LEAN_SCALAR_PTR_LITERAL(149, 14, 146, 125, 144, 1, 65, 64)}};
static const lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__4 = (const lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__4_value;
static const lean_string_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simple"};
static const lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___closed__5 = (const lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__5_value;
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value_aux_0),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__6_value_aux_1),((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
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
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value_aux_1),((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value_aux_2),((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(17, 202, 70, 6, 8, 133, 137, 74)}};
static const lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___closed__1 = (const lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__1_value;
static const lean_string_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "export"};
static const lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___closed__2 = (const lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__2_value;
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value_aux_0),((lean_object*)&l_Lean_AttributeImplCore_ref___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Attribute_Builtin_getIdent_x3f___closed__3_value_aux_1),((lean_object*)&l_Lean_Attribute_Builtin_ensureNoArgs___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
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
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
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
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_closure_object l_Lean_registerTagAttribute___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerTagAttribute___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_registerTagAttribute___closed__0 = (const lean_object*)&l_Lean_registerTagAttribute___closed__0_value;
static const lean_closure_object l_Lean_registerTagAttribute___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_registerTagAttribute___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_closure_object l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1_value;
static const lean_closure_object l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_isAttribute(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isAttribute___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAttributeNames(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl(lean_object*, lean_object*);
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
uint8_t v___y_1029__boxed_314_; lean_object* v_res_315_; 
v___y_1029__boxed_314_ = lean_unbox(v___y_310_);
v_res_315_ = l_Lean_instInhabitedAttributeImpl_default___lam__0(v_x_308_, v___y_309_, v___y_1029__boxed_314_, v___y_311_, v___y_312_);
lean_dec(v___y_312_);
lean_dec_ref(v___y_311_);
lean_dec(v___y_309_);
lean_dec(v_x_308_);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(lean_object* v_msgData_335_, lean_object* v___y_336_, lean_object* v___y_337_){
_start:
{
lean_object* v___x_339_; lean_object* v_toCold_340_; lean_object* v_env_341_; lean_object* v_options_342_; uint8_t v___x_343_; lean_object* v_env_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; 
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
v___x_348_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_348_, 0, v___x_347_);
lean_ctor_set(v___x_348_, 1, v_msgData_335_);
v___x_349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_349_, 0, v___x_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___boxed(lean_object* v_msgData_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
lean_object* v_res_354_; 
v_res_354_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(v_msgData_350_, v___y_351_, v___y_352_);
lean_dec(v___y_352_);
lean_dec_ref(v___y_351_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(lean_object* v_msg_355_, lean_object* v___y_356_, lean_object* v___y_357_){
_start:
{
lean_object* v_ref_359_; lean_object* v___x_360_; lean_object* v_a_361_; lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_369_; 
v_ref_359_ = lean_ctor_get(v___y_356_, 2);
v___x_360_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(v_msg_355_, v___y_356_, v___y_357_);
v_a_361_ = lean_ctor_get(v___x_360_, 0);
v_isSharedCheck_369_ = !lean_is_exclusive(v___x_360_);
if (v_isSharedCheck_369_ == 0)
{
v___x_363_ = v___x_360_;
v_isShared_364_ = v_isSharedCheck_369_;
goto v_resetjp_362_;
}
else
{
lean_inc(v_a_361_);
lean_dec(v___x_360_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_369_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
lean_object* v___x_365_; lean_object* v___x_367_; 
lean_inc(v_ref_359_);
v___x_365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_365_, 0, v_ref_359_);
lean_ctor_set(v___x_365_, 1, v_a_361_);
if (v_isShared_364_ == 0)
{
lean_ctor_set_tag(v___x_363_, 1);
lean_ctor_set(v___x_363_, 0, v___x_365_);
v___x_367_ = v___x_363_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v___x_365_);
v___x_367_ = v_reuseFailAlloc_368_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
return v___x_367_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg___boxed(lean_object* v_msg_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v_msg_370_, v___y_371_, v___y_372_);
lean_dec(v___y_372_);
lean_dec_ref(v___y_371_);
return v_res_374_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1(void){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_376_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__0));
v___x_377_ = l_Lean_stringToMessageData(v___x_376_);
return v___x_377_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__2));
v___x_380_ = l_Lean_stringToMessageData(v___x_379_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1(lean_object* v___x_381_, lean_object* v_decl_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v_name_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; 
v_name_386_ = lean_ctor_get(v___x_381_, 1);
lean_inc(v_name_386_);
lean_dec_ref(v___x_381_);
v___x_387_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1);
v___x_388_ = l_Lean_MessageData_ofName(v_name_386_);
v___x_389_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_389_, 0, v___x_387_);
lean_ctor_set(v___x_389_, 1, v___x_388_);
v___x_390_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3);
v___x_391_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_391_, 0, v___x_389_);
lean_ctor_set(v___x_391_, 1, v___x_390_);
v___x_392_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_391_, v___y_383_, v___y_384_);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedAttributeImpl_default___lam__1___boxed(lean_object* v___x_393_, lean_object* v_decl_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_){
_start:
{
lean_object* v_res_398_; 
v_res_398_ = l_Lean_instInhabitedAttributeImpl_default___lam__1(v___x_393_, v_decl_394_, v___y_395_, v___y_396_);
lean_dec(v___y_396_);
lean_dec_ref(v___y_395_);
lean_dec(v_decl_394_);
return v_res_398_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0(lean_object* v_00_u03b1_407_, lean_object* v_msg_408_, lean_object* v___y_409_, lean_object* v___y_410_){
_start:
{
lean_object* v___x_412_; 
v___x_412_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v_msg_408_, v___y_409_, v___y_410_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___boxed(lean_object* v_00_u03b1_413_, lean_object* v_msg_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_){
_start:
{
lean_object* v_res_418_; 
v_res_418_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0(v_00_u03b1_413_, v_msg_414_, v___y_415_, v___y_416_);
lean_dec(v___y_416_);
lean_dec_ref(v___y_415_);
return v_res_418_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_420_ = lean_box(0);
v___x_421_ = lean_unsigned_to_nat(16u);
v___x_422_ = lean_mk_array(v___x_421_, v___x_420_);
return v___x_422_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_423_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_424_ = lean_unsigned_to_nat(0u);
v___x_425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
lean_ctor_set(v___x_425_, 1, v___x_423_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_427_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_428_ = lean_st_mk_ref(v___x_427_);
v___x_429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_429_, 0, v___x_428_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2____boxed(lean_object* v_a_430_){
_start:
{
lean_object* v_res_431_; 
v_res_431_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_();
return v_res_431_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(lean_object* v_a_432_, lean_object* v_x_433_){
_start:
{
if (lean_obj_tag(v_x_433_) == 0)
{
uint8_t v___x_434_; 
v___x_434_ = 0;
return v___x_434_;
}
else
{
lean_object* v_key_435_; lean_object* v_tail_436_; uint8_t v___x_437_; 
v_key_435_ = lean_ctor_get(v_x_433_, 0);
v_tail_436_ = lean_ctor_get(v_x_433_, 2);
v___x_437_ = lean_name_eq(v_key_435_, v_a_432_);
if (v___x_437_ == 0)
{
v_x_433_ = v_tail_436_;
goto _start;
}
else
{
return v___x_437_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg___boxed(lean_object* v_a_439_, lean_object* v_x_440_){
_start:
{
uint8_t v_res_441_; lean_object* v_r_442_; 
v_res_441_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_439_, v_x_440_);
lean_dec(v_x_440_);
lean_dec(v_a_439_);
v_r_442_ = lean_box(v_res_441_);
return v_r_442_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(lean_object* v_m_443_, lean_object* v_a_444_){
_start:
{
lean_object* v_buckets_445_; lean_object* v___x_446_; uint64_t v___y_448_; 
v_buckets_445_ = lean_ctor_get(v_m_443_, 1);
v___x_446_ = lean_array_get_size(v_buckets_445_);
if (lean_obj_tag(v_a_444_) == 0)
{
uint64_t v___x_462_; 
v___x_462_ = 1723ULL;
v___y_448_ = v___x_462_;
goto v___jp_447_;
}
else
{
uint64_t v_hash_463_; 
v_hash_463_ = lean_ctor_get_uint64(v_a_444_, sizeof(void*)*2);
v___y_448_ = v_hash_463_;
goto v___jp_447_;
}
v___jp_447_:
{
uint64_t v___x_449_; uint64_t v___x_450_; uint64_t v_fold_451_; uint64_t v___x_452_; uint64_t v___x_453_; uint64_t v___x_454_; size_t v___x_455_; size_t v___x_456_; size_t v___x_457_; size_t v___x_458_; size_t v___x_459_; lean_object* v___x_460_; uint8_t v___x_461_; 
v___x_449_ = 32ULL;
v___x_450_ = lean_uint64_shift_right(v___y_448_, v___x_449_);
v_fold_451_ = lean_uint64_xor(v___y_448_, v___x_450_);
v___x_452_ = 16ULL;
v___x_453_ = lean_uint64_shift_right(v_fold_451_, v___x_452_);
v___x_454_ = lean_uint64_xor(v_fold_451_, v___x_453_);
v___x_455_ = lean_uint64_to_usize(v___x_454_);
v___x_456_ = lean_usize_of_nat(v___x_446_);
v___x_457_ = ((size_t)1ULL);
v___x_458_ = lean_usize_sub(v___x_456_, v___x_457_);
v___x_459_ = lean_usize_land(v___x_455_, v___x_458_);
v___x_460_ = lean_array_uget_borrowed(v_buckets_445_, v___x_459_);
v___x_461_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_444_, v___x_460_);
return v___x_461_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg___boxed(lean_object* v_m_464_, lean_object* v_a_465_){
_start:
{
uint8_t v_res_466_; lean_object* v_r_467_; 
v_res_466_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_m_464_, v_a_465_);
lean_dec(v_a_465_);
lean_dec_ref(v_m_464_);
v_r_467_ = lean_box(v_res_466_);
return v_r_467_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(lean_object* v_a_468_, lean_object* v_b_469_, lean_object* v_x_470_){
_start:
{
if (lean_obj_tag(v_x_470_) == 0)
{
lean_dec(v_b_469_);
lean_dec(v_a_468_);
return v_x_470_;
}
else
{
lean_object* v_key_471_; lean_object* v_value_472_; lean_object* v_tail_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_485_; 
v_key_471_ = lean_ctor_get(v_x_470_, 0);
v_value_472_ = lean_ctor_get(v_x_470_, 1);
v_tail_473_ = lean_ctor_get(v_x_470_, 2);
v_isSharedCheck_485_ = !lean_is_exclusive(v_x_470_);
if (v_isSharedCheck_485_ == 0)
{
v___x_475_ = v_x_470_;
v_isShared_476_ = v_isSharedCheck_485_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_tail_473_);
lean_inc(v_value_472_);
lean_inc(v_key_471_);
lean_dec(v_x_470_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_485_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
uint8_t v___x_477_; 
v___x_477_ = lean_name_eq(v_key_471_, v_a_468_);
if (v___x_477_ == 0)
{
lean_object* v___x_478_; lean_object* v___x_480_; 
v___x_478_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(v_a_468_, v_b_469_, v_tail_473_);
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 2, v___x_478_);
v___x_480_ = v___x_475_;
goto v_reusejp_479_;
}
else
{
lean_object* v_reuseFailAlloc_481_; 
v_reuseFailAlloc_481_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_481_, 0, v_key_471_);
lean_ctor_set(v_reuseFailAlloc_481_, 1, v_value_472_);
lean_ctor_set(v_reuseFailAlloc_481_, 2, v___x_478_);
v___x_480_ = v_reuseFailAlloc_481_;
goto v_reusejp_479_;
}
v_reusejp_479_:
{
return v___x_480_;
}
}
else
{
lean_object* v___x_483_; 
lean_dec(v_value_472_);
lean_dec(v_key_471_);
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 1, v_b_469_);
lean_ctor_set(v___x_475_, 0, v_a_468_);
v___x_483_ = v___x_475_;
goto v_reusejp_482_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v_a_468_);
lean_ctor_set(v_reuseFailAlloc_484_, 1, v_b_469_);
lean_ctor_set(v_reuseFailAlloc_484_, 2, v_tail_473_);
v___x_483_ = v_reuseFailAlloc_484_;
goto v_reusejp_482_;
}
v_reusejp_482_:
{
return v___x_483_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_486_, lean_object* v_x_487_){
_start:
{
if (lean_obj_tag(v_x_487_) == 0)
{
return v_x_486_;
}
else
{
lean_object* v_key_488_; lean_object* v_value_489_; lean_object* v_tail_490_; lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_516_; 
v_key_488_ = lean_ctor_get(v_x_487_, 0);
v_value_489_ = lean_ctor_get(v_x_487_, 1);
v_tail_490_ = lean_ctor_get(v_x_487_, 2);
v_isSharedCheck_516_ = !lean_is_exclusive(v_x_487_);
if (v_isSharedCheck_516_ == 0)
{
v___x_492_ = v_x_487_;
v_isShared_493_ = v_isSharedCheck_516_;
goto v_resetjp_491_;
}
else
{
lean_inc(v_tail_490_);
lean_inc(v_value_489_);
lean_inc(v_key_488_);
lean_dec(v_x_487_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_516_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v___x_494_; uint64_t v___y_496_; 
v___x_494_ = lean_array_get_size(v_x_486_);
if (lean_obj_tag(v_key_488_) == 0)
{
uint64_t v___x_514_; 
v___x_514_ = 1723ULL;
v___y_496_ = v___x_514_;
goto v___jp_495_;
}
else
{
uint64_t v_hash_515_; 
v_hash_515_ = lean_ctor_get_uint64(v_key_488_, sizeof(void*)*2);
v___y_496_ = v_hash_515_;
goto v___jp_495_;
}
v___jp_495_:
{
uint64_t v___x_497_; uint64_t v___x_498_; uint64_t v_fold_499_; uint64_t v___x_500_; uint64_t v___x_501_; uint64_t v___x_502_; size_t v___x_503_; size_t v___x_504_; size_t v___x_505_; size_t v___x_506_; size_t v___x_507_; lean_object* v___x_508_; lean_object* v___x_510_; 
v___x_497_ = 32ULL;
v___x_498_ = lean_uint64_shift_right(v___y_496_, v___x_497_);
v_fold_499_ = lean_uint64_xor(v___y_496_, v___x_498_);
v___x_500_ = 16ULL;
v___x_501_ = lean_uint64_shift_right(v_fold_499_, v___x_500_);
v___x_502_ = lean_uint64_xor(v_fold_499_, v___x_501_);
v___x_503_ = lean_uint64_to_usize(v___x_502_);
v___x_504_ = lean_usize_of_nat(v___x_494_);
v___x_505_ = ((size_t)1ULL);
v___x_506_ = lean_usize_sub(v___x_504_, v___x_505_);
v___x_507_ = lean_usize_land(v___x_503_, v___x_506_);
v___x_508_ = lean_array_uget_borrowed(v_x_486_, v___x_507_);
lean_inc(v___x_508_);
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 2, v___x_508_);
v___x_510_ = v___x_492_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_key_488_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v_value_489_);
lean_ctor_set(v_reuseFailAlloc_513_, 2, v___x_508_);
v___x_510_ = v_reuseFailAlloc_513_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_511_; 
v___x_511_ = lean_array_uset(v_x_486_, v___x_507_, v___x_510_);
v_x_486_ = v___x_511_;
v_x_487_ = v_tail_490_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3___redArg(lean_object* v_i_517_, lean_object* v_source_518_, lean_object* v_target_519_){
_start:
{
lean_object* v___x_520_; uint8_t v___x_521_; 
v___x_520_ = lean_array_get_size(v_source_518_);
v___x_521_ = lean_nat_dec_lt(v_i_517_, v___x_520_);
if (v___x_521_ == 0)
{
lean_dec_ref(v_source_518_);
lean_dec(v_i_517_);
return v_target_519_;
}
else
{
lean_object* v_es_522_; lean_object* v___x_523_; lean_object* v_source_524_; lean_object* v_target_525_; lean_object* v___x_526_; lean_object* v___x_527_; 
v_es_522_ = lean_array_fget(v_source_518_, v_i_517_);
v___x_523_ = lean_box(0);
v_source_524_ = lean_array_fset(v_source_518_, v_i_517_, v___x_523_);
v_target_525_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(v_target_519_, v_es_522_);
v___x_526_ = lean_unsigned_to_nat(1u);
v___x_527_ = lean_nat_add(v_i_517_, v___x_526_);
lean_dec(v_i_517_);
v_i_517_ = v___x_527_;
v_source_518_ = v_source_524_;
v_target_519_ = v_target_525_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(lean_object* v_data_529_){
_start:
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v_nbuckets_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; 
v___x_530_ = lean_array_get_size(v_data_529_);
v___x_531_ = lean_unsigned_to_nat(2u);
v_nbuckets_532_ = lean_nat_mul(v___x_530_, v___x_531_);
v___x_533_ = lean_unsigned_to_nat(0u);
v___x_534_ = lean_box(0);
v___x_535_ = lean_mk_array(v_nbuckets_532_, v___x_534_);
v___x_536_ = lean_array_propagate_mark(v_data_529_, v___x_535_);
v___x_537_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3___redArg(v___x_533_, v_data_529_, v___x_536_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(lean_object* v_m_538_, lean_object* v_a_539_, lean_object* v_b_540_){
_start:
{
lean_object* v_size_541_; lean_object* v_buckets_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_588_; 
v_size_541_ = lean_ctor_get(v_m_538_, 0);
v_buckets_542_ = lean_ctor_get(v_m_538_, 1);
v_isSharedCheck_588_ = !lean_is_exclusive(v_m_538_);
if (v_isSharedCheck_588_ == 0)
{
v___x_544_ = v_m_538_;
v_isShared_545_ = v_isSharedCheck_588_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_buckets_542_);
lean_inc(v_size_541_);
lean_dec(v_m_538_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_588_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v___x_546_; uint64_t v___y_548_; 
v___x_546_ = lean_array_get_size(v_buckets_542_);
if (lean_obj_tag(v_a_539_) == 0)
{
uint64_t v___x_586_; 
v___x_586_ = 1723ULL;
v___y_548_ = v___x_586_;
goto v___jp_547_;
}
else
{
uint64_t v_hash_587_; 
v_hash_587_ = lean_ctor_get_uint64(v_a_539_, sizeof(void*)*2);
v___y_548_ = v_hash_587_;
goto v___jp_547_;
}
v___jp_547_:
{
uint64_t v___x_549_; uint64_t v___x_550_; uint64_t v_fold_551_; uint64_t v___x_552_; uint64_t v___x_553_; uint64_t v___x_554_; size_t v___x_555_; size_t v___x_556_; size_t v___x_557_; size_t v___x_558_; size_t v___x_559_; lean_object* v_bkt_560_; uint8_t v___x_561_; 
v___x_549_ = 32ULL;
v___x_550_ = lean_uint64_shift_right(v___y_548_, v___x_549_);
v_fold_551_ = lean_uint64_xor(v___y_548_, v___x_550_);
v___x_552_ = 16ULL;
v___x_553_ = lean_uint64_shift_right(v_fold_551_, v___x_552_);
v___x_554_ = lean_uint64_xor(v_fold_551_, v___x_553_);
v___x_555_ = lean_uint64_to_usize(v___x_554_);
v___x_556_ = lean_usize_of_nat(v___x_546_);
v___x_557_ = ((size_t)1ULL);
v___x_558_ = lean_usize_sub(v___x_556_, v___x_557_);
v___x_559_ = lean_usize_land(v___x_555_, v___x_558_);
v_bkt_560_ = lean_array_uget_borrowed(v_buckets_542_, v___x_559_);
v___x_561_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_539_, v_bkt_560_);
if (v___x_561_ == 0)
{
lean_object* v___x_562_; lean_object* v_size_x27_563_; lean_object* v___x_564_; lean_object* v_buckets_x27_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; uint8_t v___x_571_; 
v___x_562_ = lean_unsigned_to_nat(1u);
v_size_x27_563_ = lean_nat_add(v_size_541_, v___x_562_);
lean_dec(v_size_541_);
lean_inc(v_bkt_560_);
v___x_564_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_564_, 0, v_a_539_);
lean_ctor_set(v___x_564_, 1, v_b_540_);
lean_ctor_set(v___x_564_, 2, v_bkt_560_);
v_buckets_x27_565_ = lean_array_uset(v_buckets_542_, v___x_559_, v___x_564_);
v___x_566_ = lean_unsigned_to_nat(4u);
v___x_567_ = lean_nat_mul(v_size_x27_563_, v___x_566_);
v___x_568_ = lean_unsigned_to_nat(3u);
v___x_569_ = lean_nat_div(v___x_567_, v___x_568_);
lean_dec(v___x_567_);
v___x_570_ = lean_array_get_size(v_buckets_x27_565_);
v___x_571_ = lean_nat_dec_le(v___x_569_, v___x_570_);
lean_dec(v___x_569_);
if (v___x_571_ == 0)
{
lean_object* v_val_572_; lean_object* v___x_574_; 
v_val_572_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(v_buckets_x27_565_);
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 1, v_val_572_);
lean_ctor_set(v___x_544_, 0, v_size_x27_563_);
v___x_574_ = v___x_544_;
goto v_reusejp_573_;
}
else
{
lean_object* v_reuseFailAlloc_575_; 
v_reuseFailAlloc_575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_575_, 0, v_size_x27_563_);
lean_ctor_set(v_reuseFailAlloc_575_, 1, v_val_572_);
v___x_574_ = v_reuseFailAlloc_575_;
goto v_reusejp_573_;
}
v_reusejp_573_:
{
return v___x_574_;
}
}
else
{
lean_object* v___x_577_; 
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 1, v_buckets_x27_565_);
lean_ctor_set(v___x_544_, 0, v_size_x27_563_);
v___x_577_ = v___x_544_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_578_; 
v_reuseFailAlloc_578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_578_, 0, v_size_x27_563_);
lean_ctor_set(v_reuseFailAlloc_578_, 1, v_buckets_x27_565_);
v___x_577_ = v_reuseFailAlloc_578_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
return v___x_577_;
}
}
}
else
{
lean_object* v___x_579_; lean_object* v_buckets_x27_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_584_; 
lean_inc(v_bkt_560_);
v___x_579_ = lean_box(0);
v_buckets_x27_580_ = lean_array_uset(v_buckets_542_, v___x_559_, v___x_579_);
v___x_581_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(v_a_539_, v_b_540_, v_bkt_560_);
v___x_582_ = lean_array_uset(v_buckets_x27_580_, v___x_559_, v___x_581_);
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 1, v___x_582_);
v___x_584_ = v___x_544_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v_size_541_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v___x_582_);
v___x_584_ = v_reuseFailAlloc_585_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
return v___x_584_;
}
}
}
}
}
}
static lean_object* _init_l_Lean_registerBuiltinAttribute___closed__1(void){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_590_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__0));
v___x_591_ = lean_mk_io_user_error(v___x_590_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerBuiltinAttribute(lean_object* v_attr_594_){
_start:
{
lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v_toAttributeImplCore_598_; lean_object* v_name_599_; uint8_t v___x_600_; 
v___x_596_ = l_Lean_attributeMapRef;
v___x_597_ = lean_st_ref_get(v___x_596_);
v_toAttributeImplCore_598_ = lean_ctor_get(v_attr_594_, 0);
v_name_599_ = lean_ctor_get(v_toAttributeImplCore_598_, 1);
lean_inc(v_name_599_);
v___x_600_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_597_, v_name_599_);
lean_dec(v___x_597_);
if (v___x_600_ == 0)
{
uint8_t v___x_601_; 
v___x_601_ = l_Lean_initializing();
if (v___x_601_ == 0)
{
lean_object* v___x_602_; lean_object* v___x_603_; 
lean_dec(v_name_599_);
lean_dec_ref(v_attr_594_);
v___x_602_ = lean_obj_once(&l_Lean_registerBuiltinAttribute___closed__1, &l_Lean_registerBuiltinAttribute___closed__1_once, _init_l_Lean_registerBuiltinAttribute___closed__1);
v___x_603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_603_, 0, v___x_602_);
return v___x_603_;
}
else
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_604_ = lean_st_ref_take(v___x_596_);
v___x_605_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v___x_604_, v_name_599_, v_attr_594_);
v___x_606_ = lean_st_ref_put(v___x_596_, v___x_605_);
v___x_607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_607_, 0, v___x_606_);
return v___x_607_;
}
}
else
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
lean_dec_ref(v_attr_594_);
v___x_608_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__2));
v___x_609_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_599_, v___x_600_);
v___x_610_ = lean_string_append(v___x_608_, v___x_609_);
lean_dec_ref(v___x_609_);
v___x_611_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__3));
v___x_612_ = lean_string_append(v___x_610_, v___x_611_);
v___x_613_ = lean_mk_io_user_error(v___x_612_);
v___x_614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_614_, 0, v___x_613_);
return v___x_614_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerBuiltinAttribute___boxed(lean_object* v_attr_615_, lean_object* v_a_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l_Lean_registerBuiltinAttribute(v_attr_615_);
return v_res_617_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0(lean_object* v_00_u03b2_618_, lean_object* v_m_619_, lean_object* v_a_620_){
_start:
{
uint8_t v___x_621_; 
v___x_621_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_m_619_, v_a_620_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___boxed(lean_object* v_00_u03b2_622_, lean_object* v_m_623_, lean_object* v_a_624_){
_start:
{
uint8_t v_res_625_; lean_object* v_r_626_; 
v_res_625_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0(v_00_u03b2_622_, v_m_623_, v_a_624_);
lean_dec(v_a_624_);
lean_dec_ref(v_m_623_);
v_r_626_ = lean_box(v_res_625_);
return v_r_626_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1(lean_object* v_00_u03b2_627_, lean_object* v_m_628_, lean_object* v_a_629_, lean_object* v_b_630_){
_start:
{
lean_object* v___x_631_; 
v___x_631_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_m_628_, v_a_629_, v_b_630_);
return v___x_631_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0(lean_object* v_00_u03b2_632_, lean_object* v_a_633_, lean_object* v_x_634_){
_start:
{
uint8_t v___x_635_; 
v___x_635_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___redArg(v_a_633_, v_x_634_);
return v___x_635_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0___boxed(lean_object* v_00_u03b2_636_, lean_object* v_a_637_, lean_object* v_x_638_){
_start:
{
uint8_t v_res_639_; lean_object* v_r_640_; 
v_res_639_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0_spec__0(v_00_u03b2_636_, v_a_637_, v_x_638_);
lean_dec(v_x_638_);
lean_dec(v_a_637_);
v_r_640_ = lean_box(v_res_639_);
return v_r_640_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2(lean_object* v_00_u03b2_641_, lean_object* v_data_642_){
_start:
{
lean_object* v___x_643_; 
v___x_643_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2___redArg(v_data_642_);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3(lean_object* v_00_u03b2_644_, lean_object* v_a_645_, lean_object* v_b_646_, lean_object* v_x_647_){
_start:
{
lean_object* v___x_648_; 
v___x_648_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__3___redArg(v_a_645_, v_b_646_, v_x_647_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_649_, lean_object* v_i_650_, lean_object* v_source_651_, lean_object* v_target_652_){
_start:
{
lean_object* v___x_653_; 
v___x_653_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3___redArg(v_i_650_, v_source_651_, v_target_652_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_654_, lean_object* v_x_655_, lean_object* v_x_656_){
_start:
{
lean_object* v___x_657_; 
v___x_657_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1_spec__2_spec__3_spec__4___redArg(v_x_655_, v_x_656_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_659_ = lean_box(1);
v___x_660_ = lean_st_mk_ref(v___x_659_);
v___x_661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_661_, 0, v___x_660_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2____boxed(lean_object* v_a_662_){
_start:
{
lean_object* v_res_663_; 
v_res_663_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2586810433____hygCtx___hyg_2_();
return v_res_663_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAutomationAttr(lean_object* v_attrName_664_, lean_object* v_isGuardedBy_665_){
_start:
{
lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_667_ = l_Lean_automationAttrsRef;
v___x_668_ = lean_st_ref_take(v___x_667_);
v___x_669_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_attrName_664_, v_isGuardedBy_665_, v___x_668_);
v___x_670_ = lean_st_ref_put(v___x_667_, v___x_669_);
v___x_671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_671_, 0, v___x_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAutomationAttr___boxed(lean_object* v_attrName_672_, lean_object* v_isGuardedBy_673_, lean_object* v_a_674_){
_start:
{
lean_object* v_res_675_; 
v_res_675_ = l_Lean_registerAutomationAttr(v_attrName_672_, v_isGuardedBy_673_);
return v_res_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttr(lean_object* v_attrName_676_){
_start:
{
lean_object* v___x_678_; lean_object* v___x_679_; uint8_t v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; 
v___x_678_ = l_Lean_automationAttrsRef;
v___x_679_ = lean_st_ref_get(v___x_678_);
v___x_680_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_attrName_676_, v___x_679_);
lean_dec(v___x_679_);
v___x_681_ = lean_box(v___x_680_);
v___x_682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_682_, 0, v___x_681_);
return v___x_682_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttr___boxed(lean_object* v_attrName_683_, lean_object* v_a_684_){
_start:
{
lean_object* v_res_685_; 
v_res_685_ = l_Lean_isAutomationAttr(v_attrName_683_);
lean_dec(v_attrName_683_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttrGuardedBy(lean_object* v_attrName_686_, lean_object* v_p_687_, lean_object* v_declName_688_, lean_object* v_stx_689_, lean_object* v_a_690_, lean_object* v_a_691_){
_start:
{
lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
v___x_693_ = l_Lean_automationAttrsRef;
v___x_694_ = lean_st_ref_get(v___x_693_);
v___x_695_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_694_, v_attrName_686_);
lean_dec(v___x_694_);
if (lean_obj_tag(v___x_695_) == 0)
{
uint8_t v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
lean_dec(v_stx_689_);
lean_dec(v_declName_688_);
lean_dec_ref(v_p_687_);
v___x_696_ = 0;
v___x_697_ = lean_box(v___x_696_);
v___x_698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_698_, 0, v___x_697_);
return v___x_698_;
}
else
{
lean_object* v_val_699_; lean_object* v___x_700_; 
v_val_699_ = lean_ctor_get(v___x_695_, 0);
lean_inc(v_val_699_);
lean_dec_ref_known(v___x_695_, 1);
lean_inc(v_a_691_);
lean_inc_ref(v_a_690_);
v___x_700_ = lean_apply_6(v_val_699_, v_p_687_, v_declName_688_, v_stx_689_, v_a_690_, v_a_691_, lean_box(0));
return v___x_700_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isAutomationAttrGuardedBy___boxed(lean_object* v_attrName_701_, lean_object* v_p_702_, lean_object* v_declName_703_, lean_object* v_stx_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_){
_start:
{
lean_object* v_res_708_; 
v_res_708_ = l_Lean_isAutomationAttrGuardedBy(v_attrName_701_, v_p_702_, v_declName_703_, v_stx_704_, v_a_705_, v_a_706_);
lean_dec(v_a_706_);
lean_dec_ref(v_a_705_);
lean_dec(v_attrName_701_);
return v_res_708_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(lean_object* v_ref_709_, lean_object* v_msg_710_, lean_object* v___y_711_, lean_object* v___y_712_){
_start:
{
lean_object* v_toCold_714_; lean_object* v_currRecDepth_715_; lean_object* v_ref_716_; uint16_t v_optionFlags_717_; uint8_t v_suppressElabErrors_718_; uint8_t v_checkDeprecated_719_; uint8_t v_isRecordingDeps_720_; lean_object* v_ref_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v_toCold_714_ = lean_ctor_get(v___y_711_, 0);
v_currRecDepth_715_ = lean_ctor_get(v___y_711_, 1);
v_ref_716_ = lean_ctor_get(v___y_711_, 2);
v_optionFlags_717_ = lean_ctor_get_uint16(v___y_711_, sizeof(void*)*3);
v_suppressElabErrors_718_ = lean_ctor_get_uint8(v___y_711_, sizeof(void*)*3 + 2);
v_checkDeprecated_719_ = lean_ctor_get_uint8(v___y_711_, sizeof(void*)*3 + 3);
v_isRecordingDeps_720_ = lean_ctor_get_uint8(v___y_711_, sizeof(void*)*3 + 4);
v_ref_721_ = l_Lean_replaceRef(v_ref_709_, v_ref_716_);
lean_inc(v_currRecDepth_715_);
lean_inc_ref(v_toCold_714_);
v___x_722_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_722_, 0, v_toCold_714_);
lean_ctor_set(v___x_722_, 1, v_currRecDepth_715_);
lean_ctor_set(v___x_722_, 2, v_ref_721_);
lean_ctor_set_uint16(v___x_722_, sizeof(void*)*3, v_optionFlags_717_);
lean_ctor_set_uint8(v___x_722_, sizeof(void*)*3 + 2, v_suppressElabErrors_718_);
lean_ctor_set_uint8(v___x_722_, sizeof(void*)*3 + 3, v_checkDeprecated_719_);
lean_ctor_set_uint8(v___x_722_, sizeof(void*)*3 + 4, v_isRecordingDeps_720_);
v___x_723_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v_msg_710_, v___x_722_, v___y_712_);
lean_dec_ref_known(v___x_722_, 3);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg___boxed(lean_object* v_ref_724_, lean_object* v_msg_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_ref_724_, v_msg_725_, v___y_726_, v___y_727_);
lean_dec(v___y_727_);
lean_dec_ref(v___y_726_);
lean_dec(v_ref_724_);
return v_res_729_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_ensureNoArgs___closed__1(void){
_start:
{
lean_object* v___x_731_; lean_object* v___x_732_; 
v___x_731_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__0));
v___x_732_ = l_Lean_stringToMessageData(v___x_731_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_ensureNoArgs(lean_object* v_stx_746_, lean_object* v_a_747_, lean_object* v_a_748_){
_start:
{
lean_object* v___y_751_; lean_object* v___y_752_; lean_object* v___x_755_; lean_object* v___x_763_; uint8_t v___x_764_; 
lean_inc(v_stx_746_);
v___x_755_ = l_Lean_Syntax_getKind(v_stx_746_);
v___x_763_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__6));
v___x_764_ = lean_name_eq(v___x_755_, v___x_763_);
if (v___x_764_ == 0)
{
goto v___jp_756_;
}
else
{
lean_object* v___x_765_; lean_object* v___x_766_; uint8_t v___x_767_; 
v___x_765_ = lean_unsigned_to_nat(1u);
v___x_766_ = l_Lean_Syntax_getArg(v_stx_746_, v___x_765_);
v___x_767_ = l_Lean_Syntax_isNone(v___x_766_);
lean_dec(v___x_766_);
if (v___x_767_ == 0)
{
goto v___jp_756_;
}
else
{
lean_object* v___x_768_; lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_768_ = lean_unsigned_to_nat(2u);
v___x_769_ = l_Lean_Syntax_getArg(v_stx_746_, v___x_768_);
v___x_770_ = l_Lean_Syntax_isNone(v___x_769_);
lean_dec(v___x_769_);
if (v___x_770_ == 0)
{
goto v___jp_756_;
}
else
{
lean_object* v___x_771_; lean_object* v___x_772_; 
lean_dec(v___x_755_);
lean_dec(v_stx_746_);
v___x_771_ = lean_box(0);
v___x_772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_772_, 0, v___x_771_);
return v___x_772_;
}
}
}
v___jp_750_:
{
lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_753_ = lean_obj_once(&l_Lean_Attribute_Builtin_ensureNoArgs___closed__1, &l_Lean_Attribute_Builtin_ensureNoArgs___closed__1_once, _init_l_Lean_Attribute_Builtin_ensureNoArgs___closed__1);
v___x_754_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_746_, v___x_753_, v___y_751_, v___y_752_);
lean_dec(v_stx_746_);
return v___x_754_;
}
v___jp_756_:
{
lean_object* v___x_757_; uint8_t v___x_758_; 
v___x_757_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__4));
v___x_758_ = lean_name_eq(v___x_755_, v___x_757_);
lean_dec(v___x_755_);
if (v___x_758_ == 0)
{
if (lean_obj_tag(v_stx_746_) == 0)
{
lean_object* v___x_759_; lean_object* v___x_760_; 
v___x_759_ = lean_box(0);
v___x_760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_760_, 0, v___x_759_);
return v___x_760_;
}
else
{
v___y_751_ = v_a_747_;
v___y_752_ = v_a_748_;
goto v___jp_750_;
}
}
else
{
lean_object* v___x_761_; lean_object* v___x_762_; 
lean_dec(v_stx_746_);
v___x_761_ = lean_box(0);
v___x_762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_762_, 0, v___x_761_);
return v___x_762_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_ensureNoArgs___boxed(lean_object* v_stx_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_773_, v_a_774_, v_a_775_);
lean_dec(v_a_775_);
lean_dec_ref(v_a_774_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0(lean_object* v_00_u03b1_778_, lean_object* v_ref_779_, lean_object* v_msg_780_, lean_object* v___y_781_, lean_object* v___y_782_){
_start:
{
lean_object* v___x_784_; 
v___x_784_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_ref_779_, v_msg_780_, v___y_781_, v___y_782_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___boxed(lean_object* v_00_u03b1_785_, lean_object* v_ref_786_, lean_object* v_msg_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_){
_start:
{
lean_object* v_res_791_; 
v_res_791_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0(v_00_u03b1_785_, v_ref_786_, v_msg_787_, v___y_788_, v___y_789_);
lean_dec(v___y_789_);
lean_dec_ref(v___y_788_);
lean_dec(v_ref_786_);
return v_res_791_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_getIdent_x3f___closed__5(void){
_start:
{
lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_805_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent_x3f___closed__4));
v___x_806_ = l_Lean_stringToMessageData(v___x_805_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent_x3f(lean_object* v_stx_807_, lean_object* v_a_808_, lean_object* v_a_809_){
_start:
{
lean_object* v___x_819_; lean_object* v___x_820_; uint8_t v___x_821_; 
lean_inc(v_stx_807_);
v___x_819_ = l_Lean_Syntax_getKind(v_stx_807_);
v___x_820_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__6));
v___x_821_ = lean_name_eq(v___x_819_, v___x_820_);
if (v___x_821_ == 0)
{
lean_object* v___x_822_; uint8_t v___x_823_; 
v___x_822_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent_x3f___closed__1));
v___x_823_ = lean_name_eq(v___x_819_, v___x_822_);
if (v___x_823_ == 0)
{
lean_object* v___x_824_; uint8_t v___x_825_; 
v___x_824_ = ((lean_object*)(l_Lean_Attribute_Builtin_getIdent_x3f___closed__3));
v___x_825_ = lean_name_eq(v___x_819_, v___x_824_);
lean_dec(v___x_819_);
if (v___x_825_ == 0)
{
lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_826_ = lean_obj_once(&l_Lean_Attribute_Builtin_getIdent_x3f___closed__5, &l_Lean_Attribute_Builtin_getIdent_x3f___closed__5_once, _init_l_Lean_Attribute_Builtin_getIdent_x3f___closed__5);
v___x_827_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_807_, v___x_826_, v_a_808_, v_a_809_);
lean_dec(v_stx_807_);
return v___x_827_;
}
else
{
goto v___jp_811_;
}
}
else
{
lean_dec(v___x_819_);
goto v___jp_811_;
}
}
else
{
lean_object* v___x_828_; lean_object* v___x_829_; uint8_t v___x_830_; 
lean_dec(v___x_819_);
v___x_828_ = lean_unsigned_to_nat(1u);
v___x_829_ = l_Lean_Syntax_getArg(v_stx_807_, v___x_828_);
lean_dec(v_stx_807_);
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
goto v___jp_816_;
}
else
{
lean_object* v___x_834_; lean_object* v___x_835_; 
v___x_834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_834_, 0, v___x_832_);
v___x_835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_835_, 0, v___x_834_);
return v___x_835_;
}
}
else
{
lean_dec(v___x_829_);
goto v___jp_816_;
}
}
v___jp_811_:
{
lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
v___x_812_ = lean_unsigned_to_nat(1u);
v___x_813_ = l_Lean_Syntax_getArg(v_stx_807_, v___x_812_);
lean_dec(v_stx_807_);
v___x_814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_814_, 0, v___x_813_);
v___x_815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_815_, 0, v___x_814_);
return v___x_815_;
}
v___jp_816_:
{
lean_object* v___x_817_; lean_object* v___x_818_; 
v___x_817_ = lean_box(0);
v___x_818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_818_, 0, v___x_817_);
return v___x_818_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent_x3f___boxed(lean_object* v_stx_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l_Lean_Attribute_Builtin_getIdent_x3f(v_stx_836_, v_a_837_, v_a_838_);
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
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent(lean_object* v_stx_844_, lean_object* v_a_845_, lean_object* v_a_846_){
_start:
{
lean_object* v___x_848_; 
lean_inc(v_stx_844_);
v___x_848_ = l_Lean_Attribute_Builtin_getIdent_x3f(v_stx_844_, v_a_845_, v_a_846_);
if (lean_obj_tag(v___x_848_) == 0)
{
lean_object* v_a_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_862_; 
v_a_849_ = lean_ctor_get(v___x_848_, 0);
v_isSharedCheck_862_ = !lean_is_exclusive(v___x_848_);
if (v_isSharedCheck_862_ == 0)
{
v___x_851_ = v___x_848_;
v_isShared_852_ = v_isSharedCheck_862_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_a_849_);
lean_dec(v___x_848_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_862_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
if (lean_obj_tag(v_a_849_) == 0)
{
lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; 
lean_del_object(v___x_851_);
v___x_853_ = lean_obj_once(&l_Lean_Attribute_Builtin_getIdent___closed__1, &l_Lean_Attribute_Builtin_getIdent___closed__1_once, _init_l_Lean_Attribute_Builtin_getIdent___closed__1);
lean_inc(v_stx_844_);
v___x_854_ = l_Lean_MessageData_ofSyntax(v_stx_844_);
v___x_855_ = l_Lean_indentD(v___x_854_);
v___x_856_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_856_, 0, v___x_853_);
lean_ctor_set(v___x_856_, 1, v___x_855_);
v___x_857_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_844_, v___x_856_, v_a_845_, v_a_846_);
lean_dec(v_stx_844_);
return v___x_857_;
}
else
{
lean_object* v_val_858_; lean_object* v___x_860_; 
lean_dec(v_stx_844_);
v_val_858_ = lean_ctor_get(v_a_849_, 0);
lean_inc(v_val_858_);
lean_dec_ref_known(v_a_849_, 1);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 0, v_val_858_);
v___x_860_ = v___x_851_;
goto v_reusejp_859_;
}
else
{
lean_object* v_reuseFailAlloc_861_; 
v_reuseFailAlloc_861_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_861_, 0, v_val_858_);
v___x_860_ = v_reuseFailAlloc_861_;
goto v_reusejp_859_;
}
v_reusejp_859_:
{
return v___x_860_;
}
}
}
}
else
{
lean_object* v_a_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_870_; 
lean_dec(v_stx_844_);
v_a_863_ = lean_ctor_get(v___x_848_, 0);
v_isSharedCheck_870_ = !lean_is_exclusive(v___x_848_);
if (v_isSharedCheck_870_ == 0)
{
v___x_865_ = v___x_848_;
v_isShared_866_ = v_isSharedCheck_870_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_a_863_);
lean_dec(v___x_848_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_870_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
lean_object* v___x_868_; 
if (v_isShared_866_ == 0)
{
v___x_868_ = v___x_865_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v_a_863_);
v___x_868_ = v_reuseFailAlloc_869_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
return v___x_868_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getIdent___boxed(lean_object* v_stx_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_){
_start:
{
lean_object* v_res_875_; 
v_res_875_ = l_Lean_Attribute_Builtin_getIdent(v_stx_871_, v_a_872_, v_a_873_);
lean_dec(v_a_873_);
lean_dec_ref(v_a_872_);
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId_x3f(lean_object* v_stx_876_, lean_object* v_a_877_, lean_object* v_a_878_){
_start:
{
lean_object* v___x_880_; 
v___x_880_ = l_Lean_Attribute_Builtin_getIdent_x3f(v_stx_876_, v_a_877_, v_a_878_);
if (lean_obj_tag(v___x_880_) == 0)
{
lean_object* v_a_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_901_; 
v_a_881_ = lean_ctor_get(v___x_880_, 0);
v_isSharedCheck_901_ = !lean_is_exclusive(v___x_880_);
if (v_isSharedCheck_901_ == 0)
{
v___x_883_ = v___x_880_;
v_isShared_884_ = v_isSharedCheck_901_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_a_881_);
lean_dec(v___x_880_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_901_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
if (lean_obj_tag(v_a_881_) == 0)
{
lean_object* v___x_885_; lean_object* v___x_887_; 
v___x_885_ = lean_box(0);
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 0, v___x_885_);
v___x_887_ = v___x_883_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v___x_885_);
v___x_887_ = v_reuseFailAlloc_888_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
return v___x_887_;
}
}
else
{
lean_object* v_val_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_900_; 
v_val_889_ = lean_ctor_get(v_a_881_, 0);
v_isSharedCheck_900_ = !lean_is_exclusive(v_a_881_);
if (v_isSharedCheck_900_ == 0)
{
v___x_891_ = v_a_881_;
v_isShared_892_ = v_isSharedCheck_900_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_val_889_);
lean_dec(v_a_881_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_900_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v___x_893_; lean_object* v___x_895_; 
v___x_893_ = l_Lean_Syntax_getId(v_val_889_);
lean_dec(v_val_889_);
if (v_isShared_892_ == 0)
{
lean_ctor_set(v___x_891_, 0, v___x_893_);
v___x_895_ = v___x_891_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v___x_893_);
v___x_895_ = v_reuseFailAlloc_899_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
lean_object* v___x_897_; 
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 0, v___x_895_);
v___x_897_ = v___x_883_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v___x_895_);
v___x_897_ = v_reuseFailAlloc_898_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
return v___x_897_;
}
}
}
}
}
}
else
{
lean_object* v_a_902_; lean_object* v___x_904_; uint8_t v_isShared_905_; uint8_t v_isSharedCheck_909_; 
v_a_902_ = lean_ctor_get(v___x_880_, 0);
v_isSharedCheck_909_ = !lean_is_exclusive(v___x_880_);
if (v_isSharedCheck_909_ == 0)
{
v___x_904_ = v___x_880_;
v_isShared_905_ = v_isSharedCheck_909_;
goto v_resetjp_903_;
}
else
{
lean_inc(v_a_902_);
lean_dec(v___x_880_);
v___x_904_ = lean_box(0);
v_isShared_905_ = v_isSharedCheck_909_;
goto v_resetjp_903_;
}
v_resetjp_903_:
{
lean_object* v___x_907_; 
if (v_isShared_905_ == 0)
{
v___x_907_ = v___x_904_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v_a_902_);
v___x_907_ = v_reuseFailAlloc_908_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
return v___x_907_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId_x3f___boxed(lean_object* v_stx_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l_Lean_Attribute_Builtin_getId_x3f(v_stx_910_, v_a_911_, v_a_912_);
lean_dec(v_a_912_);
lean_dec_ref(v_a_911_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId(lean_object* v_stx_915_, lean_object* v_a_916_, lean_object* v_a_917_){
_start:
{
lean_object* v___x_919_; 
v___x_919_ = l_Lean_Attribute_Builtin_getIdent(v_stx_915_, v_a_916_, v_a_917_);
if (lean_obj_tag(v___x_919_) == 0)
{
lean_object* v_a_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_928_; 
v_a_920_ = lean_ctor_get(v___x_919_, 0);
v_isSharedCheck_928_ = !lean_is_exclusive(v___x_919_);
if (v_isSharedCheck_928_ == 0)
{
v___x_922_ = v___x_919_;
v_isShared_923_ = v_isSharedCheck_928_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_a_920_);
lean_dec(v___x_919_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_928_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v___x_924_; lean_object* v___x_926_; 
v___x_924_ = l_Lean_Syntax_getId(v_a_920_);
lean_dec(v_a_920_);
if (v_isShared_923_ == 0)
{
lean_ctor_set(v___x_922_, 0, v___x_924_);
v___x_926_ = v___x_922_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v___x_924_);
v___x_926_ = v_reuseFailAlloc_927_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
return v___x_926_;
}
}
}
else
{
lean_object* v_a_929_; lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_936_; 
v_a_929_ = lean_ctor_get(v___x_919_, 0);
v_isSharedCheck_936_ = !lean_is_exclusive(v___x_919_);
if (v_isSharedCheck_936_ == 0)
{
v___x_931_ = v___x_919_;
v_isShared_932_ = v_isSharedCheck_936_;
goto v_resetjp_930_;
}
else
{
lean_inc(v_a_929_);
lean_dec(v___x_919_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_936_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v___x_934_; 
if (v_isShared_932_ == 0)
{
v___x_934_ = v___x_931_;
goto v_reusejp_933_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v_a_929_);
v___x_934_ = v_reuseFailAlloc_935_;
goto v_reusejp_933_;
}
v_reusejp_933_:
{
return v___x_934_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getId___boxed(lean_object* v_stx_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_){
_start:
{
lean_object* v_res_941_; 
v_res_941_ = l_Lean_Attribute_Builtin_getId(v_stx_937_, v_a_938_, v_a_939_);
lean_dec(v_a_939_);
lean_dec_ref(v_a_938_);
return v_res_941_;
}
}
static lean_object* _init_l_Lean_getAttrParamOptPrio___closed__1(void){
_start:
{
lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_943_ = ((lean_object*)(l_Lean_getAttrParamOptPrio___closed__0));
v___x_944_ = l_Lean_stringToMessageData(v___x_943_);
return v___x_944_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAttrParamOptPrio(lean_object* v_optPrioStx_945_, lean_object* v_a_946_, lean_object* v_a_947_){
_start:
{
uint8_t v___x_949_; 
v___x_949_ = l_Lean_Syntax_isNone(v_optPrioStx_945_);
if (v___x_949_ == 0)
{
lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_950_ = lean_unsigned_to_nat(0u);
v___x_951_ = l_Lean_Syntax_getArg(v_optPrioStx_945_, v___x_950_);
v___x_952_ = l_Lean_Syntax_isNatLit_x3f(v___x_951_);
lean_dec(v___x_951_);
if (lean_obj_tag(v___x_952_) == 0)
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; 
v___x_953_ = lean_obj_once(&l_Lean_getAttrParamOptPrio___closed__1, &l_Lean_getAttrParamOptPrio___closed__1_once, _init_l_Lean_getAttrParamOptPrio___closed__1);
lean_inc(v_optPrioStx_945_);
v___x_954_ = l_Lean_MessageData_ofSyntax(v_optPrioStx_945_);
v___x_955_ = l_Lean_indentD(v___x_954_);
v___x_956_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_956_, 0, v___x_953_);
lean_ctor_set(v___x_956_, 1, v___x_955_);
v___x_957_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_optPrioStx_945_, v___x_956_, v_a_946_, v_a_947_);
lean_dec(v_optPrioStx_945_);
return v___x_957_;
}
else
{
lean_object* v_val_958_; lean_object* v___x_960_; uint8_t v_isShared_961_; uint8_t v_isSharedCheck_965_; 
lean_dec(v_optPrioStx_945_);
v_val_958_ = lean_ctor_get(v___x_952_, 0);
v_isSharedCheck_965_ = !lean_is_exclusive(v___x_952_);
if (v_isSharedCheck_965_ == 0)
{
v___x_960_ = v___x_952_;
v_isShared_961_ = v_isSharedCheck_965_;
goto v_resetjp_959_;
}
else
{
lean_inc(v_val_958_);
lean_dec(v___x_952_);
v___x_960_ = lean_box(0);
v_isShared_961_ = v_isSharedCheck_965_;
goto v_resetjp_959_;
}
v_resetjp_959_:
{
lean_object* v___x_963_; 
if (v_isShared_961_ == 0)
{
lean_ctor_set_tag(v___x_960_, 0);
v___x_963_ = v___x_960_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_val_958_);
v___x_963_ = v_reuseFailAlloc_964_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
return v___x_963_;
}
}
}
}
else
{
lean_object* v___x_966_; lean_object* v___x_967_; 
lean_dec(v_optPrioStx_945_);
v___x_966_ = lean_unsigned_to_nat(1000u);
v___x_967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_967_, 0, v___x_966_);
return v___x_967_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttrParamOptPrio___boxed(lean_object* v_optPrioStx_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_){
_start:
{
lean_object* v_res_972_; 
v_res_972_ = l_Lean_getAttrParamOptPrio(v_optPrioStx_968_, v_a_969_, v_a_970_);
lean_dec(v_a_970_);
lean_dec_ref(v_a_969_);
return v_res_972_;
}
}
static lean_object* _init_l_Lean_Attribute_Builtin_getPrio___closed__1(void){
_start:
{
lean_object* v___x_974_; lean_object* v___x_975_; 
v___x_974_ = ((lean_object*)(l_Lean_Attribute_Builtin_getPrio___closed__0));
v___x_975_ = l_Lean_stringToMessageData(v___x_974_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getPrio(lean_object* v_stx_976_, lean_object* v_a_977_, lean_object* v_a_978_){
_start:
{
lean_object* v___x_980_; lean_object* v___x_981_; uint8_t v___x_982_; 
lean_inc(v_stx_976_);
v___x_980_ = l_Lean_Syntax_getKind(v_stx_976_);
v___x_981_ = ((lean_object*)(l_Lean_Attribute_Builtin_ensureNoArgs___closed__6));
v___x_982_ = lean_name_eq(v___x_980_, v___x_981_);
lean_dec(v___x_980_);
if (v___x_982_ == 0)
{
lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_983_ = lean_obj_once(&l_Lean_Attribute_Builtin_getPrio___closed__1, &l_Lean_Attribute_Builtin_getPrio___closed__1_once, _init_l_Lean_Attribute_Builtin_getPrio___closed__1);
lean_inc(v_stx_976_);
v___x_984_ = l_Lean_MessageData_ofSyntax(v_stx_976_);
v___x_985_ = l_Lean_indentD(v___x_984_);
v___x_986_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_986_, 0, v___x_983_);
lean_ctor_set(v___x_986_, 1, v___x_985_);
v___x_987_ = l_Lean_throwErrorAt___at___00Lean_Attribute_Builtin_ensureNoArgs_spec__0___redArg(v_stx_976_, v___x_986_, v_a_977_, v_a_978_);
lean_dec(v_stx_976_);
return v___x_987_;
}
else
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_988_ = lean_unsigned_to_nat(1u);
v___x_989_ = l_Lean_Syntax_getArg(v_stx_976_, v___x_988_);
lean_dec(v_stx_976_);
v___x_990_ = l_Lean_getAttrParamOptPrio(v___x_989_, v_a_977_, v_a_978_);
return v___x_990_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_Builtin_getPrio___boxed(lean_object* v_stx_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_){
_start:
{
lean_object* v_res_995_; 
v_res_995_ = l_Lean_Attribute_Builtin_getPrio(v_stx_991_, v_a_992_, v_a_993_);
lean_dec(v_a_993_);
lean_dec_ref(v_a_992_);
return v_res_995_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1(void){
_start:
{
lean_object* v___x_997_; lean_object* v___x_998_; 
v___x_997_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__0));
v___x_998_ = l_Lean_stringToMessageData(v___x_997_);
return v___x_998_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3(void){
_start:
{
lean_object* v___x_1000_; lean_object* v___x_1001_; 
v___x_1000_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__2));
v___x_1001_ = l_Lean_stringToMessageData(v___x_1000_);
return v___x_1001_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5(void){
_start:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; 
v___x_1003_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_1004_ = l_Lean_stringToMessageData(v___x_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___redArg(lean_object* v_inst_1005_, lean_object* v_inst_1006_, lean_object* v_name_1007_, uint8_t v_kind_1008_){
_start:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___y_1015_; 
v___x_1009_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1);
v___x_1010_ = l_Lean_MessageData_ofName(v_name_1007_);
v___x_1011_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1009_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
v___x_1012_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3);
v___x_1013_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1013_, 0, v___x_1011_);
lean_ctor_set(v___x_1013_, 1, v___x_1012_);
switch(v_kind_1008_)
{
case 0:
{
lean_object* v___x_1022_; 
v___x_1022_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__0));
v___y_1015_ = v___x_1022_;
goto v___jp_1014_;
}
case 1:
{
lean_object* v___x_1023_; 
v___x_1023_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__1));
v___y_1015_ = v___x_1023_;
goto v___jp_1014_;
}
default: 
{
lean_object* v___x_1024_; 
v___x_1024_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
v___y_1015_ = v___x_1024_;
goto v___jp_1014_;
}
}
v___jp_1014_:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; 
lean_inc_ref(v___y_1015_);
v___x_1016_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1016_, 0, v___y_1015_);
v___x_1017_ = l_Lean_MessageData_ofFormat(v___x_1016_);
v___x_1018_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1018_, 0, v___x_1013_);
lean_ctor_set(v___x_1018_, 1, v___x_1017_);
v___x_1019_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_1020_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1020_, 0, v___x_1018_);
lean_ctor_set(v___x_1020_, 1, v___x_1019_);
v___x_1021_ = l_Lean_throwError___redArg(v_inst_1005_, v_inst_1006_, v___x_1020_);
return v___x_1021_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___redArg___boxed(lean_object* v_inst_1025_, lean_object* v_inst_1026_, lean_object* v_name_1027_, lean_object* v_kind_1028_){
_start:
{
uint8_t v_kind_boxed_1029_; lean_object* v_res_1030_; 
v_kind_boxed_1029_ = lean_unbox(v_kind_1028_);
v_res_1030_ = l_Lean_throwAttrMustBeGlobal___redArg(v_inst_1025_, v_inst_1026_, v_name_1027_, v_kind_boxed_1029_);
return v_res_1030_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal(lean_object* v_m_1031_, lean_object* v_inst_1032_, lean_object* v_inst_1033_, lean_object* v_00_u03b1_1034_, lean_object* v_name_1035_, uint8_t v_kind_1036_){
_start:
{
lean_object* v___x_1037_; 
v___x_1037_ = l_Lean_throwAttrMustBeGlobal___redArg(v_inst_1032_, v_inst_1033_, v_name_1035_, v_kind_1036_);
return v___x_1037_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___boxed(lean_object* v_m_1038_, lean_object* v_inst_1039_, lean_object* v_inst_1040_, lean_object* v_00_u03b1_1041_, lean_object* v_name_1042_, lean_object* v_kind_1043_){
_start:
{
uint8_t v_kind_boxed_1044_; lean_object* v_res_1045_; 
v_kind_boxed_1044_ = lean_unbox(v_kind_1043_);
v_res_1045_ = l_Lean_throwAttrMustBeGlobal(v_m_1038_, v_inst_1039_, v_inst_1040_, v_00_u03b1_1041_, v_name_1042_, v_kind_boxed_1044_);
return v_res_1045_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1(void){
_start:
{
lean_object* v___x_1047_; lean_object* v___x_1048_; 
v___x_1047_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___redArg___closed__0));
v___x_1048_ = l_Lean_stringToMessageData(v___x_1047_);
return v___x_1048_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3(void){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; 
v___x_1050_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___redArg___closed__2));
v___x_1051_ = l_Lean_stringToMessageData(v___x_1050_);
return v___x_1051_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5(void){
_start:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; 
v___x_1053_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___redArg___closed__4));
v___x_1054_ = l_Lean_stringToMessageData(v___x_1053_);
return v___x_1054_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___redArg(lean_object* v_inst_1055_, lean_object* v_inst_1056_, lean_object* v_attrName_1057_, lean_object* v_declName_1058_){
_start:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; uint8_t v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1059_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1060_ = l_Lean_MessageData_ofName(v_attrName_1057_);
v___x_1061_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1059_);
lean_ctor_set(v___x_1061_, 1, v___x_1060_);
v___x_1062_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1063_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1061_);
lean_ctor_set(v___x_1063_, 1, v___x_1062_);
v___x_1064_ = 0;
v___x_1065_ = l_Lean_MessageData_ofConstName(v_declName_1058_, v___x_1064_);
v___x_1066_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1063_);
lean_ctor_set(v___x_1066_, 1, v___x_1065_);
v___x_1067_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5);
v___x_1068_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1068_, 0, v___x_1066_);
lean_ctor_set(v___x_1068_, 1, v___x_1067_);
v___x_1069_ = l_Lean_throwError___redArg(v_inst_1055_, v_inst_1056_, v___x_1068_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule(lean_object* v_m_1070_, lean_object* v_inst_1071_, lean_object* v_inst_1072_, lean_object* v_00_u03b1_1073_, lean_object* v_attrName_1074_, lean_object* v_declName_1075_){
_start:
{
lean_object* v___x_1076_; 
v___x_1076_ = l_Lean_throwAttrDeclInImportedModule___redArg(v_inst_1071_, v_inst_1072_, v_attrName_1074_, v_declName_1075_);
return v___x_1076_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1(void){
_start:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; 
v___x_1078_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___redArg___closed__0));
v___x_1079_ = l_Lean_stringToMessageData(v___x_1078_);
return v___x_1079_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; 
v___x_1081_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___redArg___closed__2));
v___x_1082_ = l_Lean_stringToMessageData(v___x_1081_);
return v___x_1082_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___redArg(lean_object* v_inst_1083_, lean_object* v_inst_1084_, lean_object* v_attrName_1085_, lean_object* v_declName_1086_, lean_object* v_asyncPrefix_x3f_1087_){
_start:
{
lean_object* v___y_1089_; 
if (lean_obj_tag(v_asyncPrefix_x3f_1087_) == 0)
{
lean_object* v___x_1102_; 
v___x_1102_ = l_Lean_MessageData_nil;
v___y_1089_ = v___x_1102_;
goto v___jp_1088_;
}
else
{
lean_object* v_val_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; 
v_val_1103_ = lean_ctor_get(v_asyncPrefix_x3f_1087_, 0);
lean_inc(v_val_1103_);
lean_dec_ref_known(v_asyncPrefix_x3f_1087_, 1);
v___x_1104_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3);
v___x_1105_ = l_Lean_MessageData_ofName(v_val_1103_);
v___x_1106_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1106_, 0, v___x_1104_);
lean_ctor_set(v___x_1106_, 1, v___x_1105_);
v___x_1107_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_1108_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1106_);
lean_ctor_set(v___x_1108_, 1, v___x_1107_);
v___y_1089_ = v___x_1108_;
goto v___jp_1088_;
}
v___jp_1088_:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; uint8_t v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1090_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1091_ = l_Lean_MessageData_ofName(v_attrName_1085_);
v___x_1092_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1092_, 0, v___x_1090_);
lean_ctor_set(v___x_1092_, 1, v___x_1091_);
v___x_1093_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1094_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1092_);
lean_ctor_set(v___x_1094_, 1, v___x_1093_);
v___x_1095_ = 0;
v___x_1096_ = l_Lean_MessageData_ofConstName(v_declName_1086_, v___x_1095_);
v___x_1097_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1097_, 0, v___x_1094_);
lean_ctor_set(v___x_1097_, 1, v___x_1096_);
v___x_1098_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1);
v___x_1099_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1097_);
lean_ctor_set(v___x_1099_, 1, v___x_1098_);
v___x_1100_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1099_);
lean_ctor_set(v___x_1100_, 1, v___y_1089_);
v___x_1101_ = l_Lean_throwError___redArg(v_inst_1083_, v_inst_1084_, v___x_1100_);
return v___x_1101_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx(lean_object* v_m_1109_, lean_object* v_inst_1110_, lean_object* v_inst_1111_, lean_object* v_00_u03b1_1112_, lean_object* v_attrName_1113_, lean_object* v_declName_1114_, lean_object* v_asyncPrefix_x3f_1115_){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = l_Lean_throwAttrNotInAsyncCtx___redArg(v_inst_1110_, v_inst_1111_, v_attrName_1113_, v_declName_1114_, v_asyncPrefix_x3f_1115_);
return v___x_1116_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1(void){
_start:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1118_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__0));
v___x_1119_ = l_Lean_stringToMessageData(v___x_1118_);
return v___x_1119_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3(void){
_start:
{
lean_object* v___x_1121_; lean_object* v___x_1122_; 
v___x_1121_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__2));
v___x_1122_ = l_Lean_stringToMessageData(v___x_1121_);
return v___x_1122_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5(void){
_start:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1124_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__4));
v___x_1125_ = l_Lean_stringToMessageData(v___x_1124_);
return v___x_1125_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7(void){
_start:
{
lean_object* v___x_1127_; lean_object* v___x_1128_; 
v___x_1127_ = ((lean_object*)(l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__6));
v___x_1128_ = l_Lean_stringToMessageData(v___x_1127_);
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclNotOfExpectedType___redArg(lean_object* v_inst_1129_, lean_object* v_inst_1130_, lean_object* v_attrName_1131_, lean_object* v_declName_1132_, lean_object* v_givenType_1133_, lean_object* v_expectedType_1134_){
_start:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; uint8_t v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1135_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1136_ = l_Lean_MessageData_ofName(v_attrName_1131_);
lean_inc_ref(v___x_1136_);
v___x_1137_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1137_, 0, v___x_1135_);
lean_ctor_set(v___x_1137_, 1, v___x_1136_);
v___x_1138_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1139_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1139_, 0, v___x_1137_);
lean_ctor_set(v___x_1139_, 1, v___x_1138_);
v___x_1140_ = 0;
v___x_1141_ = l_Lean_MessageData_ofConstName(v_declName_1132_, v___x_1140_);
v___x_1142_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1139_);
lean_ctor_set(v___x_1142_, 1, v___x_1141_);
v___x_1143_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__3);
v___x_1144_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1144_, 0, v___x_1142_);
lean_ctor_set(v___x_1144_, 1, v___x_1143_);
v___x_1145_ = l_Lean_indentExpr(v_givenType_1133_);
v___x_1146_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1144_);
lean_ctor_set(v___x_1146_, 1, v___x_1145_);
v___x_1147_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__5);
v___x_1148_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1146_);
lean_ctor_set(v___x_1148_, 1, v___x_1147_);
v___x_1149_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1149_, 0, v___x_1148_);
lean_ctor_set(v___x_1149_, 1, v___x_1136_);
v___x_1150_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__7);
v___x_1151_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1149_);
lean_ctor_set(v___x_1151_, 1, v___x_1150_);
v___x_1152_ = l_Lean_indentExpr(v_expectedType_1134_);
v___x_1153_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1153_, 0, v___x_1151_);
lean_ctor_set(v___x_1153_, 1, v___x_1152_);
v___x_1154_ = l_Lean_throwError___redArg(v_inst_1129_, v_inst_1130_, v___x_1153_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclNotOfExpectedType(lean_object* v_m_1155_, lean_object* v_inst_1156_, lean_object* v_inst_1157_, lean_object* v_00_u03b1_1158_, lean_object* v_attrName_1159_, lean_object* v_declName_1160_, lean_object* v_givenType_1161_, lean_object* v_expectedType_1162_){
_start:
{
lean_object* v___x_1163_; 
v___x_1163_ = l_Lean_throwAttrDeclNotOfExpectedType___redArg(v_inst_1156_, v_inst_1157_, v_attrName_1159_, v_declName_1160_, v_givenType_1161_, v_expectedType_1162_);
return v___x_1163_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(lean_object* v_constName_1164_, uint8_t v_skipRealize_1165_, lean_object* v___y_1166_){
_start:
{
lean_object* v___x_1168_; lean_object* v_env_1169_; uint8_t v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v___x_1168_ = lean_st_ref_get(v___y_1166_);
v_env_1169_ = lean_ctor_get(v___x_1168_, 0);
lean_inc_ref(v_env_1169_);
lean_dec(v___x_1168_);
v___x_1170_ = l_Lean_Environment_contains(v_env_1169_, v_constName_1164_, v_skipRealize_1165_);
v___x_1171_ = lean_box(v___x_1170_);
v___x_1172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg___boxed(lean_object* v_constName_1173_, lean_object* v_skipRealize_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
uint8_t v_skipRealize_boxed_1177_; lean_object* v_res_1178_; 
v_skipRealize_boxed_1177_ = lean_unbox(v_skipRealize_1174_);
v_res_1178_ = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(v_constName_1173_, v_skipRealize_boxed_1177_, v___y_1175_);
lean_dec(v___y_1175_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1(lean_object* v_constName_1179_, uint8_t v_skipRealize_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
lean_object* v___x_1184_; 
v___x_1184_ = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(v_constName_1179_, v_skipRealize_1180_, v___y_1182_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___boxed(lean_object* v_constName_1185_, lean_object* v_skipRealize_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_){
_start:
{
uint8_t v_skipRealize_boxed_1190_; lean_object* v_res_1191_; 
v_skipRealize_boxed_1190_ = lean_unbox(v_skipRealize_1186_);
v_res_1191_ = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1(v_constName_1185_, v_skipRealize_boxed_1190_, v___y_1187_, v___y_1188_);
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
return v_res_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(lean_object* v___y_1192_, uint8_t v_isExporting_1193_, lean_object* v___x_1194_, lean_object* v_a_x3f_1195_){
_start:
{
lean_object* v___x_1197_; lean_object* v_env_1198_; lean_object* v_nextMacroScope_1199_; lean_object* v_ngen_1200_; lean_object* v_auxDeclNGen_1201_; lean_object* v_traceState_1202_; lean_object* v_recordedDeps_1203_; lean_object* v_messages_1204_; lean_object* v_infoState_1205_; lean_object* v_snapshotTasks_1206_; lean_object* v___x_1208_; uint8_t v_isShared_1209_; uint8_t v_isSharedCheck_1217_; 
v___x_1197_ = lean_st_ref_take(v___y_1192_);
v_env_1198_ = lean_ctor_get(v___x_1197_, 0);
v_nextMacroScope_1199_ = lean_ctor_get(v___x_1197_, 1);
v_ngen_1200_ = lean_ctor_get(v___x_1197_, 2);
v_auxDeclNGen_1201_ = lean_ctor_get(v___x_1197_, 3);
v_traceState_1202_ = lean_ctor_get(v___x_1197_, 4);
v_recordedDeps_1203_ = lean_ctor_get(v___x_1197_, 6);
v_messages_1204_ = lean_ctor_get(v___x_1197_, 7);
v_infoState_1205_ = lean_ctor_get(v___x_1197_, 8);
v_snapshotTasks_1206_ = lean_ctor_get(v___x_1197_, 9);
v_isSharedCheck_1217_ = !lean_is_exclusive(v___x_1197_);
if (v_isSharedCheck_1217_ == 0)
{
lean_object* v_unused_1218_; 
v_unused_1218_ = lean_ctor_get(v___x_1197_, 5);
lean_dec(v_unused_1218_);
v___x_1208_ = v___x_1197_;
v_isShared_1209_ = v_isSharedCheck_1217_;
goto v_resetjp_1207_;
}
else
{
lean_inc(v_snapshotTasks_1206_);
lean_inc(v_infoState_1205_);
lean_inc(v_messages_1204_);
lean_inc(v_recordedDeps_1203_);
lean_inc(v_traceState_1202_);
lean_inc(v_auxDeclNGen_1201_);
lean_inc(v_ngen_1200_);
lean_inc(v_nextMacroScope_1199_);
lean_inc(v_env_1198_);
lean_dec(v___x_1197_);
v___x_1208_ = lean_box(0);
v_isShared_1209_ = v_isSharedCheck_1217_;
goto v_resetjp_1207_;
}
v_resetjp_1207_:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1213_; 
v___x_1210_ = lean_box(0);
v___x_1211_ = l_Lean_Environment_setExporting(v_env_1198_, v_isExporting_1193_);
if (v_isShared_1209_ == 0)
{
lean_ctor_set(v___x_1208_, 5, v___x_1194_);
lean_ctor_set(v___x_1208_, 0, v___x_1211_);
v___x_1213_ = v___x_1208_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1216_; 
v_reuseFailAlloc_1216_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1216_, 0, v___x_1211_);
lean_ctor_set(v_reuseFailAlloc_1216_, 1, v_nextMacroScope_1199_);
lean_ctor_set(v_reuseFailAlloc_1216_, 2, v_ngen_1200_);
lean_ctor_set(v_reuseFailAlloc_1216_, 3, v_auxDeclNGen_1201_);
lean_ctor_set(v_reuseFailAlloc_1216_, 4, v_traceState_1202_);
lean_ctor_set(v_reuseFailAlloc_1216_, 5, v___x_1194_);
lean_ctor_set(v_reuseFailAlloc_1216_, 6, v_recordedDeps_1203_);
lean_ctor_set(v_reuseFailAlloc_1216_, 7, v_messages_1204_);
lean_ctor_set(v_reuseFailAlloc_1216_, 8, v_infoState_1205_);
lean_ctor_set(v_reuseFailAlloc_1216_, 9, v_snapshotTasks_1206_);
v___x_1213_ = v_reuseFailAlloc_1216_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1214_ = lean_st_ref_put(v___y_1192_, v___x_1213_);
v___x_1215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1215_, 0, v___x_1210_);
return v___x_1215_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0___boxed(lean_object* v___y_1219_, lean_object* v_isExporting_1220_, lean_object* v___x_1221_, lean_object* v_a_x3f_1222_, lean_object* v___y_1223_){
_start:
{
uint8_t v_isExporting_boxed_1224_; lean_object* v_res_1225_; 
v_isExporting_boxed_1224_ = lean_unbox(v_isExporting_1220_);
v_res_1225_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(v___y_1219_, v_isExporting_boxed_1224_, v___x_1221_, v_a_x3f_1222_);
lean_dec(v_a_x3f_1222_);
lean_dec(v___y_1219_);
return v_res_1225_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1226_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0___closed__0);
v___x_1227_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1227_, 0, v___x_1226_);
return v___x_1227_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_1228_; lean_object* v___x_1229_; 
v___x_1228_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__0);
v___x_1229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1229_, 0, v___x_1228_);
lean_ctor_set(v___x_1229_, 1, v___x_1228_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(lean_object* v_x_1230_, uint8_t v_isExporting_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_){
_start:
{
lean_object* v___x_1235_; lean_object* v_env_1236_; lean_object* v___x_1237_; uint8_t v_isModule_1238_; 
v___x_1235_ = lean_st_ref_get(v___y_1233_);
v_env_1236_ = lean_ctor_get(v___x_1235_, 0);
lean_inc_ref(v_env_1236_);
lean_dec(v___x_1235_);
v___x_1237_ = l_Lean_Environment_header(v_env_1236_);
v_isModule_1238_ = lean_ctor_get_uint8(v___x_1237_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1237_);
if (v_isModule_1238_ == 0)
{
lean_object* v___x_1239_; 
lean_dec_ref(v_env_1236_);
lean_inc(v___y_1233_);
lean_inc_ref(v___y_1232_);
v___x_1239_ = lean_apply_3(v_x_1230_, v___y_1232_, v___y_1233_, lean_box(0));
return v___x_1239_;
}
else
{
uint8_t v_isExporting_1240_; 
v_isExporting_1240_ = lean_ctor_get_uint8(v_env_1236_, sizeof(void*)*13);
lean_dec_ref(v_env_1236_);
if (v_isExporting_1231_ == 0)
{
if (v_isExporting_1240_ == 0)
{
lean_object* v___x_1292_; 
lean_inc(v___y_1233_);
lean_inc_ref(v___y_1232_);
v___x_1292_ = lean_apply_3(v_x_1230_, v___y_1232_, v___y_1233_, lean_box(0));
return v___x_1292_;
}
else
{
goto v___jp_1241_;
}
}
else
{
if (v_isExporting_1240_ == 0)
{
goto v___jp_1241_;
}
else
{
lean_object* v___x_1293_; 
lean_inc(v___y_1233_);
lean_inc_ref(v___y_1232_);
v___x_1293_ = lean_apply_3(v_x_1230_, v___y_1232_, v___y_1233_, lean_box(0));
return v___x_1293_;
}
}
v___jp_1241_:
{
lean_object* v___x_1242_; lean_object* v_env_1243_; lean_object* v_nextMacroScope_1244_; lean_object* v_ngen_1245_; lean_object* v_auxDeclNGen_1246_; lean_object* v_traceState_1247_; lean_object* v_recordedDeps_1248_; lean_object* v_messages_1249_; lean_object* v_infoState_1250_; lean_object* v_snapshotTasks_1251_; lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1290_; 
v___x_1242_ = lean_st_ref_take(v___y_1233_);
v_env_1243_ = lean_ctor_get(v___x_1242_, 0);
v_nextMacroScope_1244_ = lean_ctor_get(v___x_1242_, 1);
v_ngen_1245_ = lean_ctor_get(v___x_1242_, 2);
v_auxDeclNGen_1246_ = lean_ctor_get(v___x_1242_, 3);
v_traceState_1247_ = lean_ctor_get(v___x_1242_, 4);
v_recordedDeps_1248_ = lean_ctor_get(v___x_1242_, 6);
v_messages_1249_ = lean_ctor_get(v___x_1242_, 7);
v_infoState_1250_ = lean_ctor_get(v___x_1242_, 8);
v_snapshotTasks_1251_ = lean_ctor_get(v___x_1242_, 9);
v_isSharedCheck_1290_ = !lean_is_exclusive(v___x_1242_);
if (v_isSharedCheck_1290_ == 0)
{
lean_object* v_unused_1291_; 
v_unused_1291_ = lean_ctor_get(v___x_1242_, 5);
lean_dec(v_unused_1291_);
v___x_1253_ = v___x_1242_;
v_isShared_1254_ = v_isSharedCheck_1290_;
goto v_resetjp_1252_;
}
else
{
lean_inc(v_snapshotTasks_1251_);
lean_inc(v_infoState_1250_);
lean_inc(v_messages_1249_);
lean_inc(v_recordedDeps_1248_);
lean_inc(v_traceState_1247_);
lean_inc(v_auxDeclNGen_1246_);
lean_inc(v_ngen_1245_);
lean_inc(v_nextMacroScope_1244_);
lean_inc(v_env_1243_);
lean_dec(v___x_1242_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1290_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1258_; 
v___x_1255_ = l_Lean_Environment_setExporting(v_env_1243_, v_isExporting_1231_);
v___x_1256_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
if (v_isShared_1254_ == 0)
{
lean_ctor_set(v___x_1253_, 5, v___x_1256_);
lean_ctor_set(v___x_1253_, 0, v___x_1255_);
v___x_1258_ = v___x_1253_;
goto v_reusejp_1257_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v___x_1255_);
lean_ctor_set(v_reuseFailAlloc_1289_, 1, v_nextMacroScope_1244_);
lean_ctor_set(v_reuseFailAlloc_1289_, 2, v_ngen_1245_);
lean_ctor_set(v_reuseFailAlloc_1289_, 3, v_auxDeclNGen_1246_);
lean_ctor_set(v_reuseFailAlloc_1289_, 4, v_traceState_1247_);
lean_ctor_set(v_reuseFailAlloc_1289_, 5, v___x_1256_);
lean_ctor_set(v_reuseFailAlloc_1289_, 6, v_recordedDeps_1248_);
lean_ctor_set(v_reuseFailAlloc_1289_, 7, v_messages_1249_);
lean_ctor_set(v_reuseFailAlloc_1289_, 8, v_infoState_1250_);
lean_ctor_set(v_reuseFailAlloc_1289_, 9, v_snapshotTasks_1251_);
v___x_1258_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1257_;
}
v_reusejp_1257_:
{
lean_object* v___x_1259_; lean_object* v_r_1260_; 
v___x_1259_ = lean_st_ref_put(v___y_1233_, v___x_1258_);
lean_inc(v___y_1233_);
lean_inc_ref(v___y_1232_);
v_r_1260_ = lean_apply_3(v_x_1230_, v___y_1232_, v___y_1233_, lean_box(0));
if (lean_obj_tag(v_r_1260_) == 0)
{
lean_object* v_a_1261_; lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1277_; 
v_a_1261_ = lean_ctor_get(v_r_1260_, 0);
v_isSharedCheck_1277_ = !lean_is_exclusive(v_r_1260_);
if (v_isSharedCheck_1277_ == 0)
{
v___x_1263_ = v_r_1260_;
v_isShared_1264_ = v_isSharedCheck_1277_;
goto v_resetjp_1262_;
}
else
{
lean_inc(v_a_1261_);
lean_dec(v_r_1260_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1277_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
lean_object* v___x_1266_; 
lean_inc(v_a_1261_);
if (v_isShared_1264_ == 0)
{
lean_ctor_set_tag(v___x_1263_, 1);
v___x_1266_ = v___x_1263_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v_a_1261_);
v___x_1266_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
lean_object* v___x_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1274_; 
v___x_1267_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(v___y_1233_, v_isExporting_1240_, v___x_1256_, v___x_1266_);
lean_dec_ref(v___x_1266_);
v_isSharedCheck_1274_ = !lean_is_exclusive(v___x_1267_);
if (v_isSharedCheck_1274_ == 0)
{
lean_object* v_unused_1275_; 
v_unused_1275_ = lean_ctor_get(v___x_1267_, 0);
lean_dec(v_unused_1275_);
v___x_1269_ = v___x_1267_;
v_isShared_1270_ = v_isSharedCheck_1274_;
goto v_resetjp_1268_;
}
else
{
lean_dec(v___x_1267_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1274_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v___x_1272_; 
if (v_isShared_1270_ == 0)
{
lean_ctor_set(v___x_1269_, 0, v_a_1261_);
v___x_1272_ = v___x_1269_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v_a_1261_);
v___x_1272_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
return v___x_1272_;
}
}
}
}
}
else
{
lean_object* v_a_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1282_; uint8_t v_isShared_1283_; uint8_t v_isSharedCheck_1287_; 
v_a_1278_ = lean_ctor_get(v_r_1260_, 0);
lean_inc(v_a_1278_);
lean_dec_ref_known(v_r_1260_, 1);
v___x_1279_ = lean_box(0);
v___x_1280_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___lam__0(v___y_1233_, v_isExporting_1240_, v___x_1256_, v___x_1279_);
v_isSharedCheck_1287_ = !lean_is_exclusive(v___x_1280_);
if (v_isSharedCheck_1287_ == 0)
{
lean_object* v_unused_1288_; 
v_unused_1288_ = lean_ctor_get(v___x_1280_, 0);
lean_dec(v_unused_1288_);
v___x_1282_ = v___x_1280_;
v_isShared_1283_ = v_isSharedCheck_1287_;
goto v_resetjp_1281_;
}
else
{
lean_dec(v___x_1280_);
v___x_1282_ = lean_box(0);
v_isShared_1283_ = v_isSharedCheck_1287_;
goto v_resetjp_1281_;
}
v_resetjp_1281_:
{
lean_object* v___x_1285_; 
if (v_isShared_1283_ == 0)
{
lean_ctor_set_tag(v___x_1282_, 1);
lean_ctor_set(v___x_1282_, 0, v_a_1278_);
v___x_1285_ = v___x_1282_;
goto v_reusejp_1284_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v_a_1278_);
v___x_1285_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1284_;
}
v_reusejp_1284_:
{
return v___x_1285_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___boxed(lean_object* v_x_1294_, lean_object* v_isExporting_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_){
_start:
{
uint8_t v_isExporting_boxed_1299_; lean_object* v_res_1300_; 
v_isExporting_boxed_1299_ = lean_unbox(v_isExporting_1295_);
v_res_1300_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(v_x_1294_, v_isExporting_boxed_1299_, v___y_1296_, v___y_1297_);
lean_dec(v___y_1297_);
lean_dec_ref(v___y_1296_);
return v_res_1300_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2(lean_object* v_00_u03b1_1301_, lean_object* v_x_1302_, uint8_t v_isExporting_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_){
_start:
{
lean_object* v___x_1307_; 
v___x_1307_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(v_x_1302_, v_isExporting_1303_, v___y_1304_, v___y_1305_);
return v___x_1307_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___boxed(lean_object* v_00_u03b1_1308_, lean_object* v_x_1309_, lean_object* v_isExporting_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
uint8_t v_isExporting_boxed_1314_; lean_object* v_res_1315_; 
v_isExporting_boxed_1314_ = lean_unbox(v_isExporting_1310_);
v_res_1315_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2(v_00_u03b1_1308_, v_x_1309_, v_isExporting_boxed_1314_, v___y_1311_, v___y_1312_);
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
return v_res_1315_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(lean_object* v_opts_1316_, lean_object* v_opt_1317_){
_start:
{
lean_object* v_name_1318_; lean_object* v_defValue_1319_; lean_object* v_map_1320_; lean_object* v___x_1321_; 
v_name_1318_ = lean_ctor_get(v_opt_1317_, 0);
v_defValue_1319_ = lean_ctor_get(v_opt_1317_, 1);
v_map_1320_ = lean_ctor_get(v_opts_1316_, 0);
v___x_1321_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1320_, v_name_1318_);
if (lean_obj_tag(v___x_1321_) == 0)
{
uint8_t v___x_1322_; 
v___x_1322_ = lean_unbox(v_defValue_1319_);
return v___x_1322_;
}
else
{
lean_object* v_val_1323_; 
v_val_1323_ = lean_ctor_get(v___x_1321_, 0);
lean_inc(v_val_1323_);
lean_dec_ref_known(v___x_1321_, 1);
if (lean_obj_tag(v_val_1323_) == 1)
{
uint8_t v_v_1324_; 
v_v_1324_ = lean_ctor_get_uint8(v_val_1323_, 0);
lean_dec_ref_known(v_val_1323_, 0);
return v_v_1324_;
}
else
{
uint8_t v___x_1325_; 
lean_dec(v_val_1323_);
v___x_1325_ = lean_unbox(v_defValue_1319_);
return v___x_1325_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3___boxed(lean_object* v_opts_1326_, lean_object* v_opt_1327_){
_start:
{
uint8_t v_res_1328_; lean_object* v_r_1329_; 
v_res_1328_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(v_opts_1326_, v_opt_1327_);
lean_dec_ref(v_opt_1327_);
lean_dec_ref(v_opts_1326_);
v_r_1329_ = lean_box(v_res_1328_);
return v_r_1329_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0(uint8_t v_suppressElabErrors_1337_, lean_object* v_x_1338_){
_start:
{
if (lean_obj_tag(v_x_1338_) == 1)
{
lean_object* v_pre_1339_; 
v_pre_1339_ = lean_ctor_get(v_x_1338_, 0);
switch(lean_obj_tag(v_pre_1339_))
{
case 0:
{
lean_object* v_str_1340_; lean_object* v___x_1341_; uint8_t v___x_1342_; 
v_str_1340_ = lean_ctor_get(v_x_1338_, 1);
v___x_1341_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__0));
v___x_1342_ = lean_string_dec_eq(v_str_1340_, v___x_1341_);
if (v___x_1342_ == 0)
{
return v___x_1342_;
}
else
{
return v_suppressElabErrors_1337_;
}
}
case 1:
{
lean_object* v_pre_1343_; 
v_pre_1343_ = lean_ctor_get(v_pre_1339_, 0);
switch(lean_obj_tag(v_pre_1343_))
{
case 0:
{
lean_object* v_str_1344_; lean_object* v_str_1345_; lean_object* v___x_1346_; uint8_t v___x_1347_; 
v_str_1344_ = lean_ctor_get(v_x_1338_, 1);
v_str_1345_ = lean_ctor_get(v_pre_1339_, 1);
v___x_1346_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__1));
v___x_1347_ = lean_string_dec_eq(v_str_1345_, v___x_1346_);
if (v___x_1347_ == 0)
{
lean_object* v___x_1348_; uint8_t v___x_1349_; 
v___x_1348_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__2));
v___x_1349_ = lean_string_dec_eq(v_str_1345_, v___x_1348_);
if (v___x_1349_ == 0)
{
return v___x_1349_;
}
else
{
lean_object* v___x_1350_; uint8_t v___x_1351_; 
v___x_1350_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__2));
v___x_1351_ = lean_string_dec_eq(v_str_1344_, v___x_1350_);
if (v___x_1351_ == 0)
{
return v___x_1351_;
}
else
{
return v_suppressElabErrors_1337_;
}
}
}
else
{
lean_object* v___x_1352_; uint8_t v___x_1353_; 
v___x_1352_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__3));
v___x_1353_ = lean_string_dec_eq(v_str_1344_, v___x_1352_);
if (v___x_1353_ == 0)
{
return v___x_1353_;
}
else
{
return v_suppressElabErrors_1337_;
}
}
}
case 1:
{
lean_object* v_pre_1354_; 
v_pre_1354_ = lean_ctor_get(v_pre_1343_, 0);
if (lean_obj_tag(v_pre_1354_) == 0)
{
lean_object* v_str_1355_; lean_object* v_str_1356_; lean_object* v_str_1357_; lean_object* v___x_1358_; uint8_t v___x_1359_; 
v_str_1355_ = lean_ctor_get(v_x_1338_, 1);
v_str_1356_ = lean_ctor_get(v_pre_1339_, 1);
v_str_1357_ = lean_ctor_get(v_pre_1343_, 1);
v___x_1358_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__4));
v___x_1359_ = lean_string_dec_eq(v_str_1357_, v___x_1358_);
if (v___x_1359_ == 0)
{
return v___x_1359_;
}
else
{
lean_object* v___x_1360_; uint8_t v___x_1361_; 
v___x_1360_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__5));
v___x_1361_ = lean_string_dec_eq(v_str_1356_, v___x_1360_);
if (v___x_1361_ == 0)
{
return v___x_1361_;
}
else
{
lean_object* v___x_1362_; uint8_t v___x_1363_; 
v___x_1362_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___closed__6));
v___x_1363_ = lean_string_dec_eq(v_str_1355_, v___x_1362_);
if (v___x_1363_ == 0)
{
return v___x_1363_;
}
else
{
return v_suppressElabErrors_1337_;
}
}
}
}
else
{
uint8_t v___x_1364_; 
v___x_1364_ = 0;
return v___x_1364_;
}
}
default: 
{
uint8_t v___x_1365_; 
v___x_1365_ = 0;
return v___x_1365_;
}
}
}
default: 
{
uint8_t v___x_1366_; 
v___x_1366_ = 0;
return v___x_1366_;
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
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___boxed(lean_object* v_suppressElabErrors_1368_, lean_object* v_x_1369_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1370_; uint8_t v_res_1371_; lean_object* v_r_1372_; 
v_suppressElabErrors_boxed_1370_ = lean_unbox(v_suppressElabErrors_1368_);
v_res_1371_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0(v_suppressElabErrors_boxed_1370_, v_x_1369_);
lean_dec(v_x_1369_);
v_r_1372_ = lean_box(v_res_1371_);
return v_r_1372_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(lean_object* v_ref_1373_, lean_object* v_msgData_1374_, uint8_t v_severity_1375_, uint8_t v_isSilent_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_){
_start:
{
uint8_t v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1383_; uint8_t v___y_1384_; lean_object* v___y_1385_; lean_object* v___y_1386_; lean_object* v___y_1387_; lean_object* v_toCold_1388_; lean_object* v___y_1389_; lean_object* v___y_1418_; lean_object* v___y_1419_; uint8_t v___y_1420_; uint8_t v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1423_; uint8_t v___y_1424_; lean_object* v___y_1425_; lean_object* v___y_1445_; uint8_t v___y_1446_; lean_object* v___y_1447_; uint8_t v___y_1448_; lean_object* v___y_1449_; uint8_t v___y_1450_; lean_object* v___y_1451_; uint8_t v___y_1455_; uint8_t v___y_1456_; uint8_t v___x_1466_; uint8_t v___y_1468_; uint8_t v___x_1474_; 
v___x_1466_ = 2;
v___x_1474_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1375_, v___x_1466_);
if (v___x_1474_ == 0)
{
v___y_1468_ = v___x_1474_;
goto v___jp_1467_;
}
else
{
uint8_t v___x_1475_; 
lean_inc_ref(v_msgData_1374_);
v___x_1475_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1374_);
if (v___x_1475_ == 0)
{
v___y_1468_ = v___x_1475_;
goto v___jp_1467_;
}
else
{
lean_object* v___x_1476_; lean_object* v___x_1477_; 
lean_dec_ref(v_msgData_1374_);
v___x_1476_ = lean_box(0);
v___x_1477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1476_);
return v___x_1477_;
}
}
v___jp_1380_:
{
lean_object* v_currNamespace_1390_; lean_object* v_openDecls_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v_env_1396_; lean_object* v_nextMacroScope_1397_; lean_object* v_ngen_1398_; lean_object* v_auxDeclNGen_1399_; lean_object* v_traceState_1400_; lean_object* v_cache_1401_; lean_object* v_recordedDeps_1402_; lean_object* v_messages_1403_; lean_object* v_infoState_1404_; lean_object* v_snapshotTasks_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1416_; 
v_currNamespace_1390_ = lean_ctor_get(v_toCold_1388_, 4);
v_openDecls_1391_ = lean_ctor_get(v_toCold_1388_, 5);
lean_inc(v_openDecls_1391_);
lean_inc(v_currNamespace_1390_);
v___x_1392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1392_, 0, v_currNamespace_1390_);
lean_ctor_set(v___x_1392_, 1, v_openDecls_1391_);
v___x_1393_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1392_);
lean_ctor_set(v___x_1393_, 1, v___y_1386_);
lean_inc_ref(v___y_1383_);
lean_inc_ref(v___y_1387_);
v___x_1394_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1394_, 0, v___y_1387_);
lean_ctor_set(v___x_1394_, 1, v___y_1382_);
lean_ctor_set(v___x_1394_, 2, v___y_1385_);
lean_ctor_set(v___x_1394_, 3, v___y_1383_);
lean_ctor_set(v___x_1394_, 4, v___x_1393_);
lean_ctor_set_uint8(v___x_1394_, sizeof(void*)*5, v___y_1381_);
lean_ctor_set_uint8(v___x_1394_, sizeof(void*)*5 + 1, v___y_1384_);
lean_ctor_set_uint8(v___x_1394_, sizeof(void*)*5 + 2, v_isSilent_1376_);
v___x_1395_ = lean_st_ref_take(v___y_1389_);
v_env_1396_ = lean_ctor_get(v___x_1395_, 0);
v_nextMacroScope_1397_ = lean_ctor_get(v___x_1395_, 1);
v_ngen_1398_ = lean_ctor_get(v___x_1395_, 2);
v_auxDeclNGen_1399_ = lean_ctor_get(v___x_1395_, 3);
v_traceState_1400_ = lean_ctor_get(v___x_1395_, 4);
v_cache_1401_ = lean_ctor_get(v___x_1395_, 5);
v_recordedDeps_1402_ = lean_ctor_get(v___x_1395_, 6);
v_messages_1403_ = lean_ctor_get(v___x_1395_, 7);
v_infoState_1404_ = lean_ctor_get(v___x_1395_, 8);
v_snapshotTasks_1405_ = lean_ctor_get(v___x_1395_, 9);
v_isSharedCheck_1416_ = !lean_is_exclusive(v___x_1395_);
if (v_isSharedCheck_1416_ == 0)
{
v___x_1407_ = v___x_1395_;
v_isShared_1408_ = v_isSharedCheck_1416_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_snapshotTasks_1405_);
lean_inc(v_infoState_1404_);
lean_inc(v_messages_1403_);
lean_inc(v_recordedDeps_1402_);
lean_inc(v_cache_1401_);
lean_inc(v_traceState_1400_);
lean_inc(v_auxDeclNGen_1399_);
lean_inc(v_ngen_1398_);
lean_inc(v_nextMacroScope_1397_);
lean_inc(v_env_1396_);
lean_dec(v___x_1395_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1416_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1412_; 
v___x_1409_ = lean_box(0);
v___x_1410_ = l_Lean_MessageLog_add(v___x_1394_, v_messages_1403_);
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 7, v___x_1410_);
v___x_1412_ = v___x_1407_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_env_1396_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v_nextMacroScope_1397_);
lean_ctor_set(v_reuseFailAlloc_1415_, 2, v_ngen_1398_);
lean_ctor_set(v_reuseFailAlloc_1415_, 3, v_auxDeclNGen_1399_);
lean_ctor_set(v_reuseFailAlloc_1415_, 4, v_traceState_1400_);
lean_ctor_set(v_reuseFailAlloc_1415_, 5, v_cache_1401_);
lean_ctor_set(v_reuseFailAlloc_1415_, 6, v_recordedDeps_1402_);
lean_ctor_set(v_reuseFailAlloc_1415_, 7, v___x_1410_);
lean_ctor_set(v_reuseFailAlloc_1415_, 8, v_infoState_1404_);
lean_ctor_set(v_reuseFailAlloc_1415_, 9, v_snapshotTasks_1405_);
v___x_1412_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; 
v___x_1413_ = lean_st_ref_put(v___y_1389_, v___x_1412_);
v___x_1414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1414_, 0, v___x_1409_);
return v___x_1414_;
}
}
}
v___jp_1417_:
{
lean_object* v_fileName_1426_; lean_object* v_fileMap_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v_a_1430_; lean_object* v___x_1432_; uint8_t v_isShared_1433_; uint8_t v_isSharedCheck_1443_; 
v_fileName_1426_ = lean_ctor_get(v___y_1423_, 0);
v_fileMap_1427_ = lean_ctor_get(v___y_1423_, 1);
v___x_1428_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1374_);
v___x_1429_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0_spec__0(v___x_1428_, v___y_1377_, v___y_1378_);
v_a_1430_ = lean_ctor_get(v___x_1429_, 0);
v_isSharedCheck_1443_ = !lean_is_exclusive(v___x_1429_);
if (v_isSharedCheck_1443_ == 0)
{
v___x_1432_ = v___x_1429_;
v_isShared_1433_ = v_isSharedCheck_1443_;
goto v_resetjp_1431_;
}
else
{
lean_inc(v_a_1430_);
lean_dec(v___x_1429_);
v___x_1432_ = lean_box(0);
v_isShared_1433_ = v_isSharedCheck_1443_;
goto v_resetjp_1431_;
}
v_resetjp_1431_:
{
lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; 
lean_inc_ref_n(v_fileMap_1427_, 2);
v___x_1434_ = l_Lean_FileMap_toPosition(v_fileMap_1427_, v___y_1422_);
lean_dec(v___y_1422_);
v___x_1435_ = l_Lean_FileMap_toPosition(v_fileMap_1427_, v___y_1425_);
lean_dec(v___y_1425_);
v___x_1436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1435_);
v___x_1437_ = ((lean_object*)(l_Lean_instInhabitedAttributeImplCore_default___closed__3));
if (v___y_1420_ == 0)
{
lean_del_object(v___x_1432_);
lean_dec_ref(v___y_1418_);
v___y_1381_ = v___y_1421_;
v___y_1382_ = v___x_1434_;
v___y_1383_ = v___x_1437_;
v___y_1384_ = v___y_1424_;
v___y_1385_ = v___x_1436_;
v___y_1386_ = v_a_1430_;
v___y_1387_ = v_fileName_1426_;
v_toCold_1388_ = v___y_1419_;
v___y_1389_ = v___y_1378_;
goto v___jp_1380_;
}
else
{
uint8_t v___x_1438_; 
lean_inc(v_a_1430_);
v___x_1438_ = l_Lean_MessageData_hasTag(v___y_1418_, v_a_1430_);
if (v___x_1438_ == 0)
{
lean_object* v___x_1439_; lean_object* v___x_1441_; 
lean_dec_ref_known(v___x_1436_, 1);
lean_dec_ref(v___x_1434_);
lean_dec(v_a_1430_);
v___x_1439_ = lean_box(0);
if (v_isShared_1433_ == 0)
{
lean_ctor_set(v___x_1432_, 0, v___x_1439_);
v___x_1441_ = v___x_1432_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v___x_1439_);
v___x_1441_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
return v___x_1441_;
}
}
else
{
lean_del_object(v___x_1432_);
v___y_1381_ = v___y_1421_;
v___y_1382_ = v___x_1434_;
v___y_1383_ = v___x_1437_;
v___y_1384_ = v___y_1424_;
v___y_1385_ = v___x_1436_;
v___y_1386_ = v_a_1430_;
v___y_1387_ = v_fileName_1426_;
v_toCold_1388_ = v___y_1419_;
v___y_1389_ = v___y_1378_;
goto v___jp_1380_;
}
}
}
}
v___jp_1444_:
{
lean_object* v___x_1452_; 
v___x_1452_ = l_Lean_Syntax_getTailPos_x3f(v___y_1449_, v___y_1448_);
lean_dec(v___y_1449_);
if (lean_obj_tag(v___x_1452_) == 0)
{
lean_inc(v___y_1451_);
v___y_1418_ = v___y_1445_;
v___y_1419_ = v___y_1447_;
v___y_1420_ = v___y_1446_;
v___y_1421_ = v___y_1448_;
v___y_1422_ = v___y_1451_;
v___y_1423_ = v___y_1447_;
v___y_1424_ = v___y_1450_;
v___y_1425_ = v___y_1451_;
goto v___jp_1417_;
}
else
{
lean_object* v_val_1453_; 
v_val_1453_ = lean_ctor_get(v___x_1452_, 0);
lean_inc(v_val_1453_);
lean_dec_ref_known(v___x_1452_, 1);
v___y_1418_ = v___y_1445_;
v___y_1419_ = v___y_1447_;
v___y_1420_ = v___y_1446_;
v___y_1421_ = v___y_1448_;
v___y_1422_ = v___y_1451_;
v___y_1423_ = v___y_1447_;
v___y_1424_ = v___y_1450_;
v___y_1425_ = v_val_1453_;
goto v___jp_1417_;
}
}
v___jp_1454_:
{
lean_object* v_toCold_1457_; lean_object* v_ref_1458_; uint8_t v_suppressElabErrors_1459_; lean_object* v___x_1460_; lean_object* v___f_1461_; lean_object* v_ref_1462_; lean_object* v___x_1463_; 
v_toCold_1457_ = lean_ctor_get(v___y_1377_, 0);
v_ref_1458_ = lean_ctor_get(v___y_1377_, 2);
v_suppressElabErrors_1459_ = lean_ctor_get_uint8(v___y_1377_, sizeof(void*)*3 + 2);
v___x_1460_ = lean_box(v_suppressElabErrors_1459_);
v___f_1461_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1461_, 0, v___x_1460_);
v_ref_1462_ = l_Lean_replaceRef(v_ref_1373_, v_ref_1458_);
v___x_1463_ = l_Lean_Syntax_getPos_x3f(v_ref_1462_, v___y_1455_);
if (lean_obj_tag(v___x_1463_) == 0)
{
lean_object* v___x_1464_; 
v___x_1464_ = lean_unsigned_to_nat(0u);
v___y_1445_ = v___f_1461_;
v___y_1446_ = v_suppressElabErrors_1459_;
v___y_1447_ = v_toCold_1457_;
v___y_1448_ = v___y_1455_;
v___y_1449_ = v_ref_1462_;
v___y_1450_ = v___y_1456_;
v___y_1451_ = v___x_1464_;
goto v___jp_1444_;
}
else
{
lean_object* v_val_1465_; 
v_val_1465_ = lean_ctor_get(v___x_1463_, 0);
lean_inc(v_val_1465_);
lean_dec_ref_known(v___x_1463_, 1);
v___y_1445_ = v___f_1461_;
v___y_1446_ = v_suppressElabErrors_1459_;
v___y_1447_ = v_toCold_1457_;
v___y_1448_ = v___y_1455_;
v___y_1449_ = v_ref_1462_;
v___y_1450_ = v___y_1456_;
v___y_1451_ = v_val_1465_;
goto v___jp_1444_;
}
}
v___jp_1467_:
{
uint8_t v___x_1469_; uint8_t v___x_1470_; 
v___x_1469_ = 1;
v___x_1470_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1375_, v___x_1469_);
if (v___x_1470_ == 0)
{
v___y_1455_ = v___y_1468_;
v___y_1456_ = v_severity_1375_;
goto v___jp_1454_;
}
else
{
lean_object* v___x_1471_; lean_object* v___x_1472_; uint8_t v___x_1473_; 
v___x_1471_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1377_);
v___x_1472_ = l_Lean_warningAsError;
v___x_1473_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(v___x_1471_, v___x_1472_);
lean_dec_ref(v___x_1471_);
if (v___x_1473_ == 0)
{
v___y_1455_ = v___y_1468_;
v___y_1456_ = v_severity_1375_;
goto v___jp_1454_;
}
else
{
v___y_1455_ = v___y_1468_;
v___y_1456_ = v___x_1466_;
goto v___jp_1454_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6___boxed(lean_object* v_ref_1478_, lean_object* v_msgData_1479_, lean_object* v_severity_1480_, lean_object* v_isSilent_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_){
_start:
{
uint8_t v_severity_boxed_1485_; uint8_t v_isSilent_boxed_1486_; lean_object* v_res_1487_; 
v_severity_boxed_1485_ = lean_unbox(v_severity_1480_);
v_isSilent_boxed_1486_ = lean_unbox(v_isSilent_1481_);
v_res_1487_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(v_ref_1478_, v_msgData_1479_, v_severity_boxed_1485_, v_isSilent_boxed_1486_, v___y_1482_, v___y_1483_);
lean_dec(v___y_1483_);
lean_dec_ref(v___y_1482_);
lean_dec(v_ref_1478_);
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(lean_object* v_msgData_1488_, uint8_t v_severity_1489_, uint8_t v_isSilent_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_){
_start:
{
lean_object* v_ref_1494_; lean_object* v___x_1495_; 
v_ref_1494_ = lean_ctor_get(v___y_1491_, 2);
v___x_1495_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5_spec__6(v_ref_1494_, v_msgData_1488_, v_severity_1489_, v_isSilent_1490_, v___y_1491_, v___y_1492_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5___boxed(lean_object* v_msgData_1496_, lean_object* v_severity_1497_, lean_object* v_isSilent_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_){
_start:
{
uint8_t v_severity_boxed_1502_; uint8_t v_isSilent_boxed_1503_; lean_object* v_res_1504_; 
v_severity_boxed_1502_ = lean_unbox(v_severity_1497_);
v_isSilent_boxed_1503_ = lean_unbox(v_isSilent_1498_);
v_res_1504_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(v_msgData_1496_, v_severity_boxed_1502_, v_isSilent_boxed_1503_, v___y_1499_, v___y_1500_);
lean_dec(v___y_1500_);
lean_dec_ref(v___y_1499_);
return v_res_1504_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(lean_object* v_msgData_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
uint8_t v___x_1509_; uint8_t v___x_1510_; lean_object* v___x_1511_; 
v___x_1509_ = 1;
v___x_1510_ = 0;
v___x_1511_ = l_Lean_log___at___00Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1_spec__5(v_msgData_1505_, v___x_1509_, v___x_1510_, v___y_1506_, v___y_1507_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1___boxed(lean_object* v_msgData_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_){
_start:
{
lean_object* v_res_1516_; 
v_res_1516_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(v_msgData_1512_, v___y_1513_, v___y_1514_);
lean_dec(v___y_1514_);
lean_dec_ref(v___y_1513_);
return v_res_1516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(lean_object* v_opt_1517_, lean_object* v___y_1518_){
_start:
{
lean_object* v___x_1520_; uint8_t v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; 
v___x_1520_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1518_);
v___x_1521_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0_spec__3(v___x_1520_, v_opt_1517_);
lean_dec_ref(v___x_1520_);
v___x_1522_ = lean_box(v___x_1521_);
v___x_1523_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1523_, 0, v___x_1522_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg___boxed(lean_object* v_opt_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_){
_start:
{
lean_object* v_res_1527_; 
v_res_1527_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(v_opt_1524_, v___y_1525_);
lean_dec_ref(v___y_1525_);
lean_dec_ref(v_opt_1524_);
return v_res_1527_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1529_; lean_object* v___x_1530_; 
v___x_1529_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__0));
v___x_1530_ = l_Lean_stringToMessageData(v___x_1529_);
return v___x_1530_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1532_; lean_object* v___x_1533_; 
v___x_1532_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__2));
v___x_1533_ = l_Lean_stringToMessageData(v___x_1532_);
return v___x_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(lean_object* v_id_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
lean_object* v___x_1538_; lean_object* v_env_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v_a_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1561_; 
v___x_1538_ = lean_st_ref_get(v___y_1536_);
v_env_1539_ = lean_ctor_get(v___x_1538_, 0);
lean_inc_ref(v_env_1539_);
lean_dec(v___x_1538_);
v___x_1540_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1541_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(v___x_1540_, v___y_1535_);
v_a_1542_ = lean_ctor_get(v___x_1541_, 0);
v_isSharedCheck_1561_ = !lean_is_exclusive(v___x_1541_);
if (v_isSharedCheck_1561_ == 0)
{
v___x_1544_ = v___x_1541_;
v_isShared_1545_ = v_isSharedCheck_1561_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_a_1542_);
lean_dec(v___x_1541_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1561_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
uint8_t v_isExporting_1551_; 
v_isExporting_1551_ = lean_ctor_get_uint8(v_env_1539_, sizeof(void*)*13);
lean_dec_ref(v_env_1539_);
if (v_isExporting_1551_ == 0)
{
lean_dec(v_a_1542_);
lean_dec(v_id_1534_);
goto v___jp_1546_;
}
else
{
uint8_t v___x_1552_; 
v___x_1552_ = l_Lean_isPrivateName(v_id_1534_);
if (v___x_1552_ == 0)
{
lean_dec(v_a_1542_);
lean_dec(v_id_1534_);
goto v___jp_1546_;
}
else
{
uint8_t v___x_1553_; 
v___x_1553_ = lean_unbox(v_a_1542_);
lean_dec(v_a_1542_);
if (v___x_1553_ == 0)
{
lean_dec(v_id_1534_);
goto v___jp_1546_;
}
else
{
lean_object* v___x_1554_; uint8_t v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; 
lean_del_object(v___x_1544_);
v___x_1554_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__1);
v___x_1555_ = 0;
v___x_1556_ = l_Lean_MessageData_ofConstName(v_id_1534_, v___x_1555_);
v___x_1557_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1557_, 0, v___x_1554_);
lean_ctor_set(v___x_1557_, 1, v___x_1556_);
v___x_1558_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___closed__3);
v___x_1559_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1559_, 0, v___x_1557_);
lean_ctor_set(v___x_1559_, 1, v___x_1558_);
v___x_1560_ = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__1(v___x_1559_, v___y_1535_, v___y_1536_);
return v___x_1560_;
}
}
}
v___jp_1546_:
{
lean_object* v___x_1547_; lean_object* v___x_1549_; 
v___x_1547_ = lean_box(0);
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 0, v___x_1547_);
v___x_1549_ = v___x_1544_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v___x_1547_);
v___x_1549_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
return v___x_1549_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0___boxed(lean_object* v_id_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v_res_1566_; 
v_res_1566_ = l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(v_id_1562_, v___y_1563_, v___y_1564_);
lean_dec(v___y_1564_);
lean_dec_ref(v___y_1563_);
return v_res_1566_;
}
}
static lean_object* _init_l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1568_; lean_object* v___x_1569_; 
v___x_1568_ = ((lean_object*)(l_Lean_ensureAttrDeclIsPublic___lam__0___closed__0));
v___x_1569_ = l_Lean_stringToMessageData(v___x_1568_);
return v___x_1569_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0(lean_object* v_declName_1570_, uint8_t v_isModule_1571_, lean_object* v_attrName_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_){
_start:
{
lean_object* v___x_1576_; 
lean_inc(v_declName_1570_);
v___x_1576_ = l_Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0(v_declName_1570_, v___y_1573_, v___y_1574_);
if (lean_obj_tag(v___x_1576_) == 0)
{
lean_object* v___x_1577_; lean_object* v_a_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1598_; 
lean_dec_ref_known(v___x_1576_, 1);
lean_inc(v_declName_1570_);
v___x_1577_ = l_Lean_hasConst___at___00Lean_ensureAttrDeclIsPublic_spec__1___redArg(v_declName_1570_, v_isModule_1571_, v___y_1574_);
v_a_1578_ = lean_ctor_get(v___x_1577_, 0);
v_isSharedCheck_1598_ = !lean_is_exclusive(v___x_1577_);
if (v_isSharedCheck_1598_ == 0)
{
v___x_1580_ = v___x_1577_;
v_isShared_1581_ = v_isSharedCheck_1598_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_a_1578_);
lean_dec(v___x_1577_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1598_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
uint8_t v___x_1582_; 
v___x_1582_ = lean_unbox(v_a_1578_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; uint8_t v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; 
lean_del_object(v___x_1580_);
v___x_1583_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1584_ = l_Lean_MessageData_ofName(v_attrName_1572_);
v___x_1585_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1585_, 0, v___x_1583_);
lean_ctor_set(v___x_1585_, 1, v___x_1584_);
v___x_1586_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1587_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1587_, 0, v___x_1585_);
lean_ctor_set(v___x_1587_, 1, v___x_1586_);
v___x_1588_ = lean_unbox(v_a_1578_);
lean_dec(v_a_1578_);
v___x_1589_ = l_Lean_MessageData_ofConstName(v_declName_1570_, v___x_1588_);
v___x_1590_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1590_, 0, v___x_1587_);
lean_ctor_set(v___x_1590_, 1, v___x_1589_);
v___x_1591_ = lean_obj_once(&l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1, &l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1_once, _init_l_Lean_ensureAttrDeclIsPublic___lam__0___closed__1);
v___x_1592_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1590_);
lean_ctor_set(v___x_1592_, 1, v___x_1591_);
v___x_1593_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1592_, v___y_1573_, v___y_1574_);
return v___x_1593_;
}
else
{
lean_object* v___x_1594_; lean_object* v___x_1596_; 
lean_dec(v_a_1578_);
lean_dec(v_attrName_1572_);
lean_dec(v_declName_1570_);
v___x_1594_ = lean_box(0);
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 0, v___x_1594_);
v___x_1596_ = v___x_1580_;
goto v_reusejp_1595_;
}
else
{
lean_object* v_reuseFailAlloc_1597_; 
v_reuseFailAlloc_1597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1597_, 0, v___x_1594_);
v___x_1596_ = v_reuseFailAlloc_1597_;
goto v_reusejp_1595_;
}
v_reusejp_1595_:
{
return v___x_1596_;
}
}
}
}
else
{
lean_dec(v_attrName_1572_);
lean_dec(v_declName_1570_);
return v___x_1576_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___lam__0___boxed(lean_object* v_declName_1599_, lean_object* v_isModule_1600_, lean_object* v_attrName_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_){
_start:
{
uint8_t v_isModule_boxed_1605_; lean_object* v_res_1606_; 
v_isModule_boxed_1605_ = lean_unbox(v_isModule_1600_);
v_res_1606_ = l_Lean_ensureAttrDeclIsPublic___lam__0(v_declName_1599_, v_isModule_boxed_1605_, v_attrName_1601_, v___y_1602_, v___y_1603_);
lean_dec(v___y_1603_);
lean_dec_ref(v___y_1602_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic(lean_object* v_attrName_1607_, lean_object* v_declName_1608_, uint8_t v_attrKind_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_){
_start:
{
lean_object* v___x_1613_; lean_object* v_env_1617_; lean_object* v___x_1618_; uint8_t v_isModule_1619_; 
v___x_1613_ = lean_st_ref_get(v_a_1611_);
v_env_1617_ = lean_ctor_get(v___x_1613_, 0);
lean_inc_ref(v_env_1617_);
lean_dec(v___x_1613_);
v___x_1618_ = l_Lean_Environment_header(v_env_1617_);
lean_dec_ref(v_env_1617_);
v_isModule_1619_ = lean_ctor_get_uint8(v___x_1618_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1618_);
if (v_isModule_1619_ == 0)
{
lean_dec(v_declName_1608_);
lean_dec(v_attrName_1607_);
goto v___jp_1614_;
}
else
{
uint8_t v___x_1620_; uint8_t v___x_1621_; 
v___x_1620_ = 1;
v___x_1621_ = l_Lean_instBEqAttributeKind_beq(v_attrKind_1609_, v___x_1620_);
if (v___x_1621_ == 0)
{
lean_object* v___x_1622_; lean_object* v___f_1623_; lean_object* v___x_1624_; 
v___x_1622_ = lean_box(v_isModule_1619_);
v___f_1623_ = lean_alloc_closure((void*)(l_Lean_ensureAttrDeclIsPublic___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1623_, 0, v_declName_1608_);
lean_closure_set(v___f_1623_, 1, v___x_1622_);
lean_closure_set(v___f_1623_, 2, v_attrName_1607_);
v___x_1624_ = l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg(v___f_1623_, v_isModule_1619_, v_a_1610_, v_a_1611_);
return v___x_1624_;
}
else
{
lean_dec(v_declName_1608_);
lean_dec(v_attrName_1607_);
goto v___jp_1614_;
}
}
v___jp_1614_:
{
lean_object* v___x_1615_; lean_object* v___x_1616_; 
v___x_1615_ = lean_box(0);
v___x_1616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1616_, 0, v___x_1615_);
return v___x_1616_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsPublic___boxed(lean_object* v_attrName_1625_, lean_object* v_declName_1626_, lean_object* v_attrKind_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_){
_start:
{
uint8_t v_attrKind_boxed_1631_; lean_object* v_res_1632_; 
v_attrKind_boxed_1631_ = lean_unbox(v_attrKind_1627_);
v_res_1632_ = l_Lean_ensureAttrDeclIsPublic(v_attrName_1625_, v_declName_1626_, v_attrKind_boxed_1631_, v_a_1628_, v_a_1629_);
lean_dec(v_a_1629_);
lean_dec_ref(v_a_1628_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0(lean_object* v_opt_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_){
_start:
{
lean_object* v___x_1637_; 
v___x_1637_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___redArg(v_opt_1633_, v___y_1634_);
return v___x_1637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0___boxed(lean_object* v_opt_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_){
_start:
{
lean_object* v_res_1642_; 
v_res_1642_ = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_ensureAttrDeclIsPublic_spec__0_spec__0(v_opt_1638_, v___y_1639_, v___y_1640_);
lean_dec(v___y_1640_);
lean_dec_ref(v___y_1639_);
lean_dec_ref(v_opt_1638_);
return v_res_1642_;
}
}
static lean_object* _init_l_Lean_ensureAttrDeclIsMeta___closed__1(void){
_start:
{
lean_object* v___x_1644_; lean_object* v___x_1645_; 
v___x_1644_ = ((lean_object*)(l_Lean_ensureAttrDeclIsMeta___closed__0));
v___x_1645_ = l_Lean_stringToMessageData(v___x_1644_);
return v___x_1645_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsMeta(lean_object* v_attrName_1646_, lean_object* v_declName_1647_, uint8_t v_attrKind_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_){
_start:
{
lean_object* v___x_1652_; lean_object* v_env_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; uint8_t v_isModule_1656_; 
v___x_1652_ = lean_st_ref_get(v_a_1650_);
v_env_1653_ = lean_ctor_get(v___x_1652_, 0);
lean_inc_ref(v_env_1653_);
lean_dec(v___x_1652_);
v___x_1654_ = lean_st_ref_get(v_a_1650_);
v___x_1655_ = l_Lean_Environment_header(v_env_1653_);
lean_dec_ref(v_env_1653_);
v_isModule_1656_ = lean_ctor_get_uint8(v___x_1655_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1655_);
if (v_isModule_1656_ == 0)
{
lean_object* v___x_1657_; 
lean_dec(v___x_1654_);
v___x_1657_ = l_Lean_ensureAttrDeclIsPublic(v_attrName_1646_, v_declName_1647_, v_attrKind_1648_, v_a_1649_, v_a_1650_);
return v___x_1657_;
}
else
{
lean_object* v_env_1658_; uint8_t v___x_1659_; 
v_env_1658_ = lean_ctor_get(v___x_1654_, 0);
lean_inc_ref(v_env_1658_);
lean_dec(v___x_1654_);
lean_inc(v_declName_1647_);
v___x_1659_ = l_Lean_isMarkedMeta(v_env_1658_, v_declName_1647_);
if (v___x_1659_ == 0)
{
lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; 
v___x_1660_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1661_ = l_Lean_MessageData_ofName(v_attrName_1646_);
v___x_1662_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1662_, 0, v___x_1660_);
lean_ctor_set(v___x_1662_, 1, v___x_1661_);
v___x_1663_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1664_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1662_);
lean_ctor_set(v___x_1664_, 1, v___x_1663_);
v___x_1665_ = l_Lean_MessageData_ofConstName(v_declName_1647_, v___x_1659_);
v___x_1666_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1664_);
lean_ctor_set(v___x_1666_, 1, v___x_1665_);
v___x_1667_ = lean_obj_once(&l_Lean_ensureAttrDeclIsMeta___closed__1, &l_Lean_ensureAttrDeclIsMeta___closed__1_once, _init_l_Lean_ensureAttrDeclIsMeta___closed__1);
v___x_1668_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1666_);
lean_ctor_set(v___x_1668_, 1, v___x_1667_);
v___x_1669_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1668_, v_a_1649_, v_a_1650_);
return v___x_1669_;
}
else
{
lean_object* v___x_1670_; 
v___x_1670_ = l_Lean_ensureAttrDeclIsPublic(v_attrName_1646_, v_declName_1647_, v_attrKind_1648_, v_a_1649_, v_a_1650_);
return v___x_1670_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsMeta___boxed(lean_object* v_attrName_1671_, lean_object* v_declName_1672_, lean_object* v_attrKind_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_){
_start:
{
uint8_t v_attrKind_boxed_1677_; lean_object* v_res_1678_; 
v_attrKind_boxed_1677_ = lean_unbox(v_attrKind_1673_);
v_res_1678_ = l_Lean_ensureAttrDeclIsMeta(v_attrName_1671_, v_declName_1672_, v_attrKind_boxed_1677_, v_a_1674_, v_a_1675_);
lean_dec(v_a_1675_);
lean_dec_ref(v_a_1674_);
return v_res_1678_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0(lean_object* v_x_1682_, lean_object* v___y_1683_){
_start:
{
lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1685_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_1686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1686_, 0, v___x_1685_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0___boxed(lean_object* v_x_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_){
_start:
{
lean_object* v_res_1690_; 
v_res_1690_ = l_Lean_instInhabitedTagAttribute_default___lam__0(v_x_1687_, v___y_1688_);
lean_dec_ref(v___y_1688_);
lean_dec_ref(v_x_1687_);
return v_res_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__1(lean_object* v_s_1691_, lean_object* v_x_1692_){
_start:
{
lean_inc(v_s_1691_);
return v_s_1691_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__1___boxed(lean_object* v_s_1693_, lean_object* v_x_1694_){
_start:
{
lean_object* v_res_1695_; 
v_res_1695_ = l_Lean_instInhabitedTagAttribute_default___lam__1(v_s_1693_, v_x_1694_);
lean_dec(v_x_1694_);
lean_dec(v_s_1693_);
return v_res_1695_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2(lean_object* v_x_1700_, lean_object* v_x_1701_){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__1));
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2___boxed(lean_object* v_x_1703_, lean_object* v_x_1704_){
_start:
{
lean_object* v_res_1705_; 
v_res_1705_ = l_Lean_instInhabitedTagAttribute_default___lam__2(v_x_1703_, v_x_1704_);
lean_dec(v_x_1704_);
lean_dec_ref(v_x_1703_);
return v_res_1705_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__3(lean_object* v_x_1706_){
_start:
{
lean_object* v___x_1707_; 
v___x_1707_ = lean_box(0);
return v___x_1707_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__3___boxed(lean_object* v_x_1708_){
_start:
{
lean_object* v_res_1709_; 
v_res_1709_ = l_Lean_instInhabitedTagAttribute_default___lam__3(v_x_1708_);
lean_dec(v_x_1708_);
return v_res_1709_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__4(void){
_start:
{
lean_object* v___x_1714_; 
v___x_1714_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_1714_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__5(void){
_start:
{
lean_object* v___f_1715_; lean_object* v___f_1716_; lean_object* v___f_1717_; lean_object* v___f_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; 
v___f_1715_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__3));
v___f_1716_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__2));
v___f_1717_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__1));
v___f_1718_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__0));
v___x_1719_ = lean_box(0);
v___x_1720_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_1721_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1721_, 0, v___x_1720_);
lean_ctor_set(v___x_1721_, 1, v___x_1719_);
lean_ctor_set(v___x_1721_, 2, v___f_1718_);
lean_ctor_set(v___x_1721_, 3, v___f_1717_);
lean_ctor_set(v___x_1721_, 4, v___f_1716_);
lean_ctor_set(v___x_1721_, 5, v___f_1715_);
return v___x_1721_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__6(void){
_start:
{
lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___x_1722_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__5, &l_Lean_instInhabitedTagAttribute_default___closed__5_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__5);
v___x_1723_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default));
v___x_1724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1724_, 0, v___x_1723_);
lean_ctor_set(v___x_1724_, 1, v___x_1722_);
return v___x_1724_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default(void){
_start:
{
lean_object* v___x_1725_; 
v___x_1725_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__6, &l_Lean_instInhabitedTagAttribute_default___closed__6_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__6);
return v___x_1725_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute(void){
_start:
{
lean_object* v___x_1726_; 
v___x_1726_ = l_Lean_instInhabitedTagAttribute_default;
return v___x_1726_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___auto__1(void){
_start:
{
lean_object* v___x_1727_; 
v___x_1727_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_1727_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0(lean_object* v_x_1728_){
_start:
{
lean_object* v___x_1729_; 
v___x_1729_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0));
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0___boxed(lean_object* v_x_1730_){
_start:
{
lean_object* v_res_1731_; 
v_res_1731_ = l_Lean_registerTagAttribute___lam__0(v_x_1730_);
lean_dec(v_x_1730_);
return v_res_1731_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0(lean_object* v_newState_1732_, lean_object* v_x_1733_, lean_object* v_x_1734_){
_start:
{
if (lean_obj_tag(v_x_1734_) == 0)
{
return v_x_1733_;
}
else
{
lean_object* v_head_1735_; lean_object* v_tail_1736_; uint8_t v___x_1737_; 
v_head_1735_ = lean_ctor_get(v_x_1734_, 0);
lean_inc(v_head_1735_);
v_tail_1736_ = lean_ctor_get(v_x_1734_, 1);
lean_inc(v_tail_1736_);
lean_dec_ref_known(v_x_1734_, 2);
v___x_1737_ = l_Lean_NameSet_contains(v_newState_1732_, v_head_1735_);
if (v___x_1737_ == 0)
{
lean_dec(v_head_1735_);
v_x_1734_ = v_tail_1736_;
goto _start;
}
else
{
lean_object* v___x_1739_; 
v___x_1739_ = l_Lean_NameSet_insert(v_x_1733_, v_head_1735_);
v_x_1733_ = v___x_1739_;
v_x_1734_ = v_tail_1736_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0___boxed(lean_object* v_newState_1741_, lean_object* v_x_1742_, lean_object* v_x_1743_){
_start:
{
lean_object* v_res_1744_; 
v_res_1744_ = l_List_foldl___at___00Lean_registerTagAttribute_spec__0(v_newState_1741_, v_x_1742_, v_x_1743_);
lean_dec(v_newState_1741_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1(lean_object* v_x_1745_, lean_object* v_newState_1746_, lean_object* v_newConsts_1747_, lean_object* v_s_1748_){
_start:
{
lean_object* v___x_1749_; 
v___x_1749_ = l_List_foldl___at___00Lean_registerTagAttribute_spec__0(v_newState_1746_, v_s_1748_, v_newConsts_1747_);
return v___x_1749_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1___boxed(lean_object* v_x_1750_, lean_object* v_newState_1751_, lean_object* v_newConsts_1752_, lean_object* v_s_1753_){
_start:
{
lean_object* v_res_1754_; 
v_res_1754_ = l_Lean_registerTagAttribute___lam__1(v_x_1750_, v_newState_1751_, v_newConsts_1752_, v_s_1753_);
lean_dec(v_newState_1751_);
lean_dec(v_x_1750_);
return v_res_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__2(lean_object* v_s_1767_){
_start:
{
lean_object* v___x_1768_; lean_object* v___y_1770_; 
v___x_1768_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__2___closed__5));
if (lean_obj_tag(v_s_1767_) == 0)
{
lean_object* v_size_1774_; 
v_size_1774_ = lean_ctor_get(v_s_1767_, 0);
v___y_1770_ = v_size_1774_;
goto v___jp_1769_;
}
else
{
lean_object* v___x_1775_; 
v___x_1775_ = lean_unsigned_to_nat(0u);
v___y_1770_ = v___x_1775_;
goto v___jp_1769_;
}
v___jp_1769_:
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; 
v___x_1771_ = l_Nat_reprFast(v___y_1770_);
v___x_1772_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1772_, 0, v___x_1771_);
v___x_1773_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1773_, 0, v___x_1768_);
lean_ctor_set(v___x_1773_, 1, v___x_1772_);
return v___x_1773_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__2___boxed(lean_object* v_s_1776_){
_start:
{
lean_object* v_res_1777_; 
v_res_1777_ = l_Lean_registerTagAttribute___lam__2(v_s_1776_);
lean_dec(v_s_1776_);
return v_res_1777_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(lean_object* v_hi_1778_, lean_object* v_pivot_1779_, lean_object* v_as_1780_, lean_object* v_i_1781_, lean_object* v_k_1782_){
_start:
{
uint8_t v___x_1783_; 
v___x_1783_ = lean_nat_dec_lt(v_k_1782_, v_hi_1778_);
if (v___x_1783_ == 0)
{
lean_object* v___x_1784_; lean_object* v___x_1785_; 
lean_dec(v_k_1782_);
v___x_1784_ = lean_array_fswap(v_as_1780_, v_i_1781_, v_hi_1778_);
v___x_1785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1785_, 0, v_i_1781_);
lean_ctor_set(v___x_1785_, 1, v___x_1784_);
return v___x_1785_;
}
else
{
lean_object* v___x_1786_; uint8_t v___x_1787_; 
v___x_1786_ = lean_array_fget_borrowed(v_as_1780_, v_k_1782_);
v___x_1787_ = l_Lean_Name_quickLt(v___x_1786_, v_pivot_1779_);
if (v___x_1787_ == 0)
{
lean_object* v___x_1788_; lean_object* v___x_1789_; 
v___x_1788_ = lean_unsigned_to_nat(1u);
v___x_1789_ = lean_nat_add(v_k_1782_, v___x_1788_);
lean_dec(v_k_1782_);
v_k_1782_ = v___x_1789_;
goto _start;
}
else
{
lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; 
v___x_1791_ = lean_array_fswap(v_as_1780_, v_i_1781_, v_k_1782_);
v___x_1792_ = lean_unsigned_to_nat(1u);
v___x_1793_ = lean_nat_add(v_i_1781_, v___x_1792_);
lean_dec(v_i_1781_);
v___x_1794_ = lean_nat_add(v_k_1782_, v___x_1792_);
lean_dec(v_k_1782_);
v_as_1780_ = v___x_1791_;
v_i_1781_ = v___x_1793_;
v_k_1782_ = v___x_1794_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg___boxed(lean_object* v_hi_1796_, lean_object* v_pivot_1797_, lean_object* v_as_1798_, lean_object* v_i_1799_, lean_object* v_k_1800_){
_start:
{
lean_object* v_res_1801_; 
v_res_1801_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(v_hi_1796_, v_pivot_1797_, v_as_1798_, v_i_1799_, v_k_1800_);
lean_dec(v_pivot_1797_);
lean_dec(v_hi_1796_);
return v_res_1801_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(lean_object* v_n_1802_, lean_object* v_as_1803_, lean_object* v_lo_1804_, lean_object* v_hi_1805_){
_start:
{
lean_object* v___y_1807_; uint8_t v___x_1817_; 
v___x_1817_ = lean_nat_dec_lt(v_lo_1804_, v_hi_1805_);
if (v___x_1817_ == 0)
{
lean_dec(v_lo_1804_);
return v_as_1803_;
}
else
{
lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v_mid_1820_; lean_object* v___y_1822_; lean_object* v___y_1828_; lean_object* v___x_1833_; lean_object* v___x_1834_; uint8_t v___x_1835_; 
v___x_1818_ = lean_nat_add(v_lo_1804_, v_hi_1805_);
v___x_1819_ = lean_unsigned_to_nat(1u);
v_mid_1820_ = lean_nat_shiftr(v___x_1818_, v___x_1819_);
lean_dec(v___x_1818_);
v___x_1833_ = lean_array_fget_borrowed(v_as_1803_, v_mid_1820_);
v___x_1834_ = lean_array_fget_borrowed(v_as_1803_, v_lo_1804_);
v___x_1835_ = l_Lean_Name_quickLt(v___x_1833_, v___x_1834_);
if (v___x_1835_ == 0)
{
v___y_1828_ = v_as_1803_;
goto v___jp_1827_;
}
else
{
lean_object* v___x_1836_; 
v___x_1836_ = lean_array_fswap(v_as_1803_, v_lo_1804_, v_mid_1820_);
v___y_1828_ = v___x_1836_;
goto v___jp_1827_;
}
v___jp_1821_:
{
lean_object* v___x_1823_; lean_object* v___x_1824_; uint8_t v___x_1825_; 
v___x_1823_ = lean_array_fget_borrowed(v___y_1822_, v_mid_1820_);
v___x_1824_ = lean_array_fget_borrowed(v___y_1822_, v_hi_1805_);
v___x_1825_ = l_Lean_Name_quickLt(v___x_1823_, v___x_1824_);
if (v___x_1825_ == 0)
{
lean_dec(v_mid_1820_);
v___y_1807_ = v___y_1822_;
goto v___jp_1806_;
}
else
{
lean_object* v___x_1826_; 
v___x_1826_ = lean_array_fswap(v___y_1822_, v_mid_1820_, v_hi_1805_);
lean_dec(v_mid_1820_);
v___y_1807_ = v___x_1826_;
goto v___jp_1806_;
}
}
v___jp_1827_:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; uint8_t v___x_1831_; 
v___x_1829_ = lean_array_fget_borrowed(v___y_1828_, v_hi_1805_);
v___x_1830_ = lean_array_fget_borrowed(v___y_1828_, v_lo_1804_);
v___x_1831_ = l_Lean_Name_quickLt(v___x_1829_, v___x_1830_);
if (v___x_1831_ == 0)
{
v___y_1822_ = v___y_1828_;
goto v___jp_1821_;
}
else
{
lean_object* v___x_1832_; 
v___x_1832_ = lean_array_fswap(v___y_1828_, v_lo_1804_, v_hi_1805_);
v___y_1822_ = v___x_1832_;
goto v___jp_1821_;
}
}
}
v___jp_1806_:
{
lean_object* v_pivot_1808_; lean_object* v___x_1809_; lean_object* v_fst_1810_; lean_object* v_snd_1811_; uint8_t v___x_1812_; 
v_pivot_1808_ = lean_array_fget(v___y_1807_, v_hi_1805_);
lean_inc_n(v_lo_1804_, 2);
v___x_1809_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(v_hi_1805_, v_pivot_1808_, v___y_1807_, v_lo_1804_, v_lo_1804_);
lean_dec(v_pivot_1808_);
v_fst_1810_ = lean_ctor_get(v___x_1809_, 0);
lean_inc(v_fst_1810_);
v_snd_1811_ = lean_ctor_get(v___x_1809_, 1);
lean_inc(v_snd_1811_);
lean_dec_ref(v___x_1809_);
v___x_1812_ = lean_nat_dec_le(v_hi_1805_, v_fst_1810_);
if (v___x_1812_ == 0)
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; 
v___x_1813_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_n_1802_, v_snd_1811_, v_lo_1804_, v_fst_1810_);
v___x_1814_ = lean_unsigned_to_nat(1u);
v___x_1815_ = lean_nat_add(v_fst_1810_, v___x_1814_);
lean_dec(v_fst_1810_);
v_as_1803_ = v___x_1813_;
v_lo_1804_ = v___x_1815_;
goto _start;
}
else
{
lean_dec(v_fst_1810_);
lean_dec(v_lo_1804_);
return v_snd_1811_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg___boxed(lean_object* v_n_1837_, lean_object* v_as_1838_, lean_object* v_lo_1839_, lean_object* v_hi_1840_){
_start:
{
lean_object* v_res_1841_; 
v_res_1841_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_n_1837_, v_as_1838_, v_lo_1839_, v_hi_1840_);
lean_dec(v_hi_1840_);
lean_dec(v_n_1837_);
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
lean_inc(v___x_1853_);
v___x_1856_ = l_Lean_Environment_contains(v___x_1855_, v___x_1853_, v___x_1854_);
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
if (lean_obj_tag(v_x_1867_) == 0)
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
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__3(lean_object* v_env_1874_, lean_object* v_es_1875_){
_start:
{
lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___y_1879_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___y_1890_; lean_object* v___y_1891_; uint8_t v___x_1893_; 
v___x_1876_ = lean_unsigned_to_nat(0u);
v___x_1877_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0));
v___x_1887_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v___x_1877_, v_es_1875_);
v___x_1888_ = lean_array_get_size(v___x_1887_);
v___x_1893_ = lean_nat_dec_eq(v___x_1888_, v___x_1876_);
if (v___x_1893_ == 0)
{
lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___y_1897_; uint8_t v___x_1899_; 
v___x_1894_ = lean_unsigned_to_nat(1u);
v___x_1895_ = lean_nat_sub(v___x_1888_, v___x_1894_);
v___x_1899_ = lean_nat_dec_le(v___x_1876_, v___x_1895_);
if (v___x_1899_ == 0)
{
lean_inc(v___x_1895_);
v___y_1897_ = v___x_1895_;
goto v___jp_1896_;
}
else
{
v___y_1897_ = v___x_1876_;
goto v___jp_1896_;
}
v___jp_1896_:
{
uint8_t v___x_1898_; 
v___x_1898_ = lean_nat_dec_le(v___y_1897_, v___x_1895_);
if (v___x_1898_ == 0)
{
lean_dec(v___x_1895_);
lean_inc(v___y_1897_);
v___y_1890_ = v___y_1897_;
v___y_1891_ = v___y_1897_;
goto v___jp_1889_;
}
else
{
v___y_1890_ = v___y_1897_;
v___y_1891_ = v___x_1895_;
goto v___jp_1889_;
}
}
}
else
{
v___y_1879_ = v___x_1887_;
goto v___jp_1878_;
}
v___jp_1878_:
{
lean_object* v___x_1880_; uint8_t v___x_1881_; 
v___x_1880_ = lean_array_get_size(v___y_1879_);
v___x_1881_ = lean_nat_dec_lt(v___x_1876_, v___x_1880_);
if (v___x_1881_ == 0)
{
lean_object* v___x_1882_; 
lean_dec_ref(v_env_1874_);
v___x_1882_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1882_, 0, v___x_1877_);
lean_ctor_set(v___x_1882_, 1, v___x_1877_);
lean_ctor_set(v___x_1882_, 2, v___y_1879_);
return v___x_1882_;
}
else
{
size_t v___x_1883_; size_t v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v___x_1883_ = ((size_t)0ULL);
v___x_1884_ = lean_usize_of_nat(v___x_1880_);
v___x_1885_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(v_env_1874_, v___y_1879_, v___x_1883_, v___x_1884_, v___x_1877_);
lean_inc_ref(v___x_1885_);
v___x_1886_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1886_, 0, v___x_1885_);
lean_ctor_set(v___x_1886_, 1, v___x_1885_);
lean_ctor_set(v___x_1886_, 2, v___y_1879_);
return v___x_1886_;
}
}
v___jp_1889_:
{
lean_object* v___x_1892_; 
v___x_1892_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v___x_1888_, v___x_1887_, v___y_1890_, v___y_1891_);
lean_dec(v___y_1891_);
v___y_1879_ = v___x_1892_;
goto v___jp_1878_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4(lean_object* v_name_1900_, lean_object* v_decl_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1905_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1);
v___x_1906_ = l_Lean_MessageData_ofName(v_name_1900_);
v___x_1907_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1907_, 0, v___x_1905_);
lean_ctor_set(v___x_1907_, 1, v___x_1906_);
v___x_1908_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3);
v___x_1909_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1909_, 0, v___x_1907_);
lean_ctor_set(v___x_1909_, 1, v___x_1908_);
v___x_1910_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1909_, v___y_1902_, v___y_1903_);
return v___x_1910_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4___boxed(lean_object* v_name_1911_, lean_object* v_decl_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_){
_start:
{
lean_object* v_res_1916_; 
v_res_1916_ = l_Lean_registerTagAttribute___lam__4(v_name_1911_, v_decl_1912_, v___y_1913_, v___y_1914_);
lean_dec(v___y_1914_);
lean_dec_ref(v___y_1913_);
lean_dec(v_decl_1912_);
return v_res_1916_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5(lean_object* v___x_1917_, lean_object* v_x_1918_, lean_object* v_x_1919_){
_start:
{
lean_object* v___x_1921_; 
v___x_1921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1921_, 0, v___x_1917_);
return v___x_1921_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5___boxed(lean_object* v___x_1922_, lean_object* v_x_1923_, lean_object* v_x_1924_, lean_object* v___y_1925_){
_start:
{
lean_object* v_res_1926_; 
v_res_1926_ = l_Lean_registerTagAttribute___lam__5(v___x_1922_, v_x_1923_, v_x_1924_);
lean_dec_ref(v_x_1924_);
lean_dec_ref(v_x_1923_);
return v_res_1926_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6(lean_object* v___x_1927_){
_start:
{
lean_object* v___x_1929_; 
v___x_1929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1929_, 0, v___x_1927_);
return v___x_1929_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6___boxed(lean_object* v___x_1930_, lean_object* v___y_1931_){
_start:
{
lean_object* v_res_1932_; 
v_res_1932_ = l_Lean_registerTagAttribute___lam__6(v___x_1930_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__7(lean_object* v_a_1933_, lean_object* v_decl_1934_, lean_object* v_s_1935_){
_start:
{
lean_object* v_addEntryFn_1936_; lean_object* v_importedEntries_1937_; lean_object* v_state_1938_; lean_object* v___x_1940_; uint8_t v_isShared_1941_; uint8_t v_isSharedCheck_1946_; 
v_addEntryFn_1936_ = lean_ctor_get(v_a_1933_, 3);
lean_inc(v_addEntryFn_1936_);
lean_dec_ref(v_a_1933_);
v_importedEntries_1937_ = lean_ctor_get(v_s_1935_, 0);
v_state_1938_ = lean_ctor_get(v_s_1935_, 1);
v_isSharedCheck_1946_ = !lean_is_exclusive(v_s_1935_);
if (v_isSharedCheck_1946_ == 0)
{
v___x_1940_ = v_s_1935_;
v_isShared_1941_ = v_isSharedCheck_1946_;
goto v_resetjp_1939_;
}
else
{
lean_inc(v_state_1938_);
lean_inc(v_importedEntries_1937_);
lean_dec(v_s_1935_);
v___x_1940_ = lean_box(0);
v_isShared_1941_ = v_isSharedCheck_1946_;
goto v_resetjp_1939_;
}
v_resetjp_1939_:
{
lean_object* v_state_1942_; lean_object* v___x_1944_; 
v_state_1942_ = lean_apply_2(v_addEntryFn_1936_, v_state_1938_, v_decl_1934_);
if (v_isShared_1941_ == 0)
{
lean_ctor_set(v___x_1940_, 1, v_state_1942_);
v___x_1944_ = v___x_1940_;
goto v_reusejp_1943_;
}
else
{
lean_object* v_reuseFailAlloc_1945_; 
v_reuseFailAlloc_1945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1945_, 0, v_importedEntries_1937_);
lean_ctor_set(v_reuseFailAlloc_1945_, 1, v_state_1942_);
v___x_1944_ = v_reuseFailAlloc_1945_;
goto v_reusejp_1943_;
}
v_reusejp_1943_:
{
return v___x_1944_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(lean_object* v_attrName_1947_, lean_object* v_declName_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_){
_start:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; uint8_t v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; 
v___x_1952_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1953_ = l_Lean_MessageData_ofName(v_attrName_1947_);
v___x_1954_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1954_, 0, v___x_1952_);
lean_ctor_set(v___x_1954_, 1, v___x_1953_);
v___x_1955_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1956_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1956_, 0, v___x_1954_);
lean_ctor_set(v___x_1956_, 1, v___x_1955_);
v___x_1957_ = 0;
v___x_1958_ = l_Lean_MessageData_ofConstName(v_declName_1948_, v___x_1957_);
v___x_1959_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1959_, 0, v___x_1956_);
lean_ctor_set(v___x_1959_, 1, v___x_1958_);
v___x_1960_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5);
v___x_1961_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1959_);
lean_ctor_set(v___x_1961_, 1, v___x_1960_);
v___x_1962_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1961_, v___y_1949_, v___y_1950_);
return v___x_1962_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg___boxed(lean_object* v_attrName_1963_, lean_object* v_declName_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_){
_start:
{
lean_object* v_res_1968_; 
v_res_1968_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_attrName_1963_, v_declName_1964_, v___y_1965_, v___y_1966_);
lean_dec(v___y_1966_);
lean_dec_ref(v___y_1965_);
return v_res_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(lean_object* v_attrName_1969_, lean_object* v_declName_1970_, lean_object* v_asyncPrefix_x3f_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_){
_start:
{
lean_object* v___y_1976_; 
if (lean_obj_tag(v_asyncPrefix_x3f_1971_) == 0)
{
lean_object* v___x_1989_; 
v___x_1989_ = l_Lean_MessageData_nil;
v___y_1976_ = v___x_1989_;
goto v___jp_1975_;
}
else
{
lean_object* v_val_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; 
v_val_1990_ = lean_ctor_get(v_asyncPrefix_x3f_1971_, 0);
lean_inc(v_val_1990_);
lean_dec_ref_known(v_asyncPrefix_x3f_1971_, 1);
v___x_1991_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3);
v___x_1992_ = l_Lean_MessageData_ofName(v_val_1990_);
v___x_1993_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1993_, 0, v___x_1991_);
lean_ctor_set(v___x_1993_, 1, v___x_1992_);
v___x_1994_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_1995_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1995_, 0, v___x_1993_);
lean_ctor_set(v___x_1995_, 1, v___x_1994_);
v___y_1976_ = v___x_1995_;
goto v___jp_1975_;
}
v___jp_1975_:
{
lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; uint8_t v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; 
v___x_1977_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1978_ = l_Lean_MessageData_ofName(v_attrName_1969_);
v___x_1979_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1979_, 0, v___x_1977_);
lean_ctor_set(v___x_1979_, 1, v___x_1978_);
v___x_1980_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1981_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1979_);
lean_ctor_set(v___x_1981_, 1, v___x_1980_);
v___x_1982_ = 0;
v___x_1983_ = l_Lean_MessageData_ofConstName(v_declName_1970_, v___x_1982_);
v___x_1984_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1981_);
lean_ctor_set(v___x_1984_, 1, v___x_1983_);
v___x_1985_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1);
v___x_1986_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1986_, 0, v___x_1984_);
lean_ctor_set(v___x_1986_, 1, v___x_1985_);
v___x_1987_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1987_, 0, v___x_1986_);
lean_ctor_set(v___x_1987_, 1, v___y_1976_);
v___x_1988_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1987_, v___y_1972_, v___y_1973_);
return v___x_1988_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg___boxed(lean_object* v_attrName_1996_, lean_object* v_declName_1997_, lean_object* v_asyncPrefix_x3f_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_){
_start:
{
lean_object* v_res_2002_; 
v_res_2002_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_attrName_1996_, v_declName_1997_, v_asyncPrefix_x3f_1998_, v___y_1999_, v___y_2000_);
lean_dec(v___y_2000_);
lean_dec_ref(v___y_1999_);
return v_res_2002_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(lean_object* v_name_2003_, uint8_t v_kind_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_){
_start:
{
lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___y_2014_; 
v___x_2008_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1);
v___x_2009_ = l_Lean_MessageData_ofName(v_name_2003_);
v___x_2010_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2010_, 0, v___x_2008_);
lean_ctor_set(v___x_2010_, 1, v___x_2009_);
v___x_2011_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3);
v___x_2012_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2012_, 0, v___x_2010_);
lean_ctor_set(v___x_2012_, 1, v___x_2011_);
switch(v_kind_2004_)
{
case 0:
{
lean_object* v___x_2021_; 
v___x_2021_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__0));
v___y_2014_ = v___x_2021_;
goto v___jp_2013_;
}
case 1:
{
lean_object* v___x_2022_; 
v___x_2022_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__1));
v___y_2014_ = v___x_2022_;
goto v___jp_2013_;
}
default: 
{
lean_object* v___x_2023_; 
v___x_2023_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
v___y_2014_ = v___x_2023_;
goto v___jp_2013_;
}
}
v___jp_2013_:
{
lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
lean_inc_ref(v___y_2014_);
v___x_2015_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2015_, 0, v___y_2014_);
v___x_2016_ = l_Lean_MessageData_ofFormat(v___x_2015_);
v___x_2017_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2012_);
lean_ctor_set(v___x_2017_, 1, v___x_2016_);
v___x_2018_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_2019_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2019_, 0, v___x_2017_);
lean_ctor_set(v___x_2019_, 1, v___x_2018_);
v___x_2020_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_2019_, v___y_2005_, v___y_2006_);
return v___x_2020_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg___boxed(lean_object* v_name_2024_, lean_object* v_kind_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_){
_start:
{
uint8_t v_kind_boxed_2029_; lean_object* v_res_2030_; 
v_kind_boxed_2029_ = lean_unbox(v_kind_2025_);
v_res_2030_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2024_, v_kind_boxed_2029_, v___y_2026_, v___y_2027_);
lean_dec(v___y_2027_);
lean_dec_ref(v___y_2026_);
return v_res_2030_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8(lean_object* v_a_2031_, lean_object* v_validate_2032_, lean_object* v_name_2033_, lean_object* v_decl_2034_, lean_object* v_stx_2035_, uint8_t v_kind_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_){
_start:
{
lean_object* v___y_2041_; lean_object* v___y_2042_; lean_object* v_nextMacroScope_2043_; lean_object* v_ngen_2044_; lean_object* v_auxDeclNGen_2045_; lean_object* v_traceState_2046_; lean_object* v_recordedDeps_2047_; lean_object* v_messages_2048_; lean_object* v_infoState_2049_; lean_object* v_snapshotTasks_2050_; lean_object* v___y_2051_; lean_object* v___f_2056_; lean_object* v___y_2058_; lean_object* v___y_2059_; lean_object* v___y_2080_; lean_object* v___y_2081_; lean_object* v___y_2082_; lean_object* v___x_2093_; 
lean_inc(v_decl_2034_);
lean_inc_ref(v_a_2031_);
v___f_2056_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__7), 3, 2);
lean_closure_set(v___f_2056_, 0, v_a_2031_);
lean_closure_set(v___f_2056_, 1, v_decl_2034_);
v___x_2093_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_2035_, v___y_2037_, v___y_2038_);
if (lean_obj_tag(v___x_2093_) == 0)
{
uint8_t v___x_2094_; uint8_t v___x_2095_; 
lean_dec_ref_known(v___x_2093_, 1);
v___x_2094_ = 0;
v___x_2095_ = l_Lean_instBEqAttributeKind_beq(v_kind_2036_, v___x_2094_);
if (v___x_2095_ == 0)
{
lean_object* v___x_2096_; 
lean_dec_ref(v___f_2056_);
lean_dec(v_decl_2034_);
lean_dec_ref(v_validate_2032_);
lean_dec_ref(v_a_2031_);
v___x_2096_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2033_, v_kind_2036_, v___y_2037_, v___y_2038_);
return v___x_2096_;
}
else
{
goto v___jp_2088_;
}
}
else
{
lean_dec_ref(v___f_2056_);
lean_dec(v_decl_2034_);
lean_dec(v_name_2033_);
lean_dec_ref(v_validate_2032_);
lean_dec_ref(v_a_2031_);
return v___x_2093_;
}
v___jp_2040_:
{
lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; 
v___x_2052_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_2053_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2053_, 0, v___y_2051_);
lean_ctor_set(v___x_2053_, 1, v_nextMacroScope_2043_);
lean_ctor_set(v___x_2053_, 2, v_ngen_2044_);
lean_ctor_set(v___x_2053_, 3, v_auxDeclNGen_2045_);
lean_ctor_set(v___x_2053_, 4, v_traceState_2046_);
lean_ctor_set(v___x_2053_, 5, v___x_2052_);
lean_ctor_set(v___x_2053_, 6, v_recordedDeps_2047_);
lean_ctor_set(v___x_2053_, 7, v_messages_2048_);
lean_ctor_set(v___x_2053_, 8, v_infoState_2049_);
lean_ctor_set(v___x_2053_, 9, v_snapshotTasks_2050_);
v___x_2054_ = lean_st_ref_put(v___y_2041_, v___x_2053_);
v___x_2055_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2055_, 0, v___y_2042_);
return v___x_2055_;
}
v___jp_2057_:
{
lean_object* v___x_2060_; 
lean_inc(v___y_2059_);
lean_inc_ref(v___y_2058_);
lean_inc(v_decl_2034_);
v___x_2060_ = lean_apply_4(v_validate_2032_, v_decl_2034_, v___y_2058_, v___y_2059_, lean_box(0));
if (lean_obj_tag(v___x_2060_) == 0)
{
lean_object* v___x_2061_; lean_object* v_toEnvExtension_2062_; lean_object* v_env_2063_; lean_object* v_nextMacroScope_2064_; lean_object* v_ngen_2065_; lean_object* v_auxDeclNGen_2066_; lean_object* v_traceState_2067_; lean_object* v_recordedDeps_2068_; lean_object* v_messages_2069_; lean_object* v_infoState_2070_; lean_object* v_snapshotTasks_2071_; lean_object* v_asyncMode_2072_; uint8_t v_logWrites_2073_; lean_object* v___x_2074_; uint8_t v___x_2075_; 
lean_dec_ref_known(v___x_2060_, 1);
v___x_2061_ = lean_st_ref_take(v___y_2059_);
v_toEnvExtension_2062_ = lean_ctor_get(v_a_2031_, 0);
lean_inc_ref(v_toEnvExtension_2062_);
lean_dec_ref(v_a_2031_);
v_env_2063_ = lean_ctor_get(v___x_2061_, 0);
lean_inc_ref(v_env_2063_);
v_nextMacroScope_2064_ = lean_ctor_get(v___x_2061_, 1);
lean_inc(v_nextMacroScope_2064_);
v_ngen_2065_ = lean_ctor_get(v___x_2061_, 2);
lean_inc_ref(v_ngen_2065_);
v_auxDeclNGen_2066_ = lean_ctor_get(v___x_2061_, 3);
lean_inc_ref(v_auxDeclNGen_2066_);
v_traceState_2067_ = lean_ctor_get(v___x_2061_, 4);
lean_inc_ref(v_traceState_2067_);
v_recordedDeps_2068_ = lean_ctor_get(v___x_2061_, 6);
lean_inc_ref(v_recordedDeps_2068_);
v_messages_2069_ = lean_ctor_get(v___x_2061_, 7);
lean_inc_ref(v_messages_2069_);
v_infoState_2070_ = lean_ctor_get(v___x_2061_, 8);
lean_inc_ref(v_infoState_2070_);
v_snapshotTasks_2071_ = lean_ctor_get(v___x_2061_, 9);
lean_inc_ref(v_snapshotTasks_2071_);
lean_dec(v___x_2061_);
v_asyncMode_2072_ = lean_ctor_get(v_toEnvExtension_2062_, 2);
lean_inc(v_asyncMode_2072_);
v_logWrites_2073_ = lean_ctor_get_uint8(v_toEnvExtension_2062_, sizeof(void*)*6);
v___x_2074_ = lean_box(0);
v___x_2075_ = 1;
if (v_logWrites_2073_ == 0)
{
lean_object* v___x_2076_; 
v___x_2076_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2062_, v_env_2063_, v___f_2056_, v_asyncMode_2072_, v_decl_2034_, v___x_2075_);
lean_dec(v_asyncMode_2072_);
v___y_2041_ = v___y_2059_;
v___y_2042_ = v___x_2074_;
v_nextMacroScope_2043_ = v_nextMacroScope_2064_;
v_ngen_2044_ = v_ngen_2065_;
v_auxDeclNGen_2045_ = v_auxDeclNGen_2066_;
v_traceState_2046_ = v_traceState_2067_;
v_recordedDeps_2047_ = v_recordedDeps_2068_;
v_messages_2048_ = v_messages_2069_;
v_infoState_2049_ = v_infoState_2070_;
v_snapshotTasks_2050_ = v_snapshotTasks_2071_;
v___y_2051_ = v___x_2076_;
goto v___jp_2040_;
}
else
{
lean_object* v___x_2077_; lean_object* v___x_2078_; 
lean_inc(v_decl_2034_);
v___x_2077_ = l_Lean_Environment_logDeclChange(v_env_2063_, v_decl_2034_);
v___x_2078_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2062_, v___x_2077_, v___f_2056_, v_asyncMode_2072_, v_decl_2034_, v___x_2075_);
lean_dec(v_asyncMode_2072_);
v___y_2041_ = v___y_2059_;
v___y_2042_ = v___x_2074_;
v_nextMacroScope_2043_ = v_nextMacroScope_2064_;
v_ngen_2044_ = v_ngen_2065_;
v_auxDeclNGen_2045_ = v_auxDeclNGen_2066_;
v_traceState_2046_ = v_traceState_2067_;
v_recordedDeps_2047_ = v_recordedDeps_2068_;
v_messages_2048_ = v_messages_2069_;
v_infoState_2049_ = v_infoState_2070_;
v_snapshotTasks_2050_ = v_snapshotTasks_2071_;
v___y_2051_ = v___x_2078_;
goto v___jp_2040_;
}
}
else
{
lean_dec_ref(v___f_2056_);
lean_dec(v_decl_2034_);
lean_dec_ref(v_a_2031_);
return v___x_2060_;
}
}
v___jp_2079_:
{
lean_object* v_toEnvExtension_2083_; lean_object* v_asyncMode_2084_; uint8_t v___x_2085_; 
v_toEnvExtension_2083_ = lean_ctor_get(v_a_2031_, 0);
v_asyncMode_2084_ = lean_ctor_get(v_toEnvExtension_2083_, 2);
lean_inc(v_decl_2034_);
lean_inc_ref(v___y_2080_);
v___x_2085_ = l_Lean_EnvExtension_asyncMayModify___redArg(v___y_2080_, v_decl_2034_, v_asyncMode_2084_);
if (v___x_2085_ == 0)
{
lean_object* v___x_2086_; lean_object* v___x_2087_; 
lean_dec_ref(v___f_2056_);
lean_dec_ref(v_validate_2032_);
lean_dec_ref(v_a_2031_);
v___x_2086_ = l_Lean_Environment_asyncPrefix_x3f(v___y_2080_);
v___x_2087_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_name_2033_, v_decl_2034_, v___x_2086_, v___y_2081_, v___y_2082_);
return v___x_2087_;
}
else
{
lean_dec_ref(v___y_2080_);
lean_dec(v_name_2033_);
v___y_2058_ = v___y_2081_;
v___y_2059_ = v___y_2082_;
goto v___jp_2057_;
}
}
v___jp_2088_:
{
lean_object* v___x_2089_; lean_object* v_env_2090_; lean_object* v___x_2091_; 
v___x_2089_ = lean_st_ref_get(v___y_2038_);
v_env_2090_ = lean_ctor_get(v___x_2089_, 0);
lean_inc_ref(v_env_2090_);
lean_dec(v___x_2089_);
v___x_2091_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2090_, v_decl_2034_);
if (lean_obj_tag(v___x_2091_) == 0)
{
v___y_2080_ = v_env_2090_;
v___y_2081_ = v___y_2037_;
v___y_2082_ = v___y_2038_;
goto v___jp_2079_;
}
else
{
lean_object* v___x_2092_; 
lean_dec_ref_known(v___x_2091_, 1);
lean_dec_ref(v_env_2090_);
lean_dec_ref(v___f_2056_);
lean_dec_ref(v_validate_2032_);
lean_dec_ref(v_a_2031_);
v___x_2092_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_name_2033_, v_decl_2034_, v___y_2037_, v___y_2038_);
return v___x_2092_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8___boxed(lean_object* v_a_2097_, lean_object* v_validate_2098_, lean_object* v_name_2099_, lean_object* v_decl_2100_, lean_object* v_stx_2101_, lean_object* v_kind_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_){
_start:
{
uint8_t v_kind_boxed_2106_; lean_object* v_res_2107_; 
v_kind_boxed_2106_ = lean_unbox(v_kind_2102_);
v_res_2107_ = l_Lean_registerTagAttribute___lam__8(v_a_2097_, v_validate_2098_, v_name_2099_, v_decl_2100_, v_stx_2101_, v_kind_boxed_2106_, v___y_2103_, v___y_2104_);
lean_dec(v___y_2104_);
lean_dec_ref(v___y_2103_);
return v_res_2107_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___closed__5(void){
_start:
{
lean_object* v___x_2113_; lean_object* v___f_2114_; 
v___x_2113_ = l_Lean_NameSet_empty;
v___f_2114_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__5___boxed), 4, 1);
lean_closure_set(v___f_2114_, 0, v___x_2113_);
return v___f_2114_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___closed__6(void){
_start:
{
lean_object* v___x_2115_; lean_object* v___f_2116_; 
v___x_2115_ = l_Lean_NameSet_empty;
v___f_2116_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__6___boxed), 2, 1);
lean_closure_set(v___f_2116_, 0, v___x_2115_);
return v___f_2116_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute(lean_object* v_name_2119_, lean_object* v_descr_2120_, lean_object* v_validate_2121_, lean_object* v_ref_2122_, uint8_t v_applicationTime_2123_, lean_object* v_asyncMode_2124_, uint8_t v_logWrites_2125_){
_start:
{
lean_object* v___f_2127_; lean_object* v___f_2128_; lean_object* v___f_2129_; lean_object* v___f_2130_; lean_object* v___f_2131_; lean_object* v___f_2132_; lean_object* v___f_2133_; lean_object* v___x_2134_; uint8_t v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; 
v___f_2127_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__0));
v___f_2128_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__2));
v___f_2129_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__3));
v___f_2130_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__4));
lean_inc(v_name_2119_);
v___f_2131_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__4___boxed), 5, 1);
lean_closure_set(v___f_2131_, 0, v_name_2119_);
v___f_2132_ = lean_obj_once(&l_Lean_registerTagAttribute___closed__5, &l_Lean_registerTagAttribute___closed__5_once, _init_l_Lean_registerTagAttribute___closed__5);
v___f_2133_ = lean_obj_once(&l_Lean_registerTagAttribute___closed__6, &l_Lean_registerTagAttribute___closed__6_once, _init_l_Lean_registerTagAttribute___closed__6);
v___x_2134_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__7));
v___x_2135_ = 0;
lean_inc(v_ref_2122_);
v___x_2136_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_2136_, 0, v_ref_2122_);
lean_ctor_set(v___x_2136_, 1, v___f_2133_);
lean_ctor_set(v___x_2136_, 2, v___f_2132_);
lean_ctor_set(v___x_2136_, 3, v___f_2130_);
lean_ctor_set(v___x_2136_, 4, v___f_2129_);
lean_ctor_set(v___x_2136_, 5, v___f_2128_);
lean_ctor_set(v___x_2136_, 6, v_asyncMode_2124_);
lean_ctor_set(v___x_2136_, 7, v___x_2134_);
lean_ctor_set_uint8(v___x_2136_, sizeof(void*)*8, v___x_2135_);
lean_ctor_set_uint8(v___x_2136_, sizeof(void*)*8 + 1, v_logWrites_2125_);
v___x_2137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2137_, 0, v___x_2136_);
lean_ctor_set(v___x_2137_, 1, v___f_2127_);
v___x_2138_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2137_);
if (lean_obj_tag(v___x_2138_) == 0)
{
lean_object* v_a_2139_; lean_object* v___f_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; 
v_a_2139_ = lean_ctor_get(v___x_2138_, 0);
lean_inc_n(v_a_2139_, 2);
lean_dec_ref_known(v___x_2138_, 1);
lean_inc(v_name_2119_);
v___f_2140_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__8___boxed), 9, 3);
lean_closure_set(v___f_2140_, 0, v_a_2139_);
lean_closure_set(v___f_2140_, 1, v_validate_2121_);
lean_closure_set(v___f_2140_, 2, v_name_2119_);
v___x_2141_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2141_, 0, v_ref_2122_);
lean_ctor_set(v___x_2141_, 1, v_name_2119_);
lean_ctor_set(v___x_2141_, 2, v_descr_2120_);
lean_ctor_set_uint8(v___x_2141_, sizeof(void*)*3, v_applicationTime_2123_);
v___x_2142_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2142_, 0, v___x_2141_);
lean_ctor_set(v___x_2142_, 1, v___f_2140_);
lean_ctor_set(v___x_2142_, 2, v___f_2131_);
lean_inc_ref(v___x_2142_);
v___x_2143_ = l_Lean_registerBuiltinAttribute(v___x_2142_);
if (lean_obj_tag(v___x_2143_) == 0)
{
lean_object* v___x_2145_; uint8_t v_isShared_2146_; uint8_t v_isSharedCheck_2151_; 
v_isSharedCheck_2151_ = !lean_is_exclusive(v___x_2143_);
if (v_isSharedCheck_2151_ == 0)
{
lean_object* v_unused_2152_; 
v_unused_2152_ = lean_ctor_get(v___x_2143_, 0);
lean_dec(v_unused_2152_);
v___x_2145_ = v___x_2143_;
v_isShared_2146_ = v_isSharedCheck_2151_;
goto v_resetjp_2144_;
}
else
{
lean_dec(v___x_2143_);
v___x_2145_ = lean_box(0);
v_isShared_2146_ = v_isSharedCheck_2151_;
goto v_resetjp_2144_;
}
v_resetjp_2144_:
{
lean_object* v___x_2147_; lean_object* v___x_2149_; 
v___x_2147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2147_, 0, v___x_2142_);
lean_ctor_set(v___x_2147_, 1, v_a_2139_);
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 0, v___x_2147_);
v___x_2149_ = v___x_2145_;
goto v_reusejp_2148_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v___x_2147_);
v___x_2149_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2148_;
}
v_reusejp_2148_:
{
return v___x_2149_;
}
}
}
else
{
lean_object* v_a_2153_; lean_object* v___x_2155_; uint8_t v_isShared_2156_; uint8_t v_isSharedCheck_2160_; 
lean_dec_ref_known(v___x_2142_, 3);
lean_dec(v_a_2139_);
v_a_2153_ = lean_ctor_get(v___x_2143_, 0);
v_isSharedCheck_2160_ = !lean_is_exclusive(v___x_2143_);
if (v_isSharedCheck_2160_ == 0)
{
v___x_2155_ = v___x_2143_;
v_isShared_2156_ = v_isSharedCheck_2160_;
goto v_resetjp_2154_;
}
else
{
lean_inc(v_a_2153_);
lean_dec(v___x_2143_);
v___x_2155_ = lean_box(0);
v_isShared_2156_ = v_isSharedCheck_2160_;
goto v_resetjp_2154_;
}
v_resetjp_2154_:
{
lean_object* v___x_2158_; 
if (v_isShared_2156_ == 0)
{
v___x_2158_ = v___x_2155_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v_a_2153_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
}
else
{
lean_object* v_a_2161_; lean_object* v___x_2163_; uint8_t v_isShared_2164_; uint8_t v_isSharedCheck_2168_; 
lean_dec_ref(v___f_2131_);
lean_dec(v_ref_2122_);
lean_dec_ref(v_validate_2121_);
lean_dec_ref(v_descr_2120_);
lean_dec(v_name_2119_);
v_a_2161_ = lean_ctor_get(v___x_2138_, 0);
v_isSharedCheck_2168_ = !lean_is_exclusive(v___x_2138_);
if (v_isSharedCheck_2168_ == 0)
{
v___x_2163_ = v___x_2138_;
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
else
{
lean_inc(v_a_2161_);
lean_dec(v___x_2138_);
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
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___boxed(lean_object* v_name_2169_, lean_object* v_descr_2170_, lean_object* v_validate_2171_, lean_object* v_ref_2172_, lean_object* v_applicationTime_2173_, lean_object* v_asyncMode_2174_, lean_object* v_logWrites_2175_, lean_object* v_a_2176_){
_start:
{
uint8_t v_applicationTime_boxed_2177_; uint8_t v_logWrites_boxed_2178_; lean_object* v_res_2179_; 
v_applicationTime_boxed_2177_ = lean_unbox(v_applicationTime_2173_);
v_logWrites_boxed_2178_ = lean_unbox(v_logWrites_2175_);
v_res_2179_ = l_Lean_registerTagAttribute(v_name_2169_, v_descr_2170_, v_validate_2171_, v_ref_2172_, v_applicationTime_boxed_2177_, v_asyncMode_2174_, v_logWrites_boxed_2178_);
return v_res_2179_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1(lean_object* v_init_2180_, lean_object* v_t_2181_){
_start:
{
lean_object* v___x_2182_; 
v___x_2182_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v_init_2180_, v_t_2181_);
return v___x_2182_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3(lean_object* v_n_2183_, lean_object* v_as_2184_, lean_object* v_lo_2185_, lean_object* v_hi_2186_, lean_object* v_w_2187_, lean_object* v_hlo_2188_, lean_object* v_hhi_2189_){
_start:
{
lean_object* v___x_2190_; 
v___x_2190_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_n_2183_, v_as_2184_, v_lo_2185_, v_hi_2186_);
return v___x_2190_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___boxed(lean_object* v_n_2191_, lean_object* v_as_2192_, lean_object* v_lo_2193_, lean_object* v_hi_2194_, lean_object* v_w_2195_, lean_object* v_hlo_2196_, lean_object* v_hhi_2197_){
_start:
{
lean_object* v_res_2198_; 
v_res_2198_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3(v_n_2191_, v_as_2192_, v_lo_2193_, v_hi_2194_, v_w_2195_, v_hlo_2196_, v_hhi_2197_);
lean_dec(v_hi_2194_);
lean_dec(v_n_2191_);
return v_res_2198_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(lean_object* v_00_u03b1_2199_, lean_object* v_attrName_2200_, lean_object* v_declName_2201_, lean_object* v_asyncPrefix_x3f_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_){
_start:
{
lean_object* v___x_2206_; 
v___x_2206_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_attrName_2200_, v_declName_2201_, v_asyncPrefix_x3f_2202_, v___y_2203_, v___y_2204_);
return v___x_2206_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___boxed(lean_object* v_00_u03b1_2207_, lean_object* v_attrName_2208_, lean_object* v_declName_2209_, lean_object* v_asyncPrefix_x3f_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_){
_start:
{
lean_object* v_res_2214_; 
v_res_2214_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(v_00_u03b1_2207_, v_attrName_2208_, v_declName_2209_, v_asyncPrefix_x3f_2210_, v___y_2211_, v___y_2212_);
lean_dec(v___y_2212_);
lean_dec_ref(v___y_2211_);
return v_res_2214_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(lean_object* v_00_u03b1_2215_, lean_object* v_attrName_2216_, lean_object* v_declName_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_){
_start:
{
lean_object* v___x_2221_; 
v___x_2221_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_attrName_2216_, v_declName_2217_, v___y_2218_, v___y_2219_);
return v___x_2221_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___boxed(lean_object* v_00_u03b1_2222_, lean_object* v_attrName_2223_, lean_object* v_declName_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_){
_start:
{
lean_object* v_res_2228_; 
v_res_2228_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(v_00_u03b1_2222_, v_attrName_2223_, v_declName_2224_, v___y_2225_, v___y_2226_);
lean_dec(v___y_2226_);
lean_dec_ref(v___y_2225_);
return v_res_2228_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(lean_object* v_00_u03b1_2229_, lean_object* v_name_2230_, uint8_t v_kind_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_){
_start:
{
lean_object* v___x_2235_; 
v___x_2235_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2230_, v_kind_2231_, v___y_2232_, v___y_2233_);
return v___x_2235_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___boxed(lean_object* v_00_u03b1_2236_, lean_object* v_name_2237_, lean_object* v_kind_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
uint8_t v_kind_boxed_2242_; lean_object* v_res_2243_; 
v_kind_boxed_2242_ = lean_unbox(v_kind_2238_);
v_res_2243_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(v_00_u03b1_2236_, v_name_2237_, v_kind_boxed_2242_, v___y_2239_, v___y_2240_);
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
return v_res_2243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4(lean_object* v_n_2244_, lean_object* v_lo_2245_, lean_object* v_hi_2246_, lean_object* v_hhi_2247_, lean_object* v_pivot_2248_, lean_object* v_as_2249_, lean_object* v_i_2250_, lean_object* v_k_2251_, lean_object* v_ilo_2252_, lean_object* v_ik_2253_, lean_object* v_w_2254_){
_start:
{
lean_object* v___x_2255_; 
v___x_2255_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(v_hi_2246_, v_pivot_2248_, v_as_2249_, v_i_2250_, v_k_2251_);
return v___x_2255_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___boxed(lean_object* v_n_2256_, lean_object* v_lo_2257_, lean_object* v_hi_2258_, lean_object* v_hhi_2259_, lean_object* v_pivot_2260_, lean_object* v_as_2261_, lean_object* v_i_2262_, lean_object* v_k_2263_, lean_object* v_ilo_2264_, lean_object* v_ik_2265_, lean_object* v_w_2266_){
_start:
{
lean_object* v_res_2267_; 
v_res_2267_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4(v_n_2256_, v_lo_2257_, v_hi_2258_, v_hhi_2259_, v_pivot_2260_, v_as_2261_, v_i_2262_, v_k_2263_, v_ilo_2264_, v_ik_2265_, v_w_2266_);
lean_dec(v_pivot_2260_);
lean_dec(v_hi_2258_);
lean_dec(v_lo_2257_);
lean_dec(v_n_2256_);
return v_res_2267_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__0(lean_object* v_addEntryFn_2268_, lean_object* v_decl_2269_, lean_object* v_s_2270_){
_start:
{
lean_object* v_importedEntries_2271_; lean_object* v_state_2272_; lean_object* v___x_2274_; uint8_t v_isShared_2275_; uint8_t v_isSharedCheck_2280_; 
v_importedEntries_2271_ = lean_ctor_get(v_s_2270_, 0);
v_state_2272_ = lean_ctor_get(v_s_2270_, 1);
v_isSharedCheck_2280_ = !lean_is_exclusive(v_s_2270_);
if (v_isSharedCheck_2280_ == 0)
{
v___x_2274_ = v_s_2270_;
v_isShared_2275_ = v_isSharedCheck_2280_;
goto v_resetjp_2273_;
}
else
{
lean_inc(v_state_2272_);
lean_inc(v_importedEntries_2271_);
lean_dec(v_s_2270_);
v___x_2274_ = lean_box(0);
v_isShared_2275_ = v_isSharedCheck_2280_;
goto v_resetjp_2273_;
}
v_resetjp_2273_:
{
lean_object* v_state_2276_; lean_object* v___x_2278_; 
v_state_2276_ = lean_apply_2(v_addEntryFn_2268_, v_state_2272_, v_decl_2269_);
if (v_isShared_2275_ == 0)
{
lean_ctor_set(v___x_2274_, 1, v_state_2276_);
v___x_2278_ = v___x_2274_;
goto v_reusejp_2277_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v_importedEntries_2271_);
lean_ctor_set(v_reuseFailAlloc_2279_, 1, v_state_2276_);
v___x_2278_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2277_;
}
v_reusejp_2277_:
{
return v___x_2278_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__1(lean_object* v_attr_2281_, lean_object* v_decl_2282_, lean_object* v_env_2283_){
_start:
{
lean_object* v_ext_2284_; lean_object* v_toEnvExtension_2285_; lean_object* v_addEntryFn_2286_; lean_object* v_asyncMode_2287_; uint8_t v_logWrites_2288_; lean_object* v___f_2289_; uint8_t v___x_2290_; 
v_ext_2284_ = lean_ctor_get(v_attr_2281_, 1);
lean_inc_ref(v_ext_2284_);
lean_dec_ref(v_attr_2281_);
v_toEnvExtension_2285_ = lean_ctor_get(v_ext_2284_, 0);
lean_inc_ref(v_toEnvExtension_2285_);
v_addEntryFn_2286_ = lean_ctor_get(v_ext_2284_, 3);
lean_inc(v_addEntryFn_2286_);
lean_dec_ref(v_ext_2284_);
v_asyncMode_2287_ = lean_ctor_get(v_toEnvExtension_2285_, 2);
lean_inc(v_asyncMode_2287_);
v_logWrites_2288_ = lean_ctor_get_uint8(v_toEnvExtension_2285_, sizeof(void*)*6);
lean_inc(v_decl_2282_);
v___f_2289_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2289_, 0, v_addEntryFn_2286_);
lean_closure_set(v___f_2289_, 1, v_decl_2282_);
v___x_2290_ = 1;
if (v_logWrites_2288_ == 0)
{
lean_object* v___x_2291_; 
v___x_2291_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2285_, v_env_2283_, v___f_2289_, v_asyncMode_2287_, v_decl_2282_, v___x_2290_);
lean_dec(v_asyncMode_2287_);
return v___x_2291_;
}
else
{
lean_object* v___x_2292_; lean_object* v___x_2293_; 
lean_inc_ref(v_toEnvExtension_2285_);
v___x_2292_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2285_, v_env_2283_);
lean_dec_ref(v_env_2283_);
v___x_2293_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2285_, v___x_2292_, v___f_2289_, v_asyncMode_2287_, v_decl_2282_, v___x_2290_);
lean_dec(v_asyncMode_2287_);
return v___x_2293_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__2(lean_object* v_modifyEnv_2294_, lean_object* v___f_2295_, lean_object* v_____r_2296_){
_start:
{
lean_object* v___x_2297_; 
v___x_2297_ = lean_apply_1(v_modifyEnv_2294_, v___f_2295_);
return v___x_2297_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__3(lean_object* v_attr_2298_, lean_object* v_env_2299_, lean_object* v_decl_2300_, lean_object* v_inst_2301_, lean_object* v_inst_2302_, lean_object* v_toBind_2303_, lean_object* v___f_2304_, lean_object* v_modifyEnv_2305_, lean_object* v___f_2306_, lean_object* v_____r_2307_){
_start:
{
lean_object* v_ext_2308_; lean_object* v_toEnvExtension_2309_; lean_object* v_attr_2310_; lean_object* v_asyncMode_2311_; uint8_t v___x_2312_; 
v_ext_2308_ = lean_ctor_get(v_attr_2298_, 1);
v_toEnvExtension_2309_ = lean_ctor_get(v_ext_2308_, 0);
lean_inc_ref(v_toEnvExtension_2309_);
v_attr_2310_ = lean_ctor_get(v_attr_2298_, 0);
lean_inc_ref(v_attr_2310_);
lean_dec_ref(v_attr_2298_);
v_asyncMode_2311_ = lean_ctor_get(v_toEnvExtension_2309_, 2);
lean_inc(v_asyncMode_2311_);
lean_dec_ref(v_toEnvExtension_2309_);
lean_inc(v_decl_2300_);
lean_inc_ref(v_env_2299_);
v___x_2312_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_2299_, v_decl_2300_, v_asyncMode_2311_);
lean_dec(v_asyncMode_2311_);
if (v___x_2312_ == 0)
{
lean_object* v_toAttributeImplCore_2313_; lean_object* v_name_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; 
lean_dec_ref(v___f_2306_);
lean_dec(v_modifyEnv_2305_);
v_toAttributeImplCore_2313_ = lean_ctor_get(v_attr_2310_, 0);
lean_inc_ref(v_toAttributeImplCore_2313_);
lean_dec_ref(v_attr_2310_);
v_name_2314_ = lean_ctor_get(v_toAttributeImplCore_2313_, 1);
lean_inc(v_name_2314_);
lean_dec_ref(v_toAttributeImplCore_2313_);
v___x_2315_ = l_Lean_Environment_asyncPrefix_x3f(v_env_2299_);
v___x_2316_ = l_Lean_throwAttrNotInAsyncCtx___redArg(v_inst_2301_, v_inst_2302_, v_name_2314_, v_decl_2300_, v___x_2315_);
v___x_2317_ = lean_apply_4(v_toBind_2303_, lean_box(0), lean_box(0), v___x_2316_, v___f_2304_);
return v___x_2317_;
}
else
{
lean_object* v___x_2318_; 
lean_dec_ref(v_attr_2310_);
lean_dec(v___f_2304_);
lean_dec(v_toBind_2303_);
lean_dec_ref(v_inst_2302_);
lean_dec_ref(v_inst_2301_);
lean_dec(v_decl_2300_);
lean_dec_ref(v_env_2299_);
v___x_2318_ = lean_apply_1(v_modifyEnv_2305_, v___f_2306_);
return v___x_2318_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__4(lean_object* v___f_2319_, lean_object* v_____r_2320_){
_start:
{
lean_object* v___x_2321_; 
v___x_2321_ = lean_apply_1(v___f_2319_, v_____r_2320_);
return v___x_2321_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__5(lean_object* v_attr_2322_, lean_object* v_decl_2323_, lean_object* v_inst_2324_, lean_object* v_inst_2325_, lean_object* v_toBind_2326_, lean_object* v___f_2327_, lean_object* v_modifyEnv_2328_, lean_object* v___f_2329_, lean_object* v_env_2330_){
_start:
{
lean_object* v___f_2331_; lean_object* v___x_2332_; 
lean_inc_ref(v___f_2329_);
lean_inc(v_modifyEnv_2328_);
lean_inc(v___f_2327_);
lean_inc(v_toBind_2326_);
lean_inc_ref(v_inst_2325_);
lean_inc_ref(v_inst_2324_);
lean_inc(v_decl_2323_);
lean_inc_ref(v_env_2330_);
lean_inc_ref(v_attr_2322_);
v___f_2331_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__3), 10, 9);
lean_closure_set(v___f_2331_, 0, v_attr_2322_);
lean_closure_set(v___f_2331_, 1, v_env_2330_);
lean_closure_set(v___f_2331_, 2, v_decl_2323_);
lean_closure_set(v___f_2331_, 3, v_inst_2324_);
lean_closure_set(v___f_2331_, 4, v_inst_2325_);
lean_closure_set(v___f_2331_, 5, v_toBind_2326_);
lean_closure_set(v___f_2331_, 6, v___f_2327_);
lean_closure_set(v___f_2331_, 7, v_modifyEnv_2328_);
lean_closure_set(v___f_2331_, 8, v___f_2329_);
v___x_2332_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2330_, v_decl_2323_);
if (lean_obj_tag(v___x_2332_) == 0)
{
lean_object* v___x_2333_; lean_object* v___x_2334_; 
lean_dec_ref(v___f_2331_);
v___x_2333_ = lean_box(0);
v___x_2334_ = l_Lean_TagAttribute_setTag___redArg___lam__3(v_attr_2322_, v_env_2330_, v_decl_2323_, v_inst_2324_, v_inst_2325_, v_toBind_2326_, v___f_2327_, v_modifyEnv_2328_, v___f_2329_, v___x_2333_);
return v___x_2334_;
}
else
{
lean_object* v_attr_2335_; lean_object* v_toAttributeImplCore_2336_; lean_object* v_name_2337_; lean_object* v___f_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; 
lean_dec_ref_known(v___x_2332_, 1);
lean_dec_ref(v_env_2330_);
lean_dec_ref(v___f_2329_);
lean_dec(v_modifyEnv_2328_);
lean_dec(v___f_2327_);
v_attr_2335_ = lean_ctor_get(v_attr_2322_, 0);
lean_inc_ref(v_attr_2335_);
lean_dec_ref(v_attr_2322_);
v_toAttributeImplCore_2336_ = lean_ctor_get(v_attr_2335_, 0);
lean_inc_ref(v_toAttributeImplCore_2336_);
lean_dec_ref(v_attr_2335_);
v_name_2337_ = lean_ctor_get(v_toAttributeImplCore_2336_, 1);
lean_inc(v_name_2337_);
lean_dec_ref(v_toAttributeImplCore_2336_);
v___f_2338_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__4), 2, 1);
lean_closure_set(v___f_2338_, 0, v___f_2331_);
v___x_2339_ = l_Lean_throwAttrDeclInImportedModule___redArg(v_inst_2324_, v_inst_2325_, v_name_2337_, v_decl_2323_);
v___x_2340_ = lean_apply_4(v_toBind_2326_, lean_box(0), lean_box(0), v___x_2339_, v___f_2338_);
return v___x_2340_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg(lean_object* v_inst_2341_, lean_object* v_inst_2342_, lean_object* v_inst_2343_, lean_object* v_attr_2344_, lean_object* v_decl_2345_){
_start:
{
lean_object* v_toBind_2346_; lean_object* v_getEnv_2347_; lean_object* v_modifyEnv_2348_; lean_object* v___f_2349_; lean_object* v___f_2350_; lean_object* v___f_2351_; lean_object* v___x_2352_; 
v_toBind_2346_ = lean_ctor_get(v_inst_2341_, 1);
lean_inc_n(v_toBind_2346_, 2);
v_getEnv_2347_ = lean_ctor_get(v_inst_2343_, 0);
lean_inc(v_getEnv_2347_);
v_modifyEnv_2348_ = lean_ctor_get(v_inst_2343_, 1);
lean_inc_n(v_modifyEnv_2348_, 2);
lean_dec_ref(v_inst_2343_);
lean_inc(v_decl_2345_);
lean_inc_ref(v_attr_2344_);
v___f_2349_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2349_, 0, v_attr_2344_);
lean_closure_set(v___f_2349_, 1, v_decl_2345_);
lean_inc_ref(v___f_2349_);
v___f_2350_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2350_, 0, v_modifyEnv_2348_);
lean_closure_set(v___f_2350_, 1, v___f_2349_);
v___f_2351_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__5), 9, 8);
lean_closure_set(v___f_2351_, 0, v_attr_2344_);
lean_closure_set(v___f_2351_, 1, v_decl_2345_);
lean_closure_set(v___f_2351_, 2, v_inst_2341_);
lean_closure_set(v___f_2351_, 3, v_inst_2342_);
lean_closure_set(v___f_2351_, 4, v_toBind_2346_);
lean_closure_set(v___f_2351_, 5, v___f_2350_);
lean_closure_set(v___f_2351_, 6, v_modifyEnv_2348_);
lean_closure_set(v___f_2351_, 7, v___f_2349_);
v___x_2352_ = lean_apply_4(v_toBind_2346_, lean_box(0), lean_box(0), v_getEnv_2347_, v___f_2351_);
return v___x_2352_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag(lean_object* v_m_2353_, lean_object* v_inst_2354_, lean_object* v_inst_2355_, lean_object* v_inst_2356_, lean_object* v_attr_2357_, lean_object* v_decl_2358_){
_start:
{
lean_object* v___x_2359_; 
v___x_2359_ = l_Lean_TagAttribute_setTag___redArg(v_inst_2354_, v_inst_2355_, v_inst_2356_, v_attr_2357_, v_decl_2358_);
return v___x_2359_;
}
}
LEAN_EXPORT uint8_t l_Lean_TagAttribute_hasTag(lean_object* v_attr_2360_, lean_object* v_env_2361_, lean_object* v_decl_2362_){
_start:
{
lean_object* v___x_2363_; lean_object* v___x_2364_; 
v___x_2363_ = lean_box(1);
v___x_2364_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2361_, v_decl_2362_);
if (lean_obj_tag(v___x_2364_) == 0)
{
lean_object* v_ext_2365_; lean_object* v_toEnvExtension_2366_; lean_object* v_asyncMode_2367_; uint8_t v___x_2368_; lean_object* v___x_2369_; uint8_t v___x_2370_; 
v_ext_2365_ = lean_ctor_get(v_attr_2360_, 1);
v_toEnvExtension_2366_ = lean_ctor_get(v_ext_2365_, 0);
v_asyncMode_2367_ = lean_ctor_get(v_toEnvExtension_2366_, 2);
v___x_2368_ = 0;
lean_inc(v_decl_2362_);
v___x_2369_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_2363_, v_ext_2365_, v_env_2361_, v_asyncMode_2367_, v_decl_2362_, v___x_2368_);
v___x_2370_ = l_Lean_NameSet_contains(v___x_2369_, v_decl_2362_);
lean_dec(v_decl_2362_);
lean_dec(v___x_2369_);
return v___x_2370_;
}
else
{
lean_object* v_val_2371_; lean_object* v_ext_2372_; uint8_t v___x_2373_; lean_object* v___x_2374_; uint8_t v___x_2375_; 
v_val_2371_ = lean_ctor_get(v___x_2364_, 0);
lean_inc(v_val_2371_);
lean_dec_ref_known(v___x_2364_, 1);
v_ext_2372_ = lean_ctor_get(v_attr_2360_, 1);
v___x_2373_ = 0;
v___x_2374_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2363_, v_ext_2372_, v_env_2361_, v_val_2371_, v___x_2373_);
lean_dec(v_val_2371_);
lean_dec_ref(v_env_2361_);
v___x_2375_ = l_Lean_containsSortedName(v___x_2374_, v_decl_2362_);
lean_dec(v_decl_2362_);
lean_dec_ref(v___x_2374_);
return v___x_2375_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_hasTag___boxed(lean_object* v_attr_2376_, lean_object* v_env_2377_, lean_object* v_decl_2378_){
_start:
{
uint8_t v_res_2379_; lean_object* v_r_2380_; 
v_res_2379_ = l_Lean_TagAttribute_hasTag(v_attr_2376_, v_env_2377_, v_decl_2378_);
lean_dec_ref(v_attr_2376_);
v_r_2380_ = lean_box(v_res_2379_);
return v_r_2380_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(lean_object* v_x_2381_, lean_object* v___y_2382_){
_start:
{
lean_object* v___x_2384_; lean_object* v___x_2385_; 
v___x_2384_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_2385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2385_, 0, v___x_2384_);
return v___x_2385_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0___boxed(lean_object* v_x_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_){
_start:
{
lean_object* v_res_2389_; 
v_res_2389_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(v_x_2386_, v___y_2387_);
lean_dec_ref(v___y_2387_);
lean_dec_ref(v_x_2386_);
return v_res_2389_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(lean_object* v_s_2390_, lean_object* v_x_2391_){
_start:
{
lean_inc_ref(v_s_2390_);
return v_s_2390_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1___boxed(lean_object* v_s_2392_, lean_object* v_x_2393_){
_start:
{
lean_object* v_res_2394_; 
v_res_2394_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(v_s_2392_, v_x_2393_);
lean_dec_ref(v_x_2393_);
lean_dec_ref(v_s_2392_);
return v_res_2394_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(lean_object* v_x_2399_, lean_object* v_x_2400_){
_start:
{
lean_object* v___x_2401_; 
v___x_2401_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1));
return v___x_2401_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___boxed(lean_object* v_x_2402_, lean_object* v_x_2403_){
_start:
{
lean_object* v_res_2404_; 
v_res_2404_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(v_x_2402_, v_x_2403_);
lean_dec_ref(v_x_2403_);
lean_dec_ref(v_x_2402_);
return v_res_2404_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(lean_object* v_x_2405_){
_start:
{
lean_object* v___x_2406_; 
v___x_2406_ = lean_box(0);
return v___x_2406_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3___boxed(lean_object* v_x_2407_){
_start:
{
lean_object* v_res_2408_; 
v_res_2408_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(v_x_2407_);
lean_dec_ref(v_x_2407_);
return v_res_2408_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4(void){
_start:
{
lean_object* v___f_2413_; lean_object* v___f_2414_; lean_object* v___f_2415_; lean_object* v___f_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; 
v___f_2413_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__3));
v___f_2414_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__2));
v___f_2415_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__1));
v___f_2416_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__0));
v___x_2417_ = lean_box(0);
v___x_2418_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_2419_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2418_);
lean_ctor_set(v___x_2419_, 1, v___x_2417_);
lean_ctor_set(v___x_2419_, 2, v___f_2416_);
lean_ctor_set(v___x_2419_, 3, v___f_2415_);
lean_ctor_set(v___x_2419_, 4, v___f_2414_);
lean_ctor_set(v___x_2419_, 5, v___f_2413_);
return v___x_2419_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5(void){
_start:
{
uint8_t v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; 
v___x_2420_ = 0;
v___x_2421_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4, &l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4_once, _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4);
v___x_2422_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default));
v___x_2423_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2423_, 0, v___x_2422_);
lean_ctor_set(v___x_2423_, 1, v___x_2421_);
lean_ctor_set_uint8(v___x_2423_, sizeof(void*)*2, v___x_2420_);
return v___x_2423_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg(){
_start:
{
lean_object* v___x_2425_; 
v___x_2425_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5, &l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5_once, _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5);
return v___x_2425_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___boxed(lean_object* v___dummy_2426_){
_start:
{
lean_object* v_res_2427_; 
v_res_2427_ = l_Lean_instInhabitedParametricAttribute_default___redArg();
return v_res_2427_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___closed__0(void){
_start:
{
lean_object* v___x_2428_; 
v___x_2428_ = l_Lean_instInhabitedParametricAttribute_default___redArg();
return v___x_2428_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default(lean_object* v_00_u03b1_2429_){
_start:
{
lean_object* v___x_2430_; 
v___x_2430_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2430_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg(){
_start:
{
lean_object* v___x_2432_; 
v___x_2432_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2432_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg___boxed(lean_object* v___dummy_2433_){
_start:
{
lean_object* v_res_2434_; 
v_res_2434_ = l_Lean_instInhabitedParametricAttribute___redArg();
return v_res_2434_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute(lean_object* v_a_2435_){
_start:
{
lean_object* v___x_2436_; 
v___x_2436_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2436_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__0(lean_object* v_x_2437_, lean_object* v_p_2438_){
_start:
{
lean_object* v_fst_2439_; lean_object* v_snd_2440_; lean_object* v___x_2442_; uint8_t v_isShared_2443_; uint8_t v_isSharedCheck_2457_; 
v_fst_2439_ = lean_ctor_get(v_x_2437_, 0);
v_snd_2440_ = lean_ctor_get(v_x_2437_, 1);
v_isSharedCheck_2457_ = !lean_is_exclusive(v_x_2437_);
if (v_isSharedCheck_2457_ == 0)
{
v___x_2442_ = v_x_2437_;
v_isShared_2443_ = v_isSharedCheck_2457_;
goto v_resetjp_2441_;
}
else
{
lean_inc(v_snd_2440_);
lean_inc(v_fst_2439_);
lean_dec(v_x_2437_);
v___x_2442_ = lean_box(0);
v_isShared_2443_ = v_isSharedCheck_2457_;
goto v_resetjp_2441_;
}
v_resetjp_2441_:
{
lean_object* v_fst_2444_; lean_object* v_snd_2445_; lean_object* v___x_2447_; uint8_t v_isShared_2448_; uint8_t v_isSharedCheck_2456_; 
v_fst_2444_ = lean_ctor_get(v_p_2438_, 0);
v_snd_2445_ = lean_ctor_get(v_p_2438_, 1);
v_isSharedCheck_2456_ = !lean_is_exclusive(v_p_2438_);
if (v_isSharedCheck_2456_ == 0)
{
v___x_2447_ = v_p_2438_;
v_isShared_2448_ = v_isSharedCheck_2456_;
goto v_resetjp_2446_;
}
else
{
lean_inc(v_snd_2445_);
lean_inc(v_fst_2444_);
lean_dec(v_p_2438_);
v___x_2447_ = lean_box(0);
v_isShared_2448_ = v_isSharedCheck_2456_;
goto v_resetjp_2446_;
}
v_resetjp_2446_:
{
lean_object* v___x_2450_; 
lean_inc(v_fst_2444_);
if (v_isShared_2443_ == 0)
{
lean_ctor_set_tag(v___x_2442_, 1);
lean_ctor_set(v___x_2442_, 1, v_fst_2439_);
lean_ctor_set(v___x_2442_, 0, v_fst_2444_);
v___x_2450_ = v___x_2442_;
goto v_reusejp_2449_;
}
else
{
lean_object* v_reuseFailAlloc_2455_; 
v_reuseFailAlloc_2455_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2455_, 0, v_fst_2444_);
lean_ctor_set(v_reuseFailAlloc_2455_, 1, v_fst_2439_);
v___x_2450_ = v_reuseFailAlloc_2455_;
goto v_reusejp_2449_;
}
v_reusejp_2449_:
{
lean_object* v___x_2451_; lean_object* v___x_2453_; 
v___x_2451_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_2444_, v_snd_2445_, v_snd_2440_);
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 1, v___x_2451_);
lean_ctor_set(v___x_2447_, 0, v___x_2450_);
v___x_2453_ = v___x_2447_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v___x_2450_);
lean_ctor_set(v_reuseFailAlloc_2454_, 1, v___x_2451_);
v___x_2453_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
return v___x_2453_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(lean_object* v_init_2458_, lean_object* v_x_2459_){
_start:
{
if (lean_obj_tag(v_x_2459_) == 0)
{
lean_object* v_k_2460_; lean_object* v_v_2461_; lean_object* v_l_2462_; lean_object* v_r_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; 
v_k_2460_ = lean_ctor_get(v_x_2459_, 1);
v_v_2461_ = lean_ctor_get(v_x_2459_, 2);
v_l_2462_ = lean_ctor_get(v_x_2459_, 3);
v_r_2463_ = lean_ctor_get(v_x_2459_, 4);
v___x_2464_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2458_, v_l_2462_);
lean_inc(v_v_2461_);
lean_inc(v_k_2460_);
v___x_2465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2465_, 0, v_k_2460_);
lean_ctor_set(v___x_2465_, 1, v_v_2461_);
v___x_2466_ = lean_array_push(v___x_2464_, v___x_2465_);
v_init_2458_ = v___x_2466_;
v_x_2459_ = v_r_2463_;
goto _start;
}
else
{
return v_init_2458_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg___boxed(lean_object* v_init_2468_, lean_object* v_x_2469_){
_start:
{
lean_object* v_res_2470_; 
v_res_2470_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2468_, v_x_2469_);
lean_dec(v_x_2469_);
return v_res_2470_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(lean_object* v_snd_2471_, lean_object* v_as_2472_, size_t v_i_2473_, size_t v_stop_2474_, lean_object* v_b_2475_){
_start:
{
lean_object* v___y_2477_; uint8_t v___x_2481_; 
v___x_2481_ = lean_usize_dec_eq(v_i_2473_, v_stop_2474_);
if (v___x_2481_ == 0)
{
lean_object* v___x_2482_; lean_object* v___x_2483_; 
v___x_2482_ = lean_array_uget_borrowed(v_as_2472_, v_i_2473_);
v___x_2483_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_2471_, v___x_2482_);
if (lean_obj_tag(v___x_2483_) == 0)
{
v___y_2477_ = v_b_2475_;
goto v___jp_2476_;
}
else
{
lean_object* v_val_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; 
v_val_2484_ = lean_ctor_get(v___x_2483_, 0);
lean_inc(v_val_2484_);
lean_dec_ref_known(v___x_2483_, 1);
lean_inc(v___x_2482_);
v___x_2485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2485_, 0, v___x_2482_);
lean_ctor_set(v___x_2485_, 1, v_val_2484_);
v___x_2486_ = lean_array_push(v_b_2475_, v___x_2485_);
v___y_2477_ = v___x_2486_;
goto v___jp_2476_;
}
}
else
{
return v_b_2475_;
}
v___jp_2476_:
{
size_t v___x_2478_; size_t v___x_2479_; 
v___x_2478_ = ((size_t)1ULL);
v___x_2479_ = lean_usize_add(v_i_2473_, v___x_2478_);
v_i_2473_ = v___x_2479_;
v_b_2475_ = v___y_2477_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg___boxed(lean_object* v_snd_2487_, lean_object* v_as_2488_, lean_object* v_i_2489_, lean_object* v_stop_2490_, lean_object* v_b_2491_){
_start:
{
size_t v_i_boxed_2492_; size_t v_stop_boxed_2493_; lean_object* v_res_2494_; 
v_i_boxed_2492_ = lean_unbox_usize(v_i_2489_);
lean_dec(v_i_2489_);
v_stop_boxed_2493_ = lean_unbox_usize(v_stop_2490_);
lean_dec(v_stop_2490_);
v_res_2494_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2487_, v_as_2488_, v_i_boxed_2492_, v_stop_boxed_2493_, v_b_2491_);
lean_dec_ref(v_as_2488_);
lean_dec(v_snd_2487_);
return v_res_2494_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(lean_object* v_snd_2495_, lean_object* v_as_2496_, lean_object* v_start_2497_, lean_object* v_stop_2498_){
_start:
{
lean_object* v___x_2499_; uint8_t v___x_2500_; 
v___x_2499_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_2500_ = lean_nat_dec_lt(v_start_2497_, v_stop_2498_);
if (v___x_2500_ == 0)
{
return v___x_2499_;
}
else
{
lean_object* v___x_2501_; uint8_t v___x_2502_; 
v___x_2501_ = lean_array_get_size(v_as_2496_);
v___x_2502_ = lean_nat_dec_le(v_stop_2498_, v___x_2501_);
if (v___x_2502_ == 0)
{
uint8_t v___x_2503_; 
v___x_2503_ = lean_nat_dec_lt(v_start_2497_, v___x_2501_);
if (v___x_2503_ == 0)
{
return v___x_2499_;
}
else
{
size_t v___x_2504_; size_t v___x_2505_; lean_object* v___x_2506_; 
v___x_2504_ = lean_usize_of_nat(v_start_2497_);
v___x_2505_ = lean_usize_of_nat(v___x_2501_);
v___x_2506_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2495_, v_as_2496_, v___x_2504_, v___x_2505_, v___x_2499_);
return v___x_2506_;
}
}
else
{
size_t v___x_2507_; size_t v___x_2508_; lean_object* v___x_2509_; 
v___x_2507_ = lean_usize_of_nat(v_start_2497_);
v___x_2508_ = lean_usize_of_nat(v_stop_2498_);
v___x_2509_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2495_, v_as_2496_, v___x_2507_, v___x_2508_, v___x_2499_);
return v___x_2509_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg___boxed(lean_object* v_snd_2510_, lean_object* v_as_2511_, lean_object* v_start_2512_, lean_object* v_stop_2513_){
_start:
{
lean_object* v_res_2514_; 
v_res_2514_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2510_, v_as_2511_, v_start_2512_, v_stop_2513_);
lean_dec(v_stop_2513_);
lean_dec(v_start_2512_);
lean_dec_ref(v_as_2511_);
lean_dec(v_snd_2510_);
return v_res_2514_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(lean_object* v_hi_2515_, lean_object* v_pivot_2516_, lean_object* v_as_2517_, lean_object* v_i_2518_, lean_object* v_k_2519_){
_start:
{
uint8_t v___x_2520_; 
v___x_2520_ = lean_nat_dec_lt(v_k_2519_, v_hi_2515_);
if (v___x_2520_ == 0)
{
lean_object* v___x_2521_; lean_object* v___x_2522_; 
lean_dec(v_k_2519_);
v___x_2521_ = lean_array_fswap(v_as_2517_, v_i_2518_, v_hi_2515_);
v___x_2522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2522_, 0, v_i_2518_);
lean_ctor_set(v___x_2522_, 1, v___x_2521_);
return v___x_2522_;
}
else
{
lean_object* v___x_2523_; lean_object* v_fst_2524_; lean_object* v_fst_2525_; uint8_t v___x_2526_; 
v___x_2523_ = lean_array_fget_borrowed(v_as_2517_, v_k_2519_);
v_fst_2524_ = lean_ctor_get(v___x_2523_, 0);
v_fst_2525_ = lean_ctor_get(v_pivot_2516_, 0);
v___x_2526_ = l_Lean_Name_quickLt(v_fst_2524_, v_fst_2525_);
if (v___x_2526_ == 0)
{
lean_object* v___x_2527_; lean_object* v___x_2528_; 
v___x_2527_ = lean_unsigned_to_nat(1u);
v___x_2528_ = lean_nat_add(v_k_2519_, v___x_2527_);
lean_dec(v_k_2519_);
v_k_2519_ = v___x_2528_;
goto _start;
}
else
{
lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; 
v___x_2530_ = lean_array_fswap(v_as_2517_, v_i_2518_, v_k_2519_);
v___x_2531_ = lean_unsigned_to_nat(1u);
v___x_2532_ = lean_nat_add(v_i_2518_, v___x_2531_);
lean_dec(v_i_2518_);
v___x_2533_ = lean_nat_add(v_k_2519_, v___x_2531_);
lean_dec(v_k_2519_);
v_as_2517_ = v___x_2530_;
v_i_2518_ = v___x_2532_;
v_k_2519_ = v___x_2533_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg___boxed(lean_object* v_hi_2535_, lean_object* v_pivot_2536_, lean_object* v_as_2537_, lean_object* v_i_2538_, lean_object* v_k_2539_){
_start:
{
lean_object* v_res_2540_; 
v_res_2540_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(v_hi_2535_, v_pivot_2536_, v_as_2537_, v_i_2538_, v_k_2539_);
lean_dec_ref(v_pivot_2536_);
lean_dec(v_hi_2535_);
return v_res_2540_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(lean_object* v_a_2541_, lean_object* v_b_2542_){
_start:
{
lean_object* v_fst_2543_; lean_object* v_fst_2544_; uint8_t v___x_2545_; 
v_fst_2543_ = lean_ctor_get(v_a_2541_, 0);
v_fst_2544_ = lean_ctor_get(v_b_2542_, 0);
v___x_2545_ = l_Lean_Name_quickLt(v_fst_2543_, v_fst_2544_);
return v___x_2545_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0___boxed(lean_object* v_a_2546_, lean_object* v_b_2547_){
_start:
{
uint8_t v_res_2548_; lean_object* v_r_2549_; 
v_res_2548_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v_a_2546_, v_b_2547_);
lean_dec_ref(v_b_2547_);
lean_dec_ref(v_a_2546_);
v_r_2549_ = lean_box(v_res_2548_);
return v_r_2549_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(lean_object* v_n_2550_, lean_object* v_as_2551_, lean_object* v_lo_2552_, lean_object* v_hi_2553_){
_start:
{
lean_object* v___y_2555_; uint8_t v___x_2565_; 
v___x_2565_ = lean_nat_dec_lt(v_lo_2552_, v_hi_2553_);
if (v___x_2565_ == 0)
{
lean_dec(v_lo_2552_);
return v_as_2551_;
}
else
{
lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v_mid_2568_; lean_object* v___y_2570_; lean_object* v___y_2576_; lean_object* v___x_2581_; lean_object* v___x_2582_; uint8_t v___x_2583_; 
v___x_2566_ = lean_nat_add(v_lo_2552_, v_hi_2553_);
v___x_2567_ = lean_unsigned_to_nat(1u);
v_mid_2568_ = lean_nat_shiftr(v___x_2566_, v___x_2567_);
lean_dec(v___x_2566_);
v___x_2581_ = lean_array_fget_borrowed(v_as_2551_, v_mid_2568_);
v___x_2582_ = lean_array_fget_borrowed(v_as_2551_, v_lo_2552_);
v___x_2583_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v___x_2581_, v___x_2582_);
if (v___x_2583_ == 0)
{
v___y_2576_ = v_as_2551_;
goto v___jp_2575_;
}
else
{
lean_object* v___x_2584_; 
v___x_2584_ = lean_array_fswap(v_as_2551_, v_lo_2552_, v_mid_2568_);
v___y_2576_ = v___x_2584_;
goto v___jp_2575_;
}
v___jp_2569_:
{
lean_object* v___x_2571_; lean_object* v___x_2572_; uint8_t v___x_2573_; 
v___x_2571_ = lean_array_fget_borrowed(v___y_2570_, v_mid_2568_);
v___x_2572_ = lean_array_fget_borrowed(v___y_2570_, v_hi_2553_);
v___x_2573_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v___x_2571_, v___x_2572_);
if (v___x_2573_ == 0)
{
lean_dec(v_mid_2568_);
v___y_2555_ = v___y_2570_;
goto v___jp_2554_;
}
else
{
lean_object* v___x_2574_; 
v___x_2574_ = lean_array_fswap(v___y_2570_, v_mid_2568_, v_hi_2553_);
lean_dec(v_mid_2568_);
v___y_2555_ = v___x_2574_;
goto v___jp_2554_;
}
}
v___jp_2575_:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; uint8_t v___x_2579_; 
v___x_2577_ = lean_array_fget_borrowed(v___y_2576_, v_hi_2553_);
v___x_2578_ = lean_array_fget_borrowed(v___y_2576_, v_lo_2552_);
v___x_2579_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v___x_2577_, v___x_2578_);
if (v___x_2579_ == 0)
{
v___y_2570_ = v___y_2576_;
goto v___jp_2569_;
}
else
{
lean_object* v___x_2580_; 
v___x_2580_ = lean_array_fswap(v___y_2576_, v_lo_2552_, v_hi_2553_);
v___y_2570_ = v___x_2580_;
goto v___jp_2569_;
}
}
}
v___jp_2554_:
{
lean_object* v_pivot_2556_; lean_object* v___x_2557_; lean_object* v_fst_2558_; lean_object* v_snd_2559_; uint8_t v___x_2560_; 
v_pivot_2556_ = lean_array_fget(v___y_2555_, v_hi_2553_);
lean_inc_n(v_lo_2552_, 2);
v___x_2557_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(v_hi_2553_, v_pivot_2556_, v___y_2555_, v_lo_2552_, v_lo_2552_);
lean_dec(v_pivot_2556_);
v_fst_2558_ = lean_ctor_get(v___x_2557_, 0);
lean_inc(v_fst_2558_);
v_snd_2559_ = lean_ctor_get(v___x_2557_, 1);
lean_inc(v_snd_2559_);
lean_dec_ref(v___x_2557_);
v___x_2560_ = lean_nat_dec_le(v_hi_2553_, v_fst_2558_);
if (v___x_2560_ == 0)
{
lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; 
v___x_2561_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_n_2550_, v_snd_2559_, v_lo_2552_, v_fst_2558_);
v___x_2562_ = lean_unsigned_to_nat(1u);
v___x_2563_ = lean_nat_add(v_fst_2558_, v___x_2562_);
lean_dec(v_fst_2558_);
v_as_2551_ = v___x_2561_;
v_lo_2552_ = v___x_2563_;
goto _start;
}
else
{
lean_dec(v_fst_2558_);
lean_dec(v_lo_2552_);
return v_snd_2559_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___boxed(lean_object* v_n_2585_, lean_object* v_as_2586_, lean_object* v_lo_2587_, lean_object* v_hi_2588_){
_start:
{
lean_object* v_res_2589_; 
v_res_2589_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_n_2585_, v_as_2586_, v_lo_2587_, v_hi_2588_);
lean_dec(v_hi_2588_);
lean_dec(v_n_2585_);
return v_res_2589_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(lean_object* v_filterExport_2590_, lean_object* v_env_2591_, lean_object* v_as_2592_, size_t v_i_2593_, size_t v_stop_2594_, lean_object* v_b_2595_){
_start:
{
lean_object* v___y_2597_; uint8_t v___x_2601_; 
v___x_2601_ = lean_usize_dec_eq(v_i_2593_, v_stop_2594_);
if (v___x_2601_ == 0)
{
lean_object* v___x_2602_; lean_object* v_fst_2603_; lean_object* v_snd_2604_; lean_object* v___x_2605_; uint8_t v___x_2606_; 
v___x_2602_ = lean_array_uget_borrowed(v_as_2592_, v_i_2593_);
v_fst_2603_ = lean_ctor_get(v___x_2602_, 0);
v_snd_2604_ = lean_ctor_get(v___x_2602_, 1);
lean_inc_ref(v_filterExport_2590_);
lean_inc(v_snd_2604_);
lean_inc(v_fst_2603_);
lean_inc_ref(v_env_2591_);
v___x_2605_ = lean_apply_3(v_filterExport_2590_, v_env_2591_, v_fst_2603_, v_snd_2604_);
v___x_2606_ = lean_unbox(v___x_2605_);
if (v___x_2606_ == 0)
{
v___y_2597_ = v_b_2595_;
goto v___jp_2596_;
}
else
{
lean_object* v___x_2607_; 
lean_inc(v___x_2602_);
v___x_2607_ = lean_array_push(v_b_2595_, v___x_2602_);
v___y_2597_ = v___x_2607_;
goto v___jp_2596_;
}
}
else
{
lean_dec_ref(v_env_2591_);
lean_dec_ref(v_filterExport_2590_);
return v_b_2595_;
}
v___jp_2596_:
{
size_t v___x_2598_; size_t v___x_2599_; 
v___x_2598_ = ((size_t)1ULL);
v___x_2599_ = lean_usize_add(v_i_2593_, v___x_2598_);
v_i_2593_ = v___x_2599_;
v_b_2595_ = v___y_2597_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg___boxed(lean_object* v_filterExport_2608_, lean_object* v_env_2609_, lean_object* v_as_2610_, lean_object* v_i_2611_, lean_object* v_stop_2612_, lean_object* v_b_2613_){
_start:
{
size_t v_i_boxed_2614_; size_t v_stop_boxed_2615_; lean_object* v_res_2616_; 
v_i_boxed_2614_ = lean_unbox_usize(v_i_2611_);
lean_dec(v_i_2611_);
v_stop_boxed_2615_ = lean_unbox_usize(v_stop_2612_);
lean_dec(v_stop_2612_);
v_res_2616_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2608_, v_env_2609_, v_as_2610_, v_i_boxed_2614_, v_stop_boxed_2615_, v_b_2613_);
lean_dec_ref(v_as_2610_);
return v_res_2616_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1(lean_object* v_filterExport_2617_, uint8_t v_preserveOrder_2618_, lean_object* v_env_2619_, lean_object* v_x_2620_){
_start:
{
lean_object* v___y_2622_; 
if (v_preserveOrder_2618_ == 0)
{
lean_object* v_snd_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v_r_2635_; lean_object* v___x_2636_; lean_object* v___y_2638_; lean_object* v___y_2639_; uint8_t v___x_2641_; 
v_snd_2632_ = lean_ctor_get(v_x_2620_, 1);
lean_inc(v_snd_2632_);
lean_dec_ref(v_x_2620_);
v___x_2633_ = lean_unsigned_to_nat(0u);
v___x_2634_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v_r_2635_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v___x_2634_, v_snd_2632_);
lean_dec(v_snd_2632_);
v___x_2636_ = lean_array_get_size(v_r_2635_);
v___x_2641_ = lean_nat_dec_eq(v___x_2636_, v___x_2633_);
if (v___x_2641_ == 0)
{
lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___y_2645_; uint8_t v___x_2647_; 
v___x_2642_ = lean_unsigned_to_nat(1u);
v___x_2643_ = lean_nat_sub(v___x_2636_, v___x_2642_);
v___x_2647_ = lean_nat_dec_le(v___x_2633_, v___x_2643_);
if (v___x_2647_ == 0)
{
lean_inc(v___x_2643_);
v___y_2645_ = v___x_2643_;
goto v___jp_2644_;
}
else
{
v___y_2645_ = v___x_2633_;
goto v___jp_2644_;
}
v___jp_2644_:
{
uint8_t v___x_2646_; 
v___x_2646_ = lean_nat_dec_le(v___y_2645_, v___x_2643_);
if (v___x_2646_ == 0)
{
lean_dec(v___x_2643_);
lean_inc(v___y_2645_);
v___y_2638_ = v___y_2645_;
v___y_2639_ = v___y_2645_;
goto v___jp_2637_;
}
else
{
v___y_2638_ = v___y_2645_;
v___y_2639_ = v___x_2643_;
goto v___jp_2637_;
}
}
}
else
{
v___y_2622_ = v_r_2635_;
goto v___jp_2621_;
}
v___jp_2637_:
{
lean_object* v___x_2640_; 
v___x_2640_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v___x_2636_, v_r_2635_, v___y_2638_, v___y_2639_);
lean_dec(v___y_2639_);
v___y_2622_ = v___x_2640_;
goto v___jp_2621_;
}
}
else
{
lean_object* v_fst_2648_; lean_object* v_snd_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; 
v_fst_2648_ = lean_ctor_get(v_x_2620_, 0);
lean_inc(v_fst_2648_);
v_snd_2649_ = lean_ctor_get(v_x_2620_, 1);
lean_inc(v_snd_2649_);
lean_dec_ref(v_x_2620_);
v___x_2650_ = lean_array_mk(v_fst_2648_);
v___x_2651_ = l_Array_reverse___redArg(v___x_2650_);
v___x_2652_ = lean_unsigned_to_nat(0u);
v___x_2653_ = lean_array_get_size(v___x_2651_);
v___x_2654_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2649_, v___x_2651_, v___x_2652_, v___x_2653_);
lean_dec_ref(v___x_2651_);
lean_dec(v_snd_2649_);
v___y_2622_ = v___x_2654_;
goto v___jp_2621_;
}
v___jp_2621_:
{
lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; uint8_t v___x_2626_; 
v___x_2623_ = lean_unsigned_to_nat(0u);
v___x_2624_ = lean_array_get_size(v___y_2622_);
v___x_2625_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_2626_ = lean_nat_dec_lt(v___x_2623_, v___x_2624_);
if (v___x_2626_ == 0)
{
lean_object* v___x_2627_; 
lean_dec_ref(v_env_2619_);
lean_dec_ref(v_filterExport_2617_);
v___x_2627_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2627_, 0, v___x_2625_);
lean_ctor_set(v___x_2627_, 1, v___x_2625_);
lean_ctor_set(v___x_2627_, 2, v___y_2622_);
return v___x_2627_;
}
else
{
size_t v___x_2628_; size_t v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; 
v___x_2628_ = ((size_t)0ULL);
v___x_2629_ = lean_usize_of_nat(v___x_2624_);
v___x_2630_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2617_, v_env_2619_, v___y_2622_, v___x_2628_, v___x_2629_, v___x_2625_);
lean_inc_ref(v___x_2630_);
v___x_2631_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2631_, 0, v___x_2630_);
lean_ctor_set(v___x_2631_, 1, v___x_2630_);
lean_ctor_set(v___x_2631_, 2, v___y_2622_);
return v___x_2631_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed(lean_object* v_filterExport_2655_, lean_object* v_preserveOrder_2656_, lean_object* v_env_2657_, lean_object* v_x_2658_){
_start:
{
uint8_t v_preserveOrder_boxed_2659_; lean_object* v_res_2660_; 
v_preserveOrder_boxed_2659_ = lean_unbox(v_preserveOrder_2656_);
v_res_2660_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v_filterExport_2655_, v_preserveOrder_boxed_2659_, v_env_2657_, v_x_2658_);
return v_res_2660_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2(lean_object* v_x_2670_){
_start:
{
lean_object* v_snd_2671_; lean_object* v___x_2673_; uint8_t v_isShared_2674_; uint8_t v_isSharedCheck_2685_; 
v_snd_2671_ = lean_ctor_get(v_x_2670_, 1);
v_isSharedCheck_2685_ = !lean_is_exclusive(v_x_2670_);
if (v_isSharedCheck_2685_ == 0)
{
lean_object* v_unused_2686_; 
v_unused_2686_ = lean_ctor_get(v_x_2670_, 0);
lean_dec(v_unused_2686_);
v___x_2673_ = v_x_2670_;
v_isShared_2674_ = v_isSharedCheck_2685_;
goto v_resetjp_2672_;
}
else
{
lean_inc(v_snd_2671_);
lean_dec(v_x_2670_);
v___x_2673_ = lean_box(0);
v_isShared_2674_ = v_isSharedCheck_2685_;
goto v_resetjp_2672_;
}
v_resetjp_2672_:
{
lean_object* v___x_2675_; lean_object* v___y_2677_; 
v___x_2675_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__3));
if (lean_obj_tag(v_snd_2671_) == 0)
{
lean_object* v_size_2683_; 
v_size_2683_ = lean_ctor_get(v_snd_2671_, 0);
lean_inc(v_size_2683_);
lean_dec_ref_known(v_snd_2671_, 5);
v___y_2677_ = v_size_2683_;
goto v___jp_2676_;
}
else
{
lean_object* v___x_2684_; 
v___x_2684_ = lean_unsigned_to_nat(0u);
v___y_2677_ = v___x_2684_;
goto v___jp_2676_;
}
v___jp_2676_:
{
lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2681_; 
v___x_2678_ = l_Nat_reprFast(v___y_2677_);
lean_dec(v___y_2677_);
v___x_2679_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2679_, 0, v___x_2678_);
if (v_isShared_2674_ == 0)
{
lean_ctor_set_tag(v___x_2673_, 5);
lean_ctor_set(v___x_2673_, 1, v___x_2679_);
lean_ctor_set(v___x_2673_, 0, v___x_2675_);
v___x_2681_ = v___x_2673_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v___x_2675_);
lean_ctor_set(v_reuseFailAlloc_2682_, 1, v___x_2679_);
v___x_2681_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
return v___x_2681_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3(lean_object* v_x_2687_){
_start:
{
lean_object* v___x_2688_; 
v___x_2688_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
return v___x_2688_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3___boxed(lean_object* v_x_2689_){
_start:
{
lean_object* v_res_2690_; 
v_res_2690_ = l_Lean_registerParametricAttributeExt___redArg___lam__3(v_x_2689_);
lean_dec_ref(v_x_2689_);
return v_res_2690_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4(lean_object* v___x_2691_){
_start:
{
lean_object* v___x_2693_; 
v___x_2693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2693_, 0, v___x_2691_);
return v___x_2693_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4___boxed(lean_object* v___x_2694_, lean_object* v___y_2695_){
_start:
{
lean_object* v_res_2696_; 
v_res_2696_ = l_Lean_registerParametricAttributeExt___redArg___lam__4(v___x_2694_);
return v_res_2696_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5(lean_object* v___x_2697_, lean_object* v_x_2698_, lean_object* v___y_2699_){
_start:
{
lean_object* v___x_2701_; 
v___x_2701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2701_, 0, v___x_2697_);
return v___x_2701_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5___boxed(lean_object* v___x_2702_, lean_object* v_x_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_){
_start:
{
lean_object* v_res_2706_; 
v_res_2706_ = l_Lean_registerParametricAttributeExt___redArg___lam__5(v___x_2702_, v_x_2703_, v___y_2704_);
lean_dec_ref(v___y_2704_);
lean_dec_ref(v_x_2703_);
return v_res_2706_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg(lean_object* v_ref_2717_, uint8_t v_preserveOrder_2718_, lean_object* v_filterExport_2719_, uint8_t v_logWrites_2720_){
_start:
{
lean_object* v___f_2722_; lean_object* v___x_2723_; lean_object* v___f_2724_; lean_object* v___f_2725_; lean_object* v___f_2726_; lean_object* v___f_2727_; lean_object* v___f_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; uint8_t v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; 
v___f_2722_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__0));
v___x_2723_ = lean_box(v_preserveOrder_2718_);
v___f_2724_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2724_, 0, v_filterExport_2719_);
lean_closure_set(v___f_2724_, 1, v___x_2723_);
v___f_2725_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__1));
v___f_2726_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__2));
v___f_2727_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__4));
v___f_2728_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__5));
v___x_2729_ = lean_box(2);
v___x_2730_ = lean_box(0);
v___x_2731_ = 0;
v___x_2732_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_2732_, 0, v_ref_2717_);
lean_ctor_set(v___x_2732_, 1, v___f_2727_);
lean_ctor_set(v___x_2732_, 2, v___f_2728_);
lean_ctor_set(v___x_2732_, 3, v___f_2722_);
lean_ctor_set(v___x_2732_, 4, v___f_2724_);
lean_ctor_set(v___x_2732_, 5, v___f_2725_);
lean_ctor_set(v___x_2732_, 6, v___x_2729_);
lean_ctor_set(v___x_2732_, 7, v___x_2730_);
lean_ctor_set_uint8(v___x_2732_, sizeof(void*)*8, v___x_2731_);
lean_ctor_set_uint8(v___x_2732_, sizeof(void*)*8 + 1, v_logWrites_2720_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2(lean_object* v_00_u03b1_2791_, lean_object* v_n_2792_, lean_object* v_as_2793_, lean_object* v_lo_2794_, lean_object* v_hi_2795_, lean_object* v_w_2796_, lean_object* v_hlo_2797_, lean_object* v_hhi_2798_){
_start:
{
lean_object* v___x_2799_; 
v___x_2799_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_n_2792_, v_as_2793_, v_lo_2794_, v_hi_2795_);
return v___x_2799_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___boxed(lean_object* v_00_u03b1_2800_, lean_object* v_n_2801_, lean_object* v_as_2802_, lean_object* v_lo_2803_, lean_object* v_hi_2804_, lean_object* v_w_2805_, lean_object* v_hlo_2806_, lean_object* v_hhi_2807_){
_start:
{
lean_object* v_res_2808_; 
v_res_2808_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2(v_00_u03b1_2800_, v_n_2801_, v_as_2802_, v_lo_2803_, v_hi_2804_, v_w_2805_, v_hlo_2806_, v_hhi_2807_);
lean_dec(v_hi_2804_);
lean_dec(v_n_2801_);
return v_res_2808_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(lean_object* v_00_u03b1_2809_, lean_object* v_snd_2810_, lean_object* v_as_2811_, lean_object* v_start_2812_, lean_object* v_stop_2813_){
_start:
{
lean_object* v___x_2814_; 
v___x_2814_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2810_, v_as_2811_, v_start_2812_, v_stop_2813_);
return v___x_2814_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___boxed(lean_object* v_00_u03b1_2815_, lean_object* v_snd_2816_, lean_object* v_as_2817_, lean_object* v_start_2818_, lean_object* v_stop_2819_){
_start:
{
lean_object* v_res_2820_; 
v_res_2820_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(v_00_u03b1_2815_, v_snd_2816_, v_as_2817_, v_start_2818_, v_stop_2819_);
lean_dec(v_stop_2819_);
lean_dec(v_start_2818_);
lean_dec_ref(v_as_2817_);
lean_dec(v_snd_2816_);
return v_res_2820_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(lean_object* v_00_u03b1_2821_, lean_object* v_init_2822_, lean_object* v_x_2823_){
_start:
{
lean_object* v___x_2824_; 
v___x_2824_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2822_, v_x_2823_);
return v___x_2824_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2825_, lean_object* v_init_2826_, lean_object* v_x_2827_){
_start:
{
lean_object* v_res_2828_; 
v_res_2828_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(v_00_u03b1_2825_, v_init_2826_, v_x_2827_);
lean_dec(v_x_2827_);
return v_res_2828_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3(lean_object* v_00_u03b1_2829_, lean_object* v_n_2830_, lean_object* v_lo_2831_, lean_object* v_hi_2832_, lean_object* v_hhi_2833_, lean_object* v_pivot_2834_, lean_object* v_as_2835_, lean_object* v_i_2836_, lean_object* v_k_2837_, lean_object* v_ilo_2838_, lean_object* v_ik_2839_, lean_object* v_w_2840_){
_start:
{
lean_object* v___x_2841_; 
v___x_2841_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(v_hi_2832_, v_pivot_2834_, v_as_2835_, v_i_2836_, v_k_2837_);
return v___x_2841_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___boxed(lean_object* v_00_u03b1_2842_, lean_object* v_n_2843_, lean_object* v_lo_2844_, lean_object* v_hi_2845_, lean_object* v_hhi_2846_, lean_object* v_pivot_2847_, lean_object* v_as_2848_, lean_object* v_i_2849_, lean_object* v_k_2850_, lean_object* v_ilo_2851_, lean_object* v_ik_2852_, lean_object* v_w_2853_){
_start:
{
lean_object* v_res_2854_; 
v_res_2854_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3(v_00_u03b1_2842_, v_n_2843_, v_lo_2844_, v_hi_2845_, v_hhi_2846_, v_pivot_2847_, v_as_2848_, v_i_2849_, v_k_2850_, v_ilo_2851_, v_ik_2852_, v_w_2853_);
lean_dec_ref(v_pivot_2847_);
lean_dec(v_hi_2845_);
lean_dec(v_lo_2844_);
lean_dec(v_n_2843_);
return v_res_2854_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5(lean_object* v_00_u03b1_2855_, lean_object* v_snd_2856_, lean_object* v_as_2857_, size_t v_i_2858_, size_t v_stop_2859_, lean_object* v_b_2860_){
_start:
{
lean_object* v___x_2861_; 
v___x_2861_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2856_, v_as_2857_, v_i_2858_, v_stop_2859_, v_b_2860_);
return v___x_2861_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___boxed(lean_object* v_00_u03b1_2862_, lean_object* v_snd_2863_, lean_object* v_as_2864_, lean_object* v_i_2865_, lean_object* v_stop_2866_, lean_object* v_b_2867_){
_start:
{
size_t v_i_boxed_2868_; size_t v_stop_boxed_2869_; lean_object* v_res_2870_; 
v_i_boxed_2868_ = lean_unbox_usize(v_i_2865_);
lean_dec(v_i_2865_);
v_stop_boxed_2869_ = lean_unbox_usize(v_stop_2866_);
lean_dec(v_stop_2866_);
v_res_2870_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5(v_00_u03b1_2862_, v_snd_2863_, v_as_2864_, v_i_boxed_2868_, v_stop_boxed_2869_, v_b_2867_);
lean_dec_ref(v_as_2864_);
lean_dec(v_snd_2863_);
return v_res_2870_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(lean_object* v_env_2871_, lean_object* v___y_2872_){
_start:
{
lean_object* v___x_2874_; lean_object* v_nextMacroScope_2875_; lean_object* v_ngen_2876_; lean_object* v_auxDeclNGen_2877_; lean_object* v_traceState_2878_; lean_object* v_recordedDeps_2879_; lean_object* v_messages_2880_; lean_object* v_infoState_2881_; lean_object* v_snapshotTasks_2882_; lean_object* v___x_2884_; uint8_t v_isShared_2885_; uint8_t v_isSharedCheck_2893_; 
v___x_2874_ = lean_st_ref_take(v___y_2872_);
v_nextMacroScope_2875_ = lean_ctor_get(v___x_2874_, 1);
v_ngen_2876_ = lean_ctor_get(v___x_2874_, 2);
v_auxDeclNGen_2877_ = lean_ctor_get(v___x_2874_, 3);
v_traceState_2878_ = lean_ctor_get(v___x_2874_, 4);
v_recordedDeps_2879_ = lean_ctor_get(v___x_2874_, 6);
v_messages_2880_ = lean_ctor_get(v___x_2874_, 7);
v_infoState_2881_ = lean_ctor_get(v___x_2874_, 8);
v_snapshotTasks_2882_ = lean_ctor_get(v___x_2874_, 9);
v_isSharedCheck_2893_ = !lean_is_exclusive(v___x_2874_);
if (v_isSharedCheck_2893_ == 0)
{
lean_object* v_unused_2894_; lean_object* v_unused_2895_; 
v_unused_2894_ = lean_ctor_get(v___x_2874_, 5);
lean_dec(v_unused_2894_);
v_unused_2895_ = lean_ctor_get(v___x_2874_, 0);
lean_dec(v_unused_2895_);
v___x_2884_ = v___x_2874_;
v_isShared_2885_ = v_isSharedCheck_2893_;
goto v_resetjp_2883_;
}
else
{
lean_inc(v_snapshotTasks_2882_);
lean_inc(v_infoState_2881_);
lean_inc(v_messages_2880_);
lean_inc(v_recordedDeps_2879_);
lean_inc(v_traceState_2878_);
lean_inc(v_auxDeclNGen_2877_);
lean_inc(v_ngen_2876_);
lean_inc(v_nextMacroScope_2875_);
lean_dec(v___x_2874_);
v___x_2884_ = lean_box(0);
v_isShared_2885_ = v_isSharedCheck_2893_;
goto v_resetjp_2883_;
}
v_resetjp_2883_:
{
lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2889_; 
v___x_2886_ = lean_box(0);
v___x_2887_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
if (v_isShared_2885_ == 0)
{
lean_ctor_set(v___x_2884_, 5, v___x_2887_);
lean_ctor_set(v___x_2884_, 0, v_env_2871_);
v___x_2889_ = v___x_2884_;
goto v_reusejp_2888_;
}
else
{
lean_object* v_reuseFailAlloc_2892_; 
v_reuseFailAlloc_2892_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2892_, 0, v_env_2871_);
lean_ctor_set(v_reuseFailAlloc_2892_, 1, v_nextMacroScope_2875_);
lean_ctor_set(v_reuseFailAlloc_2892_, 2, v_ngen_2876_);
lean_ctor_set(v_reuseFailAlloc_2892_, 3, v_auxDeclNGen_2877_);
lean_ctor_set(v_reuseFailAlloc_2892_, 4, v_traceState_2878_);
lean_ctor_set(v_reuseFailAlloc_2892_, 5, v___x_2887_);
lean_ctor_set(v_reuseFailAlloc_2892_, 6, v_recordedDeps_2879_);
lean_ctor_set(v_reuseFailAlloc_2892_, 7, v_messages_2880_);
lean_ctor_set(v_reuseFailAlloc_2892_, 8, v_infoState_2881_);
lean_ctor_set(v_reuseFailAlloc_2892_, 9, v_snapshotTasks_2882_);
v___x_2889_ = v_reuseFailAlloc_2892_;
goto v_reusejp_2888_;
}
v_reusejp_2888_:
{
lean_object* v___x_2890_; lean_object* v___x_2891_; 
v___x_2890_ = lean_st_ref_put(v___y_2872_, v___x_2889_);
v___x_2891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2891_, 0, v___x_2886_);
return v___x_2891_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg___boxed(lean_object* v_env_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_){
_start:
{
lean_object* v_res_2899_; 
v_res_2899_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v_env_2896_, v___y_2897_);
lean_dec(v___y_2897_);
return v_res_2899_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(lean_object* v_env_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_){
_start:
{
lean_object* v___x_2904_; 
v___x_2904_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v_env_2900_, v___y_2902_);
return v___x_2904_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___boxed(lean_object* v_env_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_){
_start:
{
lean_object* v_res_2909_; 
v_res_2909_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(v_env_2905_, v___y_2906_, v___y_2907_);
lean_dec(v___y_2907_);
lean_dec_ref(v___y_2906_);
return v_res_2909_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0(lean_object* v_addEntryFn_2910_, lean_object* v___x_2911_, lean_object* v_s_2912_){
_start:
{
lean_object* v_importedEntries_2913_; lean_object* v_state_2914_; lean_object* v___x_2916_; uint8_t v_isShared_2917_; uint8_t v_isSharedCheck_2922_; 
v_importedEntries_2913_ = lean_ctor_get(v_s_2912_, 0);
v_state_2914_ = lean_ctor_get(v_s_2912_, 1);
v_isSharedCheck_2922_ = !lean_is_exclusive(v_s_2912_);
if (v_isSharedCheck_2922_ == 0)
{
v___x_2916_ = v_s_2912_;
v_isShared_2917_ = v_isSharedCheck_2922_;
goto v_resetjp_2915_;
}
else
{
lean_inc(v_state_2914_);
lean_inc(v_importedEntries_2913_);
lean_dec(v_s_2912_);
v___x_2916_ = lean_box(0);
v_isShared_2917_ = v_isSharedCheck_2922_;
goto v_resetjp_2915_;
}
v_resetjp_2915_:
{
lean_object* v_state_2918_; lean_object* v___x_2920_; 
v_state_2918_ = lean_apply_2(v_addEntryFn_2910_, v_state_2914_, v___x_2911_);
if (v_isShared_2917_ == 0)
{
lean_ctor_set(v___x_2916_, 1, v_state_2918_);
v___x_2920_ = v___x_2916_;
goto v_reusejp_2919_;
}
else
{
lean_object* v_reuseFailAlloc_2921_; 
v_reuseFailAlloc_2921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2921_, 0, v_importedEntries_2913_);
lean_ctor_set(v_reuseFailAlloc_2921_, 1, v_state_2918_);
v___x_2920_ = v_reuseFailAlloc_2921_;
goto v_reusejp_2919_;
}
v_reusejp_2919_:
{
return v___x_2920_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__1(lean_object* v_afterSet_2923_, lean_object* v_getParam_2924_, lean_object* v_ext_2925_, lean_object* v_toAttributeImplCore_2926_, lean_object* v_decl_2927_, lean_object* v_stx_2928_, uint8_t v_kind_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_){
_start:
{
lean_object* v___y_2934_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v_nextMacroScope_2937_; lean_object* v_ngen_2938_; lean_object* v_auxDeclNGen_2939_; lean_object* v_traceState_2940_; lean_object* v_recordedDeps_2941_; lean_object* v_messages_2942_; lean_object* v_infoState_2943_; lean_object* v_snapshotTasks_2944_; lean_object* v___y_2945_; lean_object* v___y_2946_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; uint8_t v___x_2995_; uint8_t v___x_2996_; 
v___x_2995_ = 0;
v___x_2996_ = l_Lean_instBEqAttributeKind_beq(v_kind_2929_, v___x_2995_);
if (v___x_2996_ == 0)
{
lean_object* v_name_2997_; lean_object* v___x_2998_; 
lean_dec(v_stx_2928_);
lean_dec(v_decl_2927_);
lean_dec_ref(v_ext_2925_);
lean_dec_ref(v_getParam_2924_);
lean_dec_ref(v_afterSet_2923_);
v_name_2997_ = lean_ctor_get(v_toAttributeImplCore_2926_, 1);
lean_inc(v_name_2997_);
lean_dec_ref(v_toAttributeImplCore_2926_);
v___x_2998_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2997_, v_kind_2929_, v___y_2930_, v___y_2931_);
return v___x_2998_;
}
else
{
goto v___jp_2989_;
}
v___jp_2933_:
{
lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; 
v___x_2947_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_2948_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2948_, 0, v___y_2946_);
lean_ctor_set(v___x_2948_, 1, v_nextMacroScope_2937_);
lean_ctor_set(v___x_2948_, 2, v_ngen_2938_);
lean_ctor_set(v___x_2948_, 3, v_auxDeclNGen_2939_);
lean_ctor_set(v___x_2948_, 4, v_traceState_2940_);
lean_ctor_set(v___x_2948_, 5, v___x_2947_);
lean_ctor_set(v___x_2948_, 6, v_recordedDeps_2941_);
lean_ctor_set(v___x_2948_, 7, v_messages_2942_);
lean_ctor_set(v___x_2948_, 8, v_infoState_2943_);
lean_ctor_set(v___x_2948_, 9, v_snapshotTasks_2944_);
v___x_2949_ = lean_st_ref_put(v___y_2936_, v___x_2948_);
lean_inc(v___y_2936_);
lean_inc_ref(v___y_2935_);
v___x_2950_ = lean_apply_5(v_afterSet_2923_, v_decl_2927_, v___y_2945_, v___y_2935_, v___y_2936_, lean_box(0));
if (lean_obj_tag(v___x_2950_) == 0)
{
lean_dec_ref(v___y_2934_);
return v___x_2950_;
}
else
{
lean_object* v_a_2951_; uint8_t v___x_2952_; 
v_a_2951_ = lean_ctor_get(v___x_2950_, 0);
lean_inc(v_a_2951_);
v___x_2952_ = l_Lean_Exception_isInterrupt(v_a_2951_);
if (v___x_2952_ == 0)
{
uint8_t v___x_2953_; 
v___x_2953_ = l_Lean_Exception_isRuntime(v_a_2951_);
if (v___x_2953_ == 0)
{
lean_object* v___x_2954_; 
lean_dec_ref_known(v___x_2950_, 1);
v___x_2954_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v___y_2934_, v___y_2936_);
return v___x_2954_;
}
else
{
lean_dec_ref(v___y_2934_);
return v___x_2950_;
}
}
else
{
lean_dec(v_a_2951_);
lean_dec_ref(v___y_2934_);
return v___x_2950_;
}
}
}
v___jp_2955_:
{
lean_object* v___x_2959_; 
lean_inc(v___y_2958_);
lean_inc_ref(v___y_2957_);
lean_inc(v_decl_2927_);
v___x_2959_ = lean_apply_5(v_getParam_2924_, v_decl_2927_, v_stx_2928_, v___y_2957_, v___y_2958_, lean_box(0));
if (lean_obj_tag(v___x_2959_) == 0)
{
lean_object* v_a_2960_; lean_object* v___x_2961_; lean_object* v_toEnvExtension_2962_; lean_object* v_env_2963_; lean_object* v_nextMacroScope_2964_; lean_object* v_ngen_2965_; lean_object* v_auxDeclNGen_2966_; lean_object* v_traceState_2967_; lean_object* v_recordedDeps_2968_; lean_object* v_messages_2969_; lean_object* v_infoState_2970_; lean_object* v_snapshotTasks_2971_; lean_object* v_addEntryFn_2972_; lean_object* v_asyncMode_2973_; uint8_t v_logWrites_2974_; lean_object* v___x_2975_; lean_object* v___f_2976_; uint8_t v___x_2977_; 
v_a_2960_ = lean_ctor_get(v___x_2959_, 0);
lean_inc_n(v_a_2960_, 2);
lean_dec_ref_known(v___x_2959_, 1);
v___x_2961_ = lean_st_ref_take(v___y_2958_);
v_toEnvExtension_2962_ = lean_ctor_get(v_ext_2925_, 0);
lean_inc_ref(v_toEnvExtension_2962_);
v_env_2963_ = lean_ctor_get(v___x_2961_, 0);
lean_inc_ref(v_env_2963_);
v_nextMacroScope_2964_ = lean_ctor_get(v___x_2961_, 1);
lean_inc(v_nextMacroScope_2964_);
v_ngen_2965_ = lean_ctor_get(v___x_2961_, 2);
lean_inc_ref(v_ngen_2965_);
v_auxDeclNGen_2966_ = lean_ctor_get(v___x_2961_, 3);
lean_inc_ref(v_auxDeclNGen_2966_);
v_traceState_2967_ = lean_ctor_get(v___x_2961_, 4);
lean_inc_ref(v_traceState_2967_);
v_recordedDeps_2968_ = lean_ctor_get(v___x_2961_, 6);
lean_inc_ref(v_recordedDeps_2968_);
v_messages_2969_ = lean_ctor_get(v___x_2961_, 7);
lean_inc_ref(v_messages_2969_);
v_infoState_2970_ = lean_ctor_get(v___x_2961_, 8);
lean_inc_ref(v_infoState_2970_);
v_snapshotTasks_2971_ = lean_ctor_get(v___x_2961_, 9);
lean_inc_ref(v_snapshotTasks_2971_);
lean_dec(v___x_2961_);
v_addEntryFn_2972_ = lean_ctor_get(v_ext_2925_, 3);
lean_inc(v_addEntryFn_2972_);
lean_dec_ref(v_ext_2925_);
v_asyncMode_2973_ = lean_ctor_get(v_toEnvExtension_2962_, 2);
lean_inc(v_asyncMode_2973_);
v_logWrites_2974_ = lean_ctor_get_uint8(v_toEnvExtension_2962_, sizeof(void*)*6);
lean_inc(v_decl_2927_);
v___x_2975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2975_, 0, v_decl_2927_);
lean_ctor_set(v___x_2975_, 1, v_a_2960_);
v___f_2976_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2976_, 0, v_addEntryFn_2972_);
lean_closure_set(v___f_2976_, 1, v___x_2975_);
v___x_2977_ = 1;
if (v_logWrites_2974_ == 0)
{
lean_object* v___x_2978_; 
lean_inc(v_decl_2927_);
v___x_2978_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2962_, v_env_2963_, v___f_2976_, v_asyncMode_2973_, v_decl_2927_, v___x_2977_);
lean_dec(v_asyncMode_2973_);
v___y_2934_ = v___y_2956_;
v___y_2935_ = v___y_2957_;
v___y_2936_ = v___y_2958_;
v_nextMacroScope_2937_ = v_nextMacroScope_2964_;
v_ngen_2938_ = v_ngen_2965_;
v_auxDeclNGen_2939_ = v_auxDeclNGen_2966_;
v_traceState_2940_ = v_traceState_2967_;
v_recordedDeps_2941_ = v_recordedDeps_2968_;
v_messages_2942_ = v_messages_2969_;
v_infoState_2943_ = v_infoState_2970_;
v_snapshotTasks_2944_ = v_snapshotTasks_2971_;
v___y_2945_ = v_a_2960_;
v___y_2946_ = v___x_2978_;
goto v___jp_2933_;
}
else
{
lean_object* v___x_2979_; lean_object* v___x_2980_; 
lean_inc_n(v_decl_2927_, 2);
v___x_2979_ = l_Lean_Environment_logDeclChange(v_env_2963_, v_decl_2927_);
v___x_2980_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2962_, v___x_2979_, v___f_2976_, v_asyncMode_2973_, v_decl_2927_, v___x_2977_);
lean_dec(v_asyncMode_2973_);
v___y_2934_ = v___y_2956_;
v___y_2935_ = v___y_2957_;
v___y_2936_ = v___y_2958_;
v_nextMacroScope_2937_ = v_nextMacroScope_2964_;
v_ngen_2938_ = v_ngen_2965_;
v_auxDeclNGen_2939_ = v_auxDeclNGen_2966_;
v_traceState_2940_ = v_traceState_2967_;
v_recordedDeps_2941_ = v_recordedDeps_2968_;
v_messages_2942_ = v_messages_2969_;
v_infoState_2943_ = v_infoState_2970_;
v_snapshotTasks_2944_ = v_snapshotTasks_2971_;
v___y_2945_ = v_a_2960_;
v___y_2946_ = v___x_2980_;
goto v___jp_2933_;
}
}
else
{
lean_object* v_a_2981_; lean_object* v___x_2983_; uint8_t v_isShared_2984_; uint8_t v_isSharedCheck_2988_; 
lean_dec_ref(v___y_2956_);
lean_dec(v_decl_2927_);
lean_dec_ref(v_ext_2925_);
lean_dec_ref(v_afterSet_2923_);
v_a_2981_ = lean_ctor_get(v___x_2959_, 0);
v_isSharedCheck_2988_ = !lean_is_exclusive(v___x_2959_);
if (v_isSharedCheck_2988_ == 0)
{
v___x_2983_ = v___x_2959_;
v_isShared_2984_ = v_isSharedCheck_2988_;
goto v_resetjp_2982_;
}
else
{
lean_inc(v_a_2981_);
lean_dec(v___x_2959_);
v___x_2983_ = lean_box(0);
v_isShared_2984_ = v_isSharedCheck_2988_;
goto v_resetjp_2982_;
}
v_resetjp_2982_:
{
lean_object* v___x_2986_; 
if (v_isShared_2984_ == 0)
{
v___x_2986_ = v___x_2983_;
goto v_reusejp_2985_;
}
else
{
lean_object* v_reuseFailAlloc_2987_; 
v_reuseFailAlloc_2987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2987_, 0, v_a_2981_);
v___x_2986_ = v_reuseFailAlloc_2987_;
goto v_reusejp_2985_;
}
v_reusejp_2985_:
{
return v___x_2986_;
}
}
}
}
v___jp_2989_:
{
lean_object* v___x_2990_; lean_object* v_env_2991_; lean_object* v___x_2992_; 
v___x_2990_ = lean_st_ref_get(v___y_2931_);
v_env_2991_ = lean_ctor_get(v___x_2990_, 0);
lean_inc_ref(v_env_2991_);
lean_dec(v___x_2990_);
v___x_2992_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2991_, v_decl_2927_);
if (lean_obj_tag(v___x_2992_) == 0)
{
lean_dec_ref(v_toAttributeImplCore_2926_);
v___y_2956_ = v_env_2991_;
v___y_2957_ = v___y_2930_;
v___y_2958_ = v___y_2931_;
goto v___jp_2955_;
}
else
{
lean_object* v_name_2993_; lean_object* v___x_2994_; 
lean_dec_ref_known(v___x_2992_, 1);
lean_dec_ref(v_env_2991_);
lean_dec(v_stx_2928_);
lean_dec_ref(v_ext_2925_);
lean_dec_ref(v_getParam_2924_);
lean_dec_ref(v_afterSet_2923_);
v_name_2993_ = lean_ctor_get(v_toAttributeImplCore_2926_, 1);
lean_inc(v_name_2993_);
lean_dec_ref(v_toAttributeImplCore_2926_);
v___x_2994_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_name_2993_, v_decl_2927_, v___y_2930_, v___y_2931_);
return v___x_2994_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__1___boxed(lean_object* v_afterSet_2999_, lean_object* v_getParam_3000_, lean_object* v_ext_3001_, lean_object* v_toAttributeImplCore_3002_, lean_object* v_decl_3003_, lean_object* v_stx_3004_, lean_object* v_kind_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_){
_start:
{
uint8_t v_kind_boxed_3009_; lean_object* v_res_3010_; 
v_kind_boxed_3009_ = lean_unbox(v_kind_3005_);
v_res_3010_ = l_Lean_registerParametricAttributeForExt___redArg___lam__1(v_afterSet_2999_, v_getParam_3000_, v_ext_3001_, v_toAttributeImplCore_3002_, v_decl_3003_, v_stx_3004_, v_kind_boxed_3009_, v___y_3006_, v___y_3007_);
lean_dec(v___y_3007_);
lean_dec_ref(v___y_3006_);
return v_res_3010_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2(lean_object* v_toAttributeImplCore_3011_, lean_object* v_decl_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_){
_start:
{
lean_object* v_name_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; 
v_name_3016_ = lean_ctor_get(v_toAttributeImplCore_3011_, 1);
lean_inc(v_name_3016_);
lean_dec_ref(v_toAttributeImplCore_3011_);
v___x_3017_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1);
v___x_3018_ = l_Lean_MessageData_ofName(v_name_3016_);
v___x_3019_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3019_, 0, v___x_3017_);
lean_ctor_set(v___x_3019_, 1, v___x_3018_);
v___x_3020_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3);
v___x_3021_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3021_, 0, v___x_3019_);
lean_ctor_set(v___x_3021_, 1, v___x_3020_);
v___x_3022_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_3021_, v___y_3013_, v___y_3014_);
return v___x_3022_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed(lean_object* v_toAttributeImplCore_3023_, lean_object* v_decl_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_){
_start:
{
lean_object* v_res_3028_; 
v_res_3028_ = l_Lean_registerParametricAttributeForExt___redArg___lam__2(v_toAttributeImplCore_3023_, v_decl_3024_, v___y_3025_, v___y_3026_);
lean_dec(v___y_3026_);
lean_dec_ref(v___y_3025_);
lean_dec(v_decl_3024_);
return v_res_3028_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg(lean_object* v_impl_3029_, lean_object* v_ext_3030_){
_start:
{
lean_object* v_toAttributeImplCore_3032_; lean_object* v_getParam_3033_; lean_object* v_afterSet_3034_; uint8_t v_preserveOrder_3035_; lean_object* v___f_3036_; lean_object* v___f_3037_; lean_object* v_attrImpl_3038_; lean_object* v___x_3039_; 
v_toAttributeImplCore_3032_ = lean_ctor_get(v_impl_3029_, 0);
lean_inc_ref_n(v_toAttributeImplCore_3032_, 3);
v_getParam_3033_ = lean_ctor_get(v_impl_3029_, 1);
lean_inc_ref(v_getParam_3033_);
v_afterSet_3034_ = lean_ctor_get(v_impl_3029_, 2);
lean_inc_ref(v_afterSet_3034_);
v_preserveOrder_3035_ = lean_ctor_get_uint8(v_impl_3029_, sizeof(void*)*4);
lean_dec_ref(v_impl_3029_);
lean_inc_ref(v_ext_3030_);
v___f_3036_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__1___boxed), 10, 4);
lean_closure_set(v___f_3036_, 0, v_afterSet_3034_);
lean_closure_set(v___f_3036_, 1, v_getParam_3033_);
lean_closure_set(v___f_3036_, 2, v_ext_3030_);
lean_closure_set(v___f_3036_, 3, v_toAttributeImplCore_3032_);
v___f_3037_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed), 5, 1);
lean_closure_set(v___f_3037_, 0, v_toAttributeImplCore_3032_);
v_attrImpl_3038_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_attrImpl_3038_, 0, v_toAttributeImplCore_3032_);
lean_ctor_set(v_attrImpl_3038_, 1, v___f_3036_);
lean_ctor_set(v_attrImpl_3038_, 2, v___f_3037_);
lean_inc_ref(v_attrImpl_3038_);
v___x_3039_ = l_Lean_registerBuiltinAttribute(v_attrImpl_3038_);
if (lean_obj_tag(v___x_3039_) == 0)
{
lean_object* v___x_3041_; uint8_t v_isShared_3042_; uint8_t v_isSharedCheck_3047_; 
v_isSharedCheck_3047_ = !lean_is_exclusive(v___x_3039_);
if (v_isSharedCheck_3047_ == 0)
{
lean_object* v_unused_3048_; 
v_unused_3048_ = lean_ctor_get(v___x_3039_, 0);
lean_dec(v_unused_3048_);
v___x_3041_ = v___x_3039_;
v_isShared_3042_ = v_isSharedCheck_3047_;
goto v_resetjp_3040_;
}
else
{
lean_dec(v___x_3039_);
v___x_3041_ = lean_box(0);
v_isShared_3042_ = v_isSharedCheck_3047_;
goto v_resetjp_3040_;
}
v_resetjp_3040_:
{
lean_object* v___x_3043_; lean_object* v___x_3045_; 
v___x_3043_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3043_, 0, v_attrImpl_3038_);
lean_ctor_set(v___x_3043_, 1, v_ext_3030_);
lean_ctor_set_uint8(v___x_3043_, sizeof(void*)*2, v_preserveOrder_3035_);
if (v_isShared_3042_ == 0)
{
lean_ctor_set(v___x_3041_, 0, v___x_3043_);
v___x_3045_ = v___x_3041_;
goto v_reusejp_3044_;
}
else
{
lean_object* v_reuseFailAlloc_3046_; 
v_reuseFailAlloc_3046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3046_, 0, v___x_3043_);
v___x_3045_ = v_reuseFailAlloc_3046_;
goto v_reusejp_3044_;
}
v_reusejp_3044_:
{
return v___x_3045_;
}
}
}
else
{
lean_object* v_a_3049_; lean_object* v___x_3051_; uint8_t v_isShared_3052_; uint8_t v_isSharedCheck_3056_; 
lean_dec_ref_known(v_attrImpl_3038_, 3);
lean_dec_ref(v_ext_3030_);
v_a_3049_ = lean_ctor_get(v___x_3039_, 0);
v_isSharedCheck_3056_ = !lean_is_exclusive(v___x_3039_);
if (v_isSharedCheck_3056_ == 0)
{
v___x_3051_ = v___x_3039_;
v_isShared_3052_ = v_isSharedCheck_3056_;
goto v_resetjp_3050_;
}
else
{
lean_inc(v_a_3049_);
lean_dec(v___x_3039_);
v___x_3051_ = lean_box(0);
v_isShared_3052_ = v_isSharedCheck_3056_;
goto v_resetjp_3050_;
}
v_resetjp_3050_:
{
lean_object* v___x_3054_; 
if (v_isShared_3052_ == 0)
{
v___x_3054_ = v___x_3051_;
goto v_reusejp_3053_;
}
else
{
lean_object* v_reuseFailAlloc_3055_; 
v_reuseFailAlloc_3055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3055_, 0, v_a_3049_);
v___x_3054_ = v_reuseFailAlloc_3055_;
goto v_reusejp_3053_;
}
v_reusejp_3053_:
{
return v___x_3054_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___boxed(lean_object* v_impl_3057_, lean_object* v_ext_3058_, lean_object* v_a_3059_){
_start:
{
lean_object* v_res_3060_; 
v_res_3060_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3057_, v_ext_3058_);
return v_res_3060_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt(lean_object* v_00_u03b1_3061_, lean_object* v_impl_3062_, lean_object* v_ext_3063_){
_start:
{
lean_object* v___x_3065_; 
v___x_3065_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3062_, v_ext_3063_);
return v___x_3065_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___boxed(lean_object* v_00_u03b1_3066_, lean_object* v_impl_3067_, lean_object* v_ext_3068_, lean_object* v_a_3069_){
_start:
{
lean_object* v_res_3070_; 
v_res_3070_ = l_Lean_registerParametricAttributeForExt(v_00_u03b1_3066_, v_impl_3067_, v_ext_3068_);
return v_res_3070_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg(lean_object* v_impl_3071_){
_start:
{
lean_object* v_toAttributeImplCore_3073_; uint8_t v_preserveOrder_3074_; lean_object* v_filterExport_3075_; lean_object* v_ref_3076_; uint8_t v___x_3077_; lean_object* v___x_3078_; 
v_toAttributeImplCore_3073_ = lean_ctor_get(v_impl_3071_, 0);
v_preserveOrder_3074_ = lean_ctor_get_uint8(v_impl_3071_, sizeof(void*)*4);
v_filterExport_3075_ = lean_ctor_get(v_impl_3071_, 3);
v_ref_3076_ = lean_ctor_get(v_toAttributeImplCore_3073_, 0);
v___x_3077_ = 0;
lean_inc_ref(v_filterExport_3075_);
lean_inc(v_ref_3076_);
v___x_3078_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_3076_, v_preserveOrder_3074_, v_filterExport_3075_, v___x_3077_);
if (lean_obj_tag(v___x_3078_) == 0)
{
lean_object* v_a_3079_; lean_object* v___x_3080_; 
v_a_3079_ = lean_ctor_get(v___x_3078_, 0);
lean_inc(v_a_3079_);
lean_dec_ref_known(v___x_3078_, 1);
v___x_3080_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3071_, v_a_3079_);
return v___x_3080_;
}
else
{
lean_object* v_a_3081_; lean_object* v___x_3083_; uint8_t v_isShared_3084_; uint8_t v_isSharedCheck_3088_; 
lean_dec_ref(v_impl_3071_);
v_a_3081_ = lean_ctor_get(v___x_3078_, 0);
v_isSharedCheck_3088_ = !lean_is_exclusive(v___x_3078_);
if (v_isSharedCheck_3088_ == 0)
{
v___x_3083_ = v___x_3078_;
v_isShared_3084_ = v_isSharedCheck_3088_;
goto v_resetjp_3082_;
}
else
{
lean_inc(v_a_3081_);
lean_dec(v___x_3078_);
v___x_3083_ = lean_box(0);
v_isShared_3084_ = v_isSharedCheck_3088_;
goto v_resetjp_3082_;
}
v_resetjp_3082_:
{
lean_object* v___x_3086_; 
if (v_isShared_3084_ == 0)
{
v___x_3086_ = v___x_3083_;
goto v_reusejp_3085_;
}
else
{
lean_object* v_reuseFailAlloc_3087_; 
v_reuseFailAlloc_3087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3087_, 0, v_a_3081_);
v___x_3086_ = v_reuseFailAlloc_3087_;
goto v_reusejp_3085_;
}
v_reusejp_3085_:
{
return v___x_3086_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg___boxed(lean_object* v_impl_3089_, lean_object* v_a_3090_){
_start:
{
lean_object* v_res_3091_; 
v_res_3091_ = l_Lean_registerParametricAttribute___redArg(v_impl_3089_);
return v_res_3091_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute(lean_object* v_00_u03b1_3092_, lean_object* v_impl_3093_){
_start:
{
lean_object* v___x_3095_; 
v___x_3095_ = l_Lean_registerParametricAttribute___redArg(v_impl_3093_);
return v___x_3095_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___boxed(lean_object* v_00_u03b1_3096_, lean_object* v_impl_3097_, lean_object* v_a_3098_){
_start:
{
lean_object* v_res_3099_; 
v_res_3099_ = l_Lean_registerParametricAttribute(v_00_u03b1_3096_, v_impl_3097_);
return v_res_3099_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(lean_object* v_inst_3105_, lean_object* v_ext_3106_, uint8_t v_preserveOrder_3107_, lean_object* v_env_3108_, lean_object* v_decl_3109_){
_start:
{
lean_object* v___y_3111_; lean_object* v___x_3122_; lean_object* v___x_3123_; 
v___x_3122_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0));
v___x_3123_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3108_, v_decl_3109_);
if (lean_obj_tag(v___x_3123_) == 0)
{
lean_object* v_toEnvExtension_3124_; lean_object* v_asyncMode_3125_; lean_object* v___x_3126_; uint8_t v___x_3127_; lean_object* v___x_3128_; lean_object* v_snd_3129_; lean_object* v___x_3130_; 
lean_dec(v_inst_3105_);
v_toEnvExtension_3124_ = lean_ctor_get(v_ext_3106_, 0);
v_asyncMode_3125_ = lean_ctor_get(v_toEnvExtension_3124_, 2);
v___x_3126_ = lean_box(0);
v___x_3127_ = 0;
v___x_3128_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_3122_, v_ext_3106_, v_env_3108_, v_asyncMode_3125_, v___x_3126_, v___x_3127_);
v_snd_3129_ = lean_ctor_get(v___x_3128_, 1);
lean_inc(v_snd_3129_);
lean_dec(v___x_3128_);
v___x_3130_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_3129_, v_decl_3109_);
lean_dec(v_decl_3109_);
lean_dec(v_snd_3129_);
return v___x_3130_;
}
else
{
if (v_preserveOrder_3107_ == 0)
{
lean_object* v_val_3131_; uint8_t v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; uint8_t v___x_3136_; 
v_val_3131_ = lean_ctor_get(v___x_3123_, 0);
lean_inc(v_val_3131_);
lean_dec_ref_known(v___x_3123_, 1);
v___x_3132_ = 0;
v___x_3133_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3122_, v_ext_3106_, v_env_3108_, v_val_3131_, v___x_3132_);
lean_dec(v_val_3131_);
lean_dec_ref(v_env_3108_);
v___x_3134_ = lean_unsigned_to_nat(0u);
v___x_3135_ = lean_array_get_size(v___x_3133_);
v___x_3136_ = lean_nat_dec_lt(v___x_3134_, v___x_3135_);
if (v___x_3136_ == 0)
{
lean_object* v___x_3137_; 
lean_dec_ref(v___x_3133_);
lean_dec(v_decl_3109_);
lean_dec(v_inst_3105_);
v___x_3137_ = lean_box(0);
return v___x_3137_;
}
else
{
lean_object* v___x_3138_; lean_object* v___x_3139_; uint8_t v___x_3140_; 
v___x_3138_ = lean_unsigned_to_nat(1u);
v___x_3139_ = lean_nat_sub(v___x_3135_, v___x_3138_);
v___x_3140_ = lean_nat_dec_le(v___x_3134_, v___x_3139_);
if (v___x_3140_ == 0)
{
lean_object* v___x_3141_; 
lean_dec(v___x_3139_);
lean_dec_ref(v___x_3133_);
lean_dec(v_decl_3109_);
lean_dec(v_inst_3105_);
v___x_3141_ = lean_box(0);
return v___x_3141_;
}
else
{
lean_object* v___f_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; 
v___f_3142_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1));
v___x_3143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3143_, 0, v_decl_3109_);
lean_ctor_set(v___x_3143_, 1, v_inst_3105_);
v___x_3144_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2));
v___x_3145_ = l_Array_binSearchAux___redArg(v___f_3142_, v___x_3144_, v___x_3133_, v___x_3143_, v___x_3134_, v___x_3139_);
lean_dec_ref(v___x_3133_);
v___y_3111_ = v___x_3145_;
goto v___jp_3110_;
}
}
}
else
{
lean_object* v_val_3146_; uint8_t v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; 
lean_dec(v_inst_3105_);
v_val_3146_ = lean_ctor_get(v___x_3123_, 0);
lean_inc(v_val_3146_);
lean_dec_ref_known(v___x_3123_, 1);
v___x_3147_ = 0;
v___x_3148_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3122_, v_ext_3106_, v_env_3108_, v_val_3146_, v___x_3147_);
lean_dec(v_val_3146_);
lean_dec_ref(v_env_3108_);
v___x_3149_ = l_Lean_findByName_x3f___redArg(v___x_3148_, v_decl_3109_);
lean_dec(v_decl_3109_);
lean_dec_ref(v___x_3148_);
v___y_3111_ = v___x_3149_;
goto v___jp_3110_;
}
}
v___jp_3110_:
{
if (lean_obj_tag(v___y_3111_) == 0)
{
lean_object* v___x_3112_; 
v___x_3112_ = lean_box(0);
return v___x_3112_;
}
else
{
lean_object* v_val_3113_; lean_object* v___x_3115_; uint8_t v_isShared_3116_; uint8_t v_isSharedCheck_3121_; 
v_val_3113_ = lean_ctor_get(v___y_3111_, 0);
v_isSharedCheck_3121_ = !lean_is_exclusive(v___y_3111_);
if (v_isSharedCheck_3121_ == 0)
{
v___x_3115_ = v___y_3111_;
v_isShared_3116_ = v_isSharedCheck_3121_;
goto v_resetjp_3114_;
}
else
{
lean_inc(v_val_3113_);
lean_dec(v___y_3111_);
v___x_3115_ = lean_box(0);
v_isShared_3116_ = v_isSharedCheck_3121_;
goto v_resetjp_3114_;
}
v_resetjp_3114_:
{
lean_object* v_snd_3117_; lean_object* v___x_3119_; 
v_snd_3117_ = lean_ctor_get(v_val_3113_, 1);
lean_inc(v_snd_3117_);
lean_dec(v_val_3113_);
if (v_isShared_3116_ == 0)
{
lean_ctor_set(v___x_3115_, 0, v_snd_3117_);
v___x_3119_ = v___x_3115_;
goto v_reusejp_3118_;
}
else
{
lean_object* v_reuseFailAlloc_3120_; 
v_reuseFailAlloc_3120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3120_, 0, v_snd_3117_);
v___x_3119_ = v_reuseFailAlloc_3120_;
goto v_reusejp_3118_;
}
v_reusejp_3118_:
{
return v___x_3119_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___boxed(lean_object* v_inst_3150_, lean_object* v_ext_3151_, lean_object* v_preserveOrder_3152_, lean_object* v_env_3153_, lean_object* v_decl_3154_){
_start:
{
uint8_t v_preserveOrder_boxed_3155_; lean_object* v_res_3156_; 
v_preserveOrder_boxed_3155_ = lean_unbox(v_preserveOrder_3152_);
v_res_3156_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3150_, v_ext_3151_, v_preserveOrder_boxed_3155_, v_env_3153_, v_decl_3154_);
lean_dec_ref(v_ext_3151_);
return v_res_3156_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f(lean_object* v_00_u03b1_3157_, lean_object* v_inst_3158_, lean_object* v_ext_3159_, uint8_t v_preserveOrder_3160_, lean_object* v_env_3161_, lean_object* v_decl_3162_){
_start:
{
lean_object* v___x_3163_; 
v___x_3163_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3158_, v_ext_3159_, v_preserveOrder_3160_, v_env_3161_, v_decl_3162_);
return v___x_3163_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___boxed(lean_object* v_00_u03b1_3164_, lean_object* v_inst_3165_, lean_object* v_ext_3166_, lean_object* v_preserveOrder_3167_, lean_object* v_env_3168_, lean_object* v_decl_3169_){
_start:
{
uint8_t v_preserveOrder_boxed_3170_; lean_object* v_res_3171_; 
v_preserveOrder_boxed_3170_ = lean_unbox(v_preserveOrder_3167_);
v_res_3171_ = l_Lean_ParametricAttribute_getParamFromExt_x3f(v_00_u03b1_3164_, v_inst_3165_, v_ext_3166_, v_preserveOrder_boxed_3170_, v_env_3168_, v_decl_3169_);
lean_dec_ref(v_ext_3166_);
return v_res_3171_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object* v_inst_3172_, lean_object* v_attr_3173_, lean_object* v_env_3174_, lean_object* v_decl_3175_){
_start:
{
lean_object* v_ext_3176_; uint8_t v_preserveOrder_3177_; lean_object* v___x_3178_; 
v_ext_3176_ = lean_ctor_get(v_attr_3173_, 1);
v_preserveOrder_3177_ = lean_ctor_get_uint8(v_attr_3173_, sizeof(void*)*2);
v___x_3178_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3172_, v_ext_3176_, v_preserveOrder_3177_, v_env_3174_, v_decl_3175_);
return v___x_3178_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg___boxed(lean_object* v_inst_3179_, lean_object* v_attr_3180_, lean_object* v_env_3181_, lean_object* v_decl_3182_){
_start:
{
lean_object* v_res_3183_; 
v_res_3183_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v_inst_3179_, v_attr_3180_, v_env_3181_, v_decl_3182_);
lean_dec_ref(v_attr_3180_);
return v_res_3183_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f(lean_object* v_00_u03b1_3184_, lean_object* v_inst_3185_, lean_object* v_attr_3186_, lean_object* v_env_3187_, lean_object* v_decl_3188_){
_start:
{
lean_object* v___x_3189_; 
v___x_3189_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v_inst_3185_, v_attr_3186_, v_env_3187_, v_decl_3188_);
return v___x_3189_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___boxed(lean_object* v_00_u03b1_3190_, lean_object* v_inst_3191_, lean_object* v_attr_3192_, lean_object* v_env_3193_, lean_object* v_decl_3194_){
_start:
{
lean_object* v_res_3195_; 
v_res_3195_ = l_Lean_ParametricAttribute_getParam_x3f(v_00_u03b1_3190_, v_inst_3191_, v_attr_3192_, v_env_3193_, v_decl_3194_);
lean_dec_ref(v_attr_3192_);
return v_res_3195_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt___redArg(lean_object* v_ext_3200_, lean_object* v_attr_3201_, lean_object* v_env_3202_, lean_object* v_decl_3203_, lean_object* v_param_3204_){
_start:
{
lean_object* v___x_3205_; 
v___x_3205_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3202_, v_decl_3203_);
if (lean_obj_tag(v___x_3205_) == 0)
{
lean_object* v_toEnvExtension_3206_; lean_object* v_addEntryFn_3207_; lean_object* v_asyncMode_3208_; uint8_t v_logWrites_3209_; uint8_t v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; lean_object* v___x_3213_; lean_object* v_snd_3214_; lean_object* v___x_3216_; uint8_t v_isShared_3217_; uint8_t v_isSharedCheck_3249_; 
v_toEnvExtension_3206_ = lean_ctor_get(v_ext_3200_, 0);
lean_inc_ref(v_toEnvExtension_3206_);
v_addEntryFn_3207_ = lean_ctor_get(v_ext_3200_, 3);
lean_inc(v_addEntryFn_3207_);
v_asyncMode_3208_ = lean_ctor_get(v_toEnvExtension_3206_, 2);
lean_inc(v_asyncMode_3208_);
v_logWrites_3209_ = lean_ctor_get_uint8(v_toEnvExtension_3206_, sizeof(void*)*6);
v___x_3210_ = 0;
v___x_3211_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0));
v___x_3212_ = lean_box(0);
lean_inc_ref(v_env_3202_);
v___x_3213_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_3211_, v_ext_3200_, v_env_3202_, v_asyncMode_3208_, v___x_3212_, v___x_3210_);
lean_dec_ref(v_ext_3200_);
v_snd_3214_ = lean_ctor_get(v___x_3213_, 1);
v_isSharedCheck_3249_ = !lean_is_exclusive(v___x_3213_);
if (v_isSharedCheck_3249_ == 0)
{
lean_object* v_unused_3250_; 
v_unused_3250_ = lean_ctor_get(v___x_3213_, 0);
lean_dec(v_unused_3250_);
v___x_3216_ = v___x_3213_;
v_isShared_3217_ = v_isSharedCheck_3249_;
goto v_resetjp_3215_;
}
else
{
lean_inc(v_snd_3214_);
lean_dec(v___x_3213_);
v___x_3216_ = lean_box(0);
v_isShared_3217_ = v_isSharedCheck_3249_;
goto v_resetjp_3215_;
}
v_resetjp_3215_:
{
lean_object* v___x_3218_; 
v___x_3218_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_3214_, v_decl_3203_);
lean_dec(v_snd_3214_);
if (lean_obj_tag(v___x_3218_) == 0)
{
lean_object* v___x_3220_; 
lean_dec_ref(v_attr_3201_);
if (v_isShared_3217_ == 0)
{
lean_ctor_set(v___x_3216_, 1, v_param_3204_);
lean_ctor_set(v___x_3216_, 0, v_decl_3203_);
v___x_3220_ = v___x_3216_;
goto v_reusejp_3219_;
}
else
{
lean_object* v_reuseFailAlloc_3228_; 
v_reuseFailAlloc_3228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3228_, 0, v_decl_3203_);
lean_ctor_set(v_reuseFailAlloc_3228_, 1, v_param_3204_);
v___x_3220_ = v_reuseFailAlloc_3228_;
goto v_reusejp_3219_;
}
v_reusejp_3219_:
{
lean_object* v___f_3221_; uint8_t v___x_3222_; 
v___f_3221_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3221_, 0, v_addEntryFn_3207_);
lean_closure_set(v___f_3221_, 1, v___x_3220_);
v___x_3222_ = 1;
if (v_logWrites_3209_ == 0)
{
lean_object* v___x_3223_; lean_object* v___x_3224_; 
v___x_3223_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3206_, v_env_3202_, v___f_3221_, v_asyncMode_3208_, v___x_3212_, v___x_3222_);
lean_dec(v_asyncMode_3208_);
v___x_3224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3224_, 0, v___x_3223_);
return v___x_3224_;
}
else
{
lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; 
lean_inc_ref(v_toEnvExtension_3206_);
v___x_3225_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3206_, v_env_3202_);
lean_dec_ref(v_env_3202_);
v___x_3226_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3206_, v___x_3225_, v___f_3221_, v_asyncMode_3208_, v___x_3212_, v___x_3222_);
lean_dec(v_asyncMode_3208_);
v___x_3227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3227_, 0, v___x_3226_);
return v___x_3227_;
}
}
}
else
{
lean_object* v___x_3230_; uint8_t v_isShared_3231_; uint8_t v_isSharedCheck_3247_; 
lean_del_object(v___x_3216_);
lean_dec(v_asyncMode_3208_);
lean_dec(v_addEntryFn_3207_);
lean_dec_ref(v_toEnvExtension_3206_);
lean_dec(v_param_3204_);
lean_dec_ref(v_env_3202_);
v_isSharedCheck_3247_ = !lean_is_exclusive(v___x_3218_);
if (v_isSharedCheck_3247_ == 0)
{
lean_object* v_unused_3248_; 
v_unused_3248_ = lean_ctor_get(v___x_3218_, 0);
lean_dec(v_unused_3248_);
v___x_3230_ = v___x_3218_;
v_isShared_3231_ = v_isSharedCheck_3247_;
goto v_resetjp_3229_;
}
else
{
lean_dec(v___x_3218_);
v___x_3230_ = lean_box(0);
v_isShared_3231_ = v_isSharedCheck_3247_;
goto v_resetjp_3229_;
}
v_resetjp_3229_:
{
lean_object* v_toAttributeImplCore_3232_; lean_object* v_name_3233_; uint8_t v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3245_; 
v_toAttributeImplCore_3232_ = lean_ctor_get(v_attr_3201_, 0);
lean_inc_ref(v_toAttributeImplCore_3232_);
lean_dec_ref(v_attr_3201_);
v_name_3233_ = lean_ctor_get(v_toAttributeImplCore_3232_, 1);
lean_inc(v_name_3233_);
lean_dec_ref(v_toAttributeImplCore_3232_);
v___x_3234_ = 1;
v___x_3235_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0));
v___x_3236_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3233_, v___x_3234_);
v___x_3237_ = lean_string_append(v___x_3235_, v___x_3236_);
lean_dec_ref(v___x_3236_);
v___x_3238_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1));
v___x_3239_ = lean_string_append(v___x_3237_, v___x_3238_);
v___x_3240_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3203_, v___x_3234_);
v___x_3241_ = lean_string_append(v___x_3239_, v___x_3240_);
lean_dec_ref(v___x_3240_);
v___x_3242_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__2));
v___x_3243_ = lean_string_append(v___x_3241_, v___x_3242_);
if (v_isShared_3231_ == 0)
{
lean_ctor_set_tag(v___x_3230_, 0);
lean_ctor_set(v___x_3230_, 0, v___x_3243_);
v___x_3245_ = v___x_3230_;
goto v_reusejp_3244_;
}
else
{
lean_object* v_reuseFailAlloc_3246_; 
v_reuseFailAlloc_3246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3246_, 0, v___x_3243_);
v___x_3245_ = v_reuseFailAlloc_3246_;
goto v_reusejp_3244_;
}
v_reusejp_3244_:
{
return v___x_3245_;
}
}
}
}
}
else
{
lean_object* v___x_3252_; uint8_t v_isShared_3253_; uint8_t v_isSharedCheck_3269_; 
lean_dec(v_param_3204_);
lean_dec_ref(v_env_3202_);
lean_dec_ref(v_ext_3200_);
v_isSharedCheck_3269_ = !lean_is_exclusive(v___x_3205_);
if (v_isSharedCheck_3269_ == 0)
{
lean_object* v_unused_3270_; 
v_unused_3270_ = lean_ctor_get(v___x_3205_, 0);
lean_dec(v_unused_3270_);
v___x_3252_ = v___x_3205_;
v_isShared_3253_ = v_isSharedCheck_3269_;
goto v_resetjp_3251_;
}
else
{
lean_dec(v___x_3205_);
v___x_3252_ = lean_box(0);
v_isShared_3253_ = v_isSharedCheck_3269_;
goto v_resetjp_3251_;
}
v_resetjp_3251_:
{
lean_object* v_toAttributeImplCore_3254_; lean_object* v_name_3255_; uint8_t v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3267_; 
v_toAttributeImplCore_3254_ = lean_ctor_get(v_attr_3201_, 0);
lean_inc_ref(v_toAttributeImplCore_3254_);
lean_dec_ref(v_attr_3201_);
v_name_3255_ = lean_ctor_get(v_toAttributeImplCore_3254_, 1);
lean_inc(v_name_3255_);
lean_dec_ref(v_toAttributeImplCore_3254_);
v___x_3256_ = 1;
v___x_3257_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0));
v___x_3258_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3255_, v___x_3256_);
v___x_3259_ = lean_string_append(v___x_3257_, v___x_3258_);
lean_dec_ref(v___x_3258_);
v___x_3260_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1));
v___x_3261_ = lean_string_append(v___x_3259_, v___x_3260_);
v___x_3262_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3203_, v___x_3256_);
v___x_3263_ = lean_string_append(v___x_3261_, v___x_3262_);
lean_dec_ref(v___x_3262_);
v___x_3264_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__3));
v___x_3265_ = lean_string_append(v___x_3263_, v___x_3264_);
if (v_isShared_3253_ == 0)
{
lean_ctor_set_tag(v___x_3252_, 0);
lean_ctor_set(v___x_3252_, 0, v___x_3265_);
v___x_3267_ = v___x_3252_;
goto v_reusejp_3266_;
}
else
{
lean_object* v_reuseFailAlloc_3268_; 
v_reuseFailAlloc_3268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3268_, 0, v___x_3265_);
v___x_3267_ = v_reuseFailAlloc_3268_;
goto v_reusejp_3266_;
}
v_reusejp_3266_:
{
return v___x_3267_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt(lean_object* v_00_u03b1_3271_, lean_object* v_ext_3272_, lean_object* v_attr_3273_, lean_object* v_env_3274_, lean_object* v_decl_3275_, lean_object* v_param_3276_){
_start:
{
lean_object* v___x_3277_; 
v___x_3277_ = l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3272_, v_attr_3273_, v_env_3274_, v_decl_3275_, v_param_3276_);
return v___x_3277_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam___redArg(lean_object* v_attr_3278_, lean_object* v_env_3279_, lean_object* v_decl_3280_, lean_object* v_param_3281_){
_start:
{
lean_object* v_attr_3282_; lean_object* v_ext_3283_; lean_object* v___x_3284_; 
v_attr_3282_ = lean_ctor_get(v_attr_3278_, 0);
lean_inc_ref(v_attr_3282_);
v_ext_3283_ = lean_ctor_get(v_attr_3278_, 1);
lean_inc_ref(v_ext_3283_);
lean_dec_ref(v_attr_3278_);
v___x_3284_ = l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3283_, v_attr_3282_, v_env_3279_, v_decl_3280_, v_param_3281_);
return v___x_3284_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam(lean_object* v_00_u03b1_3285_, lean_object* v_attr_3286_, lean_object* v_env_3287_, lean_object* v_decl_3288_, lean_object* v_param_3289_){
_start:
{
lean_object* v___x_3290_; 
v___x_3290_ = l_Lean_ParametricAttribute_setParam___redArg(v_attr_3286_, v_env_3287_, v_decl_3288_, v_param_3289_);
return v___x_3290_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(lean_object* v_x_3291_, lean_object* v___y_3292_){
_start:
{
lean_object* v___x_3294_; lean_object* v___x_3295_; 
v___x_3294_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_3295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3295_, 0, v___x_3294_);
return v___x_3295_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0___boxed(lean_object* v_x_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_){
_start:
{
lean_object* v_res_3299_; 
v_res_3299_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(v_x_3296_, v___y_3297_);
lean_dec_ref(v___y_3297_);
lean_dec_ref(v_x_3296_);
return v_res_3299_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(lean_object* v_s_3300_, lean_object* v_x_3301_){
_start:
{
lean_inc(v_s_3300_);
return v_s_3300_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1___boxed(lean_object* v_s_3302_, lean_object* v_x_3303_){
_start:
{
lean_object* v_res_3304_; 
v_res_3304_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(v_s_3302_, v_x_3303_);
lean_dec_ref(v_x_3303_);
lean_dec(v_s_3302_);
return v_res_3304_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(lean_object* v_x_3305_, lean_object* v_x_3306_){
_start:
{
lean_object* v___x_3307_; 
v___x_3307_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1));
return v___x_3307_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2___boxed(lean_object* v_x_3308_, lean_object* v_x_3309_){
_start:
{
lean_object* v_res_3310_; 
v_res_3310_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(v_x_3308_, v_x_3309_);
lean_dec(v_x_3309_);
lean_dec_ref(v_x_3308_);
return v_res_3310_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3(void){
_start:
{
lean_object* v___f_3314_; lean_object* v___f_3315_; lean_object* v___f_3316_; lean_object* v___f_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; 
v___f_3314_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__3));
v___f_3315_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__2));
v___f_3316_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__1));
v___f_3317_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__0));
v___x_3318_ = lean_box(0);
v___x_3319_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_3320_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3320_, 0, v___x_3319_);
lean_ctor_set(v___x_3320_, 1, v___x_3318_);
lean_ctor_set(v___x_3320_, 2, v___f_3317_);
lean_ctor_set(v___x_3320_, 3, v___f_3316_);
lean_ctor_set(v___x_3320_, 4, v___f_3315_);
lean_ctor_set(v___x_3320_, 5, v___f_3314_);
return v___x_3320_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; 
v___x_3321_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3, &l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3_once, _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3);
v___x_3322_ = lean_box(0);
v___x_3323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3323_, 0, v___x_3322_);
lean_ctor_set(v___x_3323_, 1, v___x_3321_);
return v___x_3323_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg(){
_start:
{
lean_object* v___x_3325_; 
v___x_3325_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4, &l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4_once, _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4);
return v___x_3325_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___boxed(lean_object* v___dummy_3326_){
_start:
{
lean_object* v_res_3327_; 
v_res_3327_ = l_Lean_instInhabitedEnumAttributes_default___redArg();
return v_res_3327_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___closed__0(void){
_start:
{
lean_object* v___x_3328_; 
v___x_3328_ = l_Lean_instInhabitedEnumAttributes_default___redArg();
return v___x_3328_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default(lean_object* v_00_u03b1_3329_){
_start:
{
lean_object* v___x_3330_; 
v___x_3330_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg(){
_start:
{
lean_object* v___x_3332_; 
v___x_3332_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3332_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg___boxed(lean_object* v___dummy_3333_){
_start:
{
lean_object* v_res_3334_; 
v_res_3334_ = l_Lean_instInhabitedEnumAttributes___redArg();
return v_res_3334_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes(lean_object* v_a_3335_){
_start:
{
lean_object* v___x_3336_; 
v___x_3336_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3336_;
}
}
static lean_object* _init_l_Lean_registerEnumAttributes___auto__1(void){
_start:
{
lean_object* v___x_3337_; 
v___x_3337_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_3337_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0(lean_object* v_x_3338_){
_start:
{
lean_object* v___x_3339_; 
v___x_3339_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
return v___x_3339_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0___boxed(lean_object* v_x_3340_){
_start:
{
lean_object* v_res_3341_; 
v_res_3341_ = l_Lean_registerEnumAttributes___redArg___lam__0(v_x_3340_);
lean_dec(v_x_3340_);
return v_res_3341_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(lean_object* v_newState_3342_, lean_object* v_x_3343_, lean_object* v_x_3344_){
_start:
{
if (lean_obj_tag(v_x_3344_) == 0)
{
return v_x_3343_;
}
else
{
lean_object* v_head_3345_; lean_object* v_tail_3346_; lean_object* v___x_3347_; 
v_head_3345_ = lean_ctor_get(v_x_3344_, 0);
lean_inc(v_head_3345_);
v_tail_3346_ = lean_ctor_get(v_x_3344_, 1);
lean_inc(v_tail_3346_);
lean_dec_ref_known(v_x_3344_, 2);
v___x_3347_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_newState_3342_, v_head_3345_);
if (lean_obj_tag(v___x_3347_) == 0)
{
lean_dec(v_head_3345_);
v_x_3344_ = v_tail_3346_;
goto _start;
}
else
{
lean_object* v_val_3349_; lean_object* v___x_3350_; 
v_val_3349_ = lean_ctor_get(v___x_3347_, 0);
lean_inc(v_val_3349_);
lean_dec_ref_known(v___x_3347_, 1);
v___x_3350_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_head_3345_, v_val_3349_, v_x_3343_);
v_x_3343_ = v___x_3350_;
v_x_3344_ = v_tail_3346_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg___boxed(lean_object* v_newState_3352_, lean_object* v_x_3353_, lean_object* v_x_3354_){
_start:
{
lean_object* v_res_3355_; 
v_res_3355_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3352_, v_x_3353_, v_x_3354_);
lean_dec(v_newState_3352_);
return v_res_3355_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1(lean_object* v_x_3356_, lean_object* v_newState_3357_, lean_object* v_consts_3358_, lean_object* v_st_3359_){
_start:
{
lean_object* v___x_3360_; 
v___x_3360_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3357_, v_st_3359_, v_consts_3358_);
return v___x_3360_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1___boxed(lean_object* v_x_3361_, lean_object* v_newState_3362_, lean_object* v_consts_3363_, lean_object* v_st_3364_){
_start:
{
lean_object* v_res_3365_; 
v_res_3365_ = l_Lean_registerEnumAttributes___redArg___lam__1(v_x_3361_, v_newState_3362_, v_consts_3363_, v_st_3364_);
lean_dec(v_newState_3362_);
lean_dec(v_x_3361_);
return v_res_3365_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2(lean_object* v_s_3375_){
_start:
{
lean_object* v___x_3376_; lean_object* v___y_3378_; 
v___x_3376_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___lam__2___closed__3));
if (lean_obj_tag(v_s_3375_) == 0)
{
lean_object* v_size_3382_; 
v_size_3382_ = lean_ctor_get(v_s_3375_, 0);
v___y_3378_ = v_size_3382_;
goto v___jp_3377_;
}
else
{
lean_object* v___x_3383_; 
v___x_3383_ = lean_unsigned_to_nat(0u);
v___y_3378_ = v___x_3383_;
goto v___jp_3377_;
}
v___jp_3377_:
{
lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; 
v___x_3379_ = l_Nat_reprFast(v___y_3378_);
v___x_3380_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3380_, 0, v___x_3379_);
v___x_3381_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3381_, 0, v___x_3376_);
lean_ctor_set(v___x_3381_, 1, v___x_3380_);
return v___x_3381_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2___boxed(lean_object* v_s_3384_){
_start:
{
lean_object* v_res_3385_; 
v_res_3385_ = l_Lean_registerEnumAttributes___redArg___lam__2(v_s_3384_);
lean_dec(v_s_3384_);
return v_res_3385_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(lean_object* v_env_3386_, lean_object* v_as_3387_, size_t v_i_3388_, size_t v_stop_3389_, lean_object* v_b_3390_){
_start:
{
lean_object* v___y_3392_; uint8_t v___x_3396_; 
v___x_3396_ = lean_usize_dec_eq(v_i_3388_, v_stop_3389_);
if (v___x_3396_ == 0)
{
lean_object* v___x_3397_; lean_object* v_fst_3398_; uint8_t v___x_3399_; lean_object* v___x_3400_; uint8_t v___x_3401_; 
v___x_3397_ = lean_array_uget_borrowed(v_as_3387_, v_i_3388_);
v_fst_3398_ = lean_ctor_get(v___x_3397_, 0);
v___x_3399_ = 1;
lean_inc_ref(v_env_3386_);
v___x_3400_ = l_Lean_Environment_setExporting(v_env_3386_, v___x_3399_);
lean_inc(v_fst_3398_);
v___x_3401_ = l_Lean_Environment_contains(v___x_3400_, v_fst_3398_, v___x_3399_);
if (v___x_3401_ == 0)
{
v___y_3392_ = v_b_3390_;
goto v___jp_3391_;
}
else
{
lean_object* v___x_3402_; 
lean_inc(v___x_3397_);
v___x_3402_ = lean_array_push(v_b_3390_, v___x_3397_);
v___y_3392_ = v___x_3402_;
goto v___jp_3391_;
}
}
else
{
lean_dec_ref(v_env_3386_);
return v_b_3390_;
}
v___jp_3391_:
{
size_t v___x_3393_; size_t v___x_3394_; 
v___x_3393_ = ((size_t)1ULL);
v___x_3394_ = lean_usize_add(v_i_3388_, v___x_3393_);
v_i_3388_ = v___x_3394_;
v_b_3390_ = v___y_3392_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg___boxed(lean_object* v_env_3403_, lean_object* v_as_3404_, lean_object* v_i_3405_, lean_object* v_stop_3406_, lean_object* v_b_3407_){
_start:
{
size_t v_i_boxed_3408_; size_t v_stop_boxed_3409_; lean_object* v_res_3410_; 
v_i_boxed_3408_ = lean_unbox_usize(v_i_3405_);
lean_dec(v_i_3405_);
v_stop_boxed_3409_ = lean_unbox_usize(v_stop_3406_);
lean_dec(v_stop_3406_);
v_res_3410_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3403_, v_as_3404_, v_i_boxed_3408_, v_stop_boxed_3409_, v_b_3407_);
lean_dec_ref(v_as_3404_);
return v_res_3410_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3(lean_object* v_env_3411_, lean_object* v_m_3412_){
_start:
{
lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___y_3416_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___y_3427_; lean_object* v___y_3428_; uint8_t v___x_3430_; 
v___x_3413_ = lean_unsigned_to_nat(0u);
v___x_3414_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_3424_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v___x_3414_, v_m_3412_);
v___x_3425_ = lean_array_get_size(v___x_3424_);
v___x_3430_ = lean_nat_dec_eq(v___x_3425_, v___x_3413_);
if (v___x_3430_ == 0)
{
lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___y_3434_; uint8_t v___x_3436_; 
v___x_3431_ = lean_unsigned_to_nat(1u);
v___x_3432_ = lean_nat_sub(v___x_3425_, v___x_3431_);
v___x_3436_ = lean_nat_dec_le(v___x_3413_, v___x_3432_);
if (v___x_3436_ == 0)
{
lean_inc(v___x_3432_);
v___y_3434_ = v___x_3432_;
goto v___jp_3433_;
}
else
{
v___y_3434_ = v___x_3413_;
goto v___jp_3433_;
}
v___jp_3433_:
{
uint8_t v___x_3435_; 
v___x_3435_ = lean_nat_dec_le(v___y_3434_, v___x_3432_);
if (v___x_3435_ == 0)
{
lean_dec(v___x_3432_);
lean_inc(v___y_3434_);
v___y_3427_ = v___y_3434_;
v___y_3428_ = v___y_3434_;
goto v___jp_3426_;
}
else
{
v___y_3427_ = v___y_3434_;
v___y_3428_ = v___x_3432_;
goto v___jp_3426_;
}
}
}
else
{
v___y_3416_ = v___x_3424_;
goto v___jp_3415_;
}
v___jp_3415_:
{
lean_object* v___x_3417_; uint8_t v___x_3418_; 
v___x_3417_ = lean_array_get_size(v___y_3416_);
v___x_3418_ = lean_nat_dec_lt(v___x_3413_, v___x_3417_);
if (v___x_3418_ == 0)
{
lean_object* v___x_3419_; 
lean_dec_ref(v_env_3411_);
v___x_3419_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3419_, 0, v___x_3414_);
lean_ctor_set(v___x_3419_, 1, v___x_3414_);
lean_ctor_set(v___x_3419_, 2, v___y_3416_);
return v___x_3419_;
}
else
{
size_t v___x_3420_; size_t v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; 
v___x_3420_ = ((size_t)0ULL);
v___x_3421_ = lean_usize_of_nat(v___x_3417_);
v___x_3422_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3411_, v___y_3416_, v___x_3420_, v___x_3421_, v___x_3414_);
lean_inc_ref(v___x_3422_);
v___x_3423_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3423_, 0, v___x_3422_);
lean_ctor_set(v___x_3423_, 1, v___x_3422_);
lean_ctor_set(v___x_3423_, 2, v___y_3416_);
return v___x_3423_;
}
}
v___jp_3426_:
{
lean_object* v___x_3429_; 
v___x_3429_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v___x_3425_, v___x_3424_, v___y_3427_, v___y_3428_);
lean_dec(v___y_3428_);
v___y_3416_ = v___x_3429_;
goto v___jp_3415_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3___boxed(lean_object* v_env_3437_, lean_object* v_m_3438_){
_start:
{
lean_object* v_res_3439_; 
v_res_3439_ = l_Lean_registerEnumAttributes___redArg___lam__3(v_env_3437_, v_m_3438_);
lean_dec(v_m_3438_);
return v_res_3439_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__4(lean_object* v_s_3440_, lean_object* v_p_3441_){
_start:
{
lean_object* v_fst_3442_; lean_object* v_snd_3443_; lean_object* v___x_3444_; 
v_fst_3442_ = lean_ctor_get(v_p_3441_, 0);
lean_inc(v_fst_3442_);
v_snd_3443_ = lean_ctor_get(v_p_3441_, 1);
lean_inc(v_snd_3443_);
lean_dec_ref(v_p_3441_);
v___x_3444_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_3442_, v_snd_3443_, v_s_3440_);
return v___x_3444_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6(lean_object* v___x_3445_, lean_object* v_x_3446_, lean_object* v_x_3447_){
_start:
{
lean_object* v___x_3449_; 
v___x_3449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3449_, 0, v___x_3445_);
return v___x_3449_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6___boxed(lean_object* v___x_3450_, lean_object* v_x_3451_, lean_object* v_x_3452_, lean_object* v___y_3453_){
_start:
{
lean_object* v_res_3454_; 
v_res_3454_ = l_Lean_registerEnumAttributes___redArg___lam__6(v___x_3450_, v_x_3451_, v_x_3452_);
lean_dec_ref(v_x_3452_);
lean_dec_ref(v_x_3451_);
return v_res_3454_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3(lean_object* v_as_3455_){
_start:
{
if (lean_obj_tag(v_as_3455_) == 0)
{
lean_object* v___x_3457_; lean_object* v___x_3458_; 
v___x_3457_ = lean_box(0);
v___x_3458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3458_, 0, v___x_3457_);
return v___x_3458_;
}
else
{
lean_object* v_head_3459_; lean_object* v_tail_3460_; lean_object* v___x_3461_; 
v_head_3459_ = lean_ctor_get(v_as_3455_, 0);
lean_inc(v_head_3459_);
v_tail_3460_ = lean_ctor_get(v_as_3455_, 1);
lean_inc(v_tail_3460_);
lean_dec_ref_known(v_as_3455_, 2);
v___x_3461_ = l_Lean_registerBuiltinAttribute(v_head_3459_);
if (lean_obj_tag(v___x_3461_) == 0)
{
lean_dec_ref_known(v___x_3461_, 1);
v_as_3455_ = v_tail_3460_;
goto _start;
}
else
{
lean_dec(v_tail_3460_);
return v___x_3461_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3___boxed(lean_object* v_as_3463_, lean_object* v___y_3464_){
_start:
{
lean_object* v_res_3465_; 
v_res_3465_ = l_List_forM___at___00Lean_registerEnumAttributes_spec__3(v_as_3463_);
return v_res_3465_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(lean_object* v_addEntryFn_3466_, lean_object* v___x_3467_, lean_object* v_s_3468_){
_start:
{
lean_object* v_importedEntries_3469_; lean_object* v_state_3470_; lean_object* v___x_3472_; uint8_t v_isShared_3473_; uint8_t v_isSharedCheck_3478_; 
v_importedEntries_3469_ = lean_ctor_get(v_s_3468_, 0);
v_state_3470_ = lean_ctor_get(v_s_3468_, 1);
v_isSharedCheck_3478_ = !lean_is_exclusive(v_s_3468_);
if (v_isSharedCheck_3478_ == 0)
{
v___x_3472_ = v_s_3468_;
v_isShared_3473_ = v_isSharedCheck_3478_;
goto v_resetjp_3471_;
}
else
{
lean_inc(v_state_3470_);
lean_inc(v_importedEntries_3469_);
lean_dec(v_s_3468_);
v___x_3472_ = lean_box(0);
v_isShared_3473_ = v_isSharedCheck_3478_;
goto v_resetjp_3471_;
}
v_resetjp_3471_:
{
lean_object* v_state_3474_; lean_object* v___x_3476_; 
v_state_3474_ = lean_apply_2(v_addEntryFn_3466_, v_state_3470_, v___x_3467_);
if (v_isShared_3473_ == 0)
{
lean_ctor_set(v___x_3472_, 1, v_state_3474_);
v___x_3476_ = v___x_3472_;
goto v_reusejp_3475_;
}
else
{
lean_object* v_reuseFailAlloc_3477_; 
v_reuseFailAlloc_3477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3477_, 0, v_importedEntries_3469_);
lean_ctor_set(v_reuseFailAlloc_3477_, 1, v_state_3474_);
v___x_3476_ = v_reuseFailAlloc_3477_;
goto v_reusejp_3475_;
}
v_reusejp_3475_:
{
return v___x_3476_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(lean_object* v_validate_3479_, lean_object* v_snd_3480_, lean_object* v_a_3481_, lean_object* v_fst_3482_, lean_object* v_decl_3483_, lean_object* v_stx_3484_, uint8_t v_kind_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_){
_start:
{
lean_object* v___y_3490_; lean_object* v___y_3491_; lean_object* v_nextMacroScope_3492_; lean_object* v_ngen_3493_; lean_object* v_auxDeclNGen_3494_; lean_object* v_traceState_3495_; lean_object* v_recordedDeps_3496_; lean_object* v_messages_3497_; lean_object* v_infoState_3498_; lean_object* v_snapshotTasks_3499_; lean_object* v___y_3500_; lean_object* v___y_3506_; lean_object* v___y_3507_; lean_object* v___x_3535_; 
v___x_3535_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_3484_, v___y_3486_, v___y_3487_);
if (lean_obj_tag(v___x_3535_) == 0)
{
uint8_t v___x_3536_; uint8_t v___x_3537_; 
lean_dec_ref_known(v___x_3535_, 1);
v___x_3536_ = 0;
v___x_3537_ = l_Lean_instBEqAttributeKind_beq(v_kind_3485_, v___x_3536_);
if (v___x_3537_ == 0)
{
lean_object* v___x_3538_; 
lean_dec(v_decl_3483_);
lean_dec_ref(v_a_3481_);
lean_dec(v_snd_3480_);
lean_dec_ref(v_validate_3479_);
v___x_3538_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_fst_3482_, v_kind_3485_, v___y_3486_, v___y_3487_);
return v___x_3538_;
}
else
{
goto v___jp_3530_;
}
}
else
{
lean_dec(v_decl_3483_);
lean_dec(v_fst_3482_);
lean_dec_ref(v_a_3481_);
lean_dec(v_snd_3480_);
lean_dec_ref(v_validate_3479_);
return v___x_3535_;
}
v___jp_3489_:
{
lean_object* v___x_3501_; lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; 
v___x_3501_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_3502_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3502_, 0, v___y_3500_);
lean_ctor_set(v___x_3502_, 1, v_nextMacroScope_3492_);
lean_ctor_set(v___x_3502_, 2, v_ngen_3493_);
lean_ctor_set(v___x_3502_, 3, v_auxDeclNGen_3494_);
lean_ctor_set(v___x_3502_, 4, v_traceState_3495_);
lean_ctor_set(v___x_3502_, 5, v___x_3501_);
lean_ctor_set(v___x_3502_, 6, v_recordedDeps_3496_);
lean_ctor_set(v___x_3502_, 7, v_messages_3497_);
lean_ctor_set(v___x_3502_, 8, v_infoState_3498_);
lean_ctor_set(v___x_3502_, 9, v_snapshotTasks_3499_);
v___x_3503_ = lean_st_ref_put(v___y_3491_, v___x_3502_);
v___x_3504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3504_, 0, v___y_3490_);
return v___x_3504_;
}
v___jp_3505_:
{
lean_object* v___x_3508_; 
lean_inc(v___y_3507_);
lean_inc_ref(v___y_3506_);
lean_inc(v_snd_3480_);
lean_inc(v_decl_3483_);
v___x_3508_ = lean_apply_5(v_validate_3479_, v_decl_3483_, v_snd_3480_, v___y_3506_, v___y_3507_, lean_box(0));
if (lean_obj_tag(v___x_3508_) == 0)
{
lean_object* v___x_3509_; lean_object* v_toEnvExtension_3510_; lean_object* v_env_3511_; lean_object* v_nextMacroScope_3512_; lean_object* v_ngen_3513_; lean_object* v_auxDeclNGen_3514_; lean_object* v_traceState_3515_; lean_object* v_recordedDeps_3516_; lean_object* v_messages_3517_; lean_object* v_infoState_3518_; lean_object* v_snapshotTasks_3519_; lean_object* v_addEntryFn_3520_; lean_object* v_asyncMode_3521_; uint8_t v_logWrites_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; lean_object* v___f_3525_; uint8_t v___x_3526_; 
lean_dec_ref_known(v___x_3508_, 1);
v___x_3509_ = lean_st_ref_take(v___y_3507_);
v_toEnvExtension_3510_ = lean_ctor_get(v_a_3481_, 0);
lean_inc_ref(v_toEnvExtension_3510_);
v_env_3511_ = lean_ctor_get(v___x_3509_, 0);
lean_inc_ref(v_env_3511_);
v_nextMacroScope_3512_ = lean_ctor_get(v___x_3509_, 1);
lean_inc(v_nextMacroScope_3512_);
v_ngen_3513_ = lean_ctor_get(v___x_3509_, 2);
lean_inc_ref(v_ngen_3513_);
v_auxDeclNGen_3514_ = lean_ctor_get(v___x_3509_, 3);
lean_inc_ref(v_auxDeclNGen_3514_);
v_traceState_3515_ = lean_ctor_get(v___x_3509_, 4);
lean_inc_ref(v_traceState_3515_);
v_recordedDeps_3516_ = lean_ctor_get(v___x_3509_, 6);
lean_inc_ref(v_recordedDeps_3516_);
v_messages_3517_ = lean_ctor_get(v___x_3509_, 7);
lean_inc_ref(v_messages_3517_);
v_infoState_3518_ = lean_ctor_get(v___x_3509_, 8);
lean_inc_ref(v_infoState_3518_);
v_snapshotTasks_3519_ = lean_ctor_get(v___x_3509_, 9);
lean_inc_ref(v_snapshotTasks_3519_);
lean_dec(v___x_3509_);
v_addEntryFn_3520_ = lean_ctor_get(v_a_3481_, 3);
lean_inc(v_addEntryFn_3520_);
lean_dec_ref(v_a_3481_);
v_asyncMode_3521_ = lean_ctor_get(v_toEnvExtension_3510_, 2);
lean_inc(v_asyncMode_3521_);
v_logWrites_3522_ = lean_ctor_get_uint8(v_toEnvExtension_3510_, sizeof(void*)*6);
v___x_3523_ = lean_box(0);
lean_inc(v_decl_3483_);
v___x_3524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3524_, 0, v_decl_3483_);
lean_ctor_set(v___x_3524_, 1, v_snd_3480_);
v___f_3525_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3525_, 0, v_addEntryFn_3520_);
lean_closure_set(v___f_3525_, 1, v___x_3524_);
v___x_3526_ = 1;
if (v_logWrites_3522_ == 0)
{
lean_object* v___x_3527_; 
v___x_3527_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3510_, v_env_3511_, v___f_3525_, v_asyncMode_3521_, v_decl_3483_, v___x_3526_);
lean_dec(v_asyncMode_3521_);
v___y_3490_ = v___x_3523_;
v___y_3491_ = v___y_3507_;
v_nextMacroScope_3492_ = v_nextMacroScope_3512_;
v_ngen_3493_ = v_ngen_3513_;
v_auxDeclNGen_3494_ = v_auxDeclNGen_3514_;
v_traceState_3495_ = v_traceState_3515_;
v_recordedDeps_3496_ = v_recordedDeps_3516_;
v_messages_3497_ = v_messages_3517_;
v_infoState_3498_ = v_infoState_3518_;
v_snapshotTasks_3499_ = v_snapshotTasks_3519_;
v___y_3500_ = v___x_3527_;
goto v___jp_3489_;
}
else
{
lean_object* v___x_3528_; lean_object* v___x_3529_; 
lean_inc_ref(v_toEnvExtension_3510_);
v___x_3528_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3510_, v_env_3511_);
lean_dec_ref(v_env_3511_);
v___x_3529_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3510_, v___x_3528_, v___f_3525_, v_asyncMode_3521_, v_decl_3483_, v___x_3526_);
lean_dec(v_asyncMode_3521_);
v___y_3490_ = v___x_3523_;
v___y_3491_ = v___y_3507_;
v_nextMacroScope_3492_ = v_nextMacroScope_3512_;
v_ngen_3493_ = v_ngen_3513_;
v_auxDeclNGen_3494_ = v_auxDeclNGen_3514_;
v_traceState_3495_ = v_traceState_3515_;
v_recordedDeps_3496_ = v_recordedDeps_3516_;
v_messages_3497_ = v_messages_3517_;
v_infoState_3498_ = v_infoState_3518_;
v_snapshotTasks_3499_ = v_snapshotTasks_3519_;
v___y_3500_ = v___x_3529_;
goto v___jp_3489_;
}
}
else
{
lean_dec(v_decl_3483_);
lean_dec_ref(v_a_3481_);
lean_dec(v_snd_3480_);
return v___x_3508_;
}
}
v___jp_3530_:
{
lean_object* v___x_3531_; lean_object* v_env_3532_; lean_object* v___x_3533_; 
v___x_3531_ = lean_st_ref_get(v___y_3487_);
v_env_3532_ = lean_ctor_get(v___x_3531_, 0);
lean_inc_ref(v_env_3532_);
lean_dec(v___x_3531_);
v___x_3533_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3532_, v_decl_3483_);
lean_dec_ref(v_env_3532_);
if (lean_obj_tag(v___x_3533_) == 0)
{
lean_dec(v_fst_3482_);
v___y_3506_ = v___y_3486_;
v___y_3507_ = v___y_3487_;
goto v___jp_3505_;
}
else
{
lean_object* v___x_3534_; 
lean_dec_ref_known(v___x_3533_, 1);
lean_dec_ref(v_a_3481_);
lean_dec(v_snd_3480_);
lean_dec_ref(v_validate_3479_);
v___x_3534_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_fst_3482_, v_decl_3483_, v___y_3486_, v___y_3487_);
return v___x_3534_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed(lean_object* v_validate_3539_, lean_object* v_snd_3540_, lean_object* v_a_3541_, lean_object* v_fst_3542_, lean_object* v_decl_3543_, lean_object* v_stx_3544_, lean_object* v_kind_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_){
_start:
{
uint8_t v_kind_boxed_3549_; lean_object* v_res_3550_; 
v_kind_boxed_3549_ = lean_unbox(v_kind_3545_);
v_res_3550_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(v_validate_3539_, v_snd_3540_, v_a_3541_, v_fst_3542_, v_decl_3543_, v_stx_3544_, v_kind_boxed_3549_, v___y_3546_, v___y_3547_);
lean_dec(v___y_3547_);
lean_dec_ref(v___y_3546_);
return v_res_3550_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0(lean_object* v_fst_3551_, lean_object* v_decl_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_){
_start:
{
lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; 
v___x_3556_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__1);
v___x_3557_ = l_Lean_MessageData_ofName(v_fst_3551_);
v___x_3558_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3558_, 0, v___x_3556_);
lean_ctor_set(v___x_3558_, 1, v___x_3557_);
v___x_3559_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__1___closed__3);
v___x_3560_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3560_, 0, v___x_3558_);
lean_ctor_set(v___x_3560_, 1, v___x_3559_);
v___x_3561_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_3560_, v___y_3553_, v___y_3554_);
return v___x_3561_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0___boxed(lean_object* v_fst_3562_, lean_object* v_decl_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_, lean_object* v___y_3566_){
_start:
{
lean_object* v_res_3567_; 
v_res_3567_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0(v_fst_3562_, v_decl_3563_, v___y_3564_, v___y_3565_);
lean_dec(v___y_3565_);
lean_dec_ref(v___y_3564_);
lean_dec(v_decl_3563_);
return v_res_3567_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(lean_object* v_validate_3568_, lean_object* v_a_3569_, lean_object* v_ref_3570_, uint8_t v_applicationTime_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_){
_start:
{
if (lean_obj_tag(v_a_3572_) == 0)
{
lean_object* v___x_3574_; 
lean_dec(v_ref_3570_);
lean_dec_ref(v_a_3569_);
lean_dec_ref(v_validate_3568_);
v___x_3574_ = l_List_reverse___redArg(v_a_3573_);
return v___x_3574_;
}
else
{
lean_object* v_head_3575_; lean_object* v_snd_3576_; lean_object* v_tail_3577_; lean_object* v___x_3579_; uint8_t v_isShared_3580_; uint8_t v_isSharedCheck_3592_; 
v_head_3575_ = lean_ctor_get(v_a_3572_, 0);
lean_inc(v_head_3575_);
v_snd_3576_ = lean_ctor_get(v_head_3575_, 1);
lean_inc(v_snd_3576_);
v_tail_3577_ = lean_ctor_get(v_a_3572_, 1);
v_isSharedCheck_3592_ = !lean_is_exclusive(v_a_3572_);
if (v_isSharedCheck_3592_ == 0)
{
lean_object* v_unused_3593_; 
v_unused_3593_ = lean_ctor_get(v_a_3572_, 0);
lean_dec(v_unused_3593_);
v___x_3579_ = v_a_3572_;
v_isShared_3580_ = v_isSharedCheck_3592_;
goto v_resetjp_3578_;
}
else
{
lean_inc(v_tail_3577_);
lean_dec(v_a_3572_);
v___x_3579_ = lean_box(0);
v_isShared_3580_ = v_isSharedCheck_3592_;
goto v_resetjp_3578_;
}
v_resetjp_3578_:
{
lean_object* v_fst_3581_; lean_object* v_fst_3582_; lean_object* v_snd_3583_; lean_object* v___f_3584_; lean_object* v___f_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3589_; 
v_fst_3581_ = lean_ctor_get(v_head_3575_, 0);
lean_inc_n(v_fst_3581_, 3);
lean_dec(v_head_3575_);
v_fst_3582_ = lean_ctor_get(v_snd_3576_, 0);
lean_inc(v_fst_3582_);
v_snd_3583_ = lean_ctor_get(v_snd_3576_, 1);
lean_inc(v_snd_3583_);
lean_dec(v_snd_3576_);
v___f_3584_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0___boxed), 5, 1);
lean_closure_set(v___f_3584_, 0, v_fst_3581_);
lean_inc_ref(v_a_3569_);
lean_inc_ref(v_validate_3568_);
v___f_3585_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed), 10, 4);
lean_closure_set(v___f_3585_, 0, v_validate_3568_);
lean_closure_set(v___f_3585_, 1, v_snd_3583_);
lean_closure_set(v___f_3585_, 2, v_a_3569_);
lean_closure_set(v___f_3585_, 3, v_fst_3581_);
lean_inc(v_ref_3570_);
v___x_3586_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3586_, 0, v_ref_3570_);
lean_ctor_set(v___x_3586_, 1, v_fst_3581_);
lean_ctor_set(v___x_3586_, 2, v_fst_3582_);
lean_ctor_set_uint8(v___x_3586_, sizeof(void*)*3, v_applicationTime_3571_);
v___x_3587_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3587_, 0, v___x_3586_);
lean_ctor_set(v___x_3587_, 1, v___f_3585_);
lean_ctor_set(v___x_3587_, 2, v___f_3584_);
if (v_isShared_3580_ == 0)
{
lean_ctor_set(v___x_3579_, 1, v_a_3573_);
lean_ctor_set(v___x_3579_, 0, v___x_3587_);
v___x_3589_ = v___x_3579_;
goto v_reusejp_3588_;
}
else
{
lean_object* v_reuseFailAlloc_3591_; 
v_reuseFailAlloc_3591_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3591_, 0, v___x_3587_);
lean_ctor_set(v_reuseFailAlloc_3591_, 1, v_a_3573_);
v___x_3589_ = v_reuseFailAlloc_3591_;
goto v_reusejp_3588_;
}
v_reusejp_3588_:
{
v_a_3572_ = v_tail_3577_;
v_a_3573_ = v___x_3589_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___boxed(lean_object* v_validate_3594_, lean_object* v_a_3595_, lean_object* v_ref_3596_, lean_object* v_applicationTime_3597_, lean_object* v_a_3598_, lean_object* v_a_3599_){
_start:
{
uint8_t v_applicationTime_boxed_3600_; lean_object* v_res_3601_; 
v_applicationTime_boxed_3600_ = lean_unbox(v_applicationTime_3597_);
v_res_3601_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3594_, v_a_3595_, v_ref_3596_, v_applicationTime_boxed_3600_, v_a_3598_, v_a_3599_);
return v_res_3601_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg(lean_object* v_attrDescrs_3615_, lean_object* v_validate_3616_, uint8_t v_applicationTime_3617_, lean_object* v_ref_3618_){
_start:
{
lean_object* v___f_3620_; lean_object* v___f_3621_; lean_object* v___f_3622_; lean_object* v___f_3623_; lean_object* v___f_3624_; lean_object* v___f_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; uint8_t v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; 
v___f_3620_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__0));
v___f_3621_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__2));
v___f_3622_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__3));
v___f_3623_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__4));
v___f_3624_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__5));
v___f_3625_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__6));
v___x_3626_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__7));
v___x_3627_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__8));
v___x_3628_ = 0;
lean_inc(v_ref_3618_);
v___x_3629_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_3629_, 0, v_ref_3618_);
lean_ctor_set(v___x_3629_, 1, v___f_3624_);
lean_ctor_set(v___x_3629_, 2, v___f_3625_);
lean_ctor_set(v___x_3629_, 3, v___f_3623_);
lean_ctor_set(v___x_3629_, 4, v___f_3622_);
lean_ctor_set(v___x_3629_, 5, v___f_3621_);
lean_ctor_set(v___x_3629_, 6, v___x_3626_);
lean_ctor_set(v___x_3629_, 7, v___x_3627_);
lean_ctor_set_uint8(v___x_3629_, sizeof(void*)*8, v___x_3628_);
lean_ctor_set_uint8(v___x_3629_, sizeof(void*)*8 + 1, v___x_3628_);
v___x_3630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3630_, 0, v___x_3629_);
lean_ctor_set(v___x_3630_, 1, v___f_3620_);
v___x_3631_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_3630_);
if (lean_obj_tag(v___x_3631_) == 0)
{
lean_object* v_a_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; 
v_a_3632_ = lean_ctor_get(v___x_3631_, 0);
lean_inc_n(v_a_3632_, 2);
lean_dec_ref_known(v___x_3631_, 1);
v___x_3633_ = lean_box(0);
v___x_3634_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3616_, v_a_3632_, v_ref_3618_, v_applicationTime_3617_, v_attrDescrs_3615_, v___x_3633_);
lean_inc(v___x_3634_);
v___x_3635_ = l_List_forM___at___00Lean_registerEnumAttributes_spec__3(v___x_3634_);
if (lean_obj_tag(v___x_3635_) == 0)
{
lean_object* v___x_3637_; uint8_t v_isShared_3638_; uint8_t v_isSharedCheck_3643_; 
v_isSharedCheck_3643_ = !lean_is_exclusive(v___x_3635_);
if (v_isSharedCheck_3643_ == 0)
{
lean_object* v_unused_3644_; 
v_unused_3644_ = lean_ctor_get(v___x_3635_, 0);
lean_dec(v_unused_3644_);
v___x_3637_ = v___x_3635_;
v_isShared_3638_ = v_isSharedCheck_3643_;
goto v_resetjp_3636_;
}
else
{
lean_dec(v___x_3635_);
v___x_3637_ = lean_box(0);
v_isShared_3638_ = v_isSharedCheck_3643_;
goto v_resetjp_3636_;
}
v_resetjp_3636_:
{
lean_object* v___x_3639_; lean_object* v___x_3641_; 
v___x_3639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3639_, 0, v___x_3634_);
lean_ctor_set(v___x_3639_, 1, v_a_3632_);
if (v_isShared_3638_ == 0)
{
lean_ctor_set(v___x_3637_, 0, v___x_3639_);
v___x_3641_ = v___x_3637_;
goto v_reusejp_3640_;
}
else
{
lean_object* v_reuseFailAlloc_3642_; 
v_reuseFailAlloc_3642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3642_, 0, v___x_3639_);
v___x_3641_ = v_reuseFailAlloc_3642_;
goto v_reusejp_3640_;
}
v_reusejp_3640_:
{
return v___x_3641_;
}
}
}
else
{
lean_object* v_a_3645_; lean_object* v___x_3647_; uint8_t v_isShared_3648_; uint8_t v_isSharedCheck_3652_; 
lean_dec(v___x_3634_);
lean_dec(v_a_3632_);
v_a_3645_ = lean_ctor_get(v___x_3635_, 0);
v_isSharedCheck_3652_ = !lean_is_exclusive(v___x_3635_);
if (v_isSharedCheck_3652_ == 0)
{
v___x_3647_ = v___x_3635_;
v_isShared_3648_ = v_isSharedCheck_3652_;
goto v_resetjp_3646_;
}
else
{
lean_inc(v_a_3645_);
lean_dec(v___x_3635_);
v___x_3647_ = lean_box(0);
v_isShared_3648_ = v_isSharedCheck_3652_;
goto v_resetjp_3646_;
}
v_resetjp_3646_:
{
lean_object* v___x_3650_; 
if (v_isShared_3648_ == 0)
{
v___x_3650_ = v___x_3647_;
goto v_reusejp_3649_;
}
else
{
lean_object* v_reuseFailAlloc_3651_; 
v_reuseFailAlloc_3651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3651_, 0, v_a_3645_);
v___x_3650_ = v_reuseFailAlloc_3651_;
goto v_reusejp_3649_;
}
v_reusejp_3649_:
{
return v___x_3650_;
}
}
}
}
else
{
lean_object* v_a_3653_; lean_object* v___x_3655_; uint8_t v_isShared_3656_; uint8_t v_isSharedCheck_3660_; 
lean_dec(v_ref_3618_);
lean_dec_ref(v_validate_3616_);
lean_dec(v_attrDescrs_3615_);
v_a_3653_ = lean_ctor_get(v___x_3631_, 0);
v_isSharedCheck_3660_ = !lean_is_exclusive(v___x_3631_);
if (v_isSharedCheck_3660_ == 0)
{
v___x_3655_ = v___x_3631_;
v_isShared_3656_ = v_isSharedCheck_3660_;
goto v_resetjp_3654_;
}
else
{
lean_inc(v_a_3653_);
lean_dec(v___x_3631_);
v___x_3655_ = lean_box(0);
v_isShared_3656_ = v_isSharedCheck_3660_;
goto v_resetjp_3654_;
}
v_resetjp_3654_:
{
lean_object* v___x_3658_; 
if (v_isShared_3656_ == 0)
{
v___x_3658_ = v___x_3655_;
goto v_reusejp_3657_;
}
else
{
lean_object* v_reuseFailAlloc_3659_; 
v_reuseFailAlloc_3659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3659_, 0, v_a_3653_);
v___x_3658_ = v_reuseFailAlloc_3659_;
goto v_reusejp_3657_;
}
v_reusejp_3657_:
{
return v___x_3658_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___boxed(lean_object* v_attrDescrs_3661_, lean_object* v_validate_3662_, lean_object* v_applicationTime_3663_, lean_object* v_ref_3664_, lean_object* v_a_3665_){
_start:
{
uint8_t v_applicationTime_boxed_3666_; lean_object* v_res_3667_; 
v_applicationTime_boxed_3666_ = lean_unbox(v_applicationTime_3663_);
v_res_3667_ = l_Lean_registerEnumAttributes___redArg(v_attrDescrs_3661_, v_validate_3662_, v_applicationTime_boxed_3666_, v_ref_3664_);
return v_res_3667_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes(lean_object* v_00_u03b1_3668_, lean_object* v_attrDescrs_3669_, lean_object* v_validate_3670_, uint8_t v_applicationTime_3671_, lean_object* v_ref_3672_){
_start:
{
lean_object* v___x_3674_; 
v___x_3674_ = l_Lean_registerEnumAttributes___redArg(v_attrDescrs_3669_, v_validate_3670_, v_applicationTime_3671_, v_ref_3672_);
return v___x_3674_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___boxed(lean_object* v_00_u03b1_3675_, lean_object* v_attrDescrs_3676_, lean_object* v_validate_3677_, lean_object* v_applicationTime_3678_, lean_object* v_ref_3679_, lean_object* v_a_3680_){
_start:
{
uint8_t v_applicationTime_boxed_3681_; lean_object* v_res_3682_; 
v_applicationTime_boxed_3681_ = lean_unbox(v_applicationTime_3678_);
v_res_3682_ = l_Lean_registerEnumAttributes(v_00_u03b1_3675_, v_attrDescrs_3676_, v_validate_3677_, v_applicationTime_boxed_3681_, v_ref_3679_);
return v_res_3682_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(lean_object* v_00_u03b1_3683_, lean_object* v_env_3684_, lean_object* v_as_3685_, size_t v_i_3686_, size_t v_stop_3687_, lean_object* v_b_3688_){
_start:
{
lean_object* v___x_3689_; 
v___x_3689_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3684_, v_as_3685_, v_i_3686_, v_stop_3687_, v_b_3688_);
return v___x_3689_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___boxed(lean_object* v_00_u03b1_3690_, lean_object* v_env_3691_, lean_object* v_as_3692_, lean_object* v_i_3693_, lean_object* v_stop_3694_, lean_object* v_b_3695_){
_start:
{
size_t v_i_boxed_3696_; size_t v_stop_boxed_3697_; lean_object* v_res_3698_; 
v_i_boxed_3696_ = lean_unbox_usize(v_i_3693_);
lean_dec(v_i_3693_);
v_stop_boxed_3697_ = lean_unbox_usize(v_stop_3694_);
lean_dec(v_stop_3694_);
v_res_3698_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(v_00_u03b1_3690_, v_env_3691_, v_as_3692_, v_i_boxed_3696_, v_stop_boxed_3697_, v_b_3695_);
lean_dec_ref(v_as_3692_);
return v_res_3698_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(lean_object* v_00_u03b1_3699_, lean_object* v_newState_3700_, lean_object* v_x_3701_, lean_object* v_x_3702_){
_start:
{
lean_object* v___x_3703_; 
v___x_3703_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3700_, v_x_3701_, v_x_3702_);
return v___x_3703_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___boxed(lean_object* v_00_u03b1_3704_, lean_object* v_newState_3705_, lean_object* v_x_3706_, lean_object* v_x_3707_){
_start:
{
lean_object* v_res_3708_; 
v_res_3708_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(v_00_u03b1_3704_, v_newState_3705_, v_x_3706_, v_x_3707_);
lean_dec(v_newState_3705_);
return v_res_3708_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(lean_object* v_00_u03b1_3709_, lean_object* v_validate_3710_, lean_object* v_a_3711_, lean_object* v_ref_3712_, uint8_t v_applicationTime_3713_, lean_object* v_a_3714_, lean_object* v_a_3715_){
_start:
{
lean_object* v___x_3716_; 
v___x_3716_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3710_, v_a_3711_, v_ref_3712_, v_applicationTime_3713_, v_a_3714_, v_a_3715_);
return v___x_3716_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___boxed(lean_object* v_00_u03b1_3717_, lean_object* v_validate_3718_, lean_object* v_a_3719_, lean_object* v_ref_3720_, lean_object* v_applicationTime_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_){
_start:
{
uint8_t v_applicationTime_boxed_3724_; lean_object* v_res_3725_; 
v_applicationTime_boxed_3724_ = lean_unbox(v_applicationTime_3721_);
v_res_3725_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(v_00_u03b1_3717_, v_validate_3718_, v_a_3719_, v_ref_3720_, v_applicationTime_boxed_3724_, v_a_3722_, v_a_3723_);
return v_res_3725_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___redArg(lean_object* v_inst_3726_, lean_object* v_attr_3727_, lean_object* v_env_3728_, lean_object* v_decl_3729_){
_start:
{
lean_object* v___x_3730_; lean_object* v___x_3731_; 
v___x_3730_ = lean_box(1);
v___x_3731_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3728_, v_decl_3729_);
if (lean_obj_tag(v___x_3731_) == 0)
{
lean_object* v_ext_3732_; lean_object* v_toEnvExtension_3733_; lean_object* v_asyncMode_3734_; uint8_t v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; 
lean_dec(v_inst_3726_);
v_ext_3732_ = lean_ctor_get(v_attr_3727_, 1);
lean_inc_ref(v_ext_3732_);
lean_dec_ref(v_attr_3727_);
v_toEnvExtension_3733_ = lean_ctor_get(v_ext_3732_, 0);
v_asyncMode_3734_ = lean_ctor_get(v_toEnvExtension_3733_, 2);
lean_inc(v_asyncMode_3734_);
v___x_3735_ = 0;
lean_inc(v_decl_3729_);
v___x_3736_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_3730_, v_ext_3732_, v_env_3728_, v_asyncMode_3734_, v_decl_3729_, v___x_3735_);
lean_dec(v_asyncMode_3734_);
lean_dec_ref(v_ext_3732_);
v___x_3737_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_3736_, v_decl_3729_);
lean_dec(v_decl_3729_);
lean_dec(v___x_3736_);
return v___x_3737_;
}
else
{
lean_object* v_val_3738_; lean_object* v_ext_3739_; lean_object* v___x_3741_; uint8_t v_isShared_3742_; uint8_t v_isSharedCheck_3769_; 
v_val_3738_ = lean_ctor_get(v___x_3731_, 0);
lean_inc(v_val_3738_);
lean_dec_ref_known(v___x_3731_, 1);
v_ext_3739_ = lean_ctor_get(v_attr_3727_, 1);
v_isSharedCheck_3769_ = !lean_is_exclusive(v_attr_3727_);
if (v_isSharedCheck_3769_ == 0)
{
lean_object* v_unused_3770_; 
v_unused_3770_ = lean_ctor_get(v_attr_3727_, 0);
lean_dec(v_unused_3770_);
v___x_3741_ = v_attr_3727_;
v_isShared_3742_ = v_isSharedCheck_3769_;
goto v_resetjp_3740_;
}
else
{
lean_inc(v_ext_3739_);
lean_dec(v_attr_3727_);
v___x_3741_ = lean_box(0);
v_isShared_3742_ = v_isSharedCheck_3769_;
goto v_resetjp_3740_;
}
v_resetjp_3740_:
{
uint8_t v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; uint8_t v___x_3747_; 
v___x_3743_ = 0;
v___x_3744_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3730_, v_ext_3739_, v_env_3728_, v_val_3738_, v___x_3743_);
lean_dec(v_val_3738_);
lean_dec_ref(v_env_3728_);
lean_dec_ref(v_ext_3739_);
v___x_3745_ = lean_unsigned_to_nat(0u);
v___x_3746_ = lean_array_get_size(v___x_3744_);
v___x_3747_ = lean_nat_dec_lt(v___x_3745_, v___x_3746_);
if (v___x_3747_ == 0)
{
lean_object* v___x_3748_; 
lean_dec_ref(v___x_3744_);
lean_del_object(v___x_3741_);
lean_dec(v_decl_3729_);
lean_dec(v_inst_3726_);
v___x_3748_ = lean_box(0);
return v___x_3748_;
}
else
{
lean_object* v___x_3749_; lean_object* v___x_3750_; uint8_t v___x_3751_; 
v___x_3749_ = lean_unsigned_to_nat(1u);
v___x_3750_ = lean_nat_sub(v___x_3746_, v___x_3749_);
v___x_3751_ = lean_nat_dec_le(v___x_3745_, v___x_3750_);
if (v___x_3751_ == 0)
{
lean_object* v___x_3752_; 
lean_dec(v___x_3750_);
lean_dec_ref(v___x_3744_);
lean_del_object(v___x_3741_);
lean_dec(v_decl_3729_);
lean_dec(v_inst_3726_);
v___x_3752_ = lean_box(0);
return v___x_3752_;
}
else
{
lean_object* v___f_3753_; lean_object* v___x_3755_; 
v___f_3753_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1));
if (v_isShared_3742_ == 0)
{
lean_ctor_set(v___x_3741_, 1, v_inst_3726_);
lean_ctor_set(v___x_3741_, 0, v_decl_3729_);
v___x_3755_ = v___x_3741_;
goto v_reusejp_3754_;
}
else
{
lean_object* v_reuseFailAlloc_3768_; 
v_reuseFailAlloc_3768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3768_, 0, v_decl_3729_);
lean_ctor_set(v_reuseFailAlloc_3768_, 1, v_inst_3726_);
v___x_3755_ = v_reuseFailAlloc_3768_;
goto v_reusejp_3754_;
}
v_reusejp_3754_:
{
lean_object* v___x_3756_; lean_object* v___x_3757_; 
v___x_3756_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2));
v___x_3757_ = l_Array_binSearchAux___redArg(v___f_3753_, v___x_3756_, v___x_3744_, v___x_3755_, v___x_3745_, v___x_3750_);
lean_dec_ref(v___x_3744_);
if (lean_obj_tag(v___x_3757_) == 0)
{
lean_object* v___x_3758_; 
v___x_3758_ = lean_box(0);
return v___x_3758_;
}
else
{
lean_object* v_val_3759_; lean_object* v___x_3761_; uint8_t v_isShared_3762_; uint8_t v_isSharedCheck_3767_; 
v_val_3759_ = lean_ctor_get(v___x_3757_, 0);
v_isSharedCheck_3767_ = !lean_is_exclusive(v___x_3757_);
if (v_isSharedCheck_3767_ == 0)
{
v___x_3761_ = v___x_3757_;
v_isShared_3762_ = v_isSharedCheck_3767_;
goto v_resetjp_3760_;
}
else
{
lean_inc(v_val_3759_);
lean_dec(v___x_3757_);
v___x_3761_ = lean_box(0);
v_isShared_3762_ = v_isSharedCheck_3767_;
goto v_resetjp_3760_;
}
v_resetjp_3760_:
{
lean_object* v_snd_3763_; lean_object* v___x_3765_; 
v_snd_3763_ = lean_ctor_get(v_val_3759_, 1);
lean_inc(v_snd_3763_);
lean_dec(v_val_3759_);
if (v_isShared_3762_ == 0)
{
lean_ctor_set(v___x_3761_, 0, v_snd_3763_);
v___x_3765_ = v___x_3761_;
goto v_reusejp_3764_;
}
else
{
lean_object* v_reuseFailAlloc_3766_; 
v_reuseFailAlloc_3766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3766_, 0, v_snd_3763_);
v___x_3765_ = v_reuseFailAlloc_3766_;
goto v_reusejp_3764_;
}
v_reusejp_3764_:
{
return v___x_3765_;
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
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue(lean_object* v_00_u03b1_3771_, lean_object* v_inst_3772_, lean_object* v_attr_3773_, lean_object* v_env_3774_, lean_object* v_decl_3775_){
_start:
{
lean_object* v___x_3776_; 
v___x_3776_ = l_Lean_EnumAttributes_getValue___redArg(v_inst_3772_, v_attr_3773_, v_env_3774_, v_decl_3775_);
return v___x_3776_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue___redArg(lean_object* v_attrs_3785_, lean_object* v_env_3786_, lean_object* v_decl_3787_, lean_object* v_val_3788_){
_start:
{
lean_object* v_ext_3789_; lean_object* v___x_3791_; uint8_t v_isShared_3792_; uint8_t v_isSharedCheck_3859_; 
v_ext_3789_ = lean_ctor_get(v_attrs_3785_, 1);
v_isSharedCheck_3859_ = !lean_is_exclusive(v_attrs_3785_);
if (v_isSharedCheck_3859_ == 0)
{
lean_object* v_unused_3860_; 
v_unused_3860_ = lean_ctor_get(v_attrs_3785_, 0);
lean_dec(v_unused_3860_);
v___x_3791_ = v_attrs_3785_;
v_isShared_3792_ = v_isSharedCheck_3859_;
goto v_resetjp_3790_;
}
else
{
lean_inc(v_ext_3789_);
lean_dec(v_attrs_3785_);
v___x_3791_ = lean_box(0);
v_isShared_3792_ = v_isSharedCheck_3859_;
goto v_resetjp_3790_;
}
v_resetjp_3790_:
{
lean_object* v_toEnvExtension_3793_; lean_object* v_name_3794_; lean_object* v_addEntryFn_3795_; lean_object* v___x_3796_; uint8_t v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v_pfx_3805_; lean_object* v___x_3806_; 
v_toEnvExtension_3793_ = lean_ctor_get(v_ext_3789_, 0);
lean_inc_ref(v_toEnvExtension_3793_);
v_name_3794_ = lean_ctor_get(v_ext_3789_, 1);
v_addEntryFn_3795_ = lean_ctor_get(v_ext_3789_, 3);
lean_inc(v_addEntryFn_3795_);
v___x_3796_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__0));
v___x_3797_ = 1;
lean_inc(v_name_3794_);
v___x_3798_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3794_, v___x_3797_);
v___x_3799_ = lean_string_append(v___x_3796_, v___x_3798_);
lean_dec_ref(v___x_3798_);
v___x_3800_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__1));
v___x_3801_ = lean_string_append(v___x_3799_, v___x_3800_);
lean_inc(v_decl_3787_);
v___x_3802_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3787_, v___x_3797_);
v___x_3803_ = lean_string_append(v___x_3801_, v___x_3802_);
lean_dec_ref(v___x_3802_);
v___x_3804_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v_pfx_3805_ = lean_string_append(v___x_3803_, v___x_3804_);
v___x_3806_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3786_, v_decl_3787_);
if (lean_obj_tag(v___x_3806_) == 0)
{
lean_object* v_asyncMode_3807_; uint8_t v_logWrites_3808_; uint8_t v___x_3809_; 
v_asyncMode_3807_ = lean_ctor_get(v_toEnvExtension_3793_, 2);
lean_inc(v_asyncMode_3807_);
v_logWrites_3808_ = lean_ctor_get_uint8(v_toEnvExtension_3793_, sizeof(void*)*6);
lean_inc(v_decl_3787_);
lean_inc_ref(v_env_3786_);
v___x_3809_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_3786_, v_decl_3787_, v_asyncMode_3807_);
if (v___x_3809_ == 0)
{
lean_object* v___x_3810_; lean_object* v___x_3811_; lean_object* v___y_3813_; lean_object* v___x_3817_; 
lean_dec(v_asyncMode_3807_);
lean_dec(v_addEntryFn_3795_);
lean_dec_ref(v_toEnvExtension_3793_);
lean_del_object(v___x_3791_);
lean_dec_ref(v_ext_3789_);
lean_dec(v_val_3788_);
lean_dec(v_decl_3787_);
v___x_3810_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__2));
v___x_3811_ = lean_string_append(v_pfx_3805_, v___x_3810_);
v___x_3817_ = l_Lean_Environment_asyncPrefix_x3f(v_env_3786_);
if (lean_obj_tag(v___x_3817_) == 0)
{
lean_object* v___x_3818_; 
v___x_3818_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__3));
v___y_3813_ = v___x_3818_;
goto v___jp_3812_;
}
else
{
lean_object* v_val_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; 
v_val_3819_ = lean_ctor_get(v___x_3817_, 0);
lean_inc(v_val_3819_);
lean_dec_ref_known(v___x_3817_, 1);
v___x_3820_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__4));
v___x_3821_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_3819_, v___x_3797_);
v___x_3822_ = l_addParenHeuristic(v___x_3821_);
v___x_3823_ = lean_string_append(v___x_3820_, v___x_3822_);
lean_dec_ref(v___x_3822_);
v___x_3824_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__5));
v___x_3825_ = lean_string_append(v___x_3823_, v___x_3824_);
v___y_3813_ = v___x_3825_;
goto v___jp_3812_;
}
v___jp_3812_:
{
lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; 
v___x_3814_ = lean_string_append(v___x_3811_, v___y_3813_);
lean_dec_ref(v___y_3813_);
v___x_3815_ = lean_string_append(v___x_3814_, v___x_3804_);
v___x_3816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3816_, 0, v___x_3815_);
return v___x_3816_;
}
}
else
{
lean_object* v___x_3826_; uint8_t v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; 
v___x_3826_ = lean_box(1);
v___x_3827_ = 0;
lean_inc(v_decl_3787_);
lean_inc_ref(v_env_3786_);
v___x_3828_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_3826_, v_ext_3789_, v_env_3786_, v_asyncMode_3807_, v_decl_3787_, v___x_3827_);
lean_dec_ref(v_ext_3789_);
v___x_3829_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_3828_, v_decl_3787_);
lean_dec(v___x_3828_);
if (lean_obj_tag(v___x_3829_) == 0)
{
lean_object* v___x_3831_; 
lean_dec_ref(v_pfx_3805_);
lean_inc(v_decl_3787_);
if (v_isShared_3792_ == 0)
{
lean_ctor_set(v___x_3791_, 1, v_val_3788_);
lean_ctor_set(v___x_3791_, 0, v_decl_3787_);
v___x_3831_ = v___x_3791_;
goto v_reusejp_3830_;
}
else
{
lean_object* v_reuseFailAlloc_3838_; 
v_reuseFailAlloc_3838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3838_, 0, v_decl_3787_);
lean_ctor_set(v_reuseFailAlloc_3838_, 1, v_val_3788_);
v___x_3831_ = v_reuseFailAlloc_3838_;
goto v_reusejp_3830_;
}
v_reusejp_3830_:
{
lean_object* v___f_3832_; 
v___f_3832_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3832_, 0, v_addEntryFn_3795_);
lean_closure_set(v___f_3832_, 1, v___x_3831_);
if (v_logWrites_3808_ == 0)
{
lean_object* v___x_3833_; lean_object* v___x_3834_; 
v___x_3833_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3793_, v_env_3786_, v___f_3832_, v_asyncMode_3807_, v_decl_3787_, v___x_3809_);
lean_dec(v_asyncMode_3807_);
v___x_3834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3834_, 0, v___x_3833_);
return v___x_3834_;
}
else
{
lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; 
lean_inc_ref(v_toEnvExtension_3793_);
v___x_3835_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3793_, v_env_3786_);
lean_dec_ref(v_env_3786_);
v___x_3836_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3793_, v___x_3835_, v___f_3832_, v_asyncMode_3807_, v_decl_3787_, v___x_3809_);
lean_dec(v_asyncMode_3807_);
v___x_3837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3837_, 0, v___x_3836_);
return v___x_3837_;
}
}
}
else
{
lean_object* v___x_3840_; uint8_t v_isShared_3841_; uint8_t v_isSharedCheck_3847_; 
lean_dec(v_asyncMode_3807_);
lean_dec(v_addEntryFn_3795_);
lean_dec_ref(v_toEnvExtension_3793_);
lean_del_object(v___x_3791_);
lean_dec(v_val_3788_);
lean_dec(v_decl_3787_);
lean_dec_ref(v_env_3786_);
v_isSharedCheck_3847_ = !lean_is_exclusive(v___x_3829_);
if (v_isSharedCheck_3847_ == 0)
{
lean_object* v_unused_3848_; 
v_unused_3848_ = lean_ctor_get(v___x_3829_, 0);
lean_dec(v_unused_3848_);
v___x_3840_ = v___x_3829_;
v_isShared_3841_ = v_isSharedCheck_3847_;
goto v_resetjp_3839_;
}
else
{
lean_dec(v___x_3829_);
v___x_3840_ = lean_box(0);
v_isShared_3841_ = v_isSharedCheck_3847_;
goto v_resetjp_3839_;
}
v_resetjp_3839_:
{
lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v___x_3845_; 
v___x_3842_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__6));
v___x_3843_ = lean_string_append(v_pfx_3805_, v___x_3842_);
if (v_isShared_3841_ == 0)
{
lean_ctor_set_tag(v___x_3840_, 0);
lean_ctor_set(v___x_3840_, 0, v___x_3843_);
v___x_3845_ = v___x_3840_;
goto v_reusejp_3844_;
}
else
{
lean_object* v_reuseFailAlloc_3846_; 
v_reuseFailAlloc_3846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3846_, 0, v___x_3843_);
v___x_3845_ = v_reuseFailAlloc_3846_;
goto v_reusejp_3844_;
}
v_reusejp_3844_:
{
return v___x_3845_;
}
}
}
}
}
else
{
lean_object* v___x_3850_; uint8_t v_isShared_3851_; uint8_t v_isSharedCheck_3857_; 
lean_dec(v_addEntryFn_3795_);
lean_dec_ref(v_toEnvExtension_3793_);
lean_del_object(v___x_3791_);
lean_dec_ref(v_ext_3789_);
lean_dec(v_val_3788_);
lean_dec(v_decl_3787_);
lean_dec_ref(v_env_3786_);
v_isSharedCheck_3857_ = !lean_is_exclusive(v___x_3806_);
if (v_isSharedCheck_3857_ == 0)
{
lean_object* v_unused_3858_; 
v_unused_3858_ = lean_ctor_get(v___x_3806_, 0);
lean_dec(v_unused_3858_);
v___x_3850_ = v___x_3806_;
v_isShared_3851_ = v_isSharedCheck_3857_;
goto v_resetjp_3849_;
}
else
{
lean_dec(v___x_3806_);
v___x_3850_ = lean_box(0);
v_isShared_3851_ = v_isSharedCheck_3857_;
goto v_resetjp_3849_;
}
v_resetjp_3849_:
{
lean_object* v___x_3852_; lean_object* v___x_3853_; lean_object* v___x_3855_; 
v___x_3852_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__7));
v___x_3853_ = lean_string_append(v_pfx_3805_, v___x_3852_);
if (v_isShared_3851_ == 0)
{
lean_ctor_set_tag(v___x_3850_, 0);
lean_ctor_set(v___x_3850_, 0, v___x_3853_);
v___x_3855_ = v___x_3850_;
goto v_reusejp_3854_;
}
else
{
lean_object* v_reuseFailAlloc_3856_; 
v_reuseFailAlloc_3856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3856_, 0, v___x_3853_);
v___x_3855_ = v_reuseFailAlloc_3856_;
goto v_reusejp_3854_;
}
v_reusejp_3854_:
{
return v___x_3855_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue(lean_object* v_00_u03b1_3861_, lean_object* v_attrs_3862_, lean_object* v_env_3863_, lean_object* v_decl_3864_, lean_object* v_val_3865_){
_start:
{
lean_object* v___x_3866_; 
v___x_3866_ = l_Lean_EnumAttributes_setValue___redArg(v_attrs_3862_, v_env_3863_, v_decl_3864_, v_val_3865_);
return v___x_3866_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; 
v___x_3868_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_3869_ = lean_st_mk_ref(v___x_3868_);
v___x_3870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3870_, 0, v___x_3869_);
return v___x_3870_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2____boxed(lean_object* v_a_3871_){
_start:
{
lean_object* v_res_3872_; 
v_res_3872_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_();
return v_res_3872_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder(lean_object* v_builderId_3875_, lean_object* v_builder_3876_){
_start:
{
lean_object* v___x_3878_; lean_object* v___x_3879_; uint8_t v___x_3880_; 
v___x_3878_ = l_Lean_attributeImplBuilderTableRef;
v___x_3879_ = lean_st_ref_get(v___x_3878_);
v___x_3880_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_3879_, v_builderId_3875_);
lean_dec(v___x_3879_);
if (v___x_3880_ == 0)
{
lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; 
v___x_3881_ = lean_st_ref_take(v___x_3878_);
v___x_3882_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v___x_3881_, v_builderId_3875_, v_builder_3876_);
v___x_3883_ = lean_st_ref_put(v___x_3878_, v___x_3882_);
v___x_3884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3884_, 0, v___x_3883_);
return v___x_3884_;
}
else
{
lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; 
lean_dec_ref(v_builder_3876_);
v___x_3885_ = ((lean_object*)(l_Lean_registerAttributeImplBuilder___closed__0));
v___x_3886_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_builderId_3875_, v___x_3880_);
v___x_3887_ = lean_string_append(v___x_3885_, v___x_3886_);
lean_dec_ref(v___x_3886_);
v___x_3888_ = ((lean_object*)(l_Lean_registerAttributeImplBuilder___closed__1));
v___x_3889_ = lean_string_append(v___x_3887_, v___x_3888_);
v___x_3890_ = lean_mk_io_user_error(v___x_3889_);
v___x_3891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3891_, 0, v___x_3890_);
return v___x_3891_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder___boxed(lean_object* v_builderId_3892_, lean_object* v_builder_3893_, lean_object* v_a_3894_){
_start:
{
lean_object* v_res_3895_; 
v_res_3895_ = l_Lean_registerAttributeImplBuilder(v_builderId_3892_, v_builder_3893_);
return v_res_3895_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(lean_object* v_e_3896_){
_start:
{
if (lean_obj_tag(v_e_3896_) == 0)
{
lean_object* v_a_3898_; lean_object* v___x_3900_; uint8_t v_isShared_3901_; uint8_t v_isSharedCheck_3906_; 
v_a_3898_ = lean_ctor_get(v_e_3896_, 0);
v_isSharedCheck_3906_ = !lean_is_exclusive(v_e_3896_);
if (v_isSharedCheck_3906_ == 0)
{
v___x_3900_ = v_e_3896_;
v_isShared_3901_ = v_isSharedCheck_3906_;
goto v_resetjp_3899_;
}
else
{
lean_inc(v_a_3898_);
lean_dec(v_e_3896_);
v___x_3900_ = lean_box(0);
v_isShared_3901_ = v_isSharedCheck_3906_;
goto v_resetjp_3899_;
}
v_resetjp_3899_:
{
lean_object* v___x_3902_; lean_object* v___x_3904_; 
v___x_3902_ = lean_mk_io_user_error(v_a_3898_);
if (v_isShared_3901_ == 0)
{
lean_ctor_set_tag(v___x_3900_, 1);
lean_ctor_set(v___x_3900_, 0, v___x_3902_);
v___x_3904_ = v___x_3900_;
goto v_reusejp_3903_;
}
else
{
lean_object* v_reuseFailAlloc_3905_; 
v_reuseFailAlloc_3905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3905_, 0, v___x_3902_);
v___x_3904_ = v_reuseFailAlloc_3905_;
goto v_reusejp_3903_;
}
v_reusejp_3903_:
{
return v___x_3904_;
}
}
}
else
{
lean_object* v_a_3907_; lean_object* v___x_3909_; uint8_t v_isShared_3910_; uint8_t v_isSharedCheck_3914_; 
v_a_3907_ = lean_ctor_get(v_e_3896_, 0);
v_isSharedCheck_3914_ = !lean_is_exclusive(v_e_3896_);
if (v_isSharedCheck_3914_ == 0)
{
v___x_3909_ = v_e_3896_;
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
else
{
lean_inc(v_a_3907_);
lean_dec(v_e_3896_);
v___x_3909_ = lean_box(0);
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
v_resetjp_3908_:
{
lean_object* v___x_3912_; 
if (v_isShared_3910_ == 0)
{
lean_ctor_set_tag(v___x_3909_, 0);
v___x_3912_ = v___x_3909_;
goto v_reusejp_3911_;
}
else
{
lean_object* v_reuseFailAlloc_3913_; 
v_reuseFailAlloc_3913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3913_, 0, v_a_3907_);
v___x_3912_ = v_reuseFailAlloc_3913_;
goto v_reusejp_3911_;
}
v_reusejp_3911_:
{
return v___x_3912_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg___boxed(lean_object* v_e_3915_, lean_object* v_a_3916_){
_start:
{
lean_object* v_res_3917_; 
v_res_3917_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v_e_3915_);
return v_res_3917_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(lean_object* v_00_u03b1_3918_, lean_object* v_e_3919_){
_start:
{
lean_object* v___x_3921_; 
v___x_3921_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v_e_3919_);
return v___x_3921_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___boxed(lean_object* v_00_u03b1_3922_, lean_object* v_e_3923_, lean_object* v_a_3924_){
_start:
{
lean_object* v_res_3925_; 
v_res_3925_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(v_00_u03b1_3922_, v_e_3923_);
return v_res_3925_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(lean_object* v_a_3926_, lean_object* v_x_3927_){
_start:
{
if (lean_obj_tag(v_x_3927_) == 0)
{
lean_object* v___x_3928_; 
v___x_3928_ = lean_box(0);
return v___x_3928_;
}
else
{
lean_object* v_key_3929_; lean_object* v_value_3930_; lean_object* v_tail_3931_; uint8_t v___x_3932_; 
v_key_3929_ = lean_ctor_get(v_x_3927_, 0);
v_value_3930_ = lean_ctor_get(v_x_3927_, 1);
v_tail_3931_ = lean_ctor_get(v_x_3927_, 2);
v___x_3932_ = lean_name_eq(v_key_3929_, v_a_3926_);
if (v___x_3932_ == 0)
{
v_x_3927_ = v_tail_3931_;
goto _start;
}
else
{
lean_object* v___x_3934_; 
lean_inc(v_value_3930_);
v___x_3934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3934_, 0, v_value_3930_);
return v___x_3934_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg___boxed(lean_object* v_a_3935_, lean_object* v_x_3936_){
_start:
{
lean_object* v_res_3937_; 
v_res_3937_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3935_, v_x_3936_);
lean_dec(v_x_3936_);
lean_dec(v_a_3935_);
return v_res_3937_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(lean_object* v_m_3938_, lean_object* v_a_3939_){
_start:
{
lean_object* v_buckets_3940_; lean_object* v___x_3941_; uint64_t v___y_3943_; 
v_buckets_3940_ = lean_ctor_get(v_m_3938_, 1);
v___x_3941_ = lean_array_get_size(v_buckets_3940_);
if (lean_obj_tag(v_a_3939_) == 0)
{
uint64_t v___x_3957_; 
v___x_3957_ = 1723ULL;
v___y_3943_ = v___x_3957_;
goto v___jp_3942_;
}
else
{
uint64_t v_hash_3958_; 
v_hash_3958_ = lean_ctor_get_uint64(v_a_3939_, sizeof(void*)*2);
v___y_3943_ = v_hash_3958_;
goto v___jp_3942_;
}
v___jp_3942_:
{
uint64_t v___x_3944_; uint64_t v___x_3945_; uint64_t v_fold_3946_; uint64_t v___x_3947_; uint64_t v___x_3948_; uint64_t v___x_3949_; size_t v___x_3950_; size_t v___x_3951_; size_t v___x_3952_; size_t v___x_3953_; size_t v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; 
v___x_3944_ = 32ULL;
v___x_3945_ = lean_uint64_shift_right(v___y_3943_, v___x_3944_);
v_fold_3946_ = lean_uint64_xor(v___y_3943_, v___x_3945_);
v___x_3947_ = 16ULL;
v___x_3948_ = lean_uint64_shift_right(v_fold_3946_, v___x_3947_);
v___x_3949_ = lean_uint64_xor(v_fold_3946_, v___x_3948_);
v___x_3950_ = lean_uint64_to_usize(v___x_3949_);
v___x_3951_ = lean_usize_of_nat(v___x_3941_);
v___x_3952_ = ((size_t)1ULL);
v___x_3953_ = lean_usize_sub(v___x_3951_, v___x_3952_);
v___x_3954_ = lean_usize_land(v___x_3950_, v___x_3953_);
v___x_3955_ = lean_array_uget_borrowed(v_buckets_3940_, v___x_3954_);
v___x_3956_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3939_, v___x_3955_);
return v___x_3956_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg___boxed(lean_object* v_m_3959_, lean_object* v_a_3960_){
_start:
{
lean_object* v_res_3961_; 
v_res_3961_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_m_3959_, v_a_3960_);
lean_dec(v_a_3960_);
lean_dec_ref(v_m_3959_);
return v_res_3961_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry(lean_object* v_e_3963_){
_start:
{
lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v_builderId_3967_; lean_object* v_ref_3968_; lean_object* v_args_3969_; lean_object* v___x_3970_; 
v___x_3965_ = l_Lean_attributeImplBuilderTableRef;
v___x_3966_ = lean_st_ref_get(v___x_3965_);
v_builderId_3967_ = lean_ctor_get(v_e_3963_, 0);
lean_inc(v_builderId_3967_);
v_ref_3968_ = lean_ctor_get(v_e_3963_, 1);
lean_inc(v_ref_3968_);
v_args_3969_ = lean_ctor_get(v_e_3963_, 2);
lean_inc(v_args_3969_);
lean_dec_ref(v_e_3963_);
v___x_3970_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v___x_3966_, v_builderId_3967_);
lean_dec(v___x_3966_);
if (lean_obj_tag(v___x_3970_) == 0)
{
lean_object* v___x_3971_; uint8_t v___x_3972_; lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; 
lean_dec(v_args_3969_);
lean_dec(v_ref_3968_);
v___x_3971_ = ((lean_object*)(l_Lean_mkAttributeImplOfEntry___closed__0));
v___x_3972_ = 1;
v___x_3973_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_builderId_3967_, v___x_3972_);
v___x_3974_ = lean_string_append(v___x_3971_, v___x_3973_);
lean_dec_ref(v___x_3973_);
v___x_3975_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_3976_ = lean_string_append(v___x_3974_, v___x_3975_);
v___x_3977_ = lean_mk_io_user_error(v___x_3976_);
v___x_3978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3978_, 0, v___x_3977_);
return v___x_3978_;
}
else
{
lean_object* v_val_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; 
lean_dec(v_builderId_3967_);
v_val_3979_ = lean_ctor_get(v___x_3970_, 0);
lean_inc(v_val_3979_);
lean_dec_ref_known(v___x_3970_, 1);
v___x_3980_ = lean_apply_2(v_val_3979_, v_ref_3968_, v_args_3969_);
v___x_3981_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v___x_3980_);
return v___x_3981_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry___boxed(lean_object* v_e_3982_, lean_object* v_a_3983_){
_start:
{
lean_object* v_res_3984_; 
v_res_3984_ = l_Lean_mkAttributeImplOfEntry(v_e_3982_);
return v_res_3984_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(lean_object* v_00_u03b2_3985_, lean_object* v_m_3986_, lean_object* v_a_3987_){
_start:
{
lean_object* v___x_3988_; 
v___x_3988_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_m_3986_, v_a_3987_);
return v___x_3988_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___boxed(lean_object* v_00_u03b2_3989_, lean_object* v_m_3990_, lean_object* v_a_3991_){
_start:
{
lean_object* v_res_3992_; 
v_res_3992_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(v_00_u03b2_3989_, v_m_3990_, v_a_3991_);
lean_dec(v_a_3991_);
lean_dec_ref(v_m_3990_);
return v_res_3992_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(lean_object* v_00_u03b2_3993_, lean_object* v_a_3994_, lean_object* v_x_3995_){
_start:
{
lean_object* v___x_3996_; 
v___x_3996_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3994_, v_x_3995_);
return v___x_3996_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3997_, lean_object* v_a_3998_, lean_object* v_x_3999_){
_start:
{
lean_object* v_res_4000_; 
v_res_4000_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(v_00_u03b2_3997_, v_a_3998_, v_x_3999_);
lean_dec(v_x_3999_);
lean_dec(v_a_3998_);
return v_res_4000_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState_default___closed__0(void){
_start:
{
lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; 
v___x_4001_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_4002_ = lean_box(0);
v___x_4003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4003_, 0, v___x_4002_);
lean_ctor_set(v___x_4003_, 1, v___x_4001_);
return v___x_4003_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState_default(void){
_start:
{
lean_object* v___x_4004_; 
v___x_4004_ = lean_obj_once(&l_Lean_instInhabitedAttributeExtensionState_default___closed__0, &l_Lean_instInhabitedAttributeExtensionState_default___closed__0_once, _init_l_Lean_instInhabitedAttributeExtensionState_default___closed__0);
return v___x_4004_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState(void){
_start:
{
lean_object* v___x_4005_; 
v___x_4005_ = l_Lean_instInhabitedAttributeExtensionState_default;
return v___x_4005_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial(){
_start:
{
lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; 
v___x_4007_ = l_Lean_attributeMapRef;
v___x_4008_ = lean_st_ref_get(v___x_4007_);
v___x_4009_ = lean_box(0);
v___x_4010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4010_, 0, v___x_4009_);
lean_ctor_set(v___x_4010_, 1, v___x_4008_);
v___x_4011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4011_, 0, v___x_4010_);
return v___x_4011_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed(lean_object* v_a_4012_){
_start:
{
lean_object* v_res_4013_; 
v_res_4013_ = l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial();
return v_res_4013_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe(lean_object* v_env_4019_, lean_object* v_opts_4020_, lean_object* v_declName_4021_){
_start:
{
uint8_t v___x_4024_; lean_object* v___x_4025_; 
v___x_4024_ = 0;
lean_inc(v_declName_4021_);
lean_inc_ref(v_env_4019_);
v___x_4025_ = l_Lean_Environment_find_x3f(v_env_4019_, v_declName_4021_, v___x_4024_);
if (lean_obj_tag(v___x_4025_) == 0)
{
lean_object* v___x_4026_; uint8_t v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; 
lean_dec_ref(v_env_4019_);
v___x_4026_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__2));
v___x_4027_ = 1;
v___x_4028_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_4021_, v___x_4027_);
v___x_4029_ = lean_string_append(v___x_4026_, v___x_4028_);
lean_dec_ref(v___x_4028_);
v___x_4030_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4031_ = lean_string_append(v___x_4029_, v___x_4030_);
v___x_4032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4032_, 0, v___x_4031_);
return v___x_4032_;
}
else
{
lean_object* v_val_4033_; lean_object* v___x_4034_; 
v_val_4033_ = lean_ctor_get(v___x_4025_, 0);
lean_inc(v_val_4033_);
lean_dec_ref_known(v___x_4025_, 1);
v___x_4034_ = l_Lean_ConstantInfo_type(v_val_4033_);
lean_dec(v_val_4033_);
if (lean_obj_tag(v___x_4034_) == 4)
{
lean_object* v_declName_4035_; 
v_declName_4035_ = lean_ctor_get(v___x_4034_, 0);
lean_inc(v_declName_4035_);
lean_dec_ref_known(v___x_4034_, 2);
if (lean_obj_tag(v_declName_4035_) == 1)
{
lean_object* v_pre_4036_; 
v_pre_4036_ = lean_ctor_get(v_declName_4035_, 0);
lean_inc(v_pre_4036_);
if (lean_obj_tag(v_pre_4036_) == 1)
{
lean_object* v_pre_4037_; 
v_pre_4037_ = lean_ctor_get(v_pre_4036_, 0);
if (lean_obj_tag(v_pre_4037_) == 0)
{
lean_object* v_str_4038_; lean_object* v_str_4039_; lean_object* v___x_4040_; uint8_t v___x_4041_; 
v_str_4038_ = lean_ctor_get(v_declName_4035_, 1);
lean_inc_ref(v_str_4038_);
lean_dec_ref_known(v_declName_4035_, 2);
v_str_4039_ = lean_ctor_get(v_pre_4036_, 1);
lean_inc_ref(v_str_4039_);
lean_dec_ref_known(v_pre_4036_, 2);
v___x_4040_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__0));
v___x_4041_ = lean_string_dec_eq(v_str_4039_, v___x_4040_);
lean_dec_ref(v_str_4039_);
if (v___x_4041_ == 0)
{
lean_dec_ref(v_str_4038_);
lean_dec(v_declName_4021_);
lean_dec_ref(v_env_4019_);
goto v___jp_4022_;
}
else
{
lean_object* v___x_4042_; uint8_t v___x_4043_; 
v___x_4042_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__3));
v___x_4043_ = lean_string_dec_eq(v_str_4038_, v___x_4042_);
lean_dec_ref(v_str_4038_);
if (v___x_4043_ == 0)
{
lean_dec(v_declName_4021_);
lean_dec_ref(v_env_4019_);
goto v___jp_4022_;
}
else
{
lean_object* v___x_4044_; 
v___x_4044_ = l_Lean_Environment_evalConst___redArg(v_env_4019_, v_opts_4020_, v_declName_4021_, v___x_4043_);
lean_dec(v_declName_4021_);
lean_dec_ref(v_env_4019_);
return v___x_4044_;
}
}
}
else
{
lean_dec_ref_known(v_pre_4036_, 2);
lean_dec_ref_known(v_declName_4035_, 2);
lean_dec(v_declName_4021_);
lean_dec_ref(v_env_4019_);
goto v___jp_4022_;
}
}
else
{
lean_dec_ref_known(v_declName_4035_, 2);
lean_dec(v_pre_4036_);
lean_dec(v_declName_4021_);
lean_dec_ref(v_env_4019_);
goto v___jp_4022_;
}
}
else
{
lean_dec(v_declName_4035_);
lean_dec(v_declName_4021_);
lean_dec_ref(v_env_4019_);
goto v___jp_4022_;
}
}
else
{
lean_dec_ref(v___x_4034_);
lean_dec(v_declName_4021_);
lean_dec_ref(v_env_4019_);
goto v___jp_4022_;
}
}
v___jp_4022_:
{
lean_object* v___x_4023_; 
v___x_4023_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__1));
return v___x_4023_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___boxed(lean_object* v_env_4045_, lean_object* v_opts_4046_, lean_object* v_declName_4047_){
_start:
{
lean_object* v_res_4048_; 
v_res_4048_ = l_Lean_mkAttributeImplOfConstantUnsafe(v_env_4045_, v_opts_4046_, v_declName_4047_);
lean_dec_ref(v_opts_4046_);
return v_res_4048_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(lean_object* v_as_4049_, size_t v_i_4050_, size_t v_stop_4051_, lean_object* v_b_4052_){
_start:
{
uint8_t v___x_4054_; 
v___x_4054_ = lean_usize_dec_eq(v_i_4050_, v_stop_4051_);
if (v___x_4054_ == 0)
{
lean_object* v___x_4055_; lean_object* v___x_4056_; 
v___x_4055_ = lean_array_uget_borrowed(v_as_4049_, v_i_4050_);
lean_inc(v___x_4055_);
v___x_4056_ = l_Lean_mkAttributeImplOfEntry(v___x_4055_);
if (lean_obj_tag(v___x_4056_) == 0)
{
lean_object* v_a_4057_; lean_object* v_toAttributeImplCore_4058_; lean_object* v_name_4059_; lean_object* v___x_4060_; size_t v___x_4061_; size_t v___x_4062_; 
v_a_4057_ = lean_ctor_get(v___x_4056_, 0);
lean_inc(v_a_4057_);
lean_dec_ref_known(v___x_4056_, 1);
v_toAttributeImplCore_4058_ = lean_ctor_get(v_a_4057_, 0);
v_name_4059_ = lean_ctor_get(v_toAttributeImplCore_4058_, 1);
lean_inc(v_name_4059_);
v___x_4060_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_b_4052_, v_name_4059_, v_a_4057_);
v___x_4061_ = ((size_t)1ULL);
v___x_4062_ = lean_usize_add(v_i_4050_, v___x_4061_);
v_i_4050_ = v___x_4062_;
v_b_4052_ = v___x_4060_;
goto _start;
}
else
{
lean_object* v_a_4064_; lean_object* v___x_4066_; uint8_t v_isShared_4067_; uint8_t v_isSharedCheck_4071_; 
lean_dec_ref(v_b_4052_);
v_a_4064_ = lean_ctor_get(v___x_4056_, 0);
v_isSharedCheck_4071_ = !lean_is_exclusive(v___x_4056_);
if (v_isSharedCheck_4071_ == 0)
{
v___x_4066_ = v___x_4056_;
v_isShared_4067_ = v_isSharedCheck_4071_;
goto v_resetjp_4065_;
}
else
{
lean_inc(v_a_4064_);
lean_dec(v___x_4056_);
v___x_4066_ = lean_box(0);
v_isShared_4067_ = v_isSharedCheck_4071_;
goto v_resetjp_4065_;
}
v_resetjp_4065_:
{
lean_object* v___x_4069_; 
if (v_isShared_4067_ == 0)
{
v___x_4069_ = v___x_4066_;
goto v_reusejp_4068_;
}
else
{
lean_object* v_reuseFailAlloc_4070_; 
v_reuseFailAlloc_4070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4070_, 0, v_a_4064_);
v___x_4069_ = v_reuseFailAlloc_4070_;
goto v_reusejp_4068_;
}
v_reusejp_4068_:
{
return v___x_4069_;
}
}
}
}
else
{
lean_object* v___x_4072_; 
v___x_4072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4072_, 0, v_b_4052_);
return v___x_4072_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg___boxed(lean_object* v_as_4073_, lean_object* v_i_4074_, lean_object* v_stop_4075_, lean_object* v_b_4076_, lean_object* v___y_4077_){
_start:
{
size_t v_i_boxed_4078_; size_t v_stop_boxed_4079_; lean_object* v_res_4080_; 
v_i_boxed_4078_ = lean_unbox_usize(v_i_4074_);
lean_dec(v_i_4074_);
v_stop_boxed_4079_ = lean_unbox_usize(v_stop_4075_);
lean_dec(v_stop_4075_);
v_res_4080_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v_as_4073_, v_i_boxed_4078_, v_stop_boxed_4079_, v_b_4076_);
lean_dec_ref(v_as_4073_);
return v_res_4080_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(lean_object* v_as_4081_, size_t v_i_4082_, size_t v_stop_4083_, lean_object* v_b_4084_, lean_object* v___y_4085_){
_start:
{
lean_object* v_a_4088_; uint8_t v___x_4092_; 
v___x_4092_ = lean_usize_dec_eq(v_i_4082_, v_stop_4083_);
if (v___x_4092_ == 0)
{
lean_object* v___x_4093_; lean_object* v___x_4094_; lean_object* v___x_4095_; uint8_t v___x_4096_; 
v___x_4093_ = lean_array_uget_borrowed(v_as_4081_, v_i_4082_);
v___x_4094_ = lean_unsigned_to_nat(0u);
v___x_4095_ = lean_array_get_size(v___x_4093_);
v___x_4096_ = lean_nat_dec_lt(v___x_4094_, v___x_4095_);
if (v___x_4096_ == 0)
{
v_a_4088_ = v_b_4084_;
goto v___jp_4087_;
}
else
{
size_t v___x_4097_; size_t v___x_4098_; lean_object* v___x_4099_; 
v___x_4097_ = ((size_t)0ULL);
v___x_4098_ = lean_usize_of_nat(v___x_4095_);
v___x_4099_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v___x_4093_, v___x_4097_, v___x_4098_, v_b_4084_);
if (lean_obj_tag(v___x_4099_) == 0)
{
lean_object* v_a_4100_; 
v_a_4100_ = lean_ctor_get(v___x_4099_, 0);
lean_inc(v_a_4100_);
lean_dec_ref_known(v___x_4099_, 1);
v_a_4088_ = v_a_4100_;
goto v___jp_4087_;
}
else
{
return v___x_4099_;
}
}
}
else
{
lean_object* v___x_4101_; 
v___x_4101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4101_, 0, v_b_4084_);
return v___x_4101_;
}
v___jp_4087_:
{
size_t v___x_4089_; size_t v___x_4090_; 
v___x_4089_ = ((size_t)1ULL);
v___x_4090_ = lean_usize_add(v_i_4082_, v___x_4089_);
v_i_4082_ = v___x_4090_;
v_b_4084_ = v_a_4088_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1___boxed(lean_object* v_as_4102_, lean_object* v_i_4103_, lean_object* v_stop_4104_, lean_object* v_b_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_){
_start:
{
size_t v_i_boxed_4108_; size_t v_stop_boxed_4109_; lean_object* v_res_4110_; 
v_i_boxed_4108_ = lean_unbox_usize(v_i_4103_);
lean_dec(v_i_4103_);
v_stop_boxed_4109_ = lean_unbox_usize(v_stop_4104_);
lean_dec(v_stop_4104_);
v_res_4110_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(v_as_4102_, v_i_boxed_4108_, v_stop_boxed_4109_, v_b_4105_, v___y_4106_);
lean_dec_ref(v___y_4106_);
lean_dec_ref(v_as_4102_);
return v_res_4110_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(lean_object* v_es_4111_, lean_object* v_a_4112_){
_start:
{
lean_object* v_a_4115_; lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v___x_4122_; uint8_t v___x_4123_; 
v___x_4119_ = l_Lean_attributeMapRef;
v___x_4120_ = lean_st_ref_get(v___x_4119_);
v___x_4121_ = lean_unsigned_to_nat(0u);
v___x_4122_ = lean_array_get_size(v_es_4111_);
v___x_4123_ = lean_nat_dec_lt(v___x_4121_, v___x_4122_);
if (v___x_4123_ == 0)
{
v_a_4115_ = v___x_4120_;
goto v___jp_4114_;
}
else
{
size_t v___x_4124_; size_t v___x_4125_; lean_object* v___x_4126_; 
v___x_4124_ = ((size_t)0ULL);
v___x_4125_ = lean_usize_of_nat(v___x_4122_);
v___x_4126_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(v_es_4111_, v___x_4124_, v___x_4125_, v___x_4120_, v_a_4112_);
if (lean_obj_tag(v___x_4126_) == 0)
{
lean_object* v_a_4127_; 
v_a_4127_ = lean_ctor_get(v___x_4126_, 0);
lean_inc(v_a_4127_);
lean_dec_ref_known(v___x_4126_, 1);
v_a_4115_ = v_a_4127_;
goto v___jp_4114_;
}
else
{
lean_object* v_a_4128_; lean_object* v___x_4130_; uint8_t v_isShared_4131_; uint8_t v_isSharedCheck_4135_; 
v_a_4128_ = lean_ctor_get(v___x_4126_, 0);
v_isSharedCheck_4135_ = !lean_is_exclusive(v___x_4126_);
if (v_isSharedCheck_4135_ == 0)
{
v___x_4130_ = v___x_4126_;
v_isShared_4131_ = v_isSharedCheck_4135_;
goto v_resetjp_4129_;
}
else
{
lean_inc(v_a_4128_);
lean_dec(v___x_4126_);
v___x_4130_ = lean_box(0);
v_isShared_4131_ = v_isSharedCheck_4135_;
goto v_resetjp_4129_;
}
v_resetjp_4129_:
{
lean_object* v___x_4133_; 
if (v_isShared_4131_ == 0)
{
v___x_4133_ = v___x_4130_;
goto v_reusejp_4132_;
}
else
{
lean_object* v_reuseFailAlloc_4134_; 
v_reuseFailAlloc_4134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4134_, 0, v_a_4128_);
v___x_4133_ = v_reuseFailAlloc_4134_;
goto v_reusejp_4132_;
}
v_reusejp_4132_:
{
return v___x_4133_;
}
}
}
}
v___jp_4114_:
{
lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v___x_4118_; 
v___x_4116_ = lean_box(0);
v___x_4117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4117_, 0, v___x_4116_);
lean_ctor_set(v___x_4117_, 1, v_a_4115_);
v___x_4118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4118_, 0, v___x_4117_);
return v___x_4118_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported___boxed(lean_object* v_es_4136_, lean_object* v_a_4137_, lean_object* v_a_4138_){
_start:
{
lean_object* v_res_4139_; 
v_res_4139_ = l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(v_es_4136_, v_a_4137_);
lean_dec_ref(v_a_4137_);
lean_dec_ref(v_es_4136_);
return v_res_4139_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(lean_object* v_as_4140_, size_t v_i_4141_, size_t v_stop_4142_, lean_object* v_b_4143_, lean_object* v___y_4144_){
_start:
{
lean_object* v___x_4146_; 
v___x_4146_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v_as_4140_, v_i_4141_, v_stop_4142_, v_b_4143_);
return v___x_4146_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___boxed(lean_object* v_as_4147_, lean_object* v_i_4148_, lean_object* v_stop_4149_, lean_object* v_b_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_){
_start:
{
size_t v_i_boxed_4153_; size_t v_stop_boxed_4154_; lean_object* v_res_4155_; 
v_i_boxed_4153_ = lean_unbox_usize(v_i_4148_);
lean_dec(v_i_4148_);
v_stop_boxed_4154_ = lean_unbox_usize(v_stop_4149_);
lean_dec(v_stop_4149_);
v_res_4155_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(v_as_4147_, v_i_boxed_4153_, v_stop_boxed_4154_, v_b_4150_, v___y_4151_);
lean_dec_ref(v___y_4151_);
lean_dec_ref(v_as_4147_);
return v_res_4155_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_addAttrEntry(lean_object* v_s_4156_, lean_object* v_e_4157_){
_start:
{
lean_object* v_snd_4158_; lean_object* v_toAttributeImplCore_4159_; lean_object* v_fst_4160_; lean_object* v___x_4162_; uint8_t v_isShared_4163_; uint8_t v_isSharedCheck_4178_; 
v_snd_4158_ = lean_ctor_get(v_e_4157_, 1);
lean_inc(v_snd_4158_);
v_toAttributeImplCore_4159_ = lean_ctor_get(v_snd_4158_, 0);
v_fst_4160_ = lean_ctor_get(v_e_4157_, 0);
v_isSharedCheck_4178_ = !lean_is_exclusive(v_e_4157_);
if (v_isSharedCheck_4178_ == 0)
{
lean_object* v_unused_4179_; 
v_unused_4179_ = lean_ctor_get(v_e_4157_, 1);
lean_dec(v_unused_4179_);
v___x_4162_ = v_e_4157_;
v_isShared_4163_ = v_isSharedCheck_4178_;
goto v_resetjp_4161_;
}
else
{
lean_inc(v_fst_4160_);
lean_dec(v_e_4157_);
v___x_4162_ = lean_box(0);
v_isShared_4163_ = v_isSharedCheck_4178_;
goto v_resetjp_4161_;
}
v_resetjp_4161_:
{
lean_object* v_newEntries_4164_; lean_object* v_map_4165_; lean_object* v___x_4167_; uint8_t v_isShared_4168_; uint8_t v_isSharedCheck_4177_; 
v_newEntries_4164_ = lean_ctor_get(v_s_4156_, 0);
v_map_4165_ = lean_ctor_get(v_s_4156_, 1);
v_isSharedCheck_4177_ = !lean_is_exclusive(v_s_4156_);
if (v_isSharedCheck_4177_ == 0)
{
v___x_4167_ = v_s_4156_;
v_isShared_4168_ = v_isSharedCheck_4177_;
goto v_resetjp_4166_;
}
else
{
lean_inc(v_map_4165_);
lean_inc(v_newEntries_4164_);
lean_dec(v_s_4156_);
v___x_4167_ = lean_box(0);
v_isShared_4168_ = v_isSharedCheck_4177_;
goto v_resetjp_4166_;
}
v_resetjp_4166_:
{
lean_object* v_name_4169_; lean_object* v___x_4171_; 
v_name_4169_ = lean_ctor_get(v_toAttributeImplCore_4159_, 1);
lean_inc(v_name_4169_);
if (v_isShared_4163_ == 0)
{
lean_ctor_set_tag(v___x_4162_, 1);
lean_ctor_set(v___x_4162_, 1, v_newEntries_4164_);
v___x_4171_ = v___x_4162_;
goto v_reusejp_4170_;
}
else
{
lean_object* v_reuseFailAlloc_4176_; 
v_reuseFailAlloc_4176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4176_, 0, v_fst_4160_);
lean_ctor_set(v_reuseFailAlloc_4176_, 1, v_newEntries_4164_);
v___x_4171_ = v_reuseFailAlloc_4176_;
goto v_reusejp_4170_;
}
v_reusejp_4170_:
{
lean_object* v___x_4172_; lean_object* v___x_4174_; 
v___x_4172_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_map_4165_, v_name_4169_, v_snd_4158_);
if (v_isShared_4168_ == 0)
{
lean_ctor_set(v___x_4167_, 1, v___x_4172_);
lean_ctor_set(v___x_4167_, 0, v___x_4171_);
v___x_4174_ = v___x_4167_;
goto v_reusejp_4173_;
}
else
{
lean_object* v_reuseFailAlloc_4175_; 
v_reuseFailAlloc_4175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4175_, 0, v___x_4171_);
lean_ctor_set(v_reuseFailAlloc_4175_, 1, v___x_4172_);
v___x_4174_ = v_reuseFailAlloc_4175_;
goto v_reusejp_4173_;
}
v_reusejp_4173_:
{
return v___x_4174_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_x_4180_, lean_object* v_s_4181_){
_start:
{
lean_object* v_newEntries_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; 
v_newEntries_4182_ = lean_ctor_get(v_s_4181_, 0);
lean_inc(v_newEntries_4182_);
lean_dec_ref(v_s_4181_);
v___x_4183_ = l_List_reverse___redArg(v_newEntries_4182_);
v___x_4184_ = lean_array_mk(v___x_4183_);
lean_inc_ref_n(v___x_4184_, 2);
v___x_4185_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4185_, 0, v___x_4184_);
lean_ctor_set(v___x_4185_, 1, v___x_4184_);
lean_ctor_set(v___x_4185_, 2, v___x_4184_);
return v___x_4185_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object* v_x_4186_, lean_object* v_s_4187_){
_start:
{
lean_object* v_res_4188_; 
v_res_4188_ = l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(v_x_4186_, v_s_4187_);
lean_dec_ref(v_x_4186_);
return v_res_4188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_s_4189_){
_start:
{
lean_object* v_newEntries_4190_; lean_object* v___x_4192_; uint8_t v_isShared_4193_; uint8_t v_isSharedCheck_4201_; 
v_newEntries_4190_ = lean_ctor_get(v_s_4189_, 0);
v_isSharedCheck_4201_ = !lean_is_exclusive(v_s_4189_);
if (v_isSharedCheck_4201_ == 0)
{
lean_object* v_unused_4202_; 
v_unused_4202_ = lean_ctor_get(v_s_4189_, 1);
lean_dec(v_unused_4202_);
v___x_4192_ = v_s_4189_;
v_isShared_4193_ = v_isSharedCheck_4201_;
goto v_resetjp_4191_;
}
else
{
lean_inc(v_newEntries_4190_);
lean_dec(v_s_4189_);
v___x_4192_ = lean_box(0);
v_isShared_4193_ = v_isSharedCheck_4201_;
goto v_resetjp_4191_;
}
v_resetjp_4191_:
{
lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4196_; lean_object* v___x_4197_; lean_object* v___x_4199_; 
v___x_4194_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__2___closed__4));
v___x_4195_ = l_List_lengthTR___redArg(v_newEntries_4190_);
lean_dec(v_newEntries_4190_);
v___x_4196_ = l_Nat_reprFast(v___x_4195_);
lean_dec(v___x_4195_);
v___x_4197_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4197_, 0, v___x_4196_);
if (v_isShared_4193_ == 0)
{
lean_ctor_set_tag(v___x_4192_, 5);
lean_ctor_set(v___x_4192_, 1, v___x_4197_);
lean_ctor_set(v___x_4192_, 0, v___x_4194_);
v___x_4199_ = v___x_4192_;
goto v_reusejp_4198_;
}
else
{
lean_object* v_reuseFailAlloc_4200_; 
v_reuseFailAlloc_4200_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4200_, 0, v___x_4194_);
lean_ctor_set(v_reuseFailAlloc_4200_, 1, v___x_4197_);
v___x_4199_ = v_reuseFailAlloc_4200_;
goto v_reusejp_4198_;
}
v_reusejp_4198_:
{
return v___x_4199_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_s_4203_){
_start:
{
lean_object* v_newEntries_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; 
v_newEntries_4204_ = lean_ctor_get(v_s_4203_, 0);
lean_inc(v_newEntries_4204_);
lean_dec_ref(v_s_4203_);
v___x_4205_ = l_List_reverse___redArg(v_newEntries_4204_);
v___x_4206_ = lean_array_mk(v___x_4205_);
return v___x_4206_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_4216_; lean_object* v___x_4217_; lean_object* v___x_4218_; lean_object* v___f_4219_; lean_object* v___f_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; 
v___x_4216_ = 0;
v___x_4217_ = lean_box(0);
v___x_4218_ = lean_box(2);
v___f_4219_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___f_4220_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4221_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__6_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4222_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__5_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4223_ = lean_alloc_closure((void*)(l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed), 1, 0);
v___x_4224_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__4_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4225_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_4225_, 0, v___x_4224_);
lean_ctor_set(v___x_4225_, 1, v___x_4223_);
lean_ctor_set(v___x_4225_, 2, v___x_4222_);
lean_ctor_set(v___x_4225_, 3, v___x_4221_);
lean_ctor_set(v___x_4225_, 4, v___f_4220_);
lean_ctor_set(v___x_4225_, 5, v___f_4219_);
lean_ctor_set(v___x_4225_, 6, v___x_4218_);
lean_ctor_set(v___x_4225_, 7, v___x_4217_);
lean_ctor_set_uint8(v___x_4225_, sizeof(void*)*8, v___x_4216_);
lean_ctor_set_uint8(v___x_4225_, sizeof(void*)*8 + 1, v___x_4216_);
return v___x_4225_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_4226_; lean_object* v___x_4227_; lean_object* v___x_4228_; 
v___f_4226_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4227_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_);
v___x_4228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4228_, 0, v___x_4227_);
lean_ctor_set(v___x_4228_, 1, v___f_4226_);
return v___x_4228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4230_; lean_object* v___x_4231_; 
v___x_4230_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_);
v___x_4231_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_4230_);
return v___x_4231_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object* v_a_4232_){
_start:
{
lean_object* v_res_4233_; 
v_res_4233_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_();
return v_res_4233_;
}
}
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute(lean_object* v_n_4234_){
_start:
{
lean_object* v___x_4236_; lean_object* v___x_4237_; uint8_t v___x_4238_; lean_object* v___x_4239_; lean_object* v___x_4240_; 
v___x_4236_ = l_Lean_attributeMapRef;
v___x_4237_ = lean_st_ref_get(v___x_4236_);
v___x_4238_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_4237_, v_n_4234_);
lean_dec(v___x_4237_);
v___x_4239_ = lean_box(v___x_4238_);
v___x_4240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4240_, 0, v___x_4239_);
return v___x_4240_;
}
}
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute___boxed(lean_object* v_n_4241_, lean_object* v_a_4242_){
_start:
{
lean_object* v_res_4243_; 
v_res_4243_ = l_Lean_isBuiltinAttribute(v_n_4241_);
lean_dec(v_n_4241_);
return v_res_4243_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(lean_object* v_x_4244_, lean_object* v_x_4245_){
_start:
{
if (lean_obj_tag(v_x_4245_) == 0)
{
return v_x_4244_;
}
else
{
lean_object* v_key_4246_; lean_object* v_tail_4247_; lean_object* v___x_4248_; 
v_key_4246_ = lean_ctor_get(v_x_4245_, 0);
v_tail_4247_ = lean_ctor_get(v_x_4245_, 2);
lean_inc(v_key_4246_);
v___x_4248_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4248_, 0, v_key_4246_);
lean_ctor_set(v___x_4248_, 1, v_x_4244_);
v_x_4244_ = v___x_4248_;
v_x_4245_ = v_tail_4247_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0___boxed(lean_object* v_x_4250_, lean_object* v_x_4251_){
_start:
{
lean_object* v_res_4252_; 
v_res_4252_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(v_x_4250_, v_x_4251_);
lean_dec(v_x_4251_);
return v_res_4252_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(lean_object* v_as_4253_, size_t v_i_4254_, size_t v_stop_4255_, lean_object* v_b_4256_){
_start:
{
uint8_t v___x_4257_; 
v___x_4257_ = lean_usize_dec_eq(v_i_4254_, v_stop_4255_);
if (v___x_4257_ == 0)
{
lean_object* v___x_4258_; lean_object* v___x_4259_; size_t v___x_4260_; size_t v___x_4261_; 
v___x_4258_ = lean_array_uget_borrowed(v_as_4253_, v_i_4254_);
v___x_4259_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(v_b_4256_, v___x_4258_);
v___x_4260_ = ((size_t)1ULL);
v___x_4261_ = lean_usize_add(v_i_4254_, v___x_4260_);
v_i_4254_ = v___x_4261_;
v_b_4256_ = v___x_4259_;
goto _start;
}
else
{
return v_b_4256_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1___boxed(lean_object* v_as_4263_, lean_object* v_i_4264_, lean_object* v_stop_4265_, lean_object* v_b_4266_){
_start:
{
size_t v_i_boxed_4267_; size_t v_stop_boxed_4268_; lean_object* v_res_4269_; 
v_i_boxed_4267_ = lean_unbox_usize(v_i_4264_);
lean_dec(v_i_4264_);
v_stop_boxed_4268_ = lean_unbox_usize(v_stop_4265_);
lean_dec(v_stop_4265_);
v_res_4269_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_as_4263_, v_i_boxed_4267_, v_stop_boxed_4268_, v_b_4266_);
lean_dec_ref(v_as_4263_);
return v_res_4269_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames(){
_start:
{
lean_object* v___x_4271_; lean_object* v___x_4272_; lean_object* v_buckets_4273_; lean_object* v___x_4274_; lean_object* v___x_4275_; lean_object* v___x_4276_; uint8_t v___x_4277_; 
v___x_4271_ = l_Lean_attributeMapRef;
v___x_4272_ = lean_st_ref_get(v___x_4271_);
v_buckets_4273_ = lean_ctor_get(v___x_4272_, 1);
lean_inc_ref(v_buckets_4273_);
lean_dec(v___x_4272_);
v___x_4274_ = lean_box(0);
v___x_4275_ = lean_unsigned_to_nat(0u);
v___x_4276_ = lean_array_get_size(v_buckets_4273_);
v___x_4277_ = lean_nat_dec_lt(v___x_4275_, v___x_4276_);
if (v___x_4277_ == 0)
{
lean_object* v___x_4278_; 
lean_dec_ref(v_buckets_4273_);
v___x_4278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4278_, 0, v___x_4274_);
return v___x_4278_;
}
else
{
size_t v___x_4279_; size_t v___x_4280_; lean_object* v___x_4281_; lean_object* v___x_4282_; 
v___x_4279_ = ((size_t)0ULL);
v___x_4280_ = lean_usize_of_nat(v___x_4276_);
v___x_4281_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_buckets_4273_, v___x_4279_, v___x_4280_, v___x_4274_);
lean_dec_ref(v_buckets_4273_);
v___x_4282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4282_, 0, v___x_4281_);
return v___x_4282_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames___boxed(lean_object* v_a_4283_){
_start:
{
lean_object* v_res_4284_; 
v_res_4284_ = l_Lean_getBuiltinAttributeNames();
return v_res_4284_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl(lean_object* v_attrName_4286_){
_start:
{
lean_object* v___x_4288_; lean_object* v___x_4289_; lean_object* v___x_4290_; 
v___x_4288_ = l_Lean_attributeMapRef;
v___x_4289_ = lean_st_ref_get(v___x_4288_);
v___x_4290_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v___x_4289_, v_attrName_4286_);
lean_dec(v___x_4289_);
if (lean_obj_tag(v___x_4290_) == 0)
{
lean_object* v___x_4291_; uint8_t v___x_4292_; lean_object* v___x_4293_; lean_object* v___x_4294_; lean_object* v___x_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; 
v___x_4291_ = ((lean_object*)(l_Lean_getBuiltinAttributeImpl___closed__0));
v___x_4292_ = 1;
v___x_4293_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4286_, v___x_4292_);
v___x_4294_ = lean_string_append(v___x_4291_, v___x_4293_);
lean_dec_ref(v___x_4293_);
v___x_4295_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4296_ = lean_string_append(v___x_4294_, v___x_4295_);
v___x_4297_ = lean_mk_io_user_error(v___x_4296_);
v___x_4298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4298_, 0, v___x_4297_);
return v___x_4298_;
}
else
{
lean_object* v_val_4299_; lean_object* v___x_4301_; uint8_t v_isShared_4302_; uint8_t v_isSharedCheck_4306_; 
lean_dec(v_attrName_4286_);
v_val_4299_ = lean_ctor_get(v___x_4290_, 0);
v_isSharedCheck_4306_ = !lean_is_exclusive(v___x_4290_);
if (v_isSharedCheck_4306_ == 0)
{
v___x_4301_ = v___x_4290_;
v_isShared_4302_ = v_isSharedCheck_4306_;
goto v_resetjp_4300_;
}
else
{
lean_inc(v_val_4299_);
lean_dec(v___x_4290_);
v___x_4301_ = lean_box(0);
v_isShared_4302_ = v_isSharedCheck_4306_;
goto v_resetjp_4300_;
}
v_resetjp_4300_:
{
lean_object* v___x_4304_; 
if (v_isShared_4302_ == 0)
{
lean_ctor_set_tag(v___x_4301_, 0);
v___x_4304_ = v___x_4301_;
goto v_reusejp_4303_;
}
else
{
lean_object* v_reuseFailAlloc_4305_; 
v_reuseFailAlloc_4305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4305_, 0, v_val_4299_);
v___x_4304_ = v_reuseFailAlloc_4305_;
goto v_reusejp_4303_;
}
v_reusejp_4303_:
{
return v___x_4304_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl___boxed(lean_object* v_attrName_4307_, lean_object* v_a_4308_){
_start:
{
lean_object* v_res_4309_; 
v_res_4309_ = l_Lean_getBuiltinAttributeImpl(v_attrName_4307_);
return v_res_4309_;
}
}
LEAN_EXPORT uint8_t l_Lean_isAttribute(lean_object* v_env_4310_, lean_object* v_attrName_4311_){
_start:
{
lean_object* v___x_4312_; lean_object* v_toEnvExtension_4313_; lean_object* v_asyncMode_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; uint8_t v___x_4317_; lean_object* v___x_4318_; lean_object* v_map_4319_; uint8_t v___x_4320_; 
v___x_4312_ = l_Lean_attributeExtension;
v_toEnvExtension_4313_ = lean_ctor_get(v___x_4312_, 0);
v_asyncMode_4314_ = lean_ctor_get(v_toEnvExtension_4313_, 2);
v___x_4315_ = l_Lean_instInhabitedAttributeExtensionState_default;
v___x_4316_ = lean_box(0);
v___x_4317_ = 0;
v___x_4318_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_4315_, v___x_4312_, v_env_4310_, v_asyncMode_4314_, v___x_4316_, v___x_4317_);
v_map_4319_ = lean_ctor_get(v___x_4318_, 1);
lean_inc_ref(v_map_4319_);
lean_dec(v___x_4318_);
v___x_4320_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_map_4319_, v_attrName_4311_);
lean_dec_ref(v_map_4319_);
return v___x_4320_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAttribute___boxed(lean_object* v_env_4321_, lean_object* v_attrName_4322_){
_start:
{
uint8_t v_res_4323_; lean_object* v_r_4324_; 
v_res_4323_ = l_Lean_isAttribute(v_env_4321_, v_attrName_4322_);
lean_dec(v_attrName_4322_);
v_r_4324_ = lean_box(v_res_4323_);
return v_r_4324_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeNames(lean_object* v_env_4325_){
_start:
{
lean_object* v___x_4326_; lean_object* v_toEnvExtension_4327_; lean_object* v_asyncMode_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; uint8_t v___x_4331_; lean_object* v___x_4332_; lean_object* v_map_4333_; lean_object* v_buckets_4334_; lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; uint8_t v___x_4338_; 
v___x_4326_ = l_Lean_attributeExtension;
v_toEnvExtension_4327_ = lean_ctor_get(v___x_4326_, 0);
v_asyncMode_4328_ = lean_ctor_get(v_toEnvExtension_4327_, 2);
v___x_4329_ = l_Lean_instInhabitedAttributeExtensionState_default;
v___x_4330_ = lean_box(0);
v___x_4331_ = 0;
v___x_4332_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_4329_, v___x_4326_, v_env_4325_, v_asyncMode_4328_, v___x_4330_, v___x_4331_);
v_map_4333_ = lean_ctor_get(v___x_4332_, 1);
lean_inc_ref(v_map_4333_);
lean_dec(v___x_4332_);
v_buckets_4334_ = lean_ctor_get(v_map_4333_, 1);
lean_inc_ref(v_buckets_4334_);
lean_dec_ref(v_map_4333_);
v___x_4335_ = lean_box(0);
v___x_4336_ = lean_unsigned_to_nat(0u);
v___x_4337_ = lean_array_get_size(v_buckets_4334_);
v___x_4338_ = lean_nat_dec_lt(v___x_4336_, v___x_4337_);
if (v___x_4338_ == 0)
{
lean_dec_ref(v_buckets_4334_);
return v___x_4335_;
}
else
{
size_t v___x_4339_; size_t v___x_4340_; lean_object* v___x_4341_; 
v___x_4339_ = ((size_t)0ULL);
v___x_4340_ = lean_usize_of_nat(v___x_4337_);
v___x_4341_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_buckets_4334_, v___x_4339_, v___x_4340_, v___x_4335_);
lean_dec_ref(v_buckets_4334_);
return v___x_4341_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl(lean_object* v_env_4342_, lean_object* v_attrName_4343_){
_start:
{
lean_object* v___x_4344_; lean_object* v_toEnvExtension_4345_; lean_object* v_asyncMode_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; uint8_t v___x_4349_; lean_object* v___x_4350_; lean_object* v_map_4351_; lean_object* v___x_4352_; 
v___x_4344_ = l_Lean_attributeExtension;
v_toEnvExtension_4345_ = lean_ctor_get(v___x_4344_, 0);
v_asyncMode_4346_ = lean_ctor_get(v_toEnvExtension_4345_, 2);
v___x_4347_ = l_Lean_instInhabitedAttributeExtensionState_default;
v___x_4348_ = lean_box(0);
v___x_4349_ = 0;
v___x_4350_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_4347_, v___x_4344_, v_env_4342_, v_asyncMode_4346_, v___x_4348_, v___x_4349_);
v_map_4351_ = lean_ctor_get(v___x_4350_, 1);
lean_inc_ref(v_map_4351_);
lean_dec(v___x_4350_);
v___x_4352_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_map_4351_, v_attrName_4343_);
lean_dec_ref(v_map_4351_);
if (lean_obj_tag(v___x_4352_) == 0)
{
lean_object* v___x_4353_; uint8_t v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; lean_object* v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; 
v___x_4353_ = ((lean_object*)(l_Lean_getBuiltinAttributeImpl___closed__0));
v___x_4354_ = 1;
v___x_4355_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4343_, v___x_4354_);
v___x_4356_ = lean_string_append(v___x_4353_, v___x_4355_);
lean_dec_ref(v___x_4355_);
v___x_4357_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4358_ = lean_string_append(v___x_4356_, v___x_4357_);
v___x_4359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4359_, 0, v___x_4358_);
return v___x_4359_;
}
else
{
lean_object* v_val_4360_; lean_object* v___x_4362_; uint8_t v_isShared_4363_; uint8_t v_isSharedCheck_4367_; 
lean_dec(v_attrName_4343_);
v_val_4360_ = lean_ctor_get(v___x_4352_, 0);
v_isSharedCheck_4367_ = !lean_is_exclusive(v___x_4352_);
if (v_isSharedCheck_4367_ == 0)
{
v___x_4362_ = v___x_4352_;
v_isShared_4363_ = v_isSharedCheck_4367_;
goto v_resetjp_4361_;
}
else
{
lean_inc(v_val_4360_);
lean_dec(v___x_4352_);
v___x_4362_ = lean_box(0);
v_isShared_4363_ = v_isSharedCheck_4367_;
goto v_resetjp_4361_;
}
v_resetjp_4361_:
{
lean_object* v___x_4365_; 
if (v_isShared_4363_ == 0)
{
v___x_4365_ = v___x_4362_;
goto v_reusejp_4364_;
}
else
{
lean_object* v_reuseFailAlloc_4366_; 
v_reuseFailAlloc_4366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4366_, 0, v_val_4360_);
v___x_4365_ = v_reuseFailAlloc_4366_;
goto v_reusejp_4364_;
}
v_reusejp_4364_:
{
return v___x_4365_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___lam__0(lean_object* v_addEntryFn_4368_, lean_object* v___x_4369_, lean_object* v_s_4370_){
_start:
{
lean_object* v_importedEntries_4371_; lean_object* v_state_4372_; lean_object* v___x_4374_; uint8_t v_isShared_4375_; uint8_t v_isSharedCheck_4380_; 
v_importedEntries_4371_ = lean_ctor_get(v_s_4370_, 0);
v_state_4372_ = lean_ctor_get(v_s_4370_, 1);
v_isSharedCheck_4380_ = !lean_is_exclusive(v_s_4370_);
if (v_isSharedCheck_4380_ == 0)
{
v___x_4374_ = v_s_4370_;
v_isShared_4375_ = v_isSharedCheck_4380_;
goto v_resetjp_4373_;
}
else
{
lean_inc(v_state_4372_);
lean_inc(v_importedEntries_4371_);
lean_dec(v_s_4370_);
v___x_4374_ = lean_box(0);
v_isShared_4375_ = v_isSharedCheck_4380_;
goto v_resetjp_4373_;
}
v_resetjp_4373_:
{
lean_object* v_state_4376_; lean_object* v___x_4378_; 
v_state_4376_ = lean_apply_2(v_addEntryFn_4368_, v_state_4372_, v___x_4369_);
if (v_isShared_4375_ == 0)
{
lean_ctor_set(v___x_4374_, 1, v_state_4376_);
v___x_4378_ = v___x_4374_;
goto v_reusejp_4377_;
}
else
{
lean_object* v_reuseFailAlloc_4379_; 
v_reuseFailAlloc_4379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4379_, 0, v_importedEntries_4371_);
lean_ctor_set(v_reuseFailAlloc_4379_, 1, v_state_4376_);
v___x_4378_ = v_reuseFailAlloc_4379_;
goto v_reusejp_4377_;
}
v_reusejp_4377_:
{
return v___x_4378_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder(lean_object* v_env_4381_, lean_object* v_builderId_4382_, lean_object* v_ref_4383_, lean_object* v_args_4384_){
_start:
{
lean_object* v_entry_4386_; lean_object* v___x_4387_; 
v_entry_4386_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_entry_4386_, 0, v_builderId_4382_);
lean_ctor_set(v_entry_4386_, 1, v_ref_4383_);
lean_ctor_set(v_entry_4386_, 2, v_args_4384_);
lean_inc_ref(v_entry_4386_);
v___x_4387_ = l_Lean_mkAttributeImplOfEntry(v_entry_4386_);
if (lean_obj_tag(v___x_4387_) == 0)
{
lean_object* v_a_4388_; lean_object* v___x_4390_; uint8_t v_isShared_4391_; uint8_t v_isSharedCheck_4422_; 
v_a_4388_ = lean_ctor_get(v___x_4387_, 0);
v_isSharedCheck_4422_ = !lean_is_exclusive(v___x_4387_);
if (v_isSharedCheck_4422_ == 0)
{
v___x_4390_ = v___x_4387_;
v_isShared_4391_ = v_isSharedCheck_4422_;
goto v_resetjp_4389_;
}
else
{
lean_inc(v_a_4388_);
lean_dec(v___x_4387_);
v___x_4390_ = lean_box(0);
v_isShared_4391_ = v_isSharedCheck_4422_;
goto v_resetjp_4389_;
}
v_resetjp_4389_:
{
lean_object* v_toAttributeImplCore_4392_; lean_object* v_name_4393_; uint8_t v___x_4394_; 
v_toAttributeImplCore_4392_ = lean_ctor_get(v_a_4388_, 0);
v_name_4393_ = lean_ctor_get(v_toAttributeImplCore_4392_, 1);
lean_inc_ref(v_env_4381_);
v___x_4394_ = l_Lean_isAttribute(v_env_4381_, v_name_4393_);
if (v___x_4394_ == 0)
{
lean_object* v___x_4395_; lean_object* v_toEnvExtension_4396_; lean_object* v_addEntryFn_4397_; lean_object* v_asyncMode_4398_; uint8_t v_logWrites_4399_; lean_object* v___x_4400_; lean_object* v___f_4401_; lean_object* v___x_4402_; uint8_t v___x_4403_; 
v___x_4395_ = l_Lean_attributeExtension;
v_toEnvExtension_4396_ = lean_ctor_get(v___x_4395_, 0);
v_addEntryFn_4397_ = lean_ctor_get(v___x_4395_, 3);
v_asyncMode_4398_ = lean_ctor_get(v_toEnvExtension_4396_, 2);
v_logWrites_4399_ = lean_ctor_get_uint8(v_toEnvExtension_4396_, sizeof(void*)*6);
v___x_4400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4400_, 0, v_entry_4386_);
lean_ctor_set(v___x_4400_, 1, v_a_4388_);
lean_inc(v_addEntryFn_4397_);
v___f_4401_ = lean_alloc_closure((void*)(l_Lean_registerAttributeOfBuilder___lam__0), 3, 2);
lean_closure_set(v___f_4401_, 0, v_addEntryFn_4397_);
lean_closure_set(v___f_4401_, 1, v___x_4400_);
v___x_4402_ = lean_box(0);
v___x_4403_ = 1;
if (v_logWrites_4399_ == 0)
{
lean_object* v___x_4404_; lean_object* v___x_4406_; 
lean_inc_ref(v_toEnvExtension_4396_);
v___x_4404_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4396_, v_env_4381_, v___f_4401_, v_asyncMode_4398_, v___x_4402_, v___x_4403_);
if (v_isShared_4391_ == 0)
{
lean_ctor_set(v___x_4390_, 0, v___x_4404_);
v___x_4406_ = v___x_4390_;
goto v_reusejp_4405_;
}
else
{
lean_object* v_reuseFailAlloc_4407_; 
v_reuseFailAlloc_4407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4407_, 0, v___x_4404_);
v___x_4406_ = v_reuseFailAlloc_4407_;
goto v_reusejp_4405_;
}
v_reusejp_4405_:
{
return v___x_4406_;
}
}
else
{
lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4411_; 
lean_inc_ref_n(v_toEnvExtension_4396_, 2);
v___x_4408_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4396_, v_env_4381_);
lean_dec_ref(v_env_4381_);
v___x_4409_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4396_, v___x_4408_, v___f_4401_, v_asyncMode_4398_, v___x_4402_, v___x_4403_);
if (v_isShared_4391_ == 0)
{
lean_ctor_set(v___x_4390_, 0, v___x_4409_);
v___x_4411_ = v___x_4390_;
goto v_reusejp_4410_;
}
else
{
lean_object* v_reuseFailAlloc_4412_; 
v_reuseFailAlloc_4412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4412_, 0, v___x_4409_);
v___x_4411_ = v_reuseFailAlloc_4412_;
goto v_reusejp_4410_;
}
v_reusejp_4410_:
{
return v___x_4411_;
}
}
}
else
{
lean_object* v___x_4413_; lean_object* v___x_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___x_4417_; lean_object* v___x_4418_; lean_object* v___x_4420_; 
lean_inc(v_name_4393_);
lean_dec(v_a_4388_);
lean_dec_ref_known(v_entry_4386_, 3);
lean_dec_ref(v_env_4381_);
v___x_4413_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__2));
v___x_4414_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4393_, v___x_4394_);
v___x_4415_ = lean_string_append(v___x_4413_, v___x_4414_);
lean_dec_ref(v___x_4414_);
v___x_4416_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__3));
v___x_4417_ = lean_string_append(v___x_4415_, v___x_4416_);
v___x_4418_ = lean_mk_io_user_error(v___x_4417_);
if (v_isShared_4391_ == 0)
{
lean_ctor_set_tag(v___x_4390_, 1);
lean_ctor_set(v___x_4390_, 0, v___x_4418_);
v___x_4420_ = v___x_4390_;
goto v_reusejp_4419_;
}
else
{
lean_object* v_reuseFailAlloc_4421_; 
v_reuseFailAlloc_4421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4421_, 0, v___x_4418_);
v___x_4420_ = v_reuseFailAlloc_4421_;
goto v_reusejp_4419_;
}
v_reusejp_4419_:
{
return v___x_4420_;
}
}
}
}
else
{
lean_object* v_a_4423_; lean_object* v___x_4425_; uint8_t v_isShared_4426_; uint8_t v_isSharedCheck_4430_; 
lean_dec_ref_known(v_entry_4386_, 3);
lean_dec_ref(v_env_4381_);
v_a_4423_ = lean_ctor_get(v___x_4387_, 0);
v_isSharedCheck_4430_ = !lean_is_exclusive(v___x_4387_);
if (v_isSharedCheck_4430_ == 0)
{
v___x_4425_ = v___x_4387_;
v_isShared_4426_ = v_isSharedCheck_4430_;
goto v_resetjp_4424_;
}
else
{
lean_inc(v_a_4423_);
lean_dec(v___x_4387_);
v___x_4425_ = lean_box(0);
v_isShared_4426_ = v_isSharedCheck_4430_;
goto v_resetjp_4424_;
}
v_resetjp_4424_:
{
lean_object* v___x_4428_; 
if (v_isShared_4426_ == 0)
{
v___x_4428_ = v___x_4425_;
goto v_reusejp_4427_;
}
else
{
lean_object* v_reuseFailAlloc_4429_; 
v_reuseFailAlloc_4429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4429_, 0, v_a_4423_);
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
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___boxed(lean_object* v_env_4431_, lean_object* v_builderId_4432_, lean_object* v_ref_4433_, lean_object* v_args_4434_, lean_object* v_a_4435_){
_start:
{
lean_object* v_res_4436_; 
v_res_4436_ = l_Lean_registerAttributeOfBuilder(v_env_4431_, v_builderId_4432_, v_ref_4433_, v_args_4434_);
return v_res_4436_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(lean_object* v_x_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_){
_start:
{
if (lean_obj_tag(v_x_4437_) == 0)
{
lean_object* v_a_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; 
v_a_4441_ = lean_ctor_get(v_x_4437_, 0);
lean_inc(v_a_4441_);
lean_dec_ref_known(v_x_4437_, 1);
v___x_4442_ = l_Lean_stringToMessageData(v_a_4441_);
v___x_4443_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_4442_, v___y_4438_, v___y_4439_);
return v___x_4443_;
}
else
{
lean_object* v_a_4444_; lean_object* v___x_4446_; uint8_t v_isShared_4447_; uint8_t v_isSharedCheck_4451_; 
v_a_4444_ = lean_ctor_get(v_x_4437_, 0);
v_isSharedCheck_4451_ = !lean_is_exclusive(v_x_4437_);
if (v_isSharedCheck_4451_ == 0)
{
v___x_4446_ = v_x_4437_;
v_isShared_4447_ = v_isSharedCheck_4451_;
goto v_resetjp_4445_;
}
else
{
lean_inc(v_a_4444_);
lean_dec(v_x_4437_);
v___x_4446_ = lean_box(0);
v_isShared_4447_ = v_isSharedCheck_4451_;
goto v_resetjp_4445_;
}
v_resetjp_4445_:
{
lean_object* v___x_4449_; 
if (v_isShared_4447_ == 0)
{
lean_ctor_set_tag(v___x_4446_, 0);
v___x_4449_ = v___x_4446_;
goto v_reusejp_4448_;
}
else
{
lean_object* v_reuseFailAlloc_4450_; 
v_reuseFailAlloc_4450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4450_, 0, v_a_4444_);
v___x_4449_ = v_reuseFailAlloc_4450_;
goto v_reusejp_4448_;
}
v_reusejp_4448_:
{
return v___x_4449_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg___boxed(lean_object* v_x_4452_, lean_object* v___y_4453_, lean_object* v___y_4454_, lean_object* v___y_4455_){
_start:
{
lean_object* v_res_4456_; 
v_res_4456_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v_x_4452_, v___y_4453_, v___y_4454_);
lean_dec(v___y_4454_);
lean_dec_ref(v___y_4453_);
return v_res_4456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_add(lean_object* v_declName_4457_, lean_object* v_attrName_4458_, lean_object* v_stx_4459_, uint8_t v_kind_4460_, lean_object* v_a_4461_, lean_object* v_a_4462_){
_start:
{
lean_object* v___x_4464_; lean_object* v_env_4465_; lean_object* v___x_4466_; lean_object* v___x_4467_; 
v___x_4464_ = lean_st_ref_get(v_a_4462_);
v_env_4465_ = lean_ctor_get(v___x_4464_, 0);
lean_inc_ref(v_env_4465_);
lean_dec(v___x_4464_);
v___x_4466_ = l_Lean_getAttributeImpl(v_env_4465_, v_attrName_4458_);
v___x_4467_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v___x_4466_, v_a_4461_, v_a_4462_);
if (lean_obj_tag(v___x_4467_) == 0)
{
lean_object* v_a_4468_; lean_object* v_add_4469_; lean_object* v___x_4470_; lean_object* v___x_4471_; 
v_a_4468_ = lean_ctor_get(v___x_4467_, 0);
lean_inc(v_a_4468_);
lean_dec_ref_known(v___x_4467_, 1);
v_add_4469_ = lean_ctor_get(v_a_4468_, 1);
lean_inc_ref(v_add_4469_);
lean_dec(v_a_4468_);
v___x_4470_ = lean_box(v_kind_4460_);
lean_inc(v_a_4462_);
lean_inc_ref(v_a_4461_);
v___x_4471_ = lean_apply_6(v_add_4469_, v_declName_4457_, v_stx_4459_, v___x_4470_, v_a_4461_, v_a_4462_, lean_box(0));
return v___x_4471_;
}
else
{
lean_object* v_a_4472_; lean_object* v___x_4474_; uint8_t v_isShared_4475_; uint8_t v_isSharedCheck_4479_; 
lean_dec(v_stx_4459_);
lean_dec(v_declName_4457_);
v_a_4472_ = lean_ctor_get(v___x_4467_, 0);
v_isSharedCheck_4479_ = !lean_is_exclusive(v___x_4467_);
if (v_isSharedCheck_4479_ == 0)
{
v___x_4474_ = v___x_4467_;
v_isShared_4475_ = v_isSharedCheck_4479_;
goto v_resetjp_4473_;
}
else
{
lean_inc(v_a_4472_);
lean_dec(v___x_4467_);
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
LEAN_EXPORT lean_object* l_Lean_Attribute_add___boxed(lean_object* v_declName_4480_, lean_object* v_attrName_4481_, lean_object* v_stx_4482_, lean_object* v_kind_4483_, lean_object* v_a_4484_, lean_object* v_a_4485_, lean_object* v_a_4486_){
_start:
{
uint8_t v_kind_boxed_4487_; lean_object* v_res_4488_; 
v_kind_boxed_4487_ = lean_unbox(v_kind_4483_);
v_res_4488_ = l_Lean_Attribute_add(v_declName_4480_, v_attrName_4481_, v_stx_4482_, v_kind_boxed_4487_, v_a_4484_, v_a_4485_);
lean_dec(v_a_4485_);
lean_dec_ref(v_a_4484_);
return v_res_4488_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(lean_object* v_00_u03b1_4489_, lean_object* v_x_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_){
_start:
{
lean_object* v___x_4494_; 
v___x_4494_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v_x_4490_, v___y_4491_, v___y_4492_);
return v___x_4494_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___boxed(lean_object* v_00_u03b1_4495_, lean_object* v_x_4496_, lean_object* v___y_4497_, lean_object* v___y_4498_, lean_object* v___y_4499_){
_start:
{
lean_object* v_res_4500_; 
v_res_4500_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(v_00_u03b1_4495_, v_x_4496_, v___y_4497_, v___y_4498_);
lean_dec(v___y_4498_);
lean_dec_ref(v___y_4497_);
return v_res_4500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_erase(lean_object* v_declName_4501_, lean_object* v_attrName_4502_, lean_object* v_a_4503_, lean_object* v_a_4504_){
_start:
{
lean_object* v___x_4506_; lean_object* v_env_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; 
v___x_4506_ = lean_st_ref_get(v_a_4504_);
v_env_4507_ = lean_ctor_get(v___x_4506_, 0);
lean_inc_ref(v_env_4507_);
lean_dec(v___x_4506_);
v___x_4508_ = l_Lean_getAttributeImpl(v_env_4507_, v_attrName_4502_);
v___x_4509_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v___x_4508_, v_a_4503_, v_a_4504_);
if (lean_obj_tag(v___x_4509_) == 0)
{
lean_object* v_a_4510_; lean_object* v_erase_4511_; lean_object* v___x_4512_; 
v_a_4510_ = lean_ctor_get(v___x_4509_, 0);
lean_inc(v_a_4510_);
lean_dec_ref_known(v___x_4509_, 1);
v_erase_4511_ = lean_ctor_get(v_a_4510_, 2);
lean_inc_ref(v_erase_4511_);
lean_dec(v_a_4510_);
lean_inc(v_a_4504_);
lean_inc_ref(v_a_4503_);
v___x_4512_ = lean_apply_4(v_erase_4511_, v_declName_4501_, v_a_4503_, v_a_4504_, lean_box(0));
return v___x_4512_;
}
else
{
lean_object* v_a_4513_; lean_object* v___x_4515_; uint8_t v_isShared_4516_; uint8_t v_isSharedCheck_4520_; 
lean_dec(v_declName_4501_);
v_a_4513_ = lean_ctor_get(v___x_4509_, 0);
v_isSharedCheck_4520_ = !lean_is_exclusive(v___x_4509_);
if (v_isSharedCheck_4520_ == 0)
{
v___x_4515_ = v___x_4509_;
v_isShared_4516_ = v_isSharedCheck_4520_;
goto v_resetjp_4514_;
}
else
{
lean_inc(v_a_4513_);
lean_dec(v___x_4509_);
v___x_4515_ = lean_box(0);
v_isShared_4516_ = v_isSharedCheck_4520_;
goto v_resetjp_4514_;
}
v_resetjp_4514_:
{
lean_object* v___x_4518_; 
if (v_isShared_4516_ == 0)
{
v___x_4518_ = v___x_4515_;
goto v_reusejp_4517_;
}
else
{
lean_object* v_reuseFailAlloc_4519_; 
v_reuseFailAlloc_4519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4519_, 0, v_a_4513_);
v___x_4518_ = v_reuseFailAlloc_4519_;
goto v_reusejp_4517_;
}
v_reusejp_4517_:
{
return v___x_4518_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_erase___boxed(lean_object* v_declName_4521_, lean_object* v_attrName_4522_, lean_object* v_a_4523_, lean_object* v_a_4524_, lean_object* v_a_4525_){
_start:
{
lean_object* v_res_4526_; 
v_res_4526_ = l_Lean_Attribute_erase(v_declName_4521_, v_attrName_4522_, v_a_4523_, v_a_4524_);
lean_dec(v_a_4524_);
lean_dec_ref(v_a_4523_);
return v_res_4526_;
}
}
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___lam__0(lean_object* v___y_4527_, lean_object* v_ps_4528_){
_start:
{
lean_object* v_importedEntries_4529_; lean_object* v___x_4531_; uint8_t v_isShared_4532_; uint8_t v_isSharedCheck_4536_; 
v_importedEntries_4529_ = lean_ctor_get(v_ps_4528_, 0);
v_isSharedCheck_4536_ = !lean_is_exclusive(v_ps_4528_);
if (v_isSharedCheck_4536_ == 0)
{
lean_object* v_unused_4537_; 
v_unused_4537_ = lean_ctor_get(v_ps_4528_, 1);
lean_dec(v_unused_4537_);
v___x_4531_ = v_ps_4528_;
v_isShared_4532_ = v_isSharedCheck_4536_;
goto v_resetjp_4530_;
}
else
{
lean_inc(v_importedEntries_4529_);
lean_dec(v_ps_4528_);
v___x_4531_ = lean_box(0);
v_isShared_4532_ = v_isSharedCheck_4536_;
goto v_resetjp_4530_;
}
v_resetjp_4530_:
{
lean_object* v___x_4534_; 
if (v_isShared_4532_ == 0)
{
lean_ctor_set(v___x_4531_, 1, v___y_4527_);
v___x_4534_ = v___x_4531_;
goto v_reusejp_4533_;
}
else
{
lean_object* v_reuseFailAlloc_4535_; 
v_reuseFailAlloc_4535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4535_, 0, v_importedEntries_4529_);
lean_ctor_set(v_reuseFailAlloc_4535_, 1, v___y_4527_);
v___x_4534_ = v_reuseFailAlloc_4535_;
goto v_reusejp_4533_;
}
v_reusejp_4533_:
{
return v___x_4534_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(lean_object* v_x_4538_, lean_object* v_x_4539_){
_start:
{
if (lean_obj_tag(v_x_4539_) == 0)
{
return v_x_4538_;
}
else
{
lean_object* v_key_4540_; lean_object* v_value_4541_; lean_object* v_tail_4542_; lean_object* v_newEntries_4543_; lean_object* v_map_4544_; uint8_t v___x_4545_; 
v_key_4540_ = lean_ctor_get(v_x_4539_, 0);
lean_inc(v_key_4540_);
v_value_4541_ = lean_ctor_get(v_x_4539_, 1);
lean_inc(v_value_4541_);
v_tail_4542_ = lean_ctor_get(v_x_4539_, 2);
lean_inc(v_tail_4542_);
lean_dec_ref_known(v_x_4539_, 3);
v_newEntries_4543_ = lean_ctor_get(v_x_4538_, 0);
v_map_4544_ = lean_ctor_get(v_x_4538_, 1);
v___x_4545_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_map_4544_, v_key_4540_);
if (v___x_4545_ == 0)
{
lean_object* v___x_4547_; uint8_t v_isShared_4548_; uint8_t v_isSharedCheck_4554_; 
lean_inc_ref(v_map_4544_);
lean_inc(v_newEntries_4543_);
v_isSharedCheck_4554_ = !lean_is_exclusive(v_x_4538_);
if (v_isSharedCheck_4554_ == 0)
{
lean_object* v_unused_4555_; lean_object* v_unused_4556_; 
v_unused_4555_ = lean_ctor_get(v_x_4538_, 1);
lean_dec(v_unused_4555_);
v_unused_4556_ = lean_ctor_get(v_x_4538_, 0);
lean_dec(v_unused_4556_);
v___x_4547_ = v_x_4538_;
v_isShared_4548_ = v_isSharedCheck_4554_;
goto v_resetjp_4546_;
}
else
{
lean_dec(v_x_4538_);
v___x_4547_ = lean_box(0);
v_isShared_4548_ = v_isSharedCheck_4554_;
goto v_resetjp_4546_;
}
v_resetjp_4546_:
{
lean_object* v___x_4549_; lean_object* v___x_4551_; 
v___x_4549_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_map_4544_, v_key_4540_, v_value_4541_);
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 1, v___x_4549_);
v___x_4551_ = v___x_4547_;
goto v_reusejp_4550_;
}
else
{
lean_object* v_reuseFailAlloc_4553_; 
v_reuseFailAlloc_4553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4553_, 0, v_newEntries_4543_);
lean_ctor_set(v_reuseFailAlloc_4553_, 1, v___x_4549_);
v___x_4551_ = v_reuseFailAlloc_4553_;
goto v_reusejp_4550_;
}
v_reusejp_4550_:
{
v_x_4538_ = v___x_4551_;
v_x_4539_ = v_tail_4542_;
goto _start;
}
}
}
else
{
lean_dec(v_value_4541_);
lean_dec(v_key_4540_);
v_x_4539_ = v_tail_4542_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(lean_object* v_as_4558_, size_t v_i_4559_, size_t v_stop_4560_, lean_object* v_b_4561_){
_start:
{
uint8_t v___x_4562_; 
v___x_4562_ = lean_usize_dec_eq(v_i_4559_, v_stop_4560_);
if (v___x_4562_ == 0)
{
lean_object* v___x_4563_; lean_object* v___x_4564_; size_t v___x_4565_; size_t v___x_4566_; 
v___x_4563_ = lean_array_uget_borrowed(v_as_4558_, v_i_4559_);
lean_inc(v___x_4563_);
v___x_4564_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(v_b_4561_, v___x_4563_);
v___x_4565_ = ((size_t)1ULL);
v___x_4566_ = lean_usize_add(v_i_4559_, v___x_4565_);
v_i_4559_ = v___x_4566_;
v_b_4561_ = v___x_4564_;
goto _start;
}
else
{
return v_b_4561_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1___boxed(lean_object* v_as_4568_, lean_object* v_i_4569_, lean_object* v_stop_4570_, lean_object* v_b_4571_){
_start:
{
size_t v_i_boxed_4572_; size_t v_stop_boxed_4573_; lean_object* v_res_4574_; 
v_i_boxed_4572_ = lean_unbox_usize(v_i_4569_);
lean_dec(v_i_4569_);
v_stop_boxed_4573_ = lean_unbox_usize(v_stop_4570_);
lean_dec(v_stop_4570_);
v_res_4574_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(v_as_4568_, v_i_boxed_4572_, v_stop_boxed_4573_, v_b_4571_);
lean_dec_ref(v_as_4568_);
return v_res_4574_;
}
}
LEAN_EXPORT lean_object* lean_update_env_attributes(lean_object* v_env_4575_){
_start:
{
lean_object* v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; lean_object* v_toEnvExtension_4581_; lean_object* v_asyncMode_4582_; uint8_t v_logWrites_4583_; lean_object* v___y_4585_; lean_object* v_buckets_4594_; lean_object* v___x_4595_; uint8_t v___x_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; uint8_t v___x_4600_; 
v___x_4577_ = l_Lean_instInhabitedAttributeExtensionState_default;
v___x_4578_ = l_Lean_attributeMapRef;
v___x_4579_ = lean_st_ref_get(v___x_4578_);
v___x_4580_ = l_Lean_attributeExtension;
v_toEnvExtension_4581_ = lean_ctor_get(v___x_4580_, 0);
v_asyncMode_4582_ = lean_ctor_get(v_toEnvExtension_4581_, 2);
v_logWrites_4583_ = lean_ctor_get_uint8(v_toEnvExtension_4581_, sizeof(void*)*6);
v_buckets_4594_ = lean_ctor_get(v___x_4579_, 1);
lean_inc_ref(v_buckets_4594_);
lean_dec(v___x_4579_);
v___x_4595_ = lean_box(0);
v___x_4596_ = 0;
lean_inc_ref(v_env_4575_);
v___x_4597_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_4577_, v___x_4580_, v_env_4575_, v_asyncMode_4582_, v___x_4595_, v___x_4596_);
v___x_4598_ = lean_unsigned_to_nat(0u);
v___x_4599_ = lean_array_get_size(v_buckets_4594_);
v___x_4600_ = lean_nat_dec_lt(v___x_4598_, v___x_4599_);
if (v___x_4600_ == 0)
{
lean_dec_ref(v_buckets_4594_);
v___y_4585_ = v___x_4597_;
goto v___jp_4584_;
}
else
{
size_t v___x_4601_; size_t v___x_4602_; lean_object* v___x_4603_; 
v___x_4601_ = ((size_t)0ULL);
v___x_4602_ = lean_usize_of_nat(v___x_4599_);
v___x_4603_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(v_buckets_4594_, v___x_4601_, v___x_4602_, v___x_4597_);
lean_dec_ref(v_buckets_4594_);
v___y_4585_ = v___x_4603_;
goto v___jp_4584_;
}
v___jp_4584_:
{
lean_object* v___f_4586_; lean_object* v___x_4587_; uint8_t v___x_4588_; 
v___f_4586_ = lean_alloc_closure((void*)(l_Lean_updateEnvAttributesImpl___lam__0), 2, 1);
lean_closure_set(v___f_4586_, 0, v___y_4585_);
v___x_4587_ = lean_box(0);
v___x_4588_ = 1;
if (v_logWrites_4583_ == 0)
{
lean_object* v___x_4589_; lean_object* v___x_4590_; 
lean_inc_ref(v_toEnvExtension_4581_);
v___x_4589_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4581_, v_env_4575_, v___f_4586_, v_asyncMode_4582_, v___x_4587_, v___x_4588_);
v___x_4590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4590_, 0, v___x_4589_);
return v___x_4590_;
}
else
{
lean_object* v___x_4591_; lean_object* v___x_4592_; lean_object* v___x_4593_; 
lean_inc_ref_n(v_toEnvExtension_4581_, 2);
v___x_4591_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4581_, v_env_4575_);
lean_dec_ref(v_env_4575_);
v___x_4592_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4581_, v___x_4591_, v___f_4586_, v_asyncMode_4582_, v___x_4587_, v___x_4588_);
v___x_4593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4593_, 0, v___x_4592_);
return v___x_4593_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___boxed(lean_object* v_env_4604_, lean_object* v_a_4605_){
_start:
{
lean_object* v_res_4606_; 
v_res_4606_ = lean_update_env_attributes(v_env_4604_);
return v_res_4606_;
}
}
LEAN_EXPORT lean_object* lean_get_num_attributes(){
_start:
{
lean_object* v___x_4608_; lean_object* v___x_4609_; lean_object* v_size_4610_; lean_object* v___x_4611_; 
v___x_4608_ = l_Lean_attributeMapRef;
v___x_4609_ = lean_st_ref_get(v___x_4608_);
v_size_4610_ = lean_ctor_get(v___x_4609_, 0);
lean_inc(v_size_4610_);
lean_dec(v___x_4609_);
v___x_4611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4611_, 0, v_size_4610_);
return v___x_4611_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNumBuiltinAttributesImpl___boxed(lean_object* v_a_4612_){
_start:
{
lean_object* v_res_4613_; 
v_res_4613_ = lean_get_num_attributes();
return v_res_4613_;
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
