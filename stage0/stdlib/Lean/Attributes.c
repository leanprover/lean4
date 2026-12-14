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
lean_object* v___y_1386_; lean_object* v___y_1387_; lean_object* v___y_1388_; lean_object* v___y_1389_; uint8_t v___y_1390_; uint8_t v___y_1391_; lean_object* v___y_1392_; lean_object* v_toCold_1393_; lean_object* v___y_1394_; lean_object* v___y_1423_; lean_object* v___y_1424_; uint8_t v___y_1425_; lean_object* v___y_1426_; uint8_t v___y_1427_; lean_object* v___y_1428_; uint8_t v___y_1429_; lean_object* v___y_1430_; uint8_t v___y_1450_; lean_object* v___y_1451_; lean_object* v___y_1452_; uint8_t v___y_1453_; lean_object* v___y_1454_; uint8_t v___y_1455_; lean_object* v___y_1456_; uint8_t v___y_1460_; uint8_t v___y_1461_; uint8_t v___x_1471_; uint8_t v___y_1473_; uint8_t v___x_1479_; 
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
lean_ctor_set(v___x_1398_, 1, v___y_1387_);
lean_inc_ref(v___y_1386_);
lean_inc_ref(v___y_1388_);
v___x_1399_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1399_, 0, v___y_1388_);
lean_ctor_set(v___x_1399_, 1, v___y_1389_);
lean_ctor_set(v___x_1399_, 2, v___y_1392_);
lean_ctor_set(v___x_1399_, 3, v___y_1386_);
lean_ctor_set(v___x_1399_, 4, v___x_1398_);
lean_ctor_set_uint8(v___x_1399_, sizeof(void*)*5, v___y_1391_);
lean_ctor_set_uint8(v___x_1399_, sizeof(void*)*5 + 1, v___y_1390_);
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
v_fileName_1431_ = lean_ctor_get(v___y_1428_, 0);
v_fileMap_1432_ = lean_ctor_get(v___y_1428_, 1);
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
v___x_1439_ = l_Lean_FileMap_toPosition(v_fileMap_1432_, v___y_1426_);
lean_dec(v___y_1426_);
v___x_1440_ = l_Lean_FileMap_toPosition(v_fileMap_1432_, v___y_1430_);
lean_dec(v___y_1430_);
v___x_1441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1441_, 0, v___x_1440_);
v___x_1442_ = ((lean_object*)(l_Lean_instInhabitedAttributeImplCore_default___closed__3));
if (v___y_1425_ == 0)
{
lean_del_object(v___x_1437_);
lean_dec_ref(v___y_1424_);
v___y_1386_ = v___x_1442_;
v___y_1387_ = v_a_1435_;
v___y_1388_ = v_fileName_1431_;
v___y_1389_ = v___x_1439_;
v___y_1390_ = v___y_1427_;
v___y_1391_ = v___y_1429_;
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
v___y_1386_ = v___x_1442_;
v___y_1387_ = v_a_1435_;
v___y_1388_ = v_fileName_1431_;
v___y_1389_ = v___x_1439_;
v___y_1390_ = v___y_1427_;
v___y_1391_ = v___y_1429_;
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
v___x_1457_ = l_Lean_Syntax_getTailPos_x3f(v___y_1454_, v___y_1455_);
lean_dec(v___y_1454_);
if (lean_obj_tag(v___x_1457_) == 0)
{
lean_inc(v___y_1456_);
v___y_1423_ = v___y_1451_;
v___y_1424_ = v___y_1452_;
v___y_1425_ = v___y_1450_;
v___y_1426_ = v___y_1456_;
v___y_1427_ = v___y_1453_;
v___y_1428_ = v___y_1451_;
v___y_1429_ = v___y_1455_;
v___y_1430_ = v___y_1456_;
goto v___jp_1422_;
}
else
{
lean_object* v_val_1458_; 
v_val_1458_ = lean_ctor_get(v___x_1457_, 0);
lean_inc(v_val_1458_);
lean_dec_ref_known(v___x_1457_, 1);
v___y_1423_ = v___y_1451_;
v___y_1424_ = v___y_1452_;
v___y_1425_ = v___y_1450_;
v___y_1426_ = v___y_1456_;
v___y_1427_ = v___y_1453_;
v___y_1428_ = v___y_1451_;
v___y_1429_ = v___y_1455_;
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
v___y_1450_ = v_suppressElabErrors_1464_;
v___y_1451_ = v_toCold_1462_;
v___y_1452_ = v___f_1466_;
v___y_1453_ = v___y_1461_;
v___y_1454_ = v_ref_1467_;
v___y_1455_ = v___y_1460_;
v___y_1456_ = v___x_1469_;
goto v___jp_1449_;
}
else
{
lean_object* v_val_1470_; 
v_val_1470_ = lean_ctor_get(v___x_1468_, 0);
lean_inc(v_val_1470_);
lean_dec_ref_known(v___x_1468_, 1);
v___y_1450_ = v_suppressElabErrors_1464_;
v___y_1451_ = v_toCold_1462_;
v___y_1452_ = v___f_1466_;
v___y_1453_ = v___y_1461_;
v___y_1454_ = v_ref_1467_;
v___y_1455_ = v___y_1460_;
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
lean_inc(v_declName_1575_);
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
lean_object* v_env_1663_; uint8_t v___x_1664_; 
v_env_1663_ = lean_ctor_get(v___x_1659_, 0);
lean_inc_ref(v_env_1663_);
lean_dec(v___x_1659_);
lean_inc(v_declName_1652_);
v___x_1664_ = l_Lean_isMarkedMeta(v_env_1663_, v_declName_1652_);
if (v___x_1664_ == 0)
{
lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
v___x_1665_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1666_ = l_Lean_MessageData_ofName(v_attrName_1651_);
v___x_1667_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1665_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
v___x_1668_ = lean_obj_once(&l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1, &l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1_once, _init_l_Lean_throwAttrDeclNotOfExpectedType___redArg___closed__1);
v___x_1669_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1669_, 0, v___x_1667_);
lean_ctor_set(v___x_1669_, 1, v___x_1668_);
v___x_1670_ = l_Lean_MessageData_ofConstName(v_declName_1652_, v___x_1664_);
v___x_1671_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1669_);
lean_ctor_set(v___x_1671_, 1, v___x_1670_);
v___x_1672_ = lean_obj_once(&l_Lean_ensureAttrDeclIsMeta___closed__1, &l_Lean_ensureAttrDeclIsMeta___closed__1_once, _init_l_Lean_ensureAttrDeclIsMeta___closed__1);
v___x_1673_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1673_, 0, v___x_1671_);
lean_ctor_set(v___x_1673_, 1, v___x_1672_);
v___x_1674_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1673_, v_a_1654_, v_a_1655_);
return v___x_1674_;
}
else
{
lean_object* v___x_1675_; 
v___x_1675_ = l_Lean_ensureAttrDeclIsPublic(v_attrName_1651_, v_declName_1652_, v_attrKind_1653_, v_a_1654_, v_a_1655_);
return v___x_1675_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureAttrDeclIsMeta___boxed(lean_object* v_attrName_1676_, lean_object* v_declName_1677_, lean_object* v_attrKind_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_){
_start:
{
uint8_t v_attrKind_boxed_1682_; lean_object* v_res_1683_; 
v_attrKind_boxed_1682_ = lean_unbox(v_attrKind_1678_);
v_res_1683_ = l_Lean_ensureAttrDeclIsMeta(v_attrName_1676_, v_declName_1677_, v_attrKind_boxed_1682_, v_a_1679_, v_a_1680_);
lean_dec(v_a_1680_);
lean_dec_ref(v_a_1679_);
return v_res_1683_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0(lean_object* v_x_1687_, lean_object* v___y_1688_){
_start:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; 
v___x_1690_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_1691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1691_, 0, v___x_1690_);
return v___x_1691_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__0___boxed(lean_object* v_x_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
lean_object* v_res_1695_; 
v_res_1695_ = l_Lean_instInhabitedTagAttribute_default___lam__0(v_x_1692_, v___y_1693_);
lean_dec_ref(v___y_1693_);
lean_dec_ref(v_x_1692_);
return v_res_1695_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__1(lean_object* v_s_1696_, lean_object* v_x_1697_){
_start:
{
lean_inc(v_s_1696_);
return v_s_1696_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__1___boxed(lean_object* v_s_1698_, lean_object* v_x_1699_){
_start:
{
lean_object* v_res_1700_; 
v_res_1700_ = l_Lean_instInhabitedTagAttribute_default___lam__1(v_s_1698_, v_x_1699_);
lean_dec(v_x_1699_);
lean_dec(v_s_1698_);
return v_res_1700_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2(lean_object* v_x_1705_, lean_object* v_x_1706_){
_start:
{
lean_object* v___x_1707_; 
v___x_1707_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__1));
return v___x_1707_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__2___boxed(lean_object* v_x_1708_, lean_object* v_x_1709_){
_start:
{
lean_object* v_res_1710_; 
v_res_1710_ = l_Lean_instInhabitedTagAttribute_default___lam__2(v_x_1708_, v_x_1709_);
lean_dec(v_x_1709_);
lean_dec_ref(v_x_1708_);
return v_res_1710_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__3(lean_object* v_x_1711_){
_start:
{
lean_object* v___x_1712_; 
v___x_1712_ = lean_box(0);
return v___x_1712_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedTagAttribute_default___lam__3___boxed(lean_object* v_x_1713_){
_start:
{
lean_object* v_res_1714_; 
v_res_1714_ = l_Lean_instInhabitedTagAttribute_default___lam__3(v_x_1713_);
lean_dec(v_x_1713_);
return v_res_1714_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__4(void){
_start:
{
lean_object* v___x_1719_; 
v___x_1719_ = l_Lean_instInhabitedEnvExtension_default___redArg();
return v___x_1719_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__5(void){
_start:
{
lean_object* v___f_1720_; lean_object* v___f_1721_; lean_object* v___f_1722_; lean_object* v___f_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; 
v___f_1720_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__3));
v___f_1721_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__2));
v___f_1722_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__1));
v___f_1723_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__0));
v___x_1724_ = lean_box(0);
v___x_1725_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_1726_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1725_);
lean_ctor_set(v___x_1726_, 1, v___x_1724_);
lean_ctor_set(v___x_1726_, 2, v___f_1723_);
lean_ctor_set(v___x_1726_, 3, v___f_1722_);
lean_ctor_set(v___x_1726_, 4, v___f_1721_);
lean_ctor_set(v___x_1726_, 5, v___f_1720_);
return v___x_1726_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default___closed__6(void){
_start:
{
lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; 
v___x_1727_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__5, &l_Lean_instInhabitedTagAttribute_default___closed__5_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__5);
v___x_1728_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default));
v___x_1729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1728_);
lean_ctor_set(v___x_1729_, 1, v___x_1727_);
return v___x_1729_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute_default(void){
_start:
{
lean_object* v___x_1730_; 
v___x_1730_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__6, &l_Lean_instInhabitedTagAttribute_default___closed__6_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__6);
return v___x_1730_;
}
}
static lean_object* _init_l_Lean_instInhabitedTagAttribute(void){
_start:
{
lean_object* v___x_1731_; 
v___x_1731_ = l_Lean_instInhabitedTagAttribute_default;
return v___x_1731_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___auto__1(void){
_start:
{
lean_object* v___x_1732_; 
v___x_1732_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_1732_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1(lean_object* v_x_1733_){
_start:
{
lean_object* v___x_1734_; 
v___x_1734_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0));
return v___x_1734_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__1___boxed(lean_object* v_x_1735_){
_start:
{
lean_object* v_res_1736_; 
v_res_1736_ = l_Lean_registerTagAttribute___lam__1(v_x_1735_);
lean_dec(v_x_1735_);
return v_res_1736_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0(lean_object* v_newState_1737_, lean_object* v_x_1738_, lean_object* v_x_1739_){
_start:
{
if (lean_obj_tag(v_x_1739_) == 0)
{
return v_x_1738_;
}
else
{
lean_object* v_head_1740_; lean_object* v_tail_1741_; uint8_t v___x_1742_; 
v_head_1740_ = lean_ctor_get(v_x_1739_, 0);
lean_inc(v_head_1740_);
v_tail_1741_ = lean_ctor_get(v_x_1739_, 1);
lean_inc(v_tail_1741_);
lean_dec_ref_known(v_x_1739_, 2);
v___x_1742_ = l_Lean_NameSet_contains(v_newState_1737_, v_head_1740_);
if (v___x_1742_ == 0)
{
lean_dec(v_head_1740_);
v_x_1739_ = v_tail_1741_;
goto _start;
}
else
{
lean_object* v___x_1744_; 
v___x_1744_ = l_Lean_NameSet_insert(v_x_1738_, v_head_1740_);
v_x_1738_ = v___x_1744_;
v_x_1739_ = v_tail_1741_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerTagAttribute_spec__0___boxed(lean_object* v_newState_1746_, lean_object* v_x_1747_, lean_object* v_x_1748_){
_start:
{
lean_object* v_res_1749_; 
v_res_1749_ = l_List_foldl___at___00Lean_registerTagAttribute_spec__0(v_newState_1746_, v_x_1747_, v_x_1748_);
lean_dec(v_newState_1746_);
return v_res_1749_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0(lean_object* v_x_1750_, lean_object* v_newState_1751_, lean_object* v_newConsts_1752_, lean_object* v_s_1753_){
_start:
{
lean_object* v___x_1754_; 
v___x_1754_ = l_List_foldl___at___00Lean_registerTagAttribute_spec__0(v_newState_1751_, v_s_1753_, v_newConsts_1752_);
return v___x_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__0___boxed(lean_object* v_x_1755_, lean_object* v_newState_1756_, lean_object* v_newConsts_1757_, lean_object* v_s_1758_){
_start:
{
lean_object* v_res_1759_; 
v_res_1759_ = l_Lean_registerTagAttribute___lam__0(v_x_1755_, v_newState_1756_, v_newConsts_1757_, v_s_1758_);
lean_dec(v_newState_1756_);
lean_dec(v_x_1755_);
return v_res_1759_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__2(lean_object* v_s_1772_){
_start:
{
lean_object* v___x_1773_; lean_object* v___y_1775_; 
v___x_1773_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__2___closed__5));
if (lean_obj_tag(v_s_1772_) == 0)
{
lean_object* v_size_1779_; 
v_size_1779_ = lean_ctor_get(v_s_1772_, 0);
v___y_1775_ = v_size_1779_;
goto v___jp_1774_;
}
else
{
lean_object* v___x_1780_; 
v___x_1780_ = lean_unsigned_to_nat(0u);
v___y_1775_ = v___x_1780_;
goto v___jp_1774_;
}
v___jp_1774_:
{
lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; 
v___x_1776_ = l_Nat_reprFast(v___y_1775_);
v___x_1777_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1776_);
v___x_1778_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1773_);
lean_ctor_set(v___x_1778_, 1, v___x_1777_);
return v___x_1778_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__2___boxed(lean_object* v_s_1781_){
_start:
{
lean_object* v_res_1782_; 
v_res_1782_ = l_Lean_registerTagAttribute___lam__2(v_s_1781_);
lean_dec(v_s_1781_);
return v_res_1782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(lean_object* v_hi_1783_, lean_object* v_pivot_1784_, lean_object* v_as_1785_, lean_object* v_i_1786_, lean_object* v_k_1787_){
_start:
{
uint8_t v___x_1788_; 
v___x_1788_ = lean_nat_dec_lt(v_k_1787_, v_hi_1783_);
if (v___x_1788_ == 0)
{
lean_object* v___x_1789_; lean_object* v___x_1790_; 
lean_dec(v_k_1787_);
v___x_1789_ = lean_array_fswap(v_as_1785_, v_i_1786_, v_hi_1783_);
v___x_1790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1790_, 0, v_i_1786_);
lean_ctor_set(v___x_1790_, 1, v___x_1789_);
return v___x_1790_;
}
else
{
lean_object* v___x_1791_; uint8_t v___x_1792_; 
v___x_1791_ = lean_array_fget_borrowed(v_as_1785_, v_k_1787_);
v___x_1792_ = l_Lean_Name_quickLt(v___x_1791_, v_pivot_1784_);
if (v___x_1792_ == 0)
{
lean_object* v___x_1793_; lean_object* v___x_1794_; 
v___x_1793_ = lean_unsigned_to_nat(1u);
v___x_1794_ = lean_nat_add(v_k_1787_, v___x_1793_);
lean_dec(v_k_1787_);
v_k_1787_ = v___x_1794_;
goto _start;
}
else
{
lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; 
v___x_1796_ = lean_array_fswap(v_as_1785_, v_i_1786_, v_k_1787_);
v___x_1797_ = lean_unsigned_to_nat(1u);
v___x_1798_ = lean_nat_add(v_i_1786_, v___x_1797_);
lean_dec(v_i_1786_);
v___x_1799_ = lean_nat_add(v_k_1787_, v___x_1797_);
lean_dec(v_k_1787_);
v_as_1785_ = v___x_1796_;
v_i_1786_ = v___x_1798_;
v_k_1787_ = v___x_1799_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg___boxed(lean_object* v_hi_1801_, lean_object* v_pivot_1802_, lean_object* v_as_1803_, lean_object* v_i_1804_, lean_object* v_k_1805_){
_start:
{
lean_object* v_res_1806_; 
v_res_1806_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(v_hi_1801_, v_pivot_1802_, v_as_1803_, v_i_1804_, v_k_1805_);
lean_dec(v_pivot_1802_);
lean_dec(v_hi_1801_);
return v_res_1806_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(lean_object* v_n_1807_, lean_object* v_as_1808_, lean_object* v_lo_1809_, lean_object* v_hi_1810_){
_start:
{
lean_object* v___y_1812_; uint8_t v___x_1822_; 
v___x_1822_ = lean_nat_dec_lt(v_lo_1809_, v_hi_1810_);
if (v___x_1822_ == 0)
{
lean_dec(v_lo_1809_);
return v_as_1808_;
}
else
{
lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v_mid_1825_; lean_object* v___y_1827_; lean_object* v___y_1833_; lean_object* v___x_1838_; lean_object* v___x_1839_; uint8_t v___x_1840_; 
v___x_1823_ = lean_nat_add(v_lo_1809_, v_hi_1810_);
v___x_1824_ = lean_unsigned_to_nat(1u);
v_mid_1825_ = lean_nat_shiftr(v___x_1823_, v___x_1824_);
lean_dec(v___x_1823_);
v___x_1838_ = lean_array_fget_borrowed(v_as_1808_, v_mid_1825_);
v___x_1839_ = lean_array_fget_borrowed(v_as_1808_, v_lo_1809_);
v___x_1840_ = l_Lean_Name_quickLt(v___x_1838_, v___x_1839_);
if (v___x_1840_ == 0)
{
v___y_1833_ = v_as_1808_;
goto v___jp_1832_;
}
else
{
lean_object* v___x_1841_; 
v___x_1841_ = lean_array_fswap(v_as_1808_, v_lo_1809_, v_mid_1825_);
v___y_1833_ = v___x_1841_;
goto v___jp_1832_;
}
v___jp_1826_:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; uint8_t v___x_1830_; 
v___x_1828_ = lean_array_fget_borrowed(v___y_1827_, v_mid_1825_);
v___x_1829_ = lean_array_fget_borrowed(v___y_1827_, v_hi_1810_);
v___x_1830_ = l_Lean_Name_quickLt(v___x_1828_, v___x_1829_);
if (v___x_1830_ == 0)
{
lean_dec(v_mid_1825_);
v___y_1812_ = v___y_1827_;
goto v___jp_1811_;
}
else
{
lean_object* v___x_1831_; 
v___x_1831_ = lean_array_fswap(v___y_1827_, v_mid_1825_, v_hi_1810_);
lean_dec(v_mid_1825_);
v___y_1812_ = v___x_1831_;
goto v___jp_1811_;
}
}
v___jp_1832_:
{
lean_object* v___x_1834_; lean_object* v___x_1835_; uint8_t v___x_1836_; 
v___x_1834_ = lean_array_fget_borrowed(v___y_1833_, v_hi_1810_);
v___x_1835_ = lean_array_fget_borrowed(v___y_1833_, v_lo_1809_);
v___x_1836_ = l_Lean_Name_quickLt(v___x_1834_, v___x_1835_);
if (v___x_1836_ == 0)
{
v___y_1827_ = v___y_1833_;
goto v___jp_1826_;
}
else
{
lean_object* v___x_1837_; 
v___x_1837_ = lean_array_fswap(v___y_1833_, v_lo_1809_, v_hi_1810_);
v___y_1827_ = v___x_1837_;
goto v___jp_1826_;
}
}
}
v___jp_1811_:
{
lean_object* v_pivot_1813_; lean_object* v___x_1814_; lean_object* v_fst_1815_; lean_object* v_snd_1816_; uint8_t v___x_1817_; 
v_pivot_1813_ = lean_array_fget(v___y_1812_, v_hi_1810_);
lean_inc_n(v_lo_1809_, 2);
v___x_1814_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(v_hi_1810_, v_pivot_1813_, v___y_1812_, v_lo_1809_, v_lo_1809_);
lean_dec(v_pivot_1813_);
v_fst_1815_ = lean_ctor_get(v___x_1814_, 0);
lean_inc(v_fst_1815_);
v_snd_1816_ = lean_ctor_get(v___x_1814_, 1);
lean_inc(v_snd_1816_);
lean_dec_ref(v___x_1814_);
v___x_1817_ = lean_nat_dec_le(v_hi_1810_, v_fst_1815_);
if (v___x_1817_ == 0)
{
lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; 
v___x_1818_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_n_1807_, v_snd_1816_, v_lo_1809_, v_fst_1815_);
v___x_1819_ = lean_unsigned_to_nat(1u);
v___x_1820_ = lean_nat_add(v_fst_1815_, v___x_1819_);
lean_dec(v_fst_1815_);
v_as_1808_ = v___x_1818_;
v_lo_1809_ = v___x_1820_;
goto _start;
}
else
{
lean_dec(v_fst_1815_);
lean_dec(v_lo_1809_);
return v_snd_1816_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg___boxed(lean_object* v_n_1842_, lean_object* v_as_1843_, lean_object* v_lo_1844_, lean_object* v_hi_1845_){
_start:
{
lean_object* v_res_1846_; 
v_res_1846_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_n_1842_, v_as_1843_, v_lo_1844_, v_hi_1845_);
lean_dec(v_hi_1845_);
lean_dec(v_n_1842_);
return v_res_1846_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(lean_object* v_env_1847_, lean_object* v_as_1848_, size_t v_i_1849_, size_t v_stop_1850_, lean_object* v_b_1851_){
_start:
{
lean_object* v___y_1853_; uint8_t v___x_1857_; 
v___x_1857_ = lean_usize_dec_eq(v_i_1849_, v_stop_1850_);
if (v___x_1857_ == 0)
{
lean_object* v___x_1858_; uint8_t v___x_1859_; lean_object* v___x_1860_; uint8_t v___x_1861_; 
v___x_1858_ = lean_array_uget_borrowed(v_as_1848_, v_i_1849_);
v___x_1859_ = 1;
lean_inc_ref(v_env_1847_);
v___x_1860_ = l_Lean_Environment_setExporting(v_env_1847_, v___x_1859_);
lean_inc(v___x_1858_);
v___x_1861_ = l_Lean_Environment_contains(v___x_1860_, v___x_1858_, v___x_1859_);
if (v___x_1861_ == 0)
{
v___y_1853_ = v_b_1851_;
goto v___jp_1852_;
}
else
{
lean_object* v___x_1862_; 
lean_inc(v___x_1858_);
v___x_1862_ = lean_array_push(v_b_1851_, v___x_1858_);
v___y_1853_ = v___x_1862_;
goto v___jp_1852_;
}
}
else
{
lean_dec_ref(v_env_1847_);
return v_b_1851_;
}
v___jp_1852_:
{
size_t v___x_1854_; size_t v___x_1855_; 
v___x_1854_ = ((size_t)1ULL);
v___x_1855_ = lean_usize_add(v_i_1849_, v___x_1854_);
v_i_1849_ = v___x_1855_;
v_b_1851_ = v___y_1853_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2___boxed(lean_object* v_env_1863_, lean_object* v_as_1864_, lean_object* v_i_1865_, lean_object* v_stop_1866_, lean_object* v_b_1867_){
_start:
{
size_t v_i_boxed_1868_; size_t v_stop_boxed_1869_; lean_object* v_res_1870_; 
v_i_boxed_1868_ = lean_unbox_usize(v_i_1865_);
lean_dec(v_i_1865_);
v_stop_boxed_1869_ = lean_unbox_usize(v_stop_1866_);
lean_dec(v_stop_1866_);
v_res_1870_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(v_env_1863_, v_as_1864_, v_i_boxed_1868_, v_stop_boxed_1869_, v_b_1867_);
lean_dec_ref(v_as_1864_);
return v_res_1870_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(lean_object* v_init_1871_, lean_object* v_x_1872_){
_start:
{
if (lean_obj_tag(v_x_1872_) == 0)
{
lean_object* v_k_1873_; lean_object* v_l_1874_; lean_object* v_r_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; 
v_k_1873_ = lean_ctor_get(v_x_1872_, 1);
lean_inc(v_k_1873_);
v_l_1874_ = lean_ctor_get(v_x_1872_, 3);
lean_inc(v_l_1874_);
v_r_1875_ = lean_ctor_get(v_x_1872_, 4);
lean_inc(v_r_1875_);
lean_dec_ref_known(v_x_1872_, 5);
v___x_1876_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v_init_1871_, v_l_1874_);
v___x_1877_ = lean_array_push(v___x_1876_, v_k_1873_);
v_init_1871_ = v___x_1877_;
v_x_1872_ = v_r_1875_;
goto _start;
}
else
{
return v_init_1871_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__3(lean_object* v_env_1879_, lean_object* v_es_1880_){
_start:
{
lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___y_1884_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___y_1895_; lean_object* v___y_1896_; uint8_t v___x_1898_; 
v___x_1881_ = lean_unsigned_to_nat(0u);
v___x_1882_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__2___closed__0));
v___x_1892_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v___x_1882_, v_es_1880_);
v___x_1893_ = lean_array_get_size(v___x_1892_);
v___x_1898_ = lean_nat_dec_eq(v___x_1893_, v___x_1881_);
if (v___x_1898_ == 0)
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___y_1902_; uint8_t v___x_1904_; 
v___x_1899_ = lean_unsigned_to_nat(1u);
v___x_1900_ = lean_nat_sub(v___x_1893_, v___x_1899_);
v___x_1904_ = lean_nat_dec_le(v___x_1881_, v___x_1900_);
if (v___x_1904_ == 0)
{
lean_inc(v___x_1900_);
v___y_1902_ = v___x_1900_;
goto v___jp_1901_;
}
else
{
v___y_1902_ = v___x_1881_;
goto v___jp_1901_;
}
v___jp_1901_:
{
uint8_t v___x_1903_; 
v___x_1903_ = lean_nat_dec_le(v___y_1902_, v___x_1900_);
if (v___x_1903_ == 0)
{
lean_dec(v___x_1900_);
lean_inc(v___y_1902_);
v___y_1895_ = v___y_1902_;
v___y_1896_ = v___y_1902_;
goto v___jp_1894_;
}
else
{
v___y_1895_ = v___y_1902_;
v___y_1896_ = v___x_1900_;
goto v___jp_1894_;
}
}
}
else
{
v___y_1884_ = v___x_1892_;
goto v___jp_1883_;
}
v___jp_1883_:
{
lean_object* v___x_1885_; uint8_t v___x_1886_; 
v___x_1885_ = lean_array_get_size(v___y_1884_);
v___x_1886_ = lean_nat_dec_lt(v___x_1881_, v___x_1885_);
if (v___x_1886_ == 0)
{
lean_object* v___x_1887_; 
lean_dec_ref(v_env_1879_);
v___x_1887_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1887_, 0, v___x_1882_);
lean_ctor_set(v___x_1887_, 1, v___x_1882_);
lean_ctor_set(v___x_1887_, 2, v___y_1884_);
return v___x_1887_;
}
else
{
size_t v___x_1888_; size_t v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1888_ = ((size_t)0ULL);
v___x_1889_ = lean_usize_of_nat(v___x_1885_);
v___x_1890_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerTagAttribute_spec__2(v_env_1879_, v___y_1884_, v___x_1888_, v___x_1889_, v___x_1882_);
lean_inc_ref(v___x_1890_);
v___x_1891_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1891_, 0, v___x_1890_);
lean_ctor_set(v___x_1891_, 1, v___x_1890_);
lean_ctor_set(v___x_1891_, 2, v___y_1884_);
return v___x_1891_;
}
}
v___jp_1894_:
{
lean_object* v___x_1897_; 
v___x_1897_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v___x_1893_, v___x_1892_, v___y_1895_, v___y_1896_);
lean_dec(v___y_1896_);
v___y_1884_ = v___x_1897_;
goto v___jp_1883_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4(lean_object* v_name_1905_, lean_object* v_decl_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_){
_start:
{
lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; 
v___x_1910_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_1911_ = l_Lean_MessageData_ofName(v_name_1905_);
v___x_1912_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1912_, 0, v___x_1910_);
lean_ctor_set(v___x_1912_, 1, v___x_1911_);
v___x_1913_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_1914_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1914_, 0, v___x_1912_);
lean_ctor_set(v___x_1914_, 1, v___x_1913_);
v___x_1915_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1914_, v___y_1907_, v___y_1908_);
return v___x_1915_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__4___boxed(lean_object* v_name_1916_, lean_object* v_decl_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_){
_start:
{
lean_object* v_res_1921_; 
v_res_1921_ = l_Lean_registerTagAttribute___lam__4(v_name_1916_, v_decl_1917_, v___y_1918_, v___y_1919_);
lean_dec(v___y_1919_);
lean_dec_ref(v___y_1918_);
lean_dec(v_decl_1917_);
return v_res_1921_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5(lean_object* v___x_1922_, lean_object* v_x_1923_, lean_object* v_x_1924_){
_start:
{
lean_object* v___x_1926_; 
v___x_1926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1926_, 0, v___x_1922_);
return v___x_1926_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__5___boxed(lean_object* v___x_1927_, lean_object* v_x_1928_, lean_object* v_x_1929_, lean_object* v___y_1930_){
_start:
{
lean_object* v_res_1931_; 
v_res_1931_ = l_Lean_registerTagAttribute___lam__5(v___x_1927_, v_x_1928_, v_x_1929_);
lean_dec_ref(v_x_1929_);
lean_dec_ref(v_x_1928_);
return v_res_1931_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6(lean_object* v___x_1932_){
_start:
{
lean_object* v___x_1934_; 
v___x_1934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1934_, 0, v___x_1932_);
return v___x_1934_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__6___boxed(lean_object* v___x_1935_, lean_object* v___y_1936_){
_start:
{
lean_object* v_res_1937_; 
v_res_1937_ = l_Lean_registerTagAttribute___lam__6(v___x_1935_);
return v_res_1937_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__7(lean_object* v_a_1938_, lean_object* v_decl_1939_, lean_object* v_s_1940_){
_start:
{
lean_object* v_addEntryFn_1941_; lean_object* v_importedEntries_1942_; lean_object* v_state_1943_; lean_object* v___x_1945_; uint8_t v_isShared_1946_; uint8_t v_isSharedCheck_1951_; 
v_addEntryFn_1941_ = lean_ctor_get(v_a_1938_, 3);
lean_inc(v_addEntryFn_1941_);
lean_dec_ref(v_a_1938_);
v_importedEntries_1942_ = lean_ctor_get(v_s_1940_, 0);
v_state_1943_ = lean_ctor_get(v_s_1940_, 1);
v_isSharedCheck_1951_ = !lean_is_exclusive(v_s_1940_);
if (v_isSharedCheck_1951_ == 0)
{
v___x_1945_ = v_s_1940_;
v_isShared_1946_ = v_isSharedCheck_1951_;
goto v_resetjp_1944_;
}
else
{
lean_inc(v_state_1943_);
lean_inc(v_importedEntries_1942_);
lean_dec(v_s_1940_);
v___x_1945_ = lean_box(0);
v_isShared_1946_ = v_isSharedCheck_1951_;
goto v_resetjp_1944_;
}
v_resetjp_1944_:
{
lean_object* v_state_1947_; lean_object* v___x_1949_; 
v_state_1947_ = lean_apply_2(v_addEntryFn_1941_, v_state_1943_, v_decl_1939_);
if (v_isShared_1946_ == 0)
{
lean_ctor_set(v___x_1945_, 1, v_state_1947_);
v___x_1949_ = v___x_1945_;
goto v_reusejp_1948_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v_importedEntries_1942_);
lean_ctor_set(v_reuseFailAlloc_1950_, 1, v_state_1947_);
v___x_1949_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1948_;
}
v_reusejp_1948_:
{
return v___x_1949_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(lean_object* v_attrName_1952_, lean_object* v_declName_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_){
_start:
{
lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; uint8_t v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; 
v___x_1957_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1958_ = l_Lean_MessageData_ofName(v_attrName_1952_);
v___x_1959_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1959_, 0, v___x_1957_);
lean_ctor_set(v___x_1959_, 1, v___x_1958_);
v___x_1960_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1961_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1959_);
lean_ctor_set(v___x_1961_, 1, v___x_1960_);
v___x_1962_ = 0;
v___x_1963_ = l_Lean_MessageData_ofConstName(v_declName_1953_, v___x_1962_);
v___x_1964_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1964_, 0, v___x_1961_);
lean_ctor_set(v___x_1964_, 1, v___x_1963_);
v___x_1965_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__5);
v___x_1966_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1964_);
lean_ctor_set(v___x_1966_, 1, v___x_1965_);
v___x_1967_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1966_, v___y_1954_, v___y_1955_);
return v___x_1967_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg___boxed(lean_object* v_attrName_1968_, lean_object* v_declName_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_){
_start:
{
lean_object* v_res_1973_; 
v_res_1973_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_attrName_1968_, v_declName_1969_, v___y_1970_, v___y_1971_);
lean_dec(v___y_1971_);
lean_dec_ref(v___y_1970_);
return v_res_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(lean_object* v_attrName_1974_, lean_object* v_declName_1975_, lean_object* v_asyncPrefix_x3f_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_){
_start:
{
lean_object* v___y_1981_; 
if (lean_obj_tag(v_asyncPrefix_x3f_1976_) == 0)
{
lean_object* v___x_1994_; 
v___x_1994_ = l_Lean_MessageData_nil;
v___y_1981_ = v___x_1994_;
goto v___jp_1980_;
}
else
{
lean_object* v_val_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; 
v_val_1995_ = lean_ctor_get(v_asyncPrefix_x3f_1976_, 0);
lean_inc(v_val_1995_);
lean_dec_ref_known(v_asyncPrefix_x3f_1976_, 1);
v___x_1996_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__3);
v___x_1997_ = l_Lean_MessageData_ofName(v_val_1995_);
v___x_1998_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1998_, 0, v___x_1996_);
lean_ctor_set(v___x_1998_, 1, v___x_1997_);
v___x_1999_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_2000_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2000_, 0, v___x_1998_);
lean_ctor_set(v___x_2000_, 1, v___x_1999_);
v___y_1981_ = v___x_2000_;
goto v___jp_1980_;
}
v___jp_1980_:
{
lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; uint8_t v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; 
v___x_1982_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__1);
v___x_1983_ = l_Lean_MessageData_ofName(v_attrName_1974_);
v___x_1984_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1982_);
lean_ctor_set(v___x_1984_, 1, v___x_1983_);
v___x_1985_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___redArg___closed__3);
v___x_1986_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1986_, 0, v___x_1984_);
lean_ctor_set(v___x_1986_, 1, v___x_1985_);
v___x_1987_ = 0;
v___x_1988_ = l_Lean_MessageData_ofConstName(v_declName_1975_, v___x_1987_);
v___x_1989_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1989_, 0, v___x_1986_);
lean_ctor_set(v___x_1989_, 1, v___x_1988_);
v___x_1990_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___redArg___closed__1);
v___x_1991_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1989_);
lean_ctor_set(v___x_1991_, 1, v___x_1990_);
v___x_1992_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1992_, 0, v___x_1991_);
lean_ctor_set(v___x_1992_, 1, v___y_1981_);
v___x_1993_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_1992_, v___y_1977_, v___y_1978_);
return v___x_1993_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg___boxed(lean_object* v_attrName_2001_, lean_object* v_declName_2002_, lean_object* v_asyncPrefix_x3f_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_){
_start:
{
lean_object* v_res_2007_; 
v_res_2007_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_attrName_2001_, v_declName_2002_, v_asyncPrefix_x3f_2003_, v___y_2004_, v___y_2005_);
lean_dec(v___y_2005_);
lean_dec_ref(v___y_2004_);
return v_res_2007_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(lean_object* v_name_2008_, uint8_t v_kind_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_){
_start:
{
lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___y_2019_; 
v___x_2013_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__1);
v___x_2014_ = l_Lean_MessageData_ofName(v_name_2008_);
v___x_2015_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2015_, 0, v___x_2013_);
lean_ctor_set(v___x_2015_, 1, v___x_2014_);
v___x_2016_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__3);
v___x_2017_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2015_);
lean_ctor_set(v___x_2017_, 1, v___x_2016_);
switch(v_kind_2009_)
{
case 0:
{
lean_object* v___x_2026_; 
v___x_2026_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__0));
v___y_2019_ = v___x_2026_;
goto v___jp_2018_;
}
case 1:
{
lean_object* v___x_2027_; 
v___x_2027_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__1));
v___y_2019_ = v___x_2027_;
goto v___jp_2018_;
}
default: 
{
lean_object* v___x_2028_; 
v___x_2028_ = ((lean_object*)(l_Lean_instToStringAttributeKind___lam__0___closed__2));
v___y_2019_ = v___x_2028_;
goto v___jp_2018_;
}
}
v___jp_2018_:
{
lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; 
lean_inc_ref(v___y_2019_);
v___x_2020_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2020_, 0, v___y_2019_);
v___x_2021_ = l_Lean_MessageData_ofFormat(v___x_2020_);
v___x_2022_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2022_, 0, v___x_2017_);
lean_ctor_set(v___x_2022_, 1, v___x_2021_);
v___x_2023_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___redArg___closed__5);
v___x_2024_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2024_, 0, v___x_2022_);
lean_ctor_set(v___x_2024_, 1, v___x_2023_);
v___x_2025_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_2024_, v___y_2010_, v___y_2011_);
return v___x_2025_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg___boxed(lean_object* v_name_2029_, lean_object* v_kind_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_){
_start:
{
uint8_t v_kind_boxed_2034_; lean_object* v_res_2035_; 
v_kind_boxed_2034_ = lean_unbox(v_kind_2030_);
v_res_2035_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2029_, v_kind_boxed_2034_, v___y_2031_, v___y_2032_);
lean_dec(v___y_2032_);
lean_dec_ref(v___y_2031_);
return v_res_2035_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8(lean_object* v_a_2036_, lean_object* v_validate_2037_, lean_object* v_name_2038_, lean_object* v_decl_2039_, lean_object* v_stx_2040_, uint8_t v_kind_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_){
_start:
{
lean_object* v___y_2046_; lean_object* v___y_2047_; lean_object* v_nextMacroScope_2048_; lean_object* v_ngen_2049_; lean_object* v_auxDeclNGen_2050_; lean_object* v_traceState_2051_; lean_object* v_recordedDeps_2052_; lean_object* v_messages_2053_; lean_object* v_infoState_2054_; lean_object* v_snapshotTasks_2055_; lean_object* v___y_2056_; lean_object* v___f_2061_; lean_object* v___y_2063_; lean_object* v___y_2064_; lean_object* v___y_2085_; lean_object* v___y_2086_; lean_object* v___y_2087_; lean_object* v___x_2098_; 
lean_inc(v_decl_2039_);
lean_inc_ref(v_a_2036_);
v___f_2061_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__7), 3, 2);
lean_closure_set(v___f_2061_, 0, v_a_2036_);
lean_closure_set(v___f_2061_, 1, v_decl_2039_);
v___x_2098_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_2040_, v___y_2042_, v___y_2043_);
if (lean_obj_tag(v___x_2098_) == 0)
{
uint8_t v___x_2099_; uint8_t v___x_2100_; 
lean_dec_ref_known(v___x_2098_, 1);
v___x_2099_ = 0;
v___x_2100_ = l_Lean_instBEqAttributeKind_beq(v_kind_2041_, v___x_2099_);
if (v___x_2100_ == 0)
{
lean_object* v___x_2101_; 
lean_dec_ref(v___f_2061_);
lean_dec(v_decl_2039_);
lean_dec_ref(v_validate_2037_);
lean_dec_ref(v_a_2036_);
v___x_2101_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2038_, v_kind_2041_, v___y_2042_, v___y_2043_);
return v___x_2101_;
}
else
{
goto v___jp_2093_;
}
}
else
{
lean_dec_ref(v___f_2061_);
lean_dec(v_decl_2039_);
lean_dec(v_name_2038_);
lean_dec_ref(v_validate_2037_);
lean_dec_ref(v_a_2036_);
return v___x_2098_;
}
v___jp_2045_:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; 
v___x_2057_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_2058_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2058_, 0, v___y_2056_);
lean_ctor_set(v___x_2058_, 1, v_nextMacroScope_2048_);
lean_ctor_set(v___x_2058_, 2, v_ngen_2049_);
lean_ctor_set(v___x_2058_, 3, v_auxDeclNGen_2050_);
lean_ctor_set(v___x_2058_, 4, v_traceState_2051_);
lean_ctor_set(v___x_2058_, 5, v___x_2057_);
lean_ctor_set(v___x_2058_, 6, v_recordedDeps_2052_);
lean_ctor_set(v___x_2058_, 7, v_messages_2053_);
lean_ctor_set(v___x_2058_, 8, v_infoState_2054_);
lean_ctor_set(v___x_2058_, 9, v_snapshotTasks_2055_);
v___x_2059_ = lean_st_ref_put(v___y_2046_, v___x_2058_);
v___x_2060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2060_, 0, v___y_2047_);
return v___x_2060_;
}
v___jp_2062_:
{
lean_object* v___x_2065_; 
lean_inc(v___y_2064_);
lean_inc_ref(v___y_2063_);
lean_inc(v_decl_2039_);
v___x_2065_ = lean_apply_4(v_validate_2037_, v_decl_2039_, v___y_2063_, v___y_2064_, lean_box(0));
if (lean_obj_tag(v___x_2065_) == 0)
{
lean_object* v___x_2066_; lean_object* v_toEnvExtension_2067_; lean_object* v_env_2068_; lean_object* v_nextMacroScope_2069_; lean_object* v_ngen_2070_; lean_object* v_auxDeclNGen_2071_; lean_object* v_traceState_2072_; lean_object* v_recordedDeps_2073_; lean_object* v_messages_2074_; lean_object* v_infoState_2075_; lean_object* v_snapshotTasks_2076_; lean_object* v_asyncMode_2077_; uint8_t v_logWrites_2078_; lean_object* v___x_2079_; uint8_t v___x_2080_; 
lean_dec_ref_known(v___x_2065_, 1);
v___x_2066_ = lean_st_ref_take(v___y_2064_);
v_toEnvExtension_2067_ = lean_ctor_get(v_a_2036_, 0);
lean_inc_ref(v_toEnvExtension_2067_);
lean_dec_ref(v_a_2036_);
v_env_2068_ = lean_ctor_get(v___x_2066_, 0);
lean_inc_ref(v_env_2068_);
v_nextMacroScope_2069_ = lean_ctor_get(v___x_2066_, 1);
lean_inc(v_nextMacroScope_2069_);
v_ngen_2070_ = lean_ctor_get(v___x_2066_, 2);
lean_inc_ref(v_ngen_2070_);
v_auxDeclNGen_2071_ = lean_ctor_get(v___x_2066_, 3);
lean_inc_ref(v_auxDeclNGen_2071_);
v_traceState_2072_ = lean_ctor_get(v___x_2066_, 4);
lean_inc_ref(v_traceState_2072_);
v_recordedDeps_2073_ = lean_ctor_get(v___x_2066_, 6);
lean_inc_ref(v_recordedDeps_2073_);
v_messages_2074_ = lean_ctor_get(v___x_2066_, 7);
lean_inc_ref(v_messages_2074_);
v_infoState_2075_ = lean_ctor_get(v___x_2066_, 8);
lean_inc_ref(v_infoState_2075_);
v_snapshotTasks_2076_ = lean_ctor_get(v___x_2066_, 9);
lean_inc_ref(v_snapshotTasks_2076_);
lean_dec(v___x_2066_);
v_asyncMode_2077_ = lean_ctor_get(v_toEnvExtension_2067_, 2);
lean_inc(v_asyncMode_2077_);
v_logWrites_2078_ = lean_ctor_get_uint8(v_toEnvExtension_2067_, sizeof(void*)*6);
v___x_2079_ = lean_box(0);
v___x_2080_ = 1;
if (v_logWrites_2078_ == 0)
{
lean_object* v___x_2081_; 
v___x_2081_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2067_, v_env_2068_, v___f_2061_, v_asyncMode_2077_, v_decl_2039_, v___x_2080_);
lean_dec(v_asyncMode_2077_);
v___y_2046_ = v___y_2064_;
v___y_2047_ = v___x_2079_;
v_nextMacroScope_2048_ = v_nextMacroScope_2069_;
v_ngen_2049_ = v_ngen_2070_;
v_auxDeclNGen_2050_ = v_auxDeclNGen_2071_;
v_traceState_2051_ = v_traceState_2072_;
v_recordedDeps_2052_ = v_recordedDeps_2073_;
v_messages_2053_ = v_messages_2074_;
v_infoState_2054_ = v_infoState_2075_;
v_snapshotTasks_2055_ = v_snapshotTasks_2076_;
v___y_2056_ = v___x_2081_;
goto v___jp_2045_;
}
else
{
lean_object* v___x_2082_; lean_object* v___x_2083_; 
lean_inc(v_decl_2039_);
v___x_2082_ = l_Lean_Environment_logDeclChange(v_env_2068_, v_decl_2039_);
v___x_2083_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2067_, v___x_2082_, v___f_2061_, v_asyncMode_2077_, v_decl_2039_, v___x_2080_);
lean_dec(v_asyncMode_2077_);
v___y_2046_ = v___y_2064_;
v___y_2047_ = v___x_2079_;
v_nextMacroScope_2048_ = v_nextMacroScope_2069_;
v_ngen_2049_ = v_ngen_2070_;
v_auxDeclNGen_2050_ = v_auxDeclNGen_2071_;
v_traceState_2051_ = v_traceState_2072_;
v_recordedDeps_2052_ = v_recordedDeps_2073_;
v_messages_2053_ = v_messages_2074_;
v_infoState_2054_ = v_infoState_2075_;
v_snapshotTasks_2055_ = v_snapshotTasks_2076_;
v___y_2056_ = v___x_2083_;
goto v___jp_2045_;
}
}
else
{
lean_dec_ref(v___f_2061_);
lean_dec(v_decl_2039_);
lean_dec_ref(v_a_2036_);
return v___x_2065_;
}
}
v___jp_2084_:
{
lean_object* v_toEnvExtension_2088_; lean_object* v_asyncMode_2089_; uint8_t v___x_2090_; 
v_toEnvExtension_2088_ = lean_ctor_get(v_a_2036_, 0);
v_asyncMode_2089_ = lean_ctor_get(v_toEnvExtension_2088_, 2);
lean_inc(v_decl_2039_);
lean_inc_ref(v___y_2085_);
v___x_2090_ = l_Lean_EnvExtension_asyncMayModify___redArg(v___y_2085_, v_decl_2039_, v_asyncMode_2089_);
if (v___x_2090_ == 0)
{
lean_object* v___x_2091_; lean_object* v___x_2092_; 
lean_dec_ref(v___f_2061_);
lean_dec_ref(v_validate_2037_);
lean_dec_ref(v_a_2036_);
v___x_2091_ = l_Lean_Environment_asyncPrefix_x3f(v___y_2085_);
v___x_2092_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_name_2038_, v_decl_2039_, v___x_2091_, v___y_2086_, v___y_2087_);
return v___x_2092_;
}
else
{
lean_dec_ref(v___y_2085_);
lean_dec(v_name_2038_);
v___y_2063_ = v___y_2086_;
v___y_2064_ = v___y_2087_;
goto v___jp_2062_;
}
}
v___jp_2093_:
{
lean_object* v___x_2094_; lean_object* v_env_2095_; lean_object* v___x_2096_; 
v___x_2094_ = lean_st_ref_get(v___y_2043_);
v_env_2095_ = lean_ctor_get(v___x_2094_, 0);
lean_inc_ref(v_env_2095_);
lean_dec(v___x_2094_);
v___x_2096_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2095_, v_decl_2039_);
if (lean_obj_tag(v___x_2096_) == 0)
{
v___y_2085_ = v_env_2095_;
v___y_2086_ = v___y_2042_;
v___y_2087_ = v___y_2043_;
goto v___jp_2084_;
}
else
{
lean_object* v___x_2097_; 
lean_dec_ref_known(v___x_2096_, 1);
lean_dec_ref(v_env_2095_);
lean_dec_ref(v___f_2061_);
lean_dec_ref(v_validate_2037_);
lean_dec_ref(v_a_2036_);
v___x_2097_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_name_2038_, v_decl_2039_, v___y_2042_, v___y_2043_);
return v___x_2097_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___lam__8___boxed(lean_object* v_a_2102_, lean_object* v_validate_2103_, lean_object* v_name_2104_, lean_object* v_decl_2105_, lean_object* v_stx_2106_, lean_object* v_kind_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_){
_start:
{
uint8_t v_kind_boxed_2111_; lean_object* v_res_2112_; 
v_kind_boxed_2111_ = lean_unbox(v_kind_2107_);
v_res_2112_ = l_Lean_registerTagAttribute___lam__8(v_a_2102_, v_validate_2103_, v_name_2104_, v_decl_2105_, v_stx_2106_, v_kind_boxed_2111_, v___y_2108_, v___y_2109_);
lean_dec(v___y_2109_);
lean_dec_ref(v___y_2108_);
return v_res_2112_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___closed__5(void){
_start:
{
lean_object* v___x_2118_; lean_object* v___f_2119_; 
v___x_2118_ = l_Lean_NameSet_empty;
v___f_2119_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__5___boxed), 4, 1);
lean_closure_set(v___f_2119_, 0, v___x_2118_);
return v___f_2119_;
}
}
static lean_object* _init_l_Lean_registerTagAttribute___closed__6(void){
_start:
{
lean_object* v___x_2120_; lean_object* v___f_2121_; 
v___x_2120_ = l_Lean_NameSet_empty;
v___f_2121_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__6___boxed), 2, 1);
lean_closure_set(v___f_2121_, 0, v___x_2120_);
return v___f_2121_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute(lean_object* v_name_2124_, lean_object* v_descr_2125_, lean_object* v_validate_2126_, lean_object* v_ref_2127_, uint8_t v_applicationTime_2128_, lean_object* v_asyncMode_2129_, uint8_t v_logWrites_2130_){
_start:
{
lean_object* v___f_2132_; lean_object* v___f_2133_; lean_object* v___f_2134_; lean_object* v___f_2135_; lean_object* v___f_2136_; lean_object* v___f_2137_; lean_object* v___f_2138_; lean_object* v___f_2139_; lean_object* v___x_2140_; uint8_t v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; 
v___f_2132_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
v___f_2133_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__0));
v___f_2134_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__2));
v___f_2135_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__3));
v___f_2136_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__4));
lean_inc(v_name_2124_);
v___f_2137_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__4___boxed), 5, 1);
lean_closure_set(v___f_2137_, 0, v_name_2124_);
v___f_2138_ = lean_obj_once(&l_Lean_registerTagAttribute___closed__5, &l_Lean_registerTagAttribute___closed__5_once, _init_l_Lean_registerTagAttribute___closed__5);
v___f_2139_ = lean_obj_once(&l_Lean_registerTagAttribute___closed__6, &l_Lean_registerTagAttribute___closed__6_once, _init_l_Lean_registerTagAttribute___closed__6);
v___x_2140_ = ((lean_object*)(l_Lean_registerTagAttribute___closed__7));
v___x_2141_ = 0;
lean_inc(v_ref_2127_);
v___x_2142_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_2142_, 0, v_ref_2127_);
lean_ctor_set(v___x_2142_, 1, v___f_2139_);
lean_ctor_set(v___x_2142_, 2, v___f_2138_);
lean_ctor_set(v___x_2142_, 3, v___f_2136_);
lean_ctor_set(v___x_2142_, 4, v___f_2135_);
lean_ctor_set(v___x_2142_, 5, v___f_2134_);
lean_ctor_set(v___x_2142_, 6, v_asyncMode_2129_);
lean_ctor_set(v___x_2142_, 7, v___x_2140_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*8, v___x_2141_);
lean_ctor_set_uint8(v___x_2142_, sizeof(void*)*8 + 1, v_logWrites_2130_);
v___x_2143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2143_, 0, v___x_2142_);
lean_ctor_set(v___x_2143_, 1, v___f_2133_);
v___x_2144_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2143_);
if (lean_obj_tag(v___x_2144_) == 0)
{
lean_object* v_a_2145_; lean_object* v___f_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; 
v_a_2145_ = lean_ctor_get(v___x_2144_, 0);
lean_inc_n(v_a_2145_, 2);
lean_dec_ref_known(v___x_2144_, 1);
lean_inc(v_name_2124_);
v___f_2146_ = lean_alloc_closure((void*)(l_Lean_registerTagAttribute___lam__8___boxed), 9, 3);
lean_closure_set(v___f_2146_, 0, v_a_2145_);
lean_closure_set(v___f_2146_, 1, v_validate_2126_);
lean_closure_set(v___f_2146_, 2, v_name_2124_);
v___x_2147_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2147_, 0, v_ref_2127_);
lean_ctor_set(v___x_2147_, 1, v_name_2124_);
lean_ctor_set(v___x_2147_, 2, v_descr_2125_);
lean_ctor_set_uint8(v___x_2147_, sizeof(void*)*3, v_applicationTime_2128_);
v___x_2148_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2148_, 0, v___x_2147_);
lean_ctor_set(v___x_2148_, 1, v___f_2146_);
lean_ctor_set(v___x_2148_, 2, v___f_2137_);
lean_ctor_set(v___x_2148_, 3, v___f_2132_);
lean_inc_ref(v___x_2148_);
v___x_2149_ = l_Lean_registerBuiltinAttribute(v___x_2148_);
if (lean_obj_tag(v___x_2149_) == 0)
{
lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2157_; 
v_isSharedCheck_2157_ = !lean_is_exclusive(v___x_2149_);
if (v_isSharedCheck_2157_ == 0)
{
lean_object* v_unused_2158_; 
v_unused_2158_ = lean_ctor_get(v___x_2149_, 0);
lean_dec(v_unused_2158_);
v___x_2151_ = v___x_2149_;
v_isShared_2152_ = v_isSharedCheck_2157_;
goto v_resetjp_2150_;
}
else
{
lean_dec(v___x_2149_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2157_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
lean_object* v___x_2153_; lean_object* v___x_2155_; 
v___x_2153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2153_, 0, v___x_2148_);
lean_ctor_set(v___x_2153_, 1, v_a_2145_);
if (v_isShared_2152_ == 0)
{
lean_ctor_set(v___x_2151_, 0, v___x_2153_);
v___x_2155_ = v___x_2151_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2156_; 
v_reuseFailAlloc_2156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2156_, 0, v___x_2153_);
v___x_2155_ = v_reuseFailAlloc_2156_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
return v___x_2155_;
}
}
}
else
{
lean_object* v_a_2159_; lean_object* v___x_2161_; uint8_t v_isShared_2162_; uint8_t v_isSharedCheck_2166_; 
lean_dec_ref_known(v___x_2148_, 4);
lean_dec(v_a_2145_);
v_a_2159_ = lean_ctor_get(v___x_2149_, 0);
v_isSharedCheck_2166_ = !lean_is_exclusive(v___x_2149_);
if (v_isSharedCheck_2166_ == 0)
{
v___x_2161_ = v___x_2149_;
v_isShared_2162_ = v_isSharedCheck_2166_;
goto v_resetjp_2160_;
}
else
{
lean_inc(v_a_2159_);
lean_dec(v___x_2149_);
v___x_2161_ = lean_box(0);
v_isShared_2162_ = v_isSharedCheck_2166_;
goto v_resetjp_2160_;
}
v_resetjp_2160_:
{
lean_object* v___x_2164_; 
if (v_isShared_2162_ == 0)
{
v___x_2164_ = v___x_2161_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2165_; 
v_reuseFailAlloc_2165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2165_, 0, v_a_2159_);
v___x_2164_ = v_reuseFailAlloc_2165_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
return v___x_2164_;
}
}
}
}
else
{
lean_object* v_a_2167_; lean_object* v___x_2169_; uint8_t v_isShared_2170_; uint8_t v_isSharedCheck_2174_; 
lean_dec_ref(v___f_2137_);
lean_dec(v_ref_2127_);
lean_dec_ref(v_validate_2126_);
lean_dec_ref(v_descr_2125_);
lean_dec(v_name_2124_);
v_a_2167_ = lean_ctor_get(v___x_2144_, 0);
v_isSharedCheck_2174_ = !lean_is_exclusive(v___x_2144_);
if (v_isSharedCheck_2174_ == 0)
{
v___x_2169_ = v___x_2144_;
v_isShared_2170_ = v_isSharedCheck_2174_;
goto v_resetjp_2168_;
}
else
{
lean_inc(v_a_2167_);
lean_dec(v___x_2144_);
v___x_2169_ = lean_box(0);
v_isShared_2170_ = v_isSharedCheck_2174_;
goto v_resetjp_2168_;
}
v_resetjp_2168_:
{
lean_object* v___x_2172_; 
if (v_isShared_2170_ == 0)
{
v___x_2172_ = v___x_2169_;
goto v_reusejp_2171_;
}
else
{
lean_object* v_reuseFailAlloc_2173_; 
v_reuseFailAlloc_2173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2173_, 0, v_a_2167_);
v___x_2172_ = v_reuseFailAlloc_2173_;
goto v_reusejp_2171_;
}
v_reusejp_2171_:
{
return v___x_2172_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerTagAttribute___boxed(lean_object* v_name_2175_, lean_object* v_descr_2176_, lean_object* v_validate_2177_, lean_object* v_ref_2178_, lean_object* v_applicationTime_2179_, lean_object* v_asyncMode_2180_, lean_object* v_logWrites_2181_, lean_object* v_a_2182_){
_start:
{
uint8_t v_applicationTime_boxed_2183_; uint8_t v_logWrites_boxed_2184_; lean_object* v_res_2185_; 
v_applicationTime_boxed_2183_ = lean_unbox(v_applicationTime_2179_);
v_logWrites_boxed_2184_ = lean_unbox(v_logWrites_2181_);
v_res_2185_ = l_Lean_registerTagAttribute(v_name_2175_, v_descr_2176_, v_validate_2177_, v_ref_2178_, v_applicationTime_boxed_2183_, v_asyncMode_2180_, v_logWrites_boxed_2184_);
return v_res_2185_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1(lean_object* v_init_2186_, lean_object* v_t_2187_){
_start:
{
lean_object* v___x_2188_; 
v___x_2188_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerTagAttribute_spec__1_spec__1(v_init_2186_, v_t_2187_);
return v___x_2188_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3(lean_object* v_n_2189_, lean_object* v_as_2190_, lean_object* v_lo_2191_, lean_object* v_hi_2192_, lean_object* v_w_2193_, lean_object* v_hlo_2194_, lean_object* v_hhi_2195_){
_start:
{
lean_object* v___x_2196_; 
v___x_2196_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___redArg(v_n_2189_, v_as_2190_, v_lo_2191_, v_hi_2192_);
return v___x_2196_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3___boxed(lean_object* v_n_2197_, lean_object* v_as_2198_, lean_object* v_lo_2199_, lean_object* v_hi_2200_, lean_object* v_w_2201_, lean_object* v_hlo_2202_, lean_object* v_hhi_2203_){
_start:
{
lean_object* v_res_2204_; 
v_res_2204_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3(v_n_2197_, v_as_2198_, v_lo_2199_, v_hi_2200_, v_w_2201_, v_hlo_2202_, v_hhi_2203_);
lean_dec(v_hi_2200_);
lean_dec(v_n_2197_);
return v_res_2204_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(lean_object* v_00_u03b1_2205_, lean_object* v_attrName_2206_, lean_object* v_declName_2207_, lean_object* v_asyncPrefix_x3f_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_){
_start:
{
lean_object* v___x_2212_; 
v___x_2212_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___redArg(v_attrName_2206_, v_declName_2207_, v_asyncPrefix_x3f_2208_, v___y_2209_, v___y_2210_);
return v___x_2212_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4___boxed(lean_object* v_00_u03b1_2213_, lean_object* v_attrName_2214_, lean_object* v_declName_2215_, lean_object* v_asyncPrefix_x3f_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_){
_start:
{
lean_object* v_res_2220_; 
v_res_2220_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_registerTagAttribute_spec__4(v_00_u03b1_2213_, v_attrName_2214_, v_declName_2215_, v_asyncPrefix_x3f_2216_, v___y_2217_, v___y_2218_);
lean_dec(v___y_2218_);
lean_dec_ref(v___y_2217_);
return v_res_2220_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(lean_object* v_00_u03b1_2221_, lean_object* v_attrName_2222_, lean_object* v_declName_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_){
_start:
{
lean_object* v___x_2227_; 
v___x_2227_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_attrName_2222_, v_declName_2223_, v___y_2224_, v___y_2225_);
return v___x_2227_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___boxed(lean_object* v_00_u03b1_2228_, lean_object* v_attrName_2229_, lean_object* v_declName_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_){
_start:
{
lean_object* v_res_2234_; 
v_res_2234_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5(v_00_u03b1_2228_, v_attrName_2229_, v_declName_2230_, v___y_2231_, v___y_2232_);
lean_dec(v___y_2232_);
lean_dec_ref(v___y_2231_);
return v_res_2234_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(lean_object* v_00_u03b1_2235_, lean_object* v_name_2236_, uint8_t v_kind_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_){
_start:
{
lean_object* v___x_2241_; 
v___x_2241_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_2236_, v_kind_2237_, v___y_2238_, v___y_2239_);
return v___x_2241_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___boxed(lean_object* v_00_u03b1_2242_, lean_object* v_name_2243_, lean_object* v_kind_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_){
_start:
{
uint8_t v_kind_boxed_2248_; lean_object* v_res_2249_; 
v_kind_boxed_2248_ = lean_unbox(v_kind_2244_);
v_res_2249_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6(v_00_u03b1_2242_, v_name_2243_, v_kind_boxed_2248_, v___y_2245_, v___y_2246_);
lean_dec(v___y_2246_);
lean_dec_ref(v___y_2245_);
return v_res_2249_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4(lean_object* v_n_2250_, lean_object* v_lo_2251_, lean_object* v_hi_2252_, lean_object* v_hhi_2253_, lean_object* v_pivot_2254_, lean_object* v_as_2255_, lean_object* v_i_2256_, lean_object* v_k_2257_, lean_object* v_ilo_2258_, lean_object* v_ik_2259_, lean_object* v_w_2260_){
_start:
{
lean_object* v___x_2261_; 
v___x_2261_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___redArg(v_hi_2252_, v_pivot_2254_, v_as_2255_, v_i_2256_, v_k_2257_);
return v___x_2261_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4___boxed(lean_object* v_n_2262_, lean_object* v_lo_2263_, lean_object* v_hi_2264_, lean_object* v_hhi_2265_, lean_object* v_pivot_2266_, lean_object* v_as_2267_, lean_object* v_i_2268_, lean_object* v_k_2269_, lean_object* v_ilo_2270_, lean_object* v_ik_2271_, lean_object* v_w_2272_){
_start:
{
lean_object* v_res_2273_; 
v_res_2273_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerTagAttribute_spec__3_spec__4(v_n_2262_, v_lo_2263_, v_hi_2264_, v_hhi_2265_, v_pivot_2266_, v_as_2267_, v_i_2268_, v_k_2269_, v_ilo_2270_, v_ik_2271_, v_w_2272_);
lean_dec(v_pivot_2266_);
lean_dec(v_hi_2264_);
lean_dec(v_lo_2263_);
lean_dec(v_n_2262_);
return v_res_2273_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__0(lean_object* v_addEntryFn_2274_, lean_object* v_decl_2275_, lean_object* v_s_2276_){
_start:
{
lean_object* v_importedEntries_2277_; lean_object* v_state_2278_; lean_object* v___x_2280_; uint8_t v_isShared_2281_; uint8_t v_isSharedCheck_2286_; 
v_importedEntries_2277_ = lean_ctor_get(v_s_2276_, 0);
v_state_2278_ = lean_ctor_get(v_s_2276_, 1);
v_isSharedCheck_2286_ = !lean_is_exclusive(v_s_2276_);
if (v_isSharedCheck_2286_ == 0)
{
v___x_2280_ = v_s_2276_;
v_isShared_2281_ = v_isSharedCheck_2286_;
goto v_resetjp_2279_;
}
else
{
lean_inc(v_state_2278_);
lean_inc(v_importedEntries_2277_);
lean_dec(v_s_2276_);
v___x_2280_ = lean_box(0);
v_isShared_2281_ = v_isSharedCheck_2286_;
goto v_resetjp_2279_;
}
v_resetjp_2279_:
{
lean_object* v_state_2282_; lean_object* v___x_2284_; 
v_state_2282_ = lean_apply_2(v_addEntryFn_2274_, v_state_2278_, v_decl_2275_);
if (v_isShared_2281_ == 0)
{
lean_ctor_set(v___x_2280_, 1, v_state_2282_);
v___x_2284_ = v___x_2280_;
goto v_reusejp_2283_;
}
else
{
lean_object* v_reuseFailAlloc_2285_; 
v_reuseFailAlloc_2285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2285_, 0, v_importedEntries_2277_);
lean_ctor_set(v_reuseFailAlloc_2285_, 1, v_state_2282_);
v___x_2284_ = v_reuseFailAlloc_2285_;
goto v_reusejp_2283_;
}
v_reusejp_2283_:
{
return v___x_2284_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__1(lean_object* v_attr_2287_, lean_object* v_decl_2288_, lean_object* v_env_2289_){
_start:
{
lean_object* v_ext_2290_; lean_object* v_toEnvExtension_2291_; lean_object* v_addEntryFn_2292_; lean_object* v_asyncMode_2293_; uint8_t v_logWrites_2294_; lean_object* v___f_2295_; uint8_t v___x_2296_; 
v_ext_2290_ = lean_ctor_get(v_attr_2287_, 1);
lean_inc_ref(v_ext_2290_);
lean_dec_ref(v_attr_2287_);
v_toEnvExtension_2291_ = lean_ctor_get(v_ext_2290_, 0);
lean_inc_ref(v_toEnvExtension_2291_);
v_addEntryFn_2292_ = lean_ctor_get(v_ext_2290_, 3);
lean_inc(v_addEntryFn_2292_);
lean_dec_ref(v_ext_2290_);
v_asyncMode_2293_ = lean_ctor_get(v_toEnvExtension_2291_, 2);
lean_inc(v_asyncMode_2293_);
v_logWrites_2294_ = lean_ctor_get_uint8(v_toEnvExtension_2291_, sizeof(void*)*6);
lean_inc(v_decl_2288_);
v___f_2295_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2295_, 0, v_addEntryFn_2292_);
lean_closure_set(v___f_2295_, 1, v_decl_2288_);
v___x_2296_ = 1;
if (v_logWrites_2294_ == 0)
{
lean_object* v___x_2297_; 
v___x_2297_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2291_, v_env_2289_, v___f_2295_, v_asyncMode_2293_, v_decl_2288_, v___x_2296_);
lean_dec(v_asyncMode_2293_);
return v___x_2297_;
}
else
{
lean_object* v___x_2298_; lean_object* v___x_2299_; 
lean_inc_ref(v_toEnvExtension_2291_);
v___x_2298_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2291_, v_env_2289_);
lean_dec_ref(v_env_2289_);
v___x_2299_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2291_, v___x_2298_, v___f_2295_, v_asyncMode_2293_, v_decl_2288_, v___x_2296_);
lean_dec(v_asyncMode_2293_);
return v___x_2299_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__2(lean_object* v_modifyEnv_2300_, lean_object* v___f_2301_, lean_object* v_____r_2302_){
_start:
{
lean_object* v___x_2303_; 
v___x_2303_ = lean_apply_1(v_modifyEnv_2300_, v___f_2301_);
return v___x_2303_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__3(lean_object* v_attr_2304_, lean_object* v_env_2305_, lean_object* v_decl_2306_, lean_object* v_inst_2307_, lean_object* v_inst_2308_, lean_object* v_toBind_2309_, lean_object* v___f_2310_, lean_object* v_modifyEnv_2311_, lean_object* v___f_2312_, lean_object* v_____r_2313_){
_start:
{
lean_object* v_ext_2314_; lean_object* v_toEnvExtension_2315_; lean_object* v_attr_2316_; lean_object* v_asyncMode_2317_; uint8_t v___x_2318_; 
v_ext_2314_ = lean_ctor_get(v_attr_2304_, 1);
v_toEnvExtension_2315_ = lean_ctor_get(v_ext_2314_, 0);
lean_inc_ref(v_toEnvExtension_2315_);
v_attr_2316_ = lean_ctor_get(v_attr_2304_, 0);
lean_inc_ref(v_attr_2316_);
lean_dec_ref(v_attr_2304_);
v_asyncMode_2317_ = lean_ctor_get(v_toEnvExtension_2315_, 2);
lean_inc(v_asyncMode_2317_);
lean_dec_ref(v_toEnvExtension_2315_);
lean_inc(v_decl_2306_);
lean_inc_ref(v_env_2305_);
v___x_2318_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_2305_, v_decl_2306_, v_asyncMode_2317_);
lean_dec(v_asyncMode_2317_);
if (v___x_2318_ == 0)
{
lean_object* v_toAttributeImplCore_2319_; lean_object* v_name_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; 
lean_dec_ref(v___f_2312_);
lean_dec(v_modifyEnv_2311_);
v_toAttributeImplCore_2319_ = lean_ctor_get(v_attr_2316_, 0);
lean_inc_ref(v_toAttributeImplCore_2319_);
lean_dec_ref(v_attr_2316_);
v_name_2320_ = lean_ctor_get(v_toAttributeImplCore_2319_, 1);
lean_inc(v_name_2320_);
lean_dec_ref(v_toAttributeImplCore_2319_);
v___x_2321_ = l_Lean_Environment_asyncPrefix_x3f(v_env_2305_);
v___x_2322_ = l_Lean_throwAttrNotInAsyncCtx___redArg(v_inst_2307_, v_inst_2308_, v_name_2320_, v_decl_2306_, v___x_2321_);
v___x_2323_ = lean_apply_4(v_toBind_2309_, lean_box(0), lean_box(0), v___x_2322_, v___f_2310_);
return v___x_2323_;
}
else
{
lean_object* v___x_2324_; 
lean_dec_ref(v_attr_2316_);
lean_dec(v___f_2310_);
lean_dec(v_toBind_2309_);
lean_dec_ref(v_inst_2308_);
lean_dec_ref(v_inst_2307_);
lean_dec(v_decl_2306_);
lean_dec_ref(v_env_2305_);
v___x_2324_ = lean_apply_1(v_modifyEnv_2311_, v___f_2312_);
return v___x_2324_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__4(lean_object* v___f_2325_, lean_object* v_____r_2326_){
_start:
{
lean_object* v___x_2327_; 
v___x_2327_ = lean_apply_1(v___f_2325_, v_____r_2326_);
return v___x_2327_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg___lam__5(lean_object* v_attr_2328_, lean_object* v_decl_2329_, lean_object* v_inst_2330_, lean_object* v_inst_2331_, lean_object* v_toBind_2332_, lean_object* v___f_2333_, lean_object* v_modifyEnv_2334_, lean_object* v___f_2335_, lean_object* v_env_2336_){
_start:
{
lean_object* v___f_2337_; lean_object* v___x_2338_; 
lean_inc_ref(v___f_2335_);
lean_inc(v_modifyEnv_2334_);
lean_inc(v___f_2333_);
lean_inc(v_toBind_2332_);
lean_inc_ref(v_inst_2331_);
lean_inc_ref(v_inst_2330_);
lean_inc(v_decl_2329_);
lean_inc_ref(v_env_2336_);
lean_inc_ref(v_attr_2328_);
v___f_2337_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__3), 10, 9);
lean_closure_set(v___f_2337_, 0, v_attr_2328_);
lean_closure_set(v___f_2337_, 1, v_env_2336_);
lean_closure_set(v___f_2337_, 2, v_decl_2329_);
lean_closure_set(v___f_2337_, 3, v_inst_2330_);
lean_closure_set(v___f_2337_, 4, v_inst_2331_);
lean_closure_set(v___f_2337_, 5, v_toBind_2332_);
lean_closure_set(v___f_2337_, 6, v___f_2333_);
lean_closure_set(v___f_2337_, 7, v_modifyEnv_2334_);
lean_closure_set(v___f_2337_, 8, v___f_2335_);
v___x_2338_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2336_, v_decl_2329_);
if (lean_obj_tag(v___x_2338_) == 0)
{
lean_object* v___x_2339_; lean_object* v___x_2340_; 
lean_dec_ref(v___f_2337_);
v___x_2339_ = lean_box(0);
v___x_2340_ = l_Lean_TagAttribute_setTag___redArg___lam__3(v_attr_2328_, v_env_2336_, v_decl_2329_, v_inst_2330_, v_inst_2331_, v_toBind_2332_, v___f_2333_, v_modifyEnv_2334_, v___f_2335_, v___x_2339_);
return v___x_2340_;
}
else
{
lean_object* v_attr_2341_; lean_object* v_toAttributeImplCore_2342_; lean_object* v_name_2343_; lean_object* v___f_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; 
lean_dec_ref_known(v___x_2338_, 1);
lean_dec_ref(v_env_2336_);
lean_dec_ref(v___f_2335_);
lean_dec(v_modifyEnv_2334_);
lean_dec(v___f_2333_);
v_attr_2341_ = lean_ctor_get(v_attr_2328_, 0);
lean_inc_ref(v_attr_2341_);
lean_dec_ref(v_attr_2328_);
v_toAttributeImplCore_2342_ = lean_ctor_get(v_attr_2341_, 0);
lean_inc_ref(v_toAttributeImplCore_2342_);
lean_dec_ref(v_attr_2341_);
v_name_2343_ = lean_ctor_get(v_toAttributeImplCore_2342_, 1);
lean_inc(v_name_2343_);
lean_dec_ref(v_toAttributeImplCore_2342_);
v___f_2344_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__4), 2, 1);
lean_closure_set(v___f_2344_, 0, v___f_2337_);
v___x_2345_ = l_Lean_throwAttrDeclInImportedModule___redArg(v_inst_2330_, v_inst_2331_, v_name_2343_, v_decl_2329_);
v___x_2346_ = lean_apply_4(v_toBind_2332_, lean_box(0), lean_box(0), v___x_2345_, v___f_2344_);
return v___x_2346_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___redArg(lean_object* v_inst_2347_, lean_object* v_inst_2348_, lean_object* v_inst_2349_, lean_object* v_attr_2350_, lean_object* v_decl_2351_){
_start:
{
lean_object* v_toBind_2352_; lean_object* v_getEnv_2353_; lean_object* v_modifyEnv_2354_; lean_object* v___f_2355_; lean_object* v___f_2356_; lean_object* v___f_2357_; lean_object* v___x_2358_; 
v_toBind_2352_ = lean_ctor_get(v_inst_2347_, 1);
lean_inc_n(v_toBind_2352_, 2);
v_getEnv_2353_ = lean_ctor_get(v_inst_2349_, 0);
lean_inc(v_getEnv_2353_);
v_modifyEnv_2354_ = lean_ctor_get(v_inst_2349_, 1);
lean_inc_n(v_modifyEnv_2354_, 2);
lean_dec_ref(v_inst_2349_);
lean_inc(v_decl_2351_);
lean_inc_ref(v_attr_2350_);
v___f_2355_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2355_, 0, v_attr_2350_);
lean_closure_set(v___f_2355_, 1, v_decl_2351_);
lean_inc_ref(v___f_2355_);
v___f_2356_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2356_, 0, v_modifyEnv_2354_);
lean_closure_set(v___f_2356_, 1, v___f_2355_);
v___f_2357_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___redArg___lam__5), 9, 8);
lean_closure_set(v___f_2357_, 0, v_attr_2350_);
lean_closure_set(v___f_2357_, 1, v_decl_2351_);
lean_closure_set(v___f_2357_, 2, v_inst_2347_);
lean_closure_set(v___f_2357_, 3, v_inst_2348_);
lean_closure_set(v___f_2357_, 4, v_toBind_2352_);
lean_closure_set(v___f_2357_, 5, v___f_2356_);
lean_closure_set(v___f_2357_, 6, v_modifyEnv_2354_);
lean_closure_set(v___f_2357_, 7, v___f_2355_);
v___x_2358_ = lean_apply_4(v_toBind_2352_, lean_box(0), lean_box(0), v_getEnv_2353_, v___f_2357_);
return v___x_2358_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag(lean_object* v_m_2359_, lean_object* v_inst_2360_, lean_object* v_inst_2361_, lean_object* v_inst_2362_, lean_object* v_attr_2363_, lean_object* v_decl_2364_){
_start:
{
lean_object* v___x_2365_; 
v___x_2365_ = l_Lean_TagAttribute_setTag___redArg(v_inst_2360_, v_inst_2361_, v_inst_2362_, v_attr_2363_, v_decl_2364_);
return v___x_2365_;
}
}
LEAN_EXPORT uint8_t l_Lean_TagAttribute_hasTag(lean_object* v_attr_2366_, lean_object* v_env_2367_, lean_object* v_decl_2368_){
_start:
{
lean_object* v___x_2369_; lean_object* v___x_2370_; 
v___x_2369_ = lean_box(1);
v___x_2370_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2367_, v_decl_2368_);
if (lean_obj_tag(v___x_2370_) == 0)
{
lean_object* v_ext_2371_; lean_object* v_toEnvExtension_2372_; lean_object* v_asyncMode_2373_; uint8_t v___x_2374_; lean_object* v___x_2375_; uint8_t v___x_2376_; 
v_ext_2371_ = lean_ctor_get(v_attr_2366_, 1);
v_toEnvExtension_2372_ = lean_ctor_get(v_ext_2371_, 0);
v_asyncMode_2373_ = lean_ctor_get(v_toEnvExtension_2372_, 2);
v___x_2374_ = 0;
lean_inc(v_decl_2368_);
v___x_2375_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_2369_, v_ext_2371_, v_env_2367_, v_asyncMode_2373_, v_decl_2368_, v___x_2374_);
v___x_2376_ = l_Lean_NameSet_contains(v___x_2375_, v_decl_2368_);
lean_dec(v_decl_2368_);
lean_dec(v___x_2375_);
return v___x_2376_;
}
else
{
lean_object* v_val_2377_; lean_object* v_ext_2378_; uint8_t v___x_2379_; lean_object* v___x_2380_; uint8_t v___x_2381_; 
v_val_2377_ = lean_ctor_get(v___x_2370_, 0);
lean_inc(v_val_2377_);
lean_dec_ref_known(v___x_2370_, 1);
v_ext_2378_ = lean_ctor_get(v_attr_2366_, 1);
v___x_2379_ = 0;
v___x_2380_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_2369_, v_ext_2378_, v_env_2367_, v_val_2377_, v___x_2379_);
lean_dec(v_val_2377_);
lean_dec_ref(v_env_2367_);
v___x_2381_ = l_Lean_containsSortedName(v___x_2380_, v_decl_2368_);
lean_dec(v_decl_2368_);
lean_dec_ref(v___x_2380_);
return v___x_2381_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_hasTag___boxed(lean_object* v_attr_2382_, lean_object* v_env_2383_, lean_object* v_decl_2384_){
_start:
{
uint8_t v_res_2385_; lean_object* v_r_2386_; 
v_res_2385_ = l_Lean_TagAttribute_hasTag(v_attr_2382_, v_env_2383_, v_decl_2384_);
lean_dec_ref(v_attr_2382_);
v_r_2386_ = lean_box(v_res_2385_);
return v_r_2386_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(lean_object* v_x_2387_, lean_object* v___y_2388_){
_start:
{
lean_object* v___x_2390_; lean_object* v___x_2391_; 
v___x_2390_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_2391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2391_, 0, v___x_2390_);
return v___x_2391_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0___boxed(lean_object* v_x_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_){
_start:
{
lean_object* v_res_2395_; 
v_res_2395_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__0(v_x_2392_, v___y_2393_);
lean_dec_ref(v___y_2393_);
lean_dec_ref(v_x_2392_);
return v_res_2395_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(lean_object* v_s_2396_, lean_object* v_x_2397_){
_start:
{
lean_inc_ref(v_s_2396_);
return v_s_2396_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1___boxed(lean_object* v_s_2398_, lean_object* v_x_2399_){
_start:
{
lean_object* v_res_2400_; 
v_res_2400_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__1(v_s_2398_, v_x_2399_);
lean_dec_ref(v_x_2399_);
lean_dec_ref(v_s_2398_);
return v_res_2400_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(lean_object* v_x_2405_, lean_object* v_x_2406_){
_start:
{
lean_object* v___x_2407_; 
v___x_2407_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1));
return v___x_2407_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___boxed(lean_object* v_x_2408_, lean_object* v_x_2409_){
_start:
{
lean_object* v_res_2410_; 
v_res_2410_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2(v_x_2408_, v_x_2409_);
lean_dec_ref(v_x_2409_);
lean_dec_ref(v_x_2408_);
return v_res_2410_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(lean_object* v_x_2411_){
_start:
{
lean_object* v___x_2412_; 
v___x_2412_ = lean_box(0);
return v___x_2412_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3___boxed(lean_object* v_x_2413_){
_start:
{
lean_object* v_res_2414_; 
v_res_2414_ = l_Lean_instInhabitedParametricAttribute_default___redArg___lam__3(v_x_2413_);
lean_dec_ref(v_x_2413_);
return v_res_2414_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4(void){
_start:
{
lean_object* v___f_2419_; lean_object* v___f_2420_; lean_object* v___f_2421_; lean_object* v___f_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; 
v___f_2419_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__3));
v___f_2420_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__2));
v___f_2421_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__1));
v___f_2422_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___closed__0));
v___x_2423_ = lean_box(0);
v___x_2424_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_2425_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2425_, 0, v___x_2424_);
lean_ctor_set(v___x_2425_, 1, v___x_2423_);
lean_ctor_set(v___x_2425_, 2, v___f_2422_);
lean_ctor_set(v___x_2425_, 3, v___f_2421_);
lean_ctor_set(v___x_2425_, 4, v___f_2420_);
lean_ctor_set(v___x_2425_, 5, v___f_2419_);
return v___x_2425_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5(void){
_start:
{
uint8_t v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; 
v___x_2426_ = 0;
v___x_2427_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4, &l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4_once, _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__4);
v___x_2428_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default));
v___x_2429_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2429_, 0, v___x_2428_);
lean_ctor_set(v___x_2429_, 1, v___x_2427_);
lean_ctor_set_uint8(v___x_2429_, sizeof(void*)*2, v___x_2426_);
return v___x_2429_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg(){
_start:
{
lean_object* v___x_2431_; 
v___x_2431_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5, &l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5_once, _init_l_Lean_instInhabitedParametricAttribute_default___redArg___closed__5);
return v___x_2431_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default___redArg___boxed(lean_object* v___dummy_2432_){
_start:
{
lean_object* v_res_2433_; 
v_res_2433_ = l_Lean_instInhabitedParametricAttribute_default___redArg();
return v_res_2433_;
}
}
static lean_object* _init_l_Lean_instInhabitedParametricAttribute_default___closed__0(void){
_start:
{
lean_object* v___x_2434_; 
v___x_2434_ = l_Lean_instInhabitedParametricAttribute_default___redArg();
return v___x_2434_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute_default(lean_object* v_00_u03b1_2435_){
_start:
{
lean_object* v___x_2436_; 
v___x_2436_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2436_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg(){
_start:
{
lean_object* v___x_2438_; 
v___x_2438_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2438_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute___redArg___boxed(lean_object* v___dummy_2439_){
_start:
{
lean_object* v_res_2440_; 
v_res_2440_ = l_Lean_instInhabitedParametricAttribute___redArg();
return v_res_2440_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedParametricAttribute(lean_object* v_a_2441_){
_start:
{
lean_object* v___x_2442_; 
v___x_2442_ = lean_obj_once(&l_Lean_instInhabitedParametricAttribute_default___closed__0, &l_Lean_instInhabitedParametricAttribute_default___closed__0_once, _init_l_Lean_instInhabitedParametricAttribute_default___closed__0);
return v___x_2442_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__0(lean_object* v_x_2443_, lean_object* v_p_2444_){
_start:
{
lean_object* v_fst_2445_; lean_object* v_snd_2446_; lean_object* v___x_2448_; uint8_t v_isShared_2449_; uint8_t v_isSharedCheck_2463_; 
v_fst_2445_ = lean_ctor_get(v_x_2443_, 0);
v_snd_2446_ = lean_ctor_get(v_x_2443_, 1);
v_isSharedCheck_2463_ = !lean_is_exclusive(v_x_2443_);
if (v_isSharedCheck_2463_ == 0)
{
v___x_2448_ = v_x_2443_;
v_isShared_2449_ = v_isSharedCheck_2463_;
goto v_resetjp_2447_;
}
else
{
lean_inc(v_snd_2446_);
lean_inc(v_fst_2445_);
lean_dec(v_x_2443_);
v___x_2448_ = lean_box(0);
v_isShared_2449_ = v_isSharedCheck_2463_;
goto v_resetjp_2447_;
}
v_resetjp_2447_:
{
lean_object* v_fst_2450_; lean_object* v_snd_2451_; lean_object* v___x_2453_; uint8_t v_isShared_2454_; uint8_t v_isSharedCheck_2462_; 
v_fst_2450_ = lean_ctor_get(v_p_2444_, 0);
v_snd_2451_ = lean_ctor_get(v_p_2444_, 1);
v_isSharedCheck_2462_ = !lean_is_exclusive(v_p_2444_);
if (v_isSharedCheck_2462_ == 0)
{
v___x_2453_ = v_p_2444_;
v_isShared_2454_ = v_isSharedCheck_2462_;
goto v_resetjp_2452_;
}
else
{
lean_inc(v_snd_2451_);
lean_inc(v_fst_2450_);
lean_dec(v_p_2444_);
v___x_2453_ = lean_box(0);
v_isShared_2454_ = v_isSharedCheck_2462_;
goto v_resetjp_2452_;
}
v_resetjp_2452_:
{
lean_object* v___x_2456_; 
lean_inc(v_fst_2450_);
if (v_isShared_2449_ == 0)
{
lean_ctor_set_tag(v___x_2448_, 1);
lean_ctor_set(v___x_2448_, 1, v_fst_2445_);
lean_ctor_set(v___x_2448_, 0, v_fst_2450_);
v___x_2456_ = v___x_2448_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2461_; 
v_reuseFailAlloc_2461_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2461_, 0, v_fst_2450_);
lean_ctor_set(v_reuseFailAlloc_2461_, 1, v_fst_2445_);
v___x_2456_ = v_reuseFailAlloc_2461_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
lean_object* v___x_2457_; lean_object* v___x_2459_; 
v___x_2457_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_2450_, v_snd_2451_, v_snd_2446_);
if (v_isShared_2454_ == 0)
{
lean_ctor_set(v___x_2453_, 1, v___x_2457_);
lean_ctor_set(v___x_2453_, 0, v___x_2456_);
v___x_2459_ = v___x_2453_;
goto v_reusejp_2458_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2460_, 0, v___x_2456_);
lean_ctor_set(v_reuseFailAlloc_2460_, 1, v___x_2457_);
v___x_2459_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2458_;
}
v_reusejp_2458_:
{
return v___x_2459_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(lean_object* v_init_2464_, lean_object* v_x_2465_){
_start:
{
if (lean_obj_tag(v_x_2465_) == 0)
{
lean_object* v_k_2466_; lean_object* v_v_2467_; lean_object* v_l_2468_; lean_object* v_r_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; 
v_k_2466_ = lean_ctor_get(v_x_2465_, 1);
v_v_2467_ = lean_ctor_get(v_x_2465_, 2);
v_l_2468_ = lean_ctor_get(v_x_2465_, 3);
v_r_2469_ = lean_ctor_get(v_x_2465_, 4);
v___x_2470_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2464_, v_l_2468_);
lean_inc(v_v_2467_);
lean_inc(v_k_2466_);
v___x_2471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2471_, 0, v_k_2466_);
lean_ctor_set(v___x_2471_, 1, v_v_2467_);
v___x_2472_ = lean_array_push(v___x_2470_, v___x_2471_);
v_init_2464_ = v___x_2472_;
v_x_2465_ = v_r_2469_;
goto _start;
}
else
{
return v_init_2464_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg___boxed(lean_object* v_init_2474_, lean_object* v_x_2475_){
_start:
{
lean_object* v_res_2476_; 
v_res_2476_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2474_, v_x_2475_);
lean_dec(v_x_2475_);
return v_res_2476_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(lean_object* v_snd_2477_, lean_object* v_as_2478_, size_t v_i_2479_, size_t v_stop_2480_, lean_object* v_b_2481_){
_start:
{
lean_object* v___y_2483_; uint8_t v___x_2487_; 
v___x_2487_ = lean_usize_dec_eq(v_i_2479_, v_stop_2480_);
if (v___x_2487_ == 0)
{
lean_object* v___x_2488_; lean_object* v___x_2489_; 
v___x_2488_ = lean_array_uget_borrowed(v_as_2478_, v_i_2479_);
v___x_2489_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_2477_, v___x_2488_);
if (lean_obj_tag(v___x_2489_) == 0)
{
v___y_2483_ = v_b_2481_;
goto v___jp_2482_;
}
else
{
lean_object* v_val_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; 
v_val_2490_ = lean_ctor_get(v___x_2489_, 0);
lean_inc(v_val_2490_);
lean_dec_ref_known(v___x_2489_, 1);
lean_inc(v___x_2488_);
v___x_2491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2491_, 0, v___x_2488_);
lean_ctor_set(v___x_2491_, 1, v_val_2490_);
v___x_2492_ = lean_array_push(v_b_2481_, v___x_2491_);
v___y_2483_ = v___x_2492_;
goto v___jp_2482_;
}
}
else
{
return v_b_2481_;
}
v___jp_2482_:
{
size_t v___x_2484_; size_t v___x_2485_; 
v___x_2484_ = ((size_t)1ULL);
v___x_2485_ = lean_usize_add(v_i_2479_, v___x_2484_);
v_i_2479_ = v___x_2485_;
v_b_2481_ = v___y_2483_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg___boxed(lean_object* v_snd_2493_, lean_object* v_as_2494_, lean_object* v_i_2495_, lean_object* v_stop_2496_, lean_object* v_b_2497_){
_start:
{
size_t v_i_boxed_2498_; size_t v_stop_boxed_2499_; lean_object* v_res_2500_; 
v_i_boxed_2498_ = lean_unbox_usize(v_i_2495_);
lean_dec(v_i_2495_);
v_stop_boxed_2499_ = lean_unbox_usize(v_stop_2496_);
lean_dec(v_stop_2496_);
v_res_2500_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2493_, v_as_2494_, v_i_boxed_2498_, v_stop_boxed_2499_, v_b_2497_);
lean_dec_ref(v_as_2494_);
lean_dec(v_snd_2493_);
return v_res_2500_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(lean_object* v_snd_2501_, lean_object* v_as_2502_, lean_object* v_start_2503_, lean_object* v_stop_2504_){
_start:
{
lean_object* v___x_2505_; uint8_t v___x_2506_; 
v___x_2505_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_2506_ = lean_nat_dec_lt(v_start_2503_, v_stop_2504_);
if (v___x_2506_ == 0)
{
return v___x_2505_;
}
else
{
lean_object* v___x_2507_; uint8_t v___x_2508_; 
v___x_2507_ = lean_array_get_size(v_as_2502_);
v___x_2508_ = lean_nat_dec_le(v_stop_2504_, v___x_2507_);
if (v___x_2508_ == 0)
{
uint8_t v___x_2509_; 
v___x_2509_ = lean_nat_dec_lt(v_start_2503_, v___x_2507_);
if (v___x_2509_ == 0)
{
return v___x_2505_;
}
else
{
size_t v___x_2510_; size_t v___x_2511_; lean_object* v___x_2512_; 
v___x_2510_ = lean_usize_of_nat(v_start_2503_);
v___x_2511_ = lean_usize_of_nat(v___x_2507_);
v___x_2512_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2501_, v_as_2502_, v___x_2510_, v___x_2511_, v___x_2505_);
return v___x_2512_;
}
}
else
{
size_t v___x_2513_; size_t v___x_2514_; lean_object* v___x_2515_; 
v___x_2513_ = lean_usize_of_nat(v_start_2503_);
v___x_2514_ = lean_usize_of_nat(v_stop_2504_);
v___x_2515_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2501_, v_as_2502_, v___x_2513_, v___x_2514_, v___x_2505_);
return v___x_2515_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg___boxed(lean_object* v_snd_2516_, lean_object* v_as_2517_, lean_object* v_start_2518_, lean_object* v_stop_2519_){
_start:
{
lean_object* v_res_2520_; 
v_res_2520_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2516_, v_as_2517_, v_start_2518_, v_stop_2519_);
lean_dec(v_stop_2519_);
lean_dec(v_start_2518_);
lean_dec_ref(v_as_2517_);
lean_dec(v_snd_2516_);
return v_res_2520_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(lean_object* v_hi_2521_, lean_object* v_pivot_2522_, lean_object* v_as_2523_, lean_object* v_i_2524_, lean_object* v_k_2525_){
_start:
{
uint8_t v___x_2526_; 
v___x_2526_ = lean_nat_dec_lt(v_k_2525_, v_hi_2521_);
if (v___x_2526_ == 0)
{
lean_object* v___x_2527_; lean_object* v___x_2528_; 
lean_dec(v_k_2525_);
v___x_2527_ = lean_array_fswap(v_as_2523_, v_i_2524_, v_hi_2521_);
v___x_2528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2528_, 0, v_i_2524_);
lean_ctor_set(v___x_2528_, 1, v___x_2527_);
return v___x_2528_;
}
else
{
lean_object* v___x_2529_; lean_object* v_fst_2530_; lean_object* v_fst_2531_; uint8_t v___x_2532_; 
v___x_2529_ = lean_array_fget_borrowed(v_as_2523_, v_k_2525_);
v_fst_2530_ = lean_ctor_get(v___x_2529_, 0);
v_fst_2531_ = lean_ctor_get(v_pivot_2522_, 0);
v___x_2532_ = l_Lean_Name_quickLt(v_fst_2530_, v_fst_2531_);
if (v___x_2532_ == 0)
{
lean_object* v___x_2533_; lean_object* v___x_2534_; 
v___x_2533_ = lean_unsigned_to_nat(1u);
v___x_2534_ = lean_nat_add(v_k_2525_, v___x_2533_);
lean_dec(v_k_2525_);
v_k_2525_ = v___x_2534_;
goto _start;
}
else
{
lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; 
v___x_2536_ = lean_array_fswap(v_as_2523_, v_i_2524_, v_k_2525_);
v___x_2537_ = lean_unsigned_to_nat(1u);
v___x_2538_ = lean_nat_add(v_i_2524_, v___x_2537_);
lean_dec(v_i_2524_);
v___x_2539_ = lean_nat_add(v_k_2525_, v___x_2537_);
lean_dec(v_k_2525_);
v_as_2523_ = v___x_2536_;
v_i_2524_ = v___x_2538_;
v_k_2525_ = v___x_2539_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg___boxed(lean_object* v_hi_2541_, lean_object* v_pivot_2542_, lean_object* v_as_2543_, lean_object* v_i_2544_, lean_object* v_k_2545_){
_start:
{
lean_object* v_res_2546_; 
v_res_2546_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(v_hi_2541_, v_pivot_2542_, v_as_2543_, v_i_2544_, v_k_2545_);
lean_dec_ref(v_pivot_2542_);
lean_dec(v_hi_2541_);
return v_res_2546_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(lean_object* v_a_2547_, lean_object* v_b_2548_){
_start:
{
lean_object* v_fst_2549_; lean_object* v_fst_2550_; uint8_t v___x_2551_; 
v_fst_2549_ = lean_ctor_get(v_a_2547_, 0);
v_fst_2550_ = lean_ctor_get(v_b_2548_, 0);
v___x_2551_ = l_Lean_Name_quickLt(v_fst_2549_, v_fst_2550_);
return v___x_2551_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0___boxed(lean_object* v_a_2552_, lean_object* v_b_2553_){
_start:
{
uint8_t v_res_2554_; lean_object* v_r_2555_; 
v_res_2554_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v_a_2552_, v_b_2553_);
lean_dec_ref(v_b_2553_);
lean_dec_ref(v_a_2552_);
v_r_2555_ = lean_box(v_res_2554_);
return v_r_2555_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(lean_object* v_n_2556_, lean_object* v_as_2557_, lean_object* v_lo_2558_, lean_object* v_hi_2559_){
_start:
{
lean_object* v___y_2561_; uint8_t v___x_2571_; 
v___x_2571_ = lean_nat_dec_lt(v_lo_2558_, v_hi_2559_);
if (v___x_2571_ == 0)
{
lean_dec(v_lo_2558_);
return v_as_2557_;
}
else
{
lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v_mid_2574_; lean_object* v___y_2576_; lean_object* v___y_2582_; lean_object* v___x_2587_; lean_object* v___x_2588_; uint8_t v___x_2589_; 
v___x_2572_ = lean_nat_add(v_lo_2558_, v_hi_2559_);
v___x_2573_ = lean_unsigned_to_nat(1u);
v_mid_2574_ = lean_nat_shiftr(v___x_2572_, v___x_2573_);
lean_dec(v___x_2572_);
v___x_2587_ = lean_array_fget_borrowed(v_as_2557_, v_mid_2574_);
v___x_2588_ = lean_array_fget_borrowed(v_as_2557_, v_lo_2558_);
v___x_2589_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v___x_2587_, v___x_2588_);
if (v___x_2589_ == 0)
{
v___y_2582_ = v_as_2557_;
goto v___jp_2581_;
}
else
{
lean_object* v___x_2590_; 
v___x_2590_ = lean_array_fswap(v_as_2557_, v_lo_2558_, v_mid_2574_);
v___y_2582_ = v___x_2590_;
goto v___jp_2581_;
}
v___jp_2575_:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; uint8_t v___x_2579_; 
v___x_2577_ = lean_array_fget_borrowed(v___y_2576_, v_mid_2574_);
v___x_2578_ = lean_array_fget_borrowed(v___y_2576_, v_hi_2559_);
v___x_2579_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v___x_2577_, v___x_2578_);
if (v___x_2579_ == 0)
{
lean_dec(v_mid_2574_);
v___y_2561_ = v___y_2576_;
goto v___jp_2560_;
}
else
{
lean_object* v___x_2580_; 
v___x_2580_ = lean_array_fswap(v___y_2576_, v_mid_2574_, v_hi_2559_);
lean_dec(v_mid_2574_);
v___y_2561_ = v___x_2580_;
goto v___jp_2560_;
}
}
v___jp_2581_:
{
lean_object* v___x_2583_; lean_object* v___x_2584_; uint8_t v___x_2585_; 
v___x_2583_ = lean_array_fget_borrowed(v___y_2582_, v_hi_2559_);
v___x_2584_ = lean_array_fget_borrowed(v___y_2582_, v_lo_2558_);
v___x_2585_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___lam__0(v___x_2583_, v___x_2584_);
if (v___x_2585_ == 0)
{
v___y_2576_ = v___y_2582_;
goto v___jp_2575_;
}
else
{
lean_object* v___x_2586_; 
v___x_2586_ = lean_array_fswap(v___y_2582_, v_lo_2558_, v_hi_2559_);
v___y_2576_ = v___x_2586_;
goto v___jp_2575_;
}
}
}
v___jp_2560_:
{
lean_object* v_pivot_2562_; lean_object* v___x_2563_; lean_object* v_fst_2564_; lean_object* v_snd_2565_; uint8_t v___x_2566_; 
v_pivot_2562_ = lean_array_fget(v___y_2561_, v_hi_2559_);
lean_inc_n(v_lo_2558_, 2);
v___x_2563_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(v_hi_2559_, v_pivot_2562_, v___y_2561_, v_lo_2558_, v_lo_2558_);
lean_dec(v_pivot_2562_);
v_fst_2564_ = lean_ctor_get(v___x_2563_, 0);
lean_inc(v_fst_2564_);
v_snd_2565_ = lean_ctor_get(v___x_2563_, 1);
lean_inc(v_snd_2565_);
lean_dec_ref(v___x_2563_);
v___x_2566_ = lean_nat_dec_le(v_hi_2559_, v_fst_2564_);
if (v___x_2566_ == 0)
{
lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; 
v___x_2567_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_n_2556_, v_snd_2565_, v_lo_2558_, v_fst_2564_);
v___x_2568_ = lean_unsigned_to_nat(1u);
v___x_2569_ = lean_nat_add(v_fst_2564_, v___x_2568_);
lean_dec(v_fst_2564_);
v_as_2557_ = v___x_2567_;
v_lo_2558_ = v___x_2569_;
goto _start;
}
else
{
lean_dec(v_fst_2564_);
lean_dec(v_lo_2558_);
return v_snd_2565_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg___boxed(lean_object* v_n_2591_, lean_object* v_as_2592_, lean_object* v_lo_2593_, lean_object* v_hi_2594_){
_start:
{
lean_object* v_res_2595_; 
v_res_2595_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_n_2591_, v_as_2592_, v_lo_2593_, v_hi_2594_);
lean_dec(v_hi_2594_);
lean_dec(v_n_2591_);
return v_res_2595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(lean_object* v_filterExport_2596_, lean_object* v_env_2597_, lean_object* v_as_2598_, size_t v_i_2599_, size_t v_stop_2600_, lean_object* v_b_2601_){
_start:
{
lean_object* v___y_2603_; uint8_t v___x_2607_; 
v___x_2607_ = lean_usize_dec_eq(v_i_2599_, v_stop_2600_);
if (v___x_2607_ == 0)
{
lean_object* v___x_2608_; lean_object* v_fst_2609_; lean_object* v_snd_2610_; lean_object* v___x_2611_; uint8_t v___x_2612_; 
v___x_2608_ = lean_array_uget_borrowed(v_as_2598_, v_i_2599_);
v_fst_2609_ = lean_ctor_get(v___x_2608_, 0);
v_snd_2610_ = lean_ctor_get(v___x_2608_, 1);
lean_inc_ref(v_filterExport_2596_);
lean_inc(v_snd_2610_);
lean_inc(v_fst_2609_);
lean_inc_ref(v_env_2597_);
v___x_2611_ = lean_apply_3(v_filterExport_2596_, v_env_2597_, v_fst_2609_, v_snd_2610_);
v___x_2612_ = lean_unbox(v___x_2611_);
if (v___x_2612_ == 0)
{
v___y_2603_ = v_b_2601_;
goto v___jp_2602_;
}
else
{
lean_object* v___x_2613_; 
lean_inc(v___x_2608_);
v___x_2613_ = lean_array_push(v_b_2601_, v___x_2608_);
v___y_2603_ = v___x_2613_;
goto v___jp_2602_;
}
}
else
{
lean_dec_ref(v_env_2597_);
lean_dec_ref(v_filterExport_2596_);
return v_b_2601_;
}
v___jp_2602_:
{
size_t v___x_2604_; size_t v___x_2605_; 
v___x_2604_ = ((size_t)1ULL);
v___x_2605_ = lean_usize_add(v_i_2599_, v___x_2604_);
v_i_2599_ = v___x_2605_;
v_b_2601_ = v___y_2603_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg___boxed(lean_object* v_filterExport_2614_, lean_object* v_env_2615_, lean_object* v_as_2616_, lean_object* v_i_2617_, lean_object* v_stop_2618_, lean_object* v_b_2619_){
_start:
{
size_t v_i_boxed_2620_; size_t v_stop_boxed_2621_; lean_object* v_res_2622_; 
v_i_boxed_2620_ = lean_unbox_usize(v_i_2617_);
lean_dec(v_i_2617_);
v_stop_boxed_2621_ = lean_unbox_usize(v_stop_2618_);
lean_dec(v_stop_2618_);
v_res_2622_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2614_, v_env_2615_, v_as_2616_, v_i_boxed_2620_, v_stop_boxed_2621_, v_b_2619_);
lean_dec_ref(v_as_2616_);
return v_res_2622_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1(lean_object* v_filterExport_2623_, uint8_t v_preserveOrder_2624_, lean_object* v_env_2625_, lean_object* v_x_2626_){
_start:
{
lean_object* v___y_2628_; 
if (v_preserveOrder_2624_ == 0)
{
lean_object* v_snd_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v_r_2641_; lean_object* v___x_2642_; lean_object* v___y_2644_; lean_object* v___y_2645_; uint8_t v___x_2647_; 
v_snd_2638_ = lean_ctor_get(v_x_2626_, 1);
lean_inc(v_snd_2638_);
lean_dec_ref(v_x_2626_);
v___x_2639_ = lean_unsigned_to_nat(0u);
v___x_2640_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v_r_2641_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v___x_2640_, v_snd_2638_);
lean_dec(v_snd_2638_);
v___x_2642_ = lean_array_get_size(v_r_2641_);
v___x_2647_ = lean_nat_dec_eq(v___x_2642_, v___x_2639_);
if (v___x_2647_ == 0)
{
lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___y_2651_; uint8_t v___x_2653_; 
v___x_2648_ = lean_unsigned_to_nat(1u);
v___x_2649_ = lean_nat_sub(v___x_2642_, v___x_2648_);
v___x_2653_ = lean_nat_dec_le(v___x_2639_, v___x_2649_);
if (v___x_2653_ == 0)
{
lean_inc(v___x_2649_);
v___y_2651_ = v___x_2649_;
goto v___jp_2650_;
}
else
{
v___y_2651_ = v___x_2639_;
goto v___jp_2650_;
}
v___jp_2650_:
{
uint8_t v___x_2652_; 
v___x_2652_ = lean_nat_dec_le(v___y_2651_, v___x_2649_);
if (v___x_2652_ == 0)
{
lean_dec(v___x_2649_);
lean_inc(v___y_2651_);
v___y_2644_ = v___y_2651_;
v___y_2645_ = v___y_2651_;
goto v___jp_2643_;
}
else
{
v___y_2644_ = v___y_2651_;
v___y_2645_ = v___x_2649_;
goto v___jp_2643_;
}
}
}
else
{
v___y_2628_ = v_r_2641_;
goto v___jp_2627_;
}
v___jp_2643_:
{
lean_object* v___x_2646_; 
v___x_2646_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v___x_2642_, v_r_2641_, v___y_2644_, v___y_2645_);
lean_dec(v___y_2645_);
v___y_2628_ = v___x_2646_;
goto v___jp_2627_;
}
}
else
{
lean_object* v_fst_2654_; lean_object* v_snd_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; 
v_fst_2654_ = lean_ctor_get(v_x_2626_, 0);
lean_inc(v_fst_2654_);
v_snd_2655_ = lean_ctor_get(v_x_2626_, 1);
lean_inc(v_snd_2655_);
lean_dec_ref(v_x_2626_);
v___x_2656_ = lean_array_mk(v_fst_2654_);
v___x_2657_ = l_Array_reverse___redArg(v___x_2656_);
v___x_2658_ = lean_unsigned_to_nat(0u);
v___x_2659_ = lean_array_get_size(v___x_2657_);
v___x_2660_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2655_, v___x_2657_, v___x_2658_, v___x_2659_);
lean_dec_ref(v___x_2657_);
lean_dec(v_snd_2655_);
v___y_2628_ = v___x_2660_;
goto v___jp_2627_;
}
v___jp_2627_:
{
lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; uint8_t v___x_2632_; 
v___x_2629_ = lean_unsigned_to_nat(0u);
v___x_2630_ = lean_array_get_size(v___y_2628_);
v___x_2631_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_2632_ = lean_nat_dec_lt(v___x_2629_, v___x_2630_);
if (v___x_2632_ == 0)
{
lean_object* v___x_2633_; 
lean_dec_ref(v_env_2625_);
lean_dec_ref(v_filterExport_2623_);
v___x_2633_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2633_, 0, v___x_2631_);
lean_ctor_set(v___x_2633_, 1, v___x_2631_);
lean_ctor_set(v___x_2633_, 2, v___y_2628_);
return v___x_2633_;
}
else
{
size_t v___x_2634_; size_t v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; 
v___x_2634_ = ((size_t)0ULL);
v___x_2635_ = lean_usize_of_nat(v___x_2630_);
v___x_2636_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2623_, v_env_2625_, v___y_2628_, v___x_2634_, v___x_2635_, v___x_2631_);
lean_inc_ref(v___x_2636_);
v___x_2637_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2637_, 0, v___x_2636_);
lean_ctor_set(v___x_2637_, 1, v___x_2636_);
lean_ctor_set(v___x_2637_, 2, v___y_2628_);
return v___x_2637_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed(lean_object* v_filterExport_2661_, lean_object* v_preserveOrder_2662_, lean_object* v_env_2663_, lean_object* v_x_2664_){
_start:
{
uint8_t v_preserveOrder_boxed_2665_; lean_object* v_res_2666_; 
v_preserveOrder_boxed_2665_ = lean_unbox(v_preserveOrder_2662_);
v_res_2666_ = l_Lean_registerParametricAttributeExt___redArg___lam__1(v_filterExport_2661_, v_preserveOrder_boxed_2665_, v_env_2663_, v_x_2664_);
return v_res_2666_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__2(lean_object* v_x_2676_){
_start:
{
lean_object* v_snd_2677_; lean_object* v___x_2679_; uint8_t v_isShared_2680_; uint8_t v_isSharedCheck_2691_; 
v_snd_2677_ = lean_ctor_get(v_x_2676_, 1);
v_isSharedCheck_2691_ = !lean_is_exclusive(v_x_2676_);
if (v_isSharedCheck_2691_ == 0)
{
lean_object* v_unused_2692_; 
v_unused_2692_ = lean_ctor_get(v_x_2676_, 0);
lean_dec(v_unused_2692_);
v___x_2679_ = v_x_2676_;
v_isShared_2680_ = v_isSharedCheck_2691_;
goto v_resetjp_2678_;
}
else
{
lean_inc(v_snd_2677_);
lean_dec(v_x_2676_);
v___x_2679_ = lean_box(0);
v_isShared_2680_ = v_isSharedCheck_2691_;
goto v_resetjp_2678_;
}
v_resetjp_2678_:
{
lean_object* v___x_2681_; lean_object* v___y_2683_; 
v___x_2681_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___lam__2___closed__3));
if (lean_obj_tag(v_snd_2677_) == 0)
{
lean_object* v_size_2689_; 
v_size_2689_ = lean_ctor_get(v_snd_2677_, 0);
lean_inc(v_size_2689_);
lean_dec_ref_known(v_snd_2677_, 5);
v___y_2683_ = v_size_2689_;
goto v___jp_2682_;
}
else
{
lean_object* v___x_2690_; 
v___x_2690_ = lean_unsigned_to_nat(0u);
v___y_2683_ = v___x_2690_;
goto v___jp_2682_;
}
v___jp_2682_:
{
lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2687_; 
v___x_2684_ = l_Nat_reprFast(v___y_2683_);
lean_dec(v___y_2683_);
v___x_2685_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2685_, 0, v___x_2684_);
if (v_isShared_2680_ == 0)
{
lean_ctor_set_tag(v___x_2679_, 5);
lean_ctor_set(v___x_2679_, 1, v___x_2685_);
lean_ctor_set(v___x_2679_, 0, v___x_2681_);
v___x_2687_ = v___x_2679_;
goto v_reusejp_2686_;
}
else
{
lean_object* v_reuseFailAlloc_2688_; 
v_reuseFailAlloc_2688_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2688_, 0, v___x_2681_);
lean_ctor_set(v_reuseFailAlloc_2688_, 1, v___x_2685_);
v___x_2687_ = v_reuseFailAlloc_2688_;
goto v_reusejp_2686_;
}
v_reusejp_2686_:
{
return v___x_2687_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3(lean_object* v_x_2693_){
_start:
{
lean_object* v___x_2694_; 
v___x_2694_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
return v___x_2694_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__3___boxed(lean_object* v_x_2695_){
_start:
{
lean_object* v_res_2696_; 
v_res_2696_ = l_Lean_registerParametricAttributeExt___redArg___lam__3(v_x_2695_);
lean_dec_ref(v_x_2695_);
return v_res_2696_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4(lean_object* v___x_2697_){
_start:
{
lean_object* v___x_2699_; 
v___x_2699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2699_, 0, v___x_2697_);
return v___x_2699_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__4___boxed(lean_object* v___x_2700_, lean_object* v___y_2701_){
_start:
{
lean_object* v_res_2702_; 
v_res_2702_ = l_Lean_registerParametricAttributeExt___redArg___lam__4(v___x_2700_);
return v_res_2702_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5(lean_object* v___x_2703_, lean_object* v_x_2704_, lean_object* v___y_2705_){
_start:
{
lean_object* v___x_2707_; 
v___x_2707_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2707_, 0, v___x_2703_);
return v___x_2707_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___lam__5___boxed(lean_object* v___x_2708_, lean_object* v_x_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_){
_start:
{
lean_object* v_res_2712_; 
v_res_2712_ = l_Lean_registerParametricAttributeExt___redArg___lam__5(v___x_2708_, v_x_2709_, v___y_2710_);
lean_dec_ref(v___y_2710_);
lean_dec_ref(v_x_2709_);
return v_res_2712_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg(lean_object* v_ref_2723_, uint8_t v_preserveOrder_2724_, lean_object* v_filterExport_2725_, uint8_t v_logWrites_2726_){
_start:
{
lean_object* v___f_2728_; lean_object* v___x_2729_; lean_object* v___f_2730_; lean_object* v___f_2731_; lean_object* v___f_2732_; lean_object* v___f_2733_; lean_object* v___f_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; uint8_t v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; 
v___f_2728_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__0));
v___x_2729_ = lean_box(v_preserveOrder_2724_);
v___f_2730_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeExt___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2730_, 0, v_filterExport_2725_);
lean_closure_set(v___f_2730_, 1, v___x_2729_);
v___f_2731_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__1));
v___f_2732_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__2));
v___f_2733_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__4));
v___f_2734_ = ((lean_object*)(l_Lean_registerParametricAttributeExt___redArg___closed__5));
v___x_2735_ = lean_box(2);
v___x_2736_ = lean_box(0);
v___x_2737_ = 0;
v___x_2738_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_2738_, 0, v_ref_2723_);
lean_ctor_set(v___x_2738_, 1, v___f_2733_);
lean_ctor_set(v___x_2738_, 2, v___f_2734_);
lean_ctor_set(v___x_2738_, 3, v___f_2728_);
lean_ctor_set(v___x_2738_, 4, v___f_2730_);
lean_ctor_set(v___x_2738_, 5, v___f_2731_);
lean_ctor_set(v___x_2738_, 6, v___x_2735_);
lean_ctor_set(v___x_2738_, 7, v___x_2736_);
lean_ctor_set_uint8(v___x_2738_, sizeof(void*)*8, v___x_2737_);
lean_ctor_set_uint8(v___x_2738_, sizeof(void*)*8 + 1, v_logWrites_2726_);
v___x_2739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2739_, 0, v___x_2738_);
lean_ctor_set(v___x_2739_, 1, v___f_2732_);
v___x_2740_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_2739_);
return v___x_2740_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___redArg___boxed(lean_object* v_ref_2741_, lean_object* v_preserveOrder_2742_, lean_object* v_filterExport_2743_, lean_object* v_logWrites_2744_, lean_object* v_a_2745_){
_start:
{
uint8_t v_preserveOrder_boxed_2746_; uint8_t v_logWrites_boxed_2747_; lean_object* v_res_2748_; 
v_preserveOrder_boxed_2746_ = lean_unbox(v_preserveOrder_2742_);
v_logWrites_boxed_2747_ = lean_unbox(v_logWrites_2744_);
v_res_2748_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_2741_, v_preserveOrder_boxed_2746_, v_filterExport_2743_, v_logWrites_boxed_2747_);
return v_res_2748_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt(lean_object* v_00_u03b1_2749_, lean_object* v_ref_2750_, uint8_t v_preserveOrder_2751_, lean_object* v_filterExport_2752_, uint8_t v_logWrites_2753_){
_start:
{
lean_object* v___x_2755_; 
v___x_2755_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_2750_, v_preserveOrder_2751_, v_filterExport_2752_, v_logWrites_2753_);
return v___x_2755_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeExt___boxed(lean_object* v_00_u03b1_2756_, lean_object* v_ref_2757_, lean_object* v_preserveOrder_2758_, lean_object* v_filterExport_2759_, lean_object* v_logWrites_2760_, lean_object* v_a_2761_){
_start:
{
uint8_t v_preserveOrder_boxed_2762_; uint8_t v_logWrites_boxed_2763_; lean_object* v_res_2764_; 
v_preserveOrder_boxed_2762_ = lean_unbox(v_preserveOrder_2758_);
v_logWrites_boxed_2763_ = lean_unbox(v_logWrites_2760_);
v_res_2764_ = l_Lean_registerParametricAttributeExt(v_00_u03b1_2756_, v_ref_2757_, v_preserveOrder_boxed_2762_, v_filterExport_2759_, v_logWrites_boxed_2763_);
return v_res_2764_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0(lean_object* v_00_u03b1_2765_, lean_object* v_filterExport_2766_, lean_object* v_env_2767_, lean_object* v_as_2768_, size_t v_i_2769_, size_t v_stop_2770_, lean_object* v_b_2771_){
_start:
{
lean_object* v___x_2772_; 
v___x_2772_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___redArg(v_filterExport_2766_, v_env_2767_, v_as_2768_, v_i_2769_, v_stop_2770_, v_b_2771_);
return v___x_2772_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0___boxed(lean_object* v_00_u03b1_2773_, lean_object* v_filterExport_2774_, lean_object* v_env_2775_, lean_object* v_as_2776_, lean_object* v_i_2777_, lean_object* v_stop_2778_, lean_object* v_b_2779_){
_start:
{
size_t v_i_boxed_2780_; size_t v_stop_boxed_2781_; lean_object* v_res_2782_; 
v_i_boxed_2780_ = lean_unbox_usize(v_i_2777_);
lean_dec(v_i_2777_);
v_stop_boxed_2781_ = lean_unbox_usize(v_stop_2778_);
lean_dec(v_stop_2778_);
v_res_2782_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerParametricAttributeExt_spec__0(v_00_u03b1_2773_, v_filterExport_2774_, v_env_2775_, v_as_2776_, v_i_boxed_2780_, v_stop_boxed_2781_, v_b_2779_);
lean_dec_ref(v_as_2776_);
return v_res_2782_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg(lean_object* v_init_2783_, lean_object* v_t_2784_){
_start:
{
lean_object* v___x_2785_; 
v___x_2785_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2783_, v_t_2784_);
return v___x_2785_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg___boxed(lean_object* v_init_2786_, lean_object* v_t_2787_){
_start:
{
lean_object* v_res_2788_; 
v_res_2788_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___redArg(v_init_2786_, v_t_2787_);
lean_dec(v_t_2787_);
return v_res_2788_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1(lean_object* v_00_u03b1_2789_, lean_object* v_init_2790_, lean_object* v_t_2791_){
_start:
{
lean_object* v___x_2792_; 
v___x_2792_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2790_, v_t_2791_);
return v___x_2792_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1___boxed(lean_object* v_00_u03b1_2793_, lean_object* v_init_2794_, lean_object* v_t_2795_){
_start:
{
lean_object* v_res_2796_; 
v_res_2796_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1(v_00_u03b1_2793_, v_init_2794_, v_t_2795_);
lean_dec(v_t_2795_);
return v_res_2796_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2(lean_object* v_00_u03b1_2797_, lean_object* v_n_2798_, lean_object* v_as_2799_, lean_object* v_lo_2800_, lean_object* v_hi_2801_, lean_object* v_w_2802_, lean_object* v_hlo_2803_, lean_object* v_hhi_2804_){
_start:
{
lean_object* v___x_2805_; 
v___x_2805_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v_n_2798_, v_as_2799_, v_lo_2800_, v_hi_2801_);
return v___x_2805_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___boxed(lean_object* v_00_u03b1_2806_, lean_object* v_n_2807_, lean_object* v_as_2808_, lean_object* v_lo_2809_, lean_object* v_hi_2810_, lean_object* v_w_2811_, lean_object* v_hlo_2812_, lean_object* v_hhi_2813_){
_start:
{
lean_object* v_res_2814_; 
v_res_2814_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2(v_00_u03b1_2806_, v_n_2807_, v_as_2808_, v_lo_2809_, v_hi_2810_, v_w_2811_, v_hlo_2812_, v_hhi_2813_);
lean_dec(v_hi_2810_);
lean_dec(v_n_2807_);
return v_res_2814_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(lean_object* v_00_u03b1_2815_, lean_object* v_snd_2816_, lean_object* v_as_2817_, lean_object* v_start_2818_, lean_object* v_stop_2819_){
_start:
{
lean_object* v___x_2820_; 
v___x_2820_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___redArg(v_snd_2816_, v_as_2817_, v_start_2818_, v_stop_2819_);
return v___x_2820_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3___boxed(lean_object* v_00_u03b1_2821_, lean_object* v_snd_2822_, lean_object* v_as_2823_, lean_object* v_start_2824_, lean_object* v_stop_2825_){
_start:
{
lean_object* v_res_2826_; 
v_res_2826_ = l_Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3(v_00_u03b1_2821_, v_snd_2822_, v_as_2823_, v_start_2824_, v_stop_2825_);
lean_dec(v_stop_2825_);
lean_dec(v_start_2824_);
lean_dec_ref(v_as_2823_);
lean_dec(v_snd_2822_);
return v_res_2826_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(lean_object* v_00_u03b1_2827_, lean_object* v_init_2828_, lean_object* v_x_2829_){
_start:
{
lean_object* v___x_2830_; 
v___x_2830_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v_init_2828_, v_x_2829_);
return v___x_2830_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2831_, lean_object* v_init_2832_, lean_object* v_x_2833_){
_start:
{
lean_object* v_res_2834_; 
v_res_2834_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1(v_00_u03b1_2831_, v_init_2832_, v_x_2833_);
lean_dec(v_x_2833_);
return v_res_2834_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3(lean_object* v_00_u03b1_2835_, lean_object* v_n_2836_, lean_object* v_lo_2837_, lean_object* v_hi_2838_, lean_object* v_hhi_2839_, lean_object* v_pivot_2840_, lean_object* v_as_2841_, lean_object* v_i_2842_, lean_object* v_k_2843_, lean_object* v_ilo_2844_, lean_object* v_ik_2845_, lean_object* v_w_2846_){
_start:
{
lean_object* v___x_2847_; 
v___x_2847_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___redArg(v_hi_2838_, v_pivot_2840_, v_as_2841_, v_i_2842_, v_k_2843_);
return v___x_2847_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3___boxed(lean_object* v_00_u03b1_2848_, lean_object* v_n_2849_, lean_object* v_lo_2850_, lean_object* v_hi_2851_, lean_object* v_hhi_2852_, lean_object* v_pivot_2853_, lean_object* v_as_2854_, lean_object* v_i_2855_, lean_object* v_k_2856_, lean_object* v_ilo_2857_, lean_object* v_ik_2858_, lean_object* v_w_2859_){
_start:
{
lean_object* v_res_2860_; 
v_res_2860_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2_spec__3(v_00_u03b1_2848_, v_n_2849_, v_lo_2850_, v_hi_2851_, v_hhi_2852_, v_pivot_2853_, v_as_2854_, v_i_2855_, v_k_2856_, v_ilo_2857_, v_ik_2858_, v_w_2859_);
lean_dec_ref(v_pivot_2853_);
lean_dec(v_hi_2851_);
lean_dec(v_lo_2850_);
lean_dec(v_n_2849_);
return v_res_2860_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5(lean_object* v_00_u03b1_2861_, lean_object* v_snd_2862_, lean_object* v_as_2863_, size_t v_i_2864_, size_t v_stop_2865_, lean_object* v_b_2866_){
_start:
{
lean_object* v___x_2867_; 
v___x_2867_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___redArg(v_snd_2862_, v_as_2863_, v_i_2864_, v_stop_2865_, v_b_2866_);
return v___x_2867_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5___boxed(lean_object* v_00_u03b1_2868_, lean_object* v_snd_2869_, lean_object* v_as_2870_, lean_object* v_i_2871_, lean_object* v_stop_2872_, lean_object* v_b_2873_){
_start:
{
size_t v_i_boxed_2874_; size_t v_stop_boxed_2875_; lean_object* v_res_2876_; 
v_i_boxed_2874_ = lean_unbox_usize(v_i_2871_);
lean_dec(v_i_2871_);
v_stop_boxed_2875_ = lean_unbox_usize(v_stop_2872_);
lean_dec(v_stop_2872_);
v_res_2876_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_registerParametricAttributeExt_spec__3_spec__5(v_00_u03b1_2868_, v_snd_2869_, v_as_2870_, v_i_boxed_2874_, v_stop_boxed_2875_, v_b_2873_);
lean_dec_ref(v_as_2870_);
lean_dec(v_snd_2869_);
return v_res_2876_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(lean_object* v_env_2877_, lean_object* v___y_2878_){
_start:
{
lean_object* v___x_2880_; lean_object* v_nextMacroScope_2881_; lean_object* v_ngen_2882_; lean_object* v_auxDeclNGen_2883_; lean_object* v_traceState_2884_; lean_object* v_recordedDeps_2885_; lean_object* v_messages_2886_; lean_object* v_infoState_2887_; lean_object* v_snapshotTasks_2888_; lean_object* v___x_2890_; uint8_t v_isShared_2891_; uint8_t v_isSharedCheck_2899_; 
v___x_2880_ = lean_st_ref_take(v___y_2878_);
v_nextMacroScope_2881_ = lean_ctor_get(v___x_2880_, 1);
v_ngen_2882_ = lean_ctor_get(v___x_2880_, 2);
v_auxDeclNGen_2883_ = lean_ctor_get(v___x_2880_, 3);
v_traceState_2884_ = lean_ctor_get(v___x_2880_, 4);
v_recordedDeps_2885_ = lean_ctor_get(v___x_2880_, 6);
v_messages_2886_ = lean_ctor_get(v___x_2880_, 7);
v_infoState_2887_ = lean_ctor_get(v___x_2880_, 8);
v_snapshotTasks_2888_ = lean_ctor_get(v___x_2880_, 9);
v_isSharedCheck_2899_ = !lean_is_exclusive(v___x_2880_);
if (v_isSharedCheck_2899_ == 0)
{
lean_object* v_unused_2900_; lean_object* v_unused_2901_; 
v_unused_2900_ = lean_ctor_get(v___x_2880_, 5);
lean_dec(v_unused_2900_);
v_unused_2901_ = lean_ctor_get(v___x_2880_, 0);
lean_dec(v_unused_2901_);
v___x_2890_ = v___x_2880_;
v_isShared_2891_ = v_isSharedCheck_2899_;
goto v_resetjp_2889_;
}
else
{
lean_inc(v_snapshotTasks_2888_);
lean_inc(v_infoState_2887_);
lean_inc(v_messages_2886_);
lean_inc(v_recordedDeps_2885_);
lean_inc(v_traceState_2884_);
lean_inc(v_auxDeclNGen_2883_);
lean_inc(v_ngen_2882_);
lean_inc(v_nextMacroScope_2881_);
lean_dec(v___x_2880_);
v___x_2890_ = lean_box(0);
v_isShared_2891_ = v_isSharedCheck_2899_;
goto v_resetjp_2889_;
}
v_resetjp_2889_:
{
lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2895_; 
v___x_2892_ = lean_box(0);
v___x_2893_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
if (v_isShared_2891_ == 0)
{
lean_ctor_set(v___x_2890_, 5, v___x_2893_);
lean_ctor_set(v___x_2890_, 0, v_env_2877_);
v___x_2895_ = v___x_2890_;
goto v_reusejp_2894_;
}
else
{
lean_object* v_reuseFailAlloc_2898_; 
v_reuseFailAlloc_2898_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2898_, 0, v_env_2877_);
lean_ctor_set(v_reuseFailAlloc_2898_, 1, v_nextMacroScope_2881_);
lean_ctor_set(v_reuseFailAlloc_2898_, 2, v_ngen_2882_);
lean_ctor_set(v_reuseFailAlloc_2898_, 3, v_auxDeclNGen_2883_);
lean_ctor_set(v_reuseFailAlloc_2898_, 4, v_traceState_2884_);
lean_ctor_set(v_reuseFailAlloc_2898_, 5, v___x_2893_);
lean_ctor_set(v_reuseFailAlloc_2898_, 6, v_recordedDeps_2885_);
lean_ctor_set(v_reuseFailAlloc_2898_, 7, v_messages_2886_);
lean_ctor_set(v_reuseFailAlloc_2898_, 8, v_infoState_2887_);
lean_ctor_set(v_reuseFailAlloc_2898_, 9, v_snapshotTasks_2888_);
v___x_2895_ = v_reuseFailAlloc_2898_;
goto v_reusejp_2894_;
}
v_reusejp_2894_:
{
lean_object* v___x_2896_; lean_object* v___x_2897_; 
v___x_2896_ = lean_st_ref_put(v___y_2878_, v___x_2895_);
v___x_2897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2897_, 0, v___x_2892_);
return v___x_2897_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg___boxed(lean_object* v_env_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_){
_start:
{
lean_object* v_res_2905_; 
v_res_2905_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v_env_2902_, v___y_2903_);
lean_dec(v___y_2903_);
return v_res_2905_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(lean_object* v_env_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_){
_start:
{
lean_object* v___x_2910_; 
v___x_2910_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v_env_2906_, v___y_2908_);
return v___x_2910_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___boxed(lean_object* v_env_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_){
_start:
{
lean_object* v_res_2915_; 
v_res_2915_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0(v_env_2911_, v___y_2912_, v___y_2913_);
lean_dec(v___y_2913_);
lean_dec_ref(v___y_2912_);
return v_res_2915_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__1(lean_object* v_addEntryFn_2916_, lean_object* v___x_2917_, lean_object* v_s_2918_){
_start:
{
lean_object* v_importedEntries_2919_; lean_object* v_state_2920_; lean_object* v___x_2922_; uint8_t v_isShared_2923_; uint8_t v_isSharedCheck_2928_; 
v_importedEntries_2919_ = lean_ctor_get(v_s_2918_, 0);
v_state_2920_ = lean_ctor_get(v_s_2918_, 1);
v_isSharedCheck_2928_ = !lean_is_exclusive(v_s_2918_);
if (v_isSharedCheck_2928_ == 0)
{
v___x_2922_ = v_s_2918_;
v_isShared_2923_ = v_isSharedCheck_2928_;
goto v_resetjp_2921_;
}
else
{
lean_inc(v_state_2920_);
lean_inc(v_importedEntries_2919_);
lean_dec(v_s_2918_);
v___x_2922_ = lean_box(0);
v_isShared_2923_ = v_isSharedCheck_2928_;
goto v_resetjp_2921_;
}
v_resetjp_2921_:
{
lean_object* v_state_2924_; lean_object* v___x_2926_; 
v_state_2924_ = lean_apply_2(v_addEntryFn_2916_, v_state_2920_, v___x_2917_);
if (v_isShared_2923_ == 0)
{
lean_ctor_set(v___x_2922_, 1, v_state_2924_);
v___x_2926_ = v___x_2922_;
goto v_reusejp_2925_;
}
else
{
lean_object* v_reuseFailAlloc_2927_; 
v_reuseFailAlloc_2927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2927_, 0, v_importedEntries_2919_);
lean_ctor_set(v_reuseFailAlloc_2927_, 1, v_state_2924_);
v___x_2926_ = v_reuseFailAlloc_2927_;
goto v_reusejp_2925_;
}
v_reusejp_2925_:
{
return v___x_2926_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0(lean_object* v_afterSet_2929_, lean_object* v_getParam_2930_, lean_object* v_ext_2931_, lean_object* v_toAttributeImplCore_2932_, lean_object* v_decl_2933_, lean_object* v_stx_2934_, uint8_t v_kind_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_){
_start:
{
lean_object* v___y_2940_; lean_object* v_nextMacroScope_2941_; lean_object* v_ngen_2942_; lean_object* v_auxDeclNGen_2943_; lean_object* v_traceState_2944_; lean_object* v_recordedDeps_2945_; lean_object* v_messages_2946_; lean_object* v_infoState_2947_; lean_object* v_snapshotTasks_2948_; lean_object* v___y_2949_; lean_object* v___y_2950_; lean_object* v___y_2951_; lean_object* v___y_2952_; lean_object* v___y_2962_; lean_object* v___y_2963_; lean_object* v___y_2964_; uint8_t v___x_3001_; uint8_t v___x_3002_; 
v___x_3001_ = 0;
v___x_3002_ = l_Lean_instBEqAttributeKind_beq(v_kind_2935_, v___x_3001_);
if (v___x_3002_ == 0)
{
lean_object* v_name_3003_; lean_object* v___x_3004_; 
lean_dec(v_stx_2934_);
lean_dec(v_decl_2933_);
lean_dec_ref(v_ext_2931_);
lean_dec_ref(v_getParam_2930_);
lean_dec_ref(v_afterSet_2929_);
v_name_3003_ = lean_ctor_get(v_toAttributeImplCore_2932_, 1);
lean_inc(v_name_3003_);
lean_dec_ref(v_toAttributeImplCore_2932_);
v___x_3004_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_name_3003_, v_kind_2935_, v___y_2936_, v___y_2937_);
return v___x_3004_;
}
else
{
goto v___jp_2995_;
}
v___jp_2939_:
{
lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; 
v___x_2953_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_2954_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2954_, 0, v___y_2952_);
lean_ctor_set(v___x_2954_, 1, v_nextMacroScope_2941_);
lean_ctor_set(v___x_2954_, 2, v_ngen_2942_);
lean_ctor_set(v___x_2954_, 3, v_auxDeclNGen_2943_);
lean_ctor_set(v___x_2954_, 4, v_traceState_2944_);
lean_ctor_set(v___x_2954_, 5, v___x_2953_);
lean_ctor_set(v___x_2954_, 6, v_recordedDeps_2945_);
lean_ctor_set(v___x_2954_, 7, v_messages_2946_);
lean_ctor_set(v___x_2954_, 8, v_infoState_2947_);
lean_ctor_set(v___x_2954_, 9, v_snapshotTasks_2948_);
v___x_2955_ = lean_st_ref_put(v___y_2951_, v___x_2954_);
lean_inc(v___y_2951_);
lean_inc_ref(v___y_2950_);
v___x_2956_ = lean_apply_5(v_afterSet_2929_, v_decl_2933_, v___y_2949_, v___y_2950_, v___y_2951_, lean_box(0));
if (lean_obj_tag(v___x_2956_) == 0)
{
lean_dec_ref(v___y_2940_);
return v___x_2956_;
}
else
{
lean_object* v_a_2957_; uint8_t v___x_2958_; 
v_a_2957_ = lean_ctor_get(v___x_2956_, 0);
lean_inc(v_a_2957_);
v___x_2958_ = l_Lean_Exception_isInterrupt(v_a_2957_);
if (v___x_2958_ == 0)
{
uint8_t v___x_2959_; 
v___x_2959_ = l_Lean_Exception_isRuntime(v_a_2957_);
if (v___x_2959_ == 0)
{
lean_object* v___x_2960_; 
lean_dec_ref_known(v___x_2956_, 1);
v___x_2960_ = l_Lean_setEnv___at___00Lean_registerParametricAttributeForExt_spec__0___redArg(v___y_2940_, v___y_2951_);
return v___x_2960_;
}
else
{
lean_dec_ref(v___y_2940_);
return v___x_2956_;
}
}
else
{
lean_dec(v_a_2957_);
lean_dec_ref(v___y_2940_);
return v___x_2956_;
}
}
}
v___jp_2961_:
{
lean_object* v___x_2965_; 
lean_inc(v___y_2964_);
lean_inc_ref(v___y_2963_);
lean_inc(v_decl_2933_);
v___x_2965_ = lean_apply_5(v_getParam_2930_, v_decl_2933_, v_stx_2934_, v___y_2963_, v___y_2964_, lean_box(0));
if (lean_obj_tag(v___x_2965_) == 0)
{
lean_object* v_a_2966_; lean_object* v___x_2967_; lean_object* v_toEnvExtension_2968_; lean_object* v_env_2969_; lean_object* v_nextMacroScope_2970_; lean_object* v_ngen_2971_; lean_object* v_auxDeclNGen_2972_; lean_object* v_traceState_2973_; lean_object* v_recordedDeps_2974_; lean_object* v_messages_2975_; lean_object* v_infoState_2976_; lean_object* v_snapshotTasks_2977_; lean_object* v_addEntryFn_2978_; lean_object* v_asyncMode_2979_; uint8_t v_logWrites_2980_; lean_object* v___x_2981_; lean_object* v___f_2982_; uint8_t v___x_2983_; 
v_a_2966_ = lean_ctor_get(v___x_2965_, 0);
lean_inc_n(v_a_2966_, 2);
lean_dec_ref_known(v___x_2965_, 1);
v___x_2967_ = lean_st_ref_take(v___y_2964_);
v_toEnvExtension_2968_ = lean_ctor_get(v_ext_2931_, 0);
lean_inc_ref(v_toEnvExtension_2968_);
v_env_2969_ = lean_ctor_get(v___x_2967_, 0);
lean_inc_ref(v_env_2969_);
v_nextMacroScope_2970_ = lean_ctor_get(v___x_2967_, 1);
lean_inc(v_nextMacroScope_2970_);
v_ngen_2971_ = lean_ctor_get(v___x_2967_, 2);
lean_inc_ref(v_ngen_2971_);
v_auxDeclNGen_2972_ = lean_ctor_get(v___x_2967_, 3);
lean_inc_ref(v_auxDeclNGen_2972_);
v_traceState_2973_ = lean_ctor_get(v___x_2967_, 4);
lean_inc_ref(v_traceState_2973_);
v_recordedDeps_2974_ = lean_ctor_get(v___x_2967_, 6);
lean_inc_ref(v_recordedDeps_2974_);
v_messages_2975_ = lean_ctor_get(v___x_2967_, 7);
lean_inc_ref(v_messages_2975_);
v_infoState_2976_ = lean_ctor_get(v___x_2967_, 8);
lean_inc_ref(v_infoState_2976_);
v_snapshotTasks_2977_ = lean_ctor_get(v___x_2967_, 9);
lean_inc_ref(v_snapshotTasks_2977_);
lean_dec(v___x_2967_);
v_addEntryFn_2978_ = lean_ctor_get(v_ext_2931_, 3);
lean_inc(v_addEntryFn_2978_);
lean_dec_ref(v_ext_2931_);
v_asyncMode_2979_ = lean_ctor_get(v_toEnvExtension_2968_, 2);
lean_inc(v_asyncMode_2979_);
v_logWrites_2980_ = lean_ctor_get_uint8(v_toEnvExtension_2968_, sizeof(void*)*6);
lean_inc(v_decl_2933_);
v___x_2981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2981_, 0, v_decl_2933_);
lean_ctor_set(v___x_2981_, 1, v_a_2966_);
v___f_2982_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2982_, 0, v_addEntryFn_2978_);
lean_closure_set(v___f_2982_, 1, v___x_2981_);
v___x_2983_ = 1;
if (v_logWrites_2980_ == 0)
{
lean_object* v___x_2984_; 
lean_inc(v_decl_2933_);
v___x_2984_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2968_, v_env_2969_, v___f_2982_, v_asyncMode_2979_, v_decl_2933_, v___x_2983_);
lean_dec(v_asyncMode_2979_);
v___y_2940_ = v___y_2962_;
v_nextMacroScope_2941_ = v_nextMacroScope_2970_;
v_ngen_2942_ = v_ngen_2971_;
v_auxDeclNGen_2943_ = v_auxDeclNGen_2972_;
v_traceState_2944_ = v_traceState_2973_;
v_recordedDeps_2945_ = v_recordedDeps_2974_;
v_messages_2946_ = v_messages_2975_;
v_infoState_2947_ = v_infoState_2976_;
v_snapshotTasks_2948_ = v_snapshotTasks_2977_;
v___y_2949_ = v_a_2966_;
v___y_2950_ = v___y_2963_;
v___y_2951_ = v___y_2964_;
v___y_2952_ = v___x_2984_;
goto v___jp_2939_;
}
else
{
lean_object* v___x_2985_; lean_object* v___x_2986_; 
lean_inc_n(v_decl_2933_, 2);
v___x_2985_ = l_Lean_Environment_logDeclChange(v_env_2969_, v_decl_2933_);
v___x_2986_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2968_, v___x_2985_, v___f_2982_, v_asyncMode_2979_, v_decl_2933_, v___x_2983_);
lean_dec(v_asyncMode_2979_);
v___y_2940_ = v___y_2962_;
v_nextMacroScope_2941_ = v_nextMacroScope_2970_;
v_ngen_2942_ = v_ngen_2971_;
v_auxDeclNGen_2943_ = v_auxDeclNGen_2972_;
v_traceState_2944_ = v_traceState_2973_;
v_recordedDeps_2945_ = v_recordedDeps_2974_;
v_messages_2946_ = v_messages_2975_;
v_infoState_2947_ = v_infoState_2976_;
v_snapshotTasks_2948_ = v_snapshotTasks_2977_;
v___y_2949_ = v_a_2966_;
v___y_2950_ = v___y_2963_;
v___y_2951_ = v___y_2964_;
v___y_2952_ = v___x_2986_;
goto v___jp_2939_;
}
}
else
{
lean_object* v_a_2987_; lean_object* v___x_2989_; uint8_t v_isShared_2990_; uint8_t v_isSharedCheck_2994_; 
lean_dec_ref(v___y_2962_);
lean_dec(v_decl_2933_);
lean_dec_ref(v_ext_2931_);
lean_dec_ref(v_afterSet_2929_);
v_a_2987_ = lean_ctor_get(v___x_2965_, 0);
v_isSharedCheck_2994_ = !lean_is_exclusive(v___x_2965_);
if (v_isSharedCheck_2994_ == 0)
{
v___x_2989_ = v___x_2965_;
v_isShared_2990_ = v_isSharedCheck_2994_;
goto v_resetjp_2988_;
}
else
{
lean_inc(v_a_2987_);
lean_dec(v___x_2965_);
v___x_2989_ = lean_box(0);
v_isShared_2990_ = v_isSharedCheck_2994_;
goto v_resetjp_2988_;
}
v_resetjp_2988_:
{
lean_object* v___x_2992_; 
if (v_isShared_2990_ == 0)
{
v___x_2992_ = v___x_2989_;
goto v_reusejp_2991_;
}
else
{
lean_object* v_reuseFailAlloc_2993_; 
v_reuseFailAlloc_2993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2993_, 0, v_a_2987_);
v___x_2992_ = v_reuseFailAlloc_2993_;
goto v_reusejp_2991_;
}
v_reusejp_2991_:
{
return v___x_2992_;
}
}
}
}
v___jp_2995_:
{
lean_object* v___x_2996_; lean_object* v_env_2997_; lean_object* v___x_2998_; 
v___x_2996_ = lean_st_ref_get(v___y_2937_);
v_env_2997_ = lean_ctor_get(v___x_2996_, 0);
lean_inc_ref(v_env_2997_);
lean_dec(v___x_2996_);
v___x_2998_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2997_, v_decl_2933_);
if (lean_obj_tag(v___x_2998_) == 0)
{
lean_dec_ref(v_toAttributeImplCore_2932_);
v___y_2962_ = v_env_2997_;
v___y_2963_ = v___y_2936_;
v___y_2964_ = v___y_2937_;
goto v___jp_2961_;
}
else
{
lean_object* v_name_2999_; lean_object* v___x_3000_; 
lean_dec_ref_known(v___x_2998_, 1);
lean_dec_ref(v_env_2997_);
lean_dec(v_stx_2934_);
lean_dec_ref(v_ext_2931_);
lean_dec_ref(v_getParam_2930_);
lean_dec_ref(v_afterSet_2929_);
v_name_2999_ = lean_ctor_get(v_toAttributeImplCore_2932_, 1);
lean_inc(v_name_2999_);
lean_dec_ref(v_toAttributeImplCore_2932_);
v___x_3000_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_name_2999_, v_decl_2933_, v___y_2936_, v___y_2937_);
return v___x_3000_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed(lean_object* v_afterSet_3005_, lean_object* v_getParam_3006_, lean_object* v_ext_3007_, lean_object* v_toAttributeImplCore_3008_, lean_object* v_decl_3009_, lean_object* v_stx_3010_, lean_object* v_kind_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_){
_start:
{
uint8_t v_kind_boxed_3015_; lean_object* v_res_3016_; 
v_kind_boxed_3015_ = lean_unbox(v_kind_3011_);
v_res_3016_ = l_Lean_registerParametricAttributeForExt___redArg___lam__0(v_afterSet_3005_, v_getParam_3006_, v_ext_3007_, v_toAttributeImplCore_3008_, v_decl_3009_, v_stx_3010_, v_kind_boxed_3015_, v___y_3012_, v___y_3013_);
lean_dec(v___y_3013_);
lean_dec_ref(v___y_3012_);
return v_res_3016_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2(lean_object* v_toAttributeImplCore_3017_, lean_object* v_decl_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_){
_start:
{
lean_object* v_name_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; 
v_name_3022_ = lean_ctor_get(v_toAttributeImplCore_3017_, 1);
lean_inc(v_name_3022_);
lean_dec_ref(v_toAttributeImplCore_3017_);
v___x_3023_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_3024_ = l_Lean_MessageData_ofName(v_name_3022_);
v___x_3025_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3025_, 0, v___x_3023_);
lean_ctor_set(v___x_3025_, 1, v___x_3024_);
v___x_3026_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_3027_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3027_, 0, v___x_3025_);
lean_ctor_set(v___x_3027_, 1, v___x_3026_);
v___x_3028_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_3027_, v___y_3019_, v___y_3020_);
return v___x_3028_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed(lean_object* v_toAttributeImplCore_3029_, lean_object* v_decl_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_){
_start:
{
lean_object* v_res_3034_; 
v_res_3034_ = l_Lean_registerParametricAttributeForExt___redArg___lam__2(v_toAttributeImplCore_3029_, v_decl_3030_, v___y_3031_, v___y_3032_);
lean_dec(v___y_3032_);
lean_dec_ref(v___y_3031_);
lean_dec(v_decl_3030_);
return v_res_3034_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg(lean_object* v_impl_3035_, lean_object* v_ext_3036_){
_start:
{
lean_object* v_toAttributeImplCore_3038_; lean_object* v_getParam_3039_; lean_object* v_afterSet_3040_; uint8_t v_preserveOrder_3041_; lean_object* v___f_3042_; lean_object* v___f_3043_; lean_object* v___f_3044_; lean_object* v_attrImpl_3045_; lean_object* v___x_3046_; 
v_toAttributeImplCore_3038_ = lean_ctor_get(v_impl_3035_, 0);
lean_inc_ref_n(v_toAttributeImplCore_3038_, 3);
v_getParam_3039_ = lean_ctor_get(v_impl_3035_, 1);
lean_inc_ref(v_getParam_3039_);
v_afterSet_3040_ = lean_ctor_get(v_impl_3035_, 2);
lean_inc_ref(v_afterSet_3040_);
v_preserveOrder_3041_ = lean_ctor_get_uint8(v_impl_3035_, sizeof(void*)*4);
lean_dec_ref(v_impl_3035_);
v___f_3042_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
lean_inc_ref(v_ext_3036_);
v___f_3043_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_3043_, 0, v_afterSet_3040_);
lean_closure_set(v___f_3043_, 1, v_getParam_3039_);
lean_closure_set(v___f_3043_, 2, v_ext_3036_);
lean_closure_set(v___f_3043_, 3, v_toAttributeImplCore_3038_);
v___f_3044_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__2___boxed), 5, 1);
lean_closure_set(v___f_3044_, 0, v_toAttributeImplCore_3038_);
v_attrImpl_3045_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_attrImpl_3045_, 0, v_toAttributeImplCore_3038_);
lean_ctor_set(v_attrImpl_3045_, 1, v___f_3043_);
lean_ctor_set(v_attrImpl_3045_, 2, v___f_3044_);
lean_ctor_set(v_attrImpl_3045_, 3, v___f_3042_);
lean_inc_ref(v_attrImpl_3045_);
v___x_3046_ = l_Lean_registerBuiltinAttribute(v_attrImpl_3045_);
if (lean_obj_tag(v___x_3046_) == 0)
{
lean_object* v___x_3048_; uint8_t v_isShared_3049_; uint8_t v_isSharedCheck_3054_; 
v_isSharedCheck_3054_ = !lean_is_exclusive(v___x_3046_);
if (v_isSharedCheck_3054_ == 0)
{
lean_object* v_unused_3055_; 
v_unused_3055_ = lean_ctor_get(v___x_3046_, 0);
lean_dec(v_unused_3055_);
v___x_3048_ = v___x_3046_;
v_isShared_3049_ = v_isSharedCheck_3054_;
goto v_resetjp_3047_;
}
else
{
lean_dec(v___x_3046_);
v___x_3048_ = lean_box(0);
v_isShared_3049_ = v_isSharedCheck_3054_;
goto v_resetjp_3047_;
}
v_resetjp_3047_:
{
lean_object* v___x_3050_; lean_object* v___x_3052_; 
v___x_3050_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3050_, 0, v_attrImpl_3045_);
lean_ctor_set(v___x_3050_, 1, v_ext_3036_);
lean_ctor_set_uint8(v___x_3050_, sizeof(void*)*2, v_preserveOrder_3041_);
if (v_isShared_3049_ == 0)
{
lean_ctor_set(v___x_3048_, 0, v___x_3050_);
v___x_3052_ = v___x_3048_;
goto v_reusejp_3051_;
}
else
{
lean_object* v_reuseFailAlloc_3053_; 
v_reuseFailAlloc_3053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3053_, 0, v___x_3050_);
v___x_3052_ = v_reuseFailAlloc_3053_;
goto v_reusejp_3051_;
}
v_reusejp_3051_:
{
return v___x_3052_;
}
}
}
else
{
lean_object* v_a_3056_; lean_object* v___x_3058_; uint8_t v_isShared_3059_; uint8_t v_isSharedCheck_3063_; 
lean_dec_ref_known(v_attrImpl_3045_, 4);
lean_dec_ref(v_ext_3036_);
v_a_3056_ = lean_ctor_get(v___x_3046_, 0);
v_isSharedCheck_3063_ = !lean_is_exclusive(v___x_3046_);
if (v_isSharedCheck_3063_ == 0)
{
v___x_3058_ = v___x_3046_;
v_isShared_3059_ = v_isSharedCheck_3063_;
goto v_resetjp_3057_;
}
else
{
lean_inc(v_a_3056_);
lean_dec(v___x_3046_);
v___x_3058_ = lean_box(0);
v_isShared_3059_ = v_isSharedCheck_3063_;
goto v_resetjp_3057_;
}
v_resetjp_3057_:
{
lean_object* v___x_3061_; 
if (v_isShared_3059_ == 0)
{
v___x_3061_ = v___x_3058_;
goto v_reusejp_3060_;
}
else
{
lean_object* v_reuseFailAlloc_3062_; 
v_reuseFailAlloc_3062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3062_, 0, v_a_3056_);
v___x_3061_ = v_reuseFailAlloc_3062_;
goto v_reusejp_3060_;
}
v_reusejp_3060_:
{
return v___x_3061_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___redArg___boxed(lean_object* v_impl_3064_, lean_object* v_ext_3065_, lean_object* v_a_3066_){
_start:
{
lean_object* v_res_3067_; 
v_res_3067_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3064_, v_ext_3065_);
return v_res_3067_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt(lean_object* v_00_u03b1_3068_, lean_object* v_impl_3069_, lean_object* v_ext_3070_){
_start:
{
lean_object* v___x_3072_; 
v___x_3072_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3069_, v_ext_3070_);
return v___x_3072_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttributeForExt___boxed(lean_object* v_00_u03b1_3073_, lean_object* v_impl_3074_, lean_object* v_ext_3075_, lean_object* v_a_3076_){
_start:
{
lean_object* v_res_3077_; 
v_res_3077_ = l_Lean_registerParametricAttributeForExt(v_00_u03b1_3073_, v_impl_3074_, v_ext_3075_);
return v_res_3077_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg(lean_object* v_impl_3078_){
_start:
{
lean_object* v_toAttributeImplCore_3080_; uint8_t v_preserveOrder_3081_; lean_object* v_filterExport_3082_; lean_object* v_ref_3083_; uint8_t v___x_3084_; lean_object* v___x_3085_; 
v_toAttributeImplCore_3080_ = lean_ctor_get(v_impl_3078_, 0);
v_preserveOrder_3081_ = lean_ctor_get_uint8(v_impl_3078_, sizeof(void*)*4);
v_filterExport_3082_ = lean_ctor_get(v_impl_3078_, 3);
v_ref_3083_ = lean_ctor_get(v_toAttributeImplCore_3080_, 0);
v___x_3084_ = 0;
lean_inc_ref(v_filterExport_3082_);
lean_inc(v_ref_3083_);
v___x_3085_ = l_Lean_registerParametricAttributeExt___redArg(v_ref_3083_, v_preserveOrder_3081_, v_filterExport_3082_, v___x_3084_);
if (lean_obj_tag(v___x_3085_) == 0)
{
lean_object* v_a_3086_; lean_object* v___x_3087_; 
v_a_3086_ = lean_ctor_get(v___x_3085_, 0);
lean_inc(v_a_3086_);
lean_dec_ref_known(v___x_3085_, 1);
v___x_3087_ = l_Lean_registerParametricAttributeForExt___redArg(v_impl_3078_, v_a_3086_);
return v___x_3087_;
}
else
{
lean_object* v_a_3088_; lean_object* v___x_3090_; uint8_t v_isShared_3091_; uint8_t v_isSharedCheck_3095_; 
lean_dec_ref(v_impl_3078_);
v_a_3088_ = lean_ctor_get(v___x_3085_, 0);
v_isSharedCheck_3095_ = !lean_is_exclusive(v___x_3085_);
if (v_isSharedCheck_3095_ == 0)
{
v___x_3090_ = v___x_3085_;
v_isShared_3091_ = v_isSharedCheck_3095_;
goto v_resetjp_3089_;
}
else
{
lean_inc(v_a_3088_);
lean_dec(v___x_3085_);
v___x_3090_ = lean_box(0);
v_isShared_3091_ = v_isSharedCheck_3095_;
goto v_resetjp_3089_;
}
v_resetjp_3089_:
{
lean_object* v___x_3093_; 
if (v_isShared_3091_ == 0)
{
v___x_3093_ = v___x_3090_;
goto v_reusejp_3092_;
}
else
{
lean_object* v_reuseFailAlloc_3094_; 
v_reuseFailAlloc_3094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3094_, 0, v_a_3088_);
v___x_3093_ = v_reuseFailAlloc_3094_;
goto v_reusejp_3092_;
}
v_reusejp_3092_:
{
return v___x_3093_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___redArg___boxed(lean_object* v_impl_3096_, lean_object* v_a_3097_){
_start:
{
lean_object* v_res_3098_; 
v_res_3098_ = l_Lean_registerParametricAttribute___redArg(v_impl_3096_);
return v_res_3098_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute(lean_object* v_00_u03b1_3099_, lean_object* v_impl_3100_){
_start:
{
lean_object* v___x_3102_; 
v___x_3102_ = l_Lean_registerParametricAttribute___redArg(v_impl_3100_);
return v___x_3102_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerParametricAttribute___boxed(lean_object* v_00_u03b1_3103_, lean_object* v_impl_3104_, lean_object* v_a_3105_){
_start:
{
lean_object* v_res_3106_; 
v_res_3106_ = l_Lean_registerParametricAttribute(v_00_u03b1_3103_, v_impl_3104_);
return v_res_3106_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(lean_object* v_inst_3112_, lean_object* v_ext_3113_, uint8_t v_preserveOrder_3114_, lean_object* v_env_3115_, lean_object* v_decl_3116_){
_start:
{
lean_object* v___y_3118_; lean_object* v___x_3129_; lean_object* v___x_3130_; 
v___x_3129_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0));
v___x_3130_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3115_, v_decl_3116_);
if (lean_obj_tag(v___x_3130_) == 0)
{
lean_object* v_toEnvExtension_3131_; lean_object* v_asyncMode_3132_; lean_object* v___x_3133_; uint8_t v___x_3134_; lean_object* v___x_3135_; lean_object* v_snd_3136_; lean_object* v___x_3137_; 
lean_dec(v_inst_3112_);
v_toEnvExtension_3131_ = lean_ctor_get(v_ext_3113_, 0);
v_asyncMode_3132_ = lean_ctor_get(v_toEnvExtension_3131_, 2);
v___x_3133_ = lean_box(0);
v___x_3134_ = 0;
v___x_3135_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_3129_, v_ext_3113_, v_env_3115_, v_asyncMode_3132_, v___x_3133_, v___x_3134_);
v_snd_3136_ = lean_ctor_get(v___x_3135_, 1);
lean_inc(v_snd_3136_);
lean_dec(v___x_3135_);
v___x_3137_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_3136_, v_decl_3116_);
lean_dec(v_decl_3116_);
lean_dec(v_snd_3136_);
return v___x_3137_;
}
else
{
if (v_preserveOrder_3114_ == 0)
{
lean_object* v_val_3138_; uint8_t v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; uint8_t v___x_3143_; 
v_val_3138_ = lean_ctor_get(v___x_3130_, 0);
lean_inc(v_val_3138_);
lean_dec_ref_known(v___x_3130_, 1);
v___x_3139_ = 0;
v___x_3140_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3129_, v_ext_3113_, v_env_3115_, v_val_3138_, v___x_3139_);
lean_dec(v_val_3138_);
lean_dec_ref(v_env_3115_);
v___x_3141_ = lean_unsigned_to_nat(0u);
v___x_3142_ = lean_array_get_size(v___x_3140_);
v___x_3143_ = lean_nat_dec_lt(v___x_3141_, v___x_3142_);
if (v___x_3143_ == 0)
{
lean_object* v___x_3144_; 
lean_dec_ref(v___x_3140_);
lean_dec(v_decl_3116_);
lean_dec(v_inst_3112_);
v___x_3144_ = lean_box(0);
return v___x_3144_;
}
else
{
lean_object* v___x_3145_; lean_object* v___x_3146_; uint8_t v___x_3147_; 
v___x_3145_ = lean_unsigned_to_nat(1u);
v___x_3146_ = lean_nat_sub(v___x_3142_, v___x_3145_);
v___x_3147_ = lean_nat_dec_le(v___x_3141_, v___x_3146_);
if (v___x_3147_ == 0)
{
lean_object* v___x_3148_; 
lean_dec(v___x_3146_);
lean_dec_ref(v___x_3140_);
lean_dec(v_decl_3116_);
lean_dec(v_inst_3112_);
v___x_3148_ = lean_box(0);
return v___x_3148_;
}
else
{
lean_object* v___f_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; 
v___f_3149_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1));
v___x_3150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3150_, 0, v_decl_3116_);
lean_ctor_set(v___x_3150_, 1, v_inst_3112_);
v___x_3151_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2));
v___x_3152_ = l_Array_binSearchAux___redArg(v___f_3149_, v___x_3151_, v___x_3140_, v___x_3150_, v___x_3141_, v___x_3146_);
lean_dec_ref(v___x_3140_);
v___y_3118_ = v___x_3152_;
goto v___jp_3117_;
}
}
}
else
{
lean_object* v_val_3153_; uint8_t v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; 
lean_dec(v_inst_3112_);
v_val_3153_ = lean_ctor_get(v___x_3130_, 0);
lean_inc(v_val_3153_);
lean_dec_ref_known(v___x_3130_, 1);
v___x_3154_ = 0;
v___x_3155_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3129_, v_ext_3113_, v_env_3115_, v_val_3153_, v___x_3154_);
lean_dec(v_val_3153_);
lean_dec_ref(v_env_3115_);
v___x_3156_ = l_Lean_findByName_x3f___redArg(v___x_3155_, v_decl_3116_);
lean_dec(v_decl_3116_);
lean_dec_ref(v___x_3155_);
v___y_3118_ = v___x_3156_;
goto v___jp_3117_;
}
}
v___jp_3117_:
{
if (lean_obj_tag(v___y_3118_) == 0)
{
lean_object* v___x_3119_; 
v___x_3119_ = lean_box(0);
return v___x_3119_;
}
else
{
lean_object* v_val_3120_; lean_object* v___x_3122_; uint8_t v_isShared_3123_; uint8_t v_isSharedCheck_3128_; 
v_val_3120_ = lean_ctor_get(v___y_3118_, 0);
v_isSharedCheck_3128_ = !lean_is_exclusive(v___y_3118_);
if (v_isSharedCheck_3128_ == 0)
{
v___x_3122_ = v___y_3118_;
v_isShared_3123_ = v_isSharedCheck_3128_;
goto v_resetjp_3121_;
}
else
{
lean_inc(v_val_3120_);
lean_dec(v___y_3118_);
v___x_3122_ = lean_box(0);
v_isShared_3123_ = v_isSharedCheck_3128_;
goto v_resetjp_3121_;
}
v_resetjp_3121_:
{
lean_object* v_snd_3124_; lean_object* v___x_3126_; 
v_snd_3124_ = lean_ctor_get(v_val_3120_, 1);
lean_inc(v_snd_3124_);
lean_dec(v_val_3120_);
if (v_isShared_3123_ == 0)
{
lean_ctor_set(v___x_3122_, 0, v_snd_3124_);
v___x_3126_ = v___x_3122_;
goto v_reusejp_3125_;
}
else
{
lean_object* v_reuseFailAlloc_3127_; 
v_reuseFailAlloc_3127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3127_, 0, v_snd_3124_);
v___x_3126_ = v_reuseFailAlloc_3127_;
goto v_reusejp_3125_;
}
v_reusejp_3125_:
{
return v___x_3126_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___boxed(lean_object* v_inst_3157_, lean_object* v_ext_3158_, lean_object* v_preserveOrder_3159_, lean_object* v_env_3160_, lean_object* v_decl_3161_){
_start:
{
uint8_t v_preserveOrder_boxed_3162_; lean_object* v_res_3163_; 
v_preserveOrder_boxed_3162_ = lean_unbox(v_preserveOrder_3159_);
v_res_3163_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3157_, v_ext_3158_, v_preserveOrder_boxed_3162_, v_env_3160_, v_decl_3161_);
lean_dec_ref(v_ext_3158_);
return v_res_3163_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f(lean_object* v_00_u03b1_3164_, lean_object* v_inst_3165_, lean_object* v_ext_3166_, uint8_t v_preserveOrder_3167_, lean_object* v_env_3168_, lean_object* v_decl_3169_){
_start:
{
lean_object* v___x_3170_; 
v___x_3170_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3165_, v_ext_3166_, v_preserveOrder_3167_, v_env_3168_, v_decl_3169_);
return v___x_3170_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParamFromExt_x3f___boxed(lean_object* v_00_u03b1_3171_, lean_object* v_inst_3172_, lean_object* v_ext_3173_, lean_object* v_preserveOrder_3174_, lean_object* v_env_3175_, lean_object* v_decl_3176_){
_start:
{
uint8_t v_preserveOrder_boxed_3177_; lean_object* v_res_3178_; 
v_preserveOrder_boxed_3177_ = lean_unbox(v_preserveOrder_3174_);
v_res_3178_ = l_Lean_ParametricAttribute_getParamFromExt_x3f(v_00_u03b1_3171_, v_inst_3172_, v_ext_3173_, v_preserveOrder_boxed_3177_, v_env_3175_, v_decl_3176_);
lean_dec_ref(v_ext_3173_);
return v_res_3178_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object* v_inst_3179_, lean_object* v_attr_3180_, lean_object* v_env_3181_, lean_object* v_decl_3182_){
_start:
{
lean_object* v_ext_3183_; uint8_t v_preserveOrder_3184_; lean_object* v___x_3185_; 
v_ext_3183_ = lean_ctor_get(v_attr_3180_, 1);
v_preserveOrder_3184_ = lean_ctor_get_uint8(v_attr_3180_, sizeof(void*)*2);
v___x_3185_ = l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg(v_inst_3179_, v_ext_3183_, v_preserveOrder_3184_, v_env_3181_, v_decl_3182_);
return v___x_3185_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg___boxed(lean_object* v_inst_3186_, lean_object* v_attr_3187_, lean_object* v_env_3188_, lean_object* v_decl_3189_){
_start:
{
lean_object* v_res_3190_; 
v_res_3190_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v_inst_3186_, v_attr_3187_, v_env_3188_, v_decl_3189_);
lean_dec_ref(v_attr_3187_);
return v_res_3190_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f(lean_object* v_00_u03b1_3191_, lean_object* v_inst_3192_, lean_object* v_attr_3193_, lean_object* v_env_3194_, lean_object* v_decl_3195_){
_start:
{
lean_object* v___x_3196_; 
v___x_3196_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v_inst_3192_, v_attr_3193_, v_env_3194_, v_decl_3195_);
return v___x_3196_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_getParam_x3f___boxed(lean_object* v_00_u03b1_3197_, lean_object* v_inst_3198_, lean_object* v_attr_3199_, lean_object* v_env_3200_, lean_object* v_decl_3201_){
_start:
{
lean_object* v_res_3202_; 
v_res_3202_ = l_Lean_ParametricAttribute_getParam_x3f(v_00_u03b1_3197_, v_inst_3198_, v_attr_3199_, v_env_3200_, v_decl_3201_);
lean_dec_ref(v_attr_3199_);
return v_res_3202_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt___redArg(lean_object* v_ext_3207_, lean_object* v_attr_3208_, lean_object* v_env_3209_, lean_object* v_decl_3210_, lean_object* v_param_3211_){
_start:
{
lean_object* v___x_3212_; 
v___x_3212_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3209_, v_decl_3210_);
if (lean_obj_tag(v___x_3212_) == 0)
{
lean_object* v_toEnvExtension_3213_; lean_object* v_addEntryFn_3214_; lean_object* v_asyncMode_3215_; uint8_t v_logWrites_3216_; uint8_t v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v_snd_3221_; lean_object* v___x_3223_; uint8_t v_isShared_3224_; uint8_t v_isSharedCheck_3256_; 
v_toEnvExtension_3213_ = lean_ctor_get(v_ext_3207_, 0);
lean_inc_ref(v_toEnvExtension_3213_);
v_addEntryFn_3214_ = lean_ctor_get(v_ext_3207_, 3);
lean_inc(v_addEntryFn_3214_);
v_asyncMode_3215_ = lean_ctor_get(v_toEnvExtension_3213_, 2);
lean_inc(v_asyncMode_3215_);
v_logWrites_3216_ = lean_ctor_get_uint8(v_toEnvExtension_3213_, sizeof(void*)*6);
v___x_3217_ = 0;
v___x_3218_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__0));
v___x_3219_ = lean_box(0);
lean_inc_ref(v_env_3209_);
v___x_3220_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_3218_, v_ext_3207_, v_env_3209_, v_asyncMode_3215_, v___x_3219_, v___x_3217_);
lean_dec_ref(v_ext_3207_);
v_snd_3221_ = lean_ctor_get(v___x_3220_, 1);
v_isSharedCheck_3256_ = !lean_is_exclusive(v___x_3220_);
if (v_isSharedCheck_3256_ == 0)
{
lean_object* v_unused_3257_; 
v_unused_3257_ = lean_ctor_get(v___x_3220_, 0);
lean_dec(v_unused_3257_);
v___x_3223_ = v___x_3220_;
v_isShared_3224_ = v_isSharedCheck_3256_;
goto v_resetjp_3222_;
}
else
{
lean_inc(v_snd_3221_);
lean_dec(v___x_3220_);
v___x_3223_ = lean_box(0);
v_isShared_3224_ = v_isSharedCheck_3256_;
goto v_resetjp_3222_;
}
v_resetjp_3222_:
{
lean_object* v___x_3225_; 
v___x_3225_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_3221_, v_decl_3210_);
lean_dec(v_snd_3221_);
if (lean_obj_tag(v___x_3225_) == 0)
{
lean_object* v___x_3227_; 
lean_dec_ref(v_attr_3208_);
if (v_isShared_3224_ == 0)
{
lean_ctor_set(v___x_3223_, 1, v_param_3211_);
lean_ctor_set(v___x_3223_, 0, v_decl_3210_);
v___x_3227_ = v___x_3223_;
goto v_reusejp_3226_;
}
else
{
lean_object* v_reuseFailAlloc_3235_; 
v_reuseFailAlloc_3235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3235_, 0, v_decl_3210_);
lean_ctor_set(v_reuseFailAlloc_3235_, 1, v_param_3211_);
v___x_3227_ = v_reuseFailAlloc_3235_;
goto v_reusejp_3226_;
}
v_reusejp_3226_:
{
lean_object* v___f_3228_; uint8_t v___x_3229_; 
v___f_3228_ = lean_alloc_closure((void*)(l_Lean_registerParametricAttributeForExt___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3228_, 0, v_addEntryFn_3214_);
lean_closure_set(v___f_3228_, 1, v___x_3227_);
v___x_3229_ = 1;
if (v_logWrites_3216_ == 0)
{
lean_object* v___x_3230_; lean_object* v___x_3231_; 
v___x_3230_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3213_, v_env_3209_, v___f_3228_, v_asyncMode_3215_, v___x_3219_, v___x_3229_);
lean_dec(v_asyncMode_3215_);
v___x_3231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3231_, 0, v___x_3230_);
return v___x_3231_;
}
else
{
lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; 
lean_inc_ref(v_toEnvExtension_3213_);
v___x_3232_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3213_, v_env_3209_);
lean_dec_ref(v_env_3209_);
v___x_3233_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3213_, v___x_3232_, v___f_3228_, v_asyncMode_3215_, v___x_3219_, v___x_3229_);
lean_dec(v_asyncMode_3215_);
v___x_3234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3234_, 0, v___x_3233_);
return v___x_3234_;
}
}
}
else
{
lean_object* v___x_3237_; uint8_t v_isShared_3238_; uint8_t v_isSharedCheck_3254_; 
lean_del_object(v___x_3223_);
lean_dec(v_asyncMode_3215_);
lean_dec(v_addEntryFn_3214_);
lean_dec_ref(v_toEnvExtension_3213_);
lean_dec(v_param_3211_);
lean_dec_ref(v_env_3209_);
v_isSharedCheck_3254_ = !lean_is_exclusive(v___x_3225_);
if (v_isSharedCheck_3254_ == 0)
{
lean_object* v_unused_3255_; 
v_unused_3255_ = lean_ctor_get(v___x_3225_, 0);
lean_dec(v_unused_3255_);
v___x_3237_ = v___x_3225_;
v_isShared_3238_ = v_isSharedCheck_3254_;
goto v_resetjp_3236_;
}
else
{
lean_dec(v___x_3225_);
v___x_3237_ = lean_box(0);
v_isShared_3238_ = v_isSharedCheck_3254_;
goto v_resetjp_3236_;
}
v_resetjp_3236_:
{
lean_object* v_toAttributeImplCore_3239_; lean_object* v_name_3240_; uint8_t v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3252_; 
v_toAttributeImplCore_3239_ = lean_ctor_get(v_attr_3208_, 0);
lean_inc_ref(v_toAttributeImplCore_3239_);
lean_dec_ref(v_attr_3208_);
v_name_3240_ = lean_ctor_get(v_toAttributeImplCore_3239_, 1);
lean_inc(v_name_3240_);
lean_dec_ref(v_toAttributeImplCore_3239_);
v___x_3241_ = 1;
v___x_3242_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0));
v___x_3243_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3240_, v___x_3241_);
v___x_3244_ = lean_string_append(v___x_3242_, v___x_3243_);
lean_dec_ref(v___x_3243_);
v___x_3245_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1));
v___x_3246_ = lean_string_append(v___x_3244_, v___x_3245_);
v___x_3247_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3210_, v___x_3241_);
v___x_3248_ = lean_string_append(v___x_3246_, v___x_3247_);
lean_dec_ref(v___x_3247_);
v___x_3249_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__2));
v___x_3250_ = lean_string_append(v___x_3248_, v___x_3249_);
if (v_isShared_3238_ == 0)
{
lean_ctor_set_tag(v___x_3237_, 0);
lean_ctor_set(v___x_3237_, 0, v___x_3250_);
v___x_3252_ = v___x_3237_;
goto v_reusejp_3251_;
}
else
{
lean_object* v_reuseFailAlloc_3253_; 
v_reuseFailAlloc_3253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3253_, 0, v___x_3250_);
v___x_3252_ = v_reuseFailAlloc_3253_;
goto v_reusejp_3251_;
}
v_reusejp_3251_:
{
return v___x_3252_;
}
}
}
}
}
else
{
lean_object* v___x_3259_; uint8_t v_isShared_3260_; uint8_t v_isSharedCheck_3276_; 
lean_dec(v_param_3211_);
lean_dec_ref(v_env_3209_);
lean_dec_ref(v_ext_3207_);
v_isSharedCheck_3276_ = !lean_is_exclusive(v___x_3212_);
if (v_isSharedCheck_3276_ == 0)
{
lean_object* v_unused_3277_; 
v_unused_3277_ = lean_ctor_get(v___x_3212_, 0);
lean_dec(v_unused_3277_);
v___x_3259_ = v___x_3212_;
v_isShared_3260_ = v_isSharedCheck_3276_;
goto v_resetjp_3258_;
}
else
{
lean_dec(v___x_3212_);
v___x_3259_ = lean_box(0);
v_isShared_3260_ = v_isSharedCheck_3276_;
goto v_resetjp_3258_;
}
v_resetjp_3258_:
{
lean_object* v_toAttributeImplCore_3261_; lean_object* v_name_3262_; uint8_t v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3274_; 
v_toAttributeImplCore_3261_ = lean_ctor_get(v_attr_3208_, 0);
lean_inc_ref(v_toAttributeImplCore_3261_);
lean_dec_ref(v_attr_3208_);
v_name_3262_ = lean_ctor_get(v_toAttributeImplCore_3261_, 1);
lean_inc(v_name_3262_);
lean_dec_ref(v_toAttributeImplCore_3261_);
v___x_3263_ = 1;
v___x_3264_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__0));
v___x_3265_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3262_, v___x_3263_);
v___x_3266_ = lean_string_append(v___x_3264_, v___x_3265_);
lean_dec_ref(v___x_3265_);
v___x_3267_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__1));
v___x_3268_ = lean_string_append(v___x_3266_, v___x_3267_);
v___x_3269_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3210_, v___x_3263_);
v___x_3270_ = lean_string_append(v___x_3268_, v___x_3269_);
lean_dec_ref(v___x_3269_);
v___x_3271_ = ((lean_object*)(l_Lean_ParametricAttribute_setParamFromExt___redArg___closed__3));
v___x_3272_ = lean_string_append(v___x_3270_, v___x_3271_);
if (v_isShared_3260_ == 0)
{
lean_ctor_set_tag(v___x_3259_, 0);
lean_ctor_set(v___x_3259_, 0, v___x_3272_);
v___x_3274_ = v___x_3259_;
goto v_reusejp_3273_;
}
else
{
lean_object* v_reuseFailAlloc_3275_; 
v_reuseFailAlloc_3275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3275_, 0, v___x_3272_);
v___x_3274_ = v_reuseFailAlloc_3275_;
goto v_reusejp_3273_;
}
v_reusejp_3273_:
{
return v___x_3274_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParamFromExt(lean_object* v_00_u03b1_3278_, lean_object* v_ext_3279_, lean_object* v_attr_3280_, lean_object* v_env_3281_, lean_object* v_decl_3282_, lean_object* v_param_3283_){
_start:
{
lean_object* v___x_3284_; 
v___x_3284_ = l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3279_, v_attr_3280_, v_env_3281_, v_decl_3282_, v_param_3283_);
return v___x_3284_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam___redArg(lean_object* v_attr_3285_, lean_object* v_env_3286_, lean_object* v_decl_3287_, lean_object* v_param_3288_){
_start:
{
lean_object* v_attr_3289_; lean_object* v_ext_3290_; lean_object* v___x_3291_; 
v_attr_3289_ = lean_ctor_get(v_attr_3285_, 0);
lean_inc_ref(v_attr_3289_);
v_ext_3290_ = lean_ctor_get(v_attr_3285_, 1);
lean_inc_ref(v_ext_3290_);
lean_dec_ref(v_attr_3285_);
v___x_3291_ = l_Lean_ParametricAttribute_setParamFromExt___redArg(v_ext_3290_, v_attr_3289_, v_env_3286_, v_decl_3287_, v_param_3288_);
return v___x_3291_;
}
}
LEAN_EXPORT lean_object* l_Lean_ParametricAttribute_setParam(lean_object* v_00_u03b1_3292_, lean_object* v_attr_3293_, lean_object* v_env_3294_, lean_object* v_decl_3295_, lean_object* v_param_3296_){
_start:
{
lean_object* v___x_3297_; 
v___x_3297_ = l_Lean_ParametricAttribute_setParam___redArg(v_attr_3293_, v_env_3294_, v_decl_3295_, v_param_3296_);
return v___x_3297_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(lean_object* v_x_3298_, lean_object* v___y_3299_){
_start:
{
lean_object* v___x_3301_; lean_object* v___x_3302_; 
v___x_3301_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___lam__0___closed__1));
v___x_3302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3302_, 0, v___x_3301_);
return v___x_3302_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0___boxed(lean_object* v_x_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_){
_start:
{
lean_object* v_res_3306_; 
v_res_3306_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__0(v_x_3303_, v___y_3304_);
lean_dec_ref(v___y_3304_);
lean_dec_ref(v_x_3303_);
return v_res_3306_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(lean_object* v_s_3307_, lean_object* v_x_3308_){
_start:
{
lean_inc(v_s_3307_);
return v_s_3307_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1___boxed(lean_object* v_s_3309_, lean_object* v_x_3310_){
_start:
{
lean_object* v_res_3311_; 
v_res_3311_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__1(v_s_3309_, v_x_3310_);
lean_dec_ref(v_x_3310_);
lean_dec(v_s_3309_);
return v_res_3311_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(lean_object* v_x_3312_, lean_object* v_x_3313_){
_start:
{
lean_object* v___x_3314_; 
v___x_3314_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__1));
return v___x_3314_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2___boxed(lean_object* v_x_3315_, lean_object* v_x_3316_){
_start:
{
lean_object* v_res_3317_; 
v_res_3317_ = l_Lean_instInhabitedEnumAttributes_default___redArg___lam__2(v_x_3315_, v_x_3316_);
lean_dec(v_x_3316_);
lean_dec_ref(v_x_3315_);
return v_res_3317_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3(void){
_start:
{
lean_object* v___f_3321_; lean_object* v___f_3322_; lean_object* v___f_3323_; lean_object* v___f_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; 
v___f_3321_ = ((lean_object*)(l_Lean_instInhabitedTagAttribute_default___closed__3));
v___f_3322_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__2));
v___f_3323_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__1));
v___f_3324_ = ((lean_object*)(l_Lean_instInhabitedEnumAttributes_default___redArg___closed__0));
v___x_3325_ = lean_box(0);
v___x_3326_ = lean_obj_once(&l_Lean_instInhabitedTagAttribute_default___closed__4, &l_Lean_instInhabitedTagAttribute_default___closed__4_once, _init_l_Lean_instInhabitedTagAttribute_default___closed__4);
v___x_3327_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3327_, 0, v___x_3326_);
lean_ctor_set(v___x_3327_, 1, v___x_3325_);
lean_ctor_set(v___x_3327_, 2, v___f_3324_);
lean_ctor_set(v___x_3327_, 3, v___f_3323_);
lean_ctor_set(v___x_3327_, 4, v___f_3322_);
lean_ctor_set(v___x_3327_, 5, v___f_3321_);
return v___x_3327_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; 
v___x_3328_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3, &l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3_once, _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__3);
v___x_3329_ = lean_box(0);
v___x_3330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3330_, 0, v___x_3329_);
lean_ctor_set(v___x_3330_, 1, v___x_3328_);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg(){
_start:
{
lean_object* v___x_3332_; 
v___x_3332_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4, &l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4_once, _init_l_Lean_instInhabitedEnumAttributes_default___redArg___closed__4);
return v___x_3332_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default___redArg___boxed(lean_object* v___dummy_3333_){
_start:
{
lean_object* v_res_3334_; 
v_res_3334_ = l_Lean_instInhabitedEnumAttributes_default___redArg();
return v_res_3334_;
}
}
static lean_object* _init_l_Lean_instInhabitedEnumAttributes_default___closed__0(void){
_start:
{
lean_object* v___x_3335_; 
v___x_3335_ = l_Lean_instInhabitedEnumAttributes_default___redArg();
return v___x_3335_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes_default(lean_object* v_00_u03b1_3336_){
_start:
{
lean_object* v___x_3337_; 
v___x_3337_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3337_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg(){
_start:
{
lean_object* v___x_3339_; 
v___x_3339_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3339_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes___redArg___boxed(lean_object* v___dummy_3340_){
_start:
{
lean_object* v_res_3341_; 
v_res_3341_ = l_Lean_instInhabitedEnumAttributes___redArg();
return v_res_3341_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedEnumAttributes(lean_object* v_a_3342_){
_start:
{
lean_object* v___x_3343_; 
v___x_3343_ = lean_obj_once(&l_Lean_instInhabitedEnumAttributes_default___closed__0, &l_Lean_instInhabitedEnumAttributes_default___closed__0_once, _init_l_Lean_instInhabitedEnumAttributes_default___closed__0);
return v___x_3343_;
}
}
static lean_object* _init_l_Lean_registerEnumAttributes___auto__1(void){
_start:
{
lean_object* v___x_3344_; 
v___x_3344_ = lean_obj_once(&l_Lean_AttributeImplCore_ref___autoParam___closed__28, &l_Lean_AttributeImplCore_ref___autoParam___closed__28_once, _init_l_Lean_AttributeImplCore_ref___autoParam___closed__28);
return v___x_3344_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0(lean_object* v_x_3345_){
_start:
{
lean_object* v___x_3346_; 
v___x_3346_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
return v___x_3346_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__0___boxed(lean_object* v_x_3347_){
_start:
{
lean_object* v_res_3348_; 
v_res_3348_ = l_Lean_registerEnumAttributes___redArg___lam__0(v_x_3347_);
lean_dec(v_x_3347_);
return v_res_3348_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(lean_object* v_newState_3349_, lean_object* v_x_3350_, lean_object* v_x_3351_){
_start:
{
if (lean_obj_tag(v_x_3351_) == 0)
{
return v_x_3350_;
}
else
{
lean_object* v_head_3352_; lean_object* v_tail_3353_; lean_object* v___x_3354_; 
v_head_3352_ = lean_ctor_get(v_x_3351_, 0);
lean_inc(v_head_3352_);
v_tail_3353_ = lean_ctor_get(v_x_3351_, 1);
lean_inc(v_tail_3353_);
lean_dec_ref_known(v_x_3351_, 2);
v___x_3354_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_newState_3349_, v_head_3352_);
if (lean_obj_tag(v___x_3354_) == 1)
{
lean_object* v_val_3355_; lean_object* v___x_3356_; 
v_val_3355_ = lean_ctor_get(v___x_3354_, 0);
lean_inc(v_val_3355_);
lean_dec_ref_known(v___x_3354_, 1);
v___x_3356_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_head_3352_, v_val_3355_, v_x_3350_);
v_x_3350_ = v___x_3356_;
v_x_3351_ = v_tail_3353_;
goto _start;
}
else
{
lean_dec(v___x_3354_);
lean_dec(v_head_3352_);
v_x_3351_ = v_tail_3353_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg___boxed(lean_object* v_newState_3359_, lean_object* v_x_3360_, lean_object* v_x_3361_){
_start:
{
lean_object* v_res_3362_; 
v_res_3362_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3359_, v_x_3360_, v_x_3361_);
lean_dec(v_newState_3359_);
return v_res_3362_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1(lean_object* v_x_3363_, lean_object* v_newState_3364_, lean_object* v_consts_3365_, lean_object* v_st_3366_){
_start:
{
lean_object* v___x_3367_; 
v___x_3367_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3364_, v_st_3366_, v_consts_3365_);
return v___x_3367_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__1___boxed(lean_object* v_x_3368_, lean_object* v_newState_3369_, lean_object* v_consts_3370_, lean_object* v_st_3371_){
_start:
{
lean_object* v_res_3372_; 
v_res_3372_ = l_Lean_registerEnumAttributes___redArg___lam__1(v_x_3368_, v_newState_3369_, v_consts_3370_, v_st_3371_);
lean_dec(v_newState_3369_);
lean_dec(v_x_3368_);
return v_res_3372_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2(lean_object* v_s_3382_){
_start:
{
lean_object* v___x_3383_; lean_object* v___y_3385_; 
v___x_3383_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___lam__2___closed__3));
if (lean_obj_tag(v_s_3382_) == 0)
{
lean_object* v_size_3389_; 
v_size_3389_ = lean_ctor_get(v_s_3382_, 0);
v___y_3385_ = v_size_3389_;
goto v___jp_3384_;
}
else
{
lean_object* v___x_3390_; 
v___x_3390_ = lean_unsigned_to_nat(0u);
v___y_3385_ = v___x_3390_;
goto v___jp_3384_;
}
v___jp_3384_:
{
lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; 
v___x_3386_ = l_Nat_reprFast(v___y_3385_);
v___x_3387_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3387_, 0, v___x_3386_);
v___x_3388_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3388_, 0, v___x_3383_);
lean_ctor_set(v___x_3388_, 1, v___x_3387_);
return v___x_3388_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__2___boxed(lean_object* v_s_3391_){
_start:
{
lean_object* v_res_3392_; 
v_res_3392_ = l_Lean_registerEnumAttributes___redArg___lam__2(v_s_3391_);
lean_dec(v_s_3391_);
return v_res_3392_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(lean_object* v_env_3393_, lean_object* v_as_3394_, size_t v_i_3395_, size_t v_stop_3396_, lean_object* v_b_3397_){
_start:
{
lean_object* v___y_3399_; uint8_t v___x_3403_; 
v___x_3403_ = lean_usize_dec_eq(v_i_3395_, v_stop_3396_);
if (v___x_3403_ == 0)
{
lean_object* v___x_3404_; lean_object* v_fst_3405_; uint8_t v___x_3406_; lean_object* v___x_3407_; uint8_t v___x_3408_; 
v___x_3404_ = lean_array_uget_borrowed(v_as_3394_, v_i_3395_);
v_fst_3405_ = lean_ctor_get(v___x_3404_, 0);
v___x_3406_ = 1;
lean_inc_ref(v_env_3393_);
v___x_3407_ = l_Lean_Environment_setExporting(v_env_3393_, v___x_3406_);
lean_inc(v_fst_3405_);
v___x_3408_ = l_Lean_Environment_contains(v___x_3407_, v_fst_3405_, v___x_3406_);
if (v___x_3408_ == 0)
{
v___y_3399_ = v_b_3397_;
goto v___jp_3398_;
}
else
{
lean_object* v___x_3409_; 
lean_inc(v___x_3404_);
v___x_3409_ = lean_array_push(v_b_3397_, v___x_3404_);
v___y_3399_ = v___x_3409_;
goto v___jp_3398_;
}
}
else
{
lean_dec_ref(v_env_3393_);
return v_b_3397_;
}
v___jp_3398_:
{
size_t v___x_3400_; size_t v___x_3401_; 
v___x_3400_ = ((size_t)1ULL);
v___x_3401_ = lean_usize_add(v_i_3395_, v___x_3400_);
v_i_3395_ = v___x_3401_;
v_b_3397_ = v___y_3399_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg___boxed(lean_object* v_env_3410_, lean_object* v_as_3411_, lean_object* v_i_3412_, lean_object* v_stop_3413_, lean_object* v_b_3414_){
_start:
{
size_t v_i_boxed_3415_; size_t v_stop_boxed_3416_; lean_object* v_res_3417_; 
v_i_boxed_3415_ = lean_unbox_usize(v_i_3412_);
lean_dec(v_i_3412_);
v_stop_boxed_3416_ = lean_unbox_usize(v_stop_3413_);
lean_dec(v_stop_3413_);
v_res_3417_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3410_, v_as_3411_, v_i_boxed_3415_, v_stop_boxed_3416_, v_b_3414_);
lean_dec_ref(v_as_3411_);
return v_res_3417_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3(lean_object* v_env_3418_, lean_object* v_m_3419_){
_start:
{
lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___y_3423_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___y_3434_; lean_object* v___y_3435_; uint8_t v___x_3437_; 
v___x_3420_ = lean_unsigned_to_nat(0u);
v___x_3421_ = ((lean_object*)(l_Lean_instInhabitedParametricAttribute_default___redArg___lam__2___closed__0));
v___x_3431_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_registerParametricAttributeExt_spec__1_spec__1___redArg(v___x_3421_, v_m_3419_);
v___x_3432_ = lean_array_get_size(v___x_3431_);
v___x_3437_ = lean_nat_dec_eq(v___x_3432_, v___x_3420_);
if (v___x_3437_ == 0)
{
lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___y_3441_; uint8_t v___x_3443_; 
v___x_3438_ = lean_unsigned_to_nat(1u);
v___x_3439_ = lean_nat_sub(v___x_3432_, v___x_3438_);
v___x_3443_ = lean_nat_dec_le(v___x_3420_, v___x_3439_);
if (v___x_3443_ == 0)
{
lean_inc(v___x_3439_);
v___y_3441_ = v___x_3439_;
goto v___jp_3440_;
}
else
{
v___y_3441_ = v___x_3420_;
goto v___jp_3440_;
}
v___jp_3440_:
{
uint8_t v___x_3442_; 
v___x_3442_ = lean_nat_dec_le(v___y_3441_, v___x_3439_);
if (v___x_3442_ == 0)
{
lean_dec(v___x_3439_);
lean_inc(v___y_3441_);
v___y_3434_ = v___y_3441_;
v___y_3435_ = v___y_3441_;
goto v___jp_3433_;
}
else
{
v___y_3434_ = v___y_3441_;
v___y_3435_ = v___x_3439_;
goto v___jp_3433_;
}
}
}
else
{
v___y_3423_ = v___x_3431_;
goto v___jp_3422_;
}
v___jp_3422_:
{
lean_object* v___x_3424_; uint8_t v___x_3425_; 
v___x_3424_ = lean_array_get_size(v___y_3423_);
v___x_3425_ = lean_nat_dec_lt(v___x_3420_, v___x_3424_);
if (v___x_3425_ == 0)
{
lean_object* v___x_3426_; 
lean_dec_ref(v_env_3418_);
v___x_3426_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3426_, 0, v___x_3421_);
lean_ctor_set(v___x_3426_, 1, v___x_3421_);
lean_ctor_set(v___x_3426_, 2, v___y_3423_);
return v___x_3426_;
}
else
{
size_t v___x_3427_; size_t v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; 
v___x_3427_ = ((size_t)0ULL);
v___x_3428_ = lean_usize_of_nat(v___x_3424_);
v___x_3429_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3418_, v___y_3423_, v___x_3427_, v___x_3428_, v___x_3421_);
lean_inc_ref(v___x_3429_);
v___x_3430_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3430_, 0, v___x_3429_);
lean_ctor_set(v___x_3430_, 1, v___x_3429_);
lean_ctor_set(v___x_3430_, 2, v___y_3423_);
return v___x_3430_;
}
}
v___jp_3433_:
{
lean_object* v___x_3436_; 
v___x_3436_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_registerParametricAttributeExt_spec__2___redArg(v___x_3432_, v___x_3431_, v___y_3434_, v___y_3435_);
lean_dec(v___y_3435_);
v___y_3423_ = v___x_3436_;
goto v___jp_3422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__3___boxed(lean_object* v_env_3444_, lean_object* v_m_3445_){
_start:
{
lean_object* v_res_3446_; 
v_res_3446_ = l_Lean_registerEnumAttributes___redArg___lam__3(v_env_3444_, v_m_3445_);
lean_dec(v_m_3445_);
return v_res_3446_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__4(lean_object* v_s_3447_, lean_object* v_p_3448_){
_start:
{
lean_object* v_fst_3449_; lean_object* v_snd_3450_; lean_object* v___x_3451_; 
v_fst_3449_ = lean_ctor_get(v_p_3448_, 0);
lean_inc(v_fst_3449_);
v_snd_3450_ = lean_ctor_get(v_p_3448_, 1);
lean_inc(v_snd_3450_);
lean_dec_ref(v_p_3448_);
v___x_3451_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_3449_, v_snd_3450_, v_s_3447_);
return v___x_3451_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6(lean_object* v___x_3452_, lean_object* v_x_3453_, lean_object* v_x_3454_){
_start:
{
lean_object* v___x_3456_; 
v___x_3456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3456_, 0, v___x_3452_);
return v___x_3456_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___lam__6___boxed(lean_object* v___x_3457_, lean_object* v_x_3458_, lean_object* v_x_3459_, lean_object* v___y_3460_){
_start:
{
lean_object* v_res_3461_; 
v_res_3461_ = l_Lean_registerEnumAttributes___redArg___lam__6(v___x_3457_, v_x_3458_, v_x_3459_);
lean_dec_ref(v_x_3459_);
lean_dec_ref(v_x_3458_);
return v_res_3461_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3(lean_object* v_as_3462_){
_start:
{
if (lean_obj_tag(v_as_3462_) == 0)
{
lean_object* v___x_3464_; lean_object* v___x_3465_; 
v___x_3464_ = lean_box(0);
v___x_3465_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3465_, 0, v___x_3464_);
return v___x_3465_;
}
else
{
lean_object* v_head_3466_; lean_object* v_tail_3467_; lean_object* v___x_3468_; 
v_head_3466_ = lean_ctor_get(v_as_3462_, 0);
lean_inc(v_head_3466_);
v_tail_3467_ = lean_ctor_get(v_as_3462_, 1);
lean_inc(v_tail_3467_);
lean_dec_ref_known(v_as_3462_, 2);
v___x_3468_ = l_Lean_registerBuiltinAttribute(v_head_3466_);
if (lean_obj_tag(v___x_3468_) == 0)
{
lean_dec_ref_known(v___x_3468_, 1);
v_as_3462_ = v_tail_3467_;
goto _start;
}
else
{
lean_dec(v_tail_3467_);
return v___x_3468_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_registerEnumAttributes_spec__3___boxed(lean_object* v_as_3470_, lean_object* v___y_3471_){
_start:
{
lean_object* v_res_3472_; 
v_res_3472_ = l_List_forM___at___00Lean_registerEnumAttributes_spec__3(v_as_3470_);
return v_res_3472_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0(lean_object* v_addEntryFn_3473_, lean_object* v___x_3474_, lean_object* v_s_3475_){
_start:
{
lean_object* v_importedEntries_3476_; lean_object* v_state_3477_; lean_object* v___x_3479_; uint8_t v_isShared_3480_; uint8_t v_isSharedCheck_3485_; 
v_importedEntries_3476_ = lean_ctor_get(v_s_3475_, 0);
v_state_3477_ = lean_ctor_get(v_s_3475_, 1);
v_isSharedCheck_3485_ = !lean_is_exclusive(v_s_3475_);
if (v_isSharedCheck_3485_ == 0)
{
v___x_3479_ = v_s_3475_;
v_isShared_3480_ = v_isSharedCheck_3485_;
goto v_resetjp_3478_;
}
else
{
lean_inc(v_state_3477_);
lean_inc(v_importedEntries_3476_);
lean_dec(v_s_3475_);
v___x_3479_ = lean_box(0);
v_isShared_3480_ = v_isSharedCheck_3485_;
goto v_resetjp_3478_;
}
v_resetjp_3478_:
{
lean_object* v_state_3481_; lean_object* v___x_3483_; 
v_state_3481_ = lean_apply_2(v_addEntryFn_3473_, v_state_3477_, v___x_3474_);
if (v_isShared_3480_ == 0)
{
lean_ctor_set(v___x_3479_, 1, v_state_3481_);
v___x_3483_ = v___x_3479_;
goto v_reusejp_3482_;
}
else
{
lean_object* v_reuseFailAlloc_3484_; 
v_reuseFailAlloc_3484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3484_, 0, v_importedEntries_3476_);
lean_ctor_set(v_reuseFailAlloc_3484_, 1, v_state_3481_);
v___x_3483_ = v_reuseFailAlloc_3484_;
goto v_reusejp_3482_;
}
v_reusejp_3482_:
{
return v___x_3483_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(lean_object* v_validate_3486_, lean_object* v_snd_3487_, lean_object* v_a_3488_, lean_object* v_fst_3489_, lean_object* v_decl_3490_, lean_object* v_stx_3491_, uint8_t v_kind_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_){
_start:
{
lean_object* v_nextMacroScope_3497_; lean_object* v_ngen_3498_; lean_object* v_auxDeclNGen_3499_; lean_object* v_traceState_3500_; lean_object* v_recordedDeps_3501_; lean_object* v_messages_3502_; lean_object* v_infoState_3503_; lean_object* v_snapshotTasks_3504_; lean_object* v___y_3505_; lean_object* v___y_3506_; lean_object* v___y_3507_; lean_object* v___y_3513_; lean_object* v___y_3514_; lean_object* v___x_3542_; 
v___x_3542_ = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_3491_, v___y_3493_, v___y_3494_);
if (lean_obj_tag(v___x_3542_) == 0)
{
uint8_t v___x_3543_; uint8_t v___x_3544_; 
lean_dec_ref_known(v___x_3542_, 1);
v___x_3543_ = 0;
v___x_3544_ = l_Lean_instBEqAttributeKind_beq(v_kind_3492_, v___x_3543_);
if (v___x_3544_ == 0)
{
lean_object* v___x_3545_; 
lean_dec(v_decl_3490_);
lean_dec_ref(v_a_3488_);
lean_dec(v_snd_3487_);
lean_dec_ref(v_validate_3486_);
v___x_3545_ = l_Lean_throwAttrMustBeGlobal___at___00Lean_registerTagAttribute_spec__6___redArg(v_fst_3489_, v_kind_3492_, v___y_3493_, v___y_3494_);
return v___x_3545_;
}
else
{
goto v___jp_3537_;
}
}
else
{
lean_dec(v_decl_3490_);
lean_dec(v_fst_3489_);
lean_dec_ref(v_a_3488_);
lean_dec(v_snd_3487_);
lean_dec_ref(v_validate_3486_);
return v___x_3542_;
}
v___jp_3496_:
{
lean_object* v___x_3508_; lean_object* v___x_3509_; lean_object* v___x_3510_; lean_object* v___x_3511_; 
v___x_3508_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_ensureAttrDeclIsPublic_spec__2___redArg___closed__1);
v___x_3509_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_3509_, 0, v___y_3507_);
lean_ctor_set(v___x_3509_, 1, v_nextMacroScope_3497_);
lean_ctor_set(v___x_3509_, 2, v_ngen_3498_);
lean_ctor_set(v___x_3509_, 3, v_auxDeclNGen_3499_);
lean_ctor_set(v___x_3509_, 4, v_traceState_3500_);
lean_ctor_set(v___x_3509_, 5, v___x_3508_);
lean_ctor_set(v___x_3509_, 6, v_recordedDeps_3501_);
lean_ctor_set(v___x_3509_, 7, v_messages_3502_);
lean_ctor_set(v___x_3509_, 8, v_infoState_3503_);
lean_ctor_set(v___x_3509_, 9, v_snapshotTasks_3504_);
v___x_3510_ = lean_st_ref_put(v___y_3506_, v___x_3509_);
v___x_3511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3511_, 0, v___y_3505_);
return v___x_3511_;
}
v___jp_3512_:
{
lean_object* v___x_3515_; 
lean_inc(v___y_3514_);
lean_inc_ref(v___y_3513_);
lean_inc(v_snd_3487_);
lean_inc(v_decl_3490_);
v___x_3515_ = lean_apply_5(v_validate_3486_, v_decl_3490_, v_snd_3487_, v___y_3513_, v___y_3514_, lean_box(0));
if (lean_obj_tag(v___x_3515_) == 0)
{
lean_object* v___x_3516_; lean_object* v_toEnvExtension_3517_; lean_object* v_env_3518_; lean_object* v_nextMacroScope_3519_; lean_object* v_ngen_3520_; lean_object* v_auxDeclNGen_3521_; lean_object* v_traceState_3522_; lean_object* v_recordedDeps_3523_; lean_object* v_messages_3524_; lean_object* v_infoState_3525_; lean_object* v_snapshotTasks_3526_; lean_object* v_addEntryFn_3527_; lean_object* v_asyncMode_3528_; uint8_t v_logWrites_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___f_3532_; uint8_t v___x_3533_; 
lean_dec_ref_known(v___x_3515_, 1);
v___x_3516_ = lean_st_ref_take(v___y_3514_);
v_toEnvExtension_3517_ = lean_ctor_get(v_a_3488_, 0);
lean_inc_ref(v_toEnvExtension_3517_);
v_env_3518_ = lean_ctor_get(v___x_3516_, 0);
lean_inc_ref(v_env_3518_);
v_nextMacroScope_3519_ = lean_ctor_get(v___x_3516_, 1);
lean_inc(v_nextMacroScope_3519_);
v_ngen_3520_ = lean_ctor_get(v___x_3516_, 2);
lean_inc_ref(v_ngen_3520_);
v_auxDeclNGen_3521_ = lean_ctor_get(v___x_3516_, 3);
lean_inc_ref(v_auxDeclNGen_3521_);
v_traceState_3522_ = lean_ctor_get(v___x_3516_, 4);
lean_inc_ref(v_traceState_3522_);
v_recordedDeps_3523_ = lean_ctor_get(v___x_3516_, 6);
lean_inc_ref(v_recordedDeps_3523_);
v_messages_3524_ = lean_ctor_get(v___x_3516_, 7);
lean_inc_ref(v_messages_3524_);
v_infoState_3525_ = lean_ctor_get(v___x_3516_, 8);
lean_inc_ref(v_infoState_3525_);
v_snapshotTasks_3526_ = lean_ctor_get(v___x_3516_, 9);
lean_inc_ref(v_snapshotTasks_3526_);
lean_dec(v___x_3516_);
v_addEntryFn_3527_ = lean_ctor_get(v_a_3488_, 3);
lean_inc(v_addEntryFn_3527_);
lean_dec_ref(v_a_3488_);
v_asyncMode_3528_ = lean_ctor_get(v_toEnvExtension_3517_, 2);
lean_inc(v_asyncMode_3528_);
v_logWrites_3529_ = lean_ctor_get_uint8(v_toEnvExtension_3517_, sizeof(void*)*6);
v___x_3530_ = lean_box(0);
lean_inc(v_decl_3490_);
v___x_3531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3531_, 0, v_decl_3490_);
lean_ctor_set(v___x_3531_, 1, v_snd_3487_);
v___f_3532_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3532_, 0, v_addEntryFn_3527_);
lean_closure_set(v___f_3532_, 1, v___x_3531_);
v___x_3533_ = 1;
if (v_logWrites_3529_ == 0)
{
lean_object* v___x_3534_; 
v___x_3534_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3517_, v_env_3518_, v___f_3532_, v_asyncMode_3528_, v_decl_3490_, v___x_3533_);
lean_dec(v_asyncMode_3528_);
v_nextMacroScope_3497_ = v_nextMacroScope_3519_;
v_ngen_3498_ = v_ngen_3520_;
v_auxDeclNGen_3499_ = v_auxDeclNGen_3521_;
v_traceState_3500_ = v_traceState_3522_;
v_recordedDeps_3501_ = v_recordedDeps_3523_;
v_messages_3502_ = v_messages_3524_;
v_infoState_3503_ = v_infoState_3525_;
v_snapshotTasks_3504_ = v_snapshotTasks_3526_;
v___y_3505_ = v___x_3530_;
v___y_3506_ = v___y_3514_;
v___y_3507_ = v___x_3534_;
goto v___jp_3496_;
}
else
{
lean_object* v___x_3535_; lean_object* v___x_3536_; 
lean_inc_ref(v_toEnvExtension_3517_);
v___x_3535_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3517_, v_env_3518_);
lean_dec_ref(v_env_3518_);
v___x_3536_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3517_, v___x_3535_, v___f_3532_, v_asyncMode_3528_, v_decl_3490_, v___x_3533_);
lean_dec(v_asyncMode_3528_);
v_nextMacroScope_3497_ = v_nextMacroScope_3519_;
v_ngen_3498_ = v_ngen_3520_;
v_auxDeclNGen_3499_ = v_auxDeclNGen_3521_;
v_traceState_3500_ = v_traceState_3522_;
v_recordedDeps_3501_ = v_recordedDeps_3523_;
v_messages_3502_ = v_messages_3524_;
v_infoState_3503_ = v_infoState_3525_;
v_snapshotTasks_3504_ = v_snapshotTasks_3526_;
v___y_3505_ = v___x_3530_;
v___y_3506_ = v___y_3514_;
v___y_3507_ = v___x_3536_;
goto v___jp_3496_;
}
}
else
{
lean_dec(v_decl_3490_);
lean_dec_ref(v_a_3488_);
lean_dec(v_snd_3487_);
return v___x_3515_;
}
}
v___jp_3537_:
{
lean_object* v___x_3538_; lean_object* v_env_3539_; lean_object* v___x_3540_; 
v___x_3538_ = lean_st_ref_get(v___y_3494_);
v_env_3539_ = lean_ctor_get(v___x_3538_, 0);
lean_inc_ref(v_env_3539_);
lean_dec(v___x_3538_);
v___x_3540_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3539_, v_decl_3490_);
lean_dec_ref(v_env_3539_);
if (lean_obj_tag(v___x_3540_) == 0)
{
lean_dec(v_fst_3489_);
v___y_3513_ = v___y_3493_;
v___y_3514_ = v___y_3494_;
goto v___jp_3512_;
}
else
{
lean_object* v___x_3541_; 
lean_dec_ref_known(v___x_3540_, 1);
lean_dec_ref(v_a_3488_);
lean_dec(v_snd_3487_);
lean_dec_ref(v_validate_3486_);
v___x_3541_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_registerTagAttribute_spec__5___redArg(v_fst_3489_, v_decl_3490_, v___y_3493_, v___y_3494_);
return v___x_3541_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed(lean_object* v_validate_3546_, lean_object* v_snd_3547_, lean_object* v_a_3548_, lean_object* v_fst_3549_, lean_object* v_decl_3550_, lean_object* v_stx_3551_, lean_object* v_kind_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_){
_start:
{
uint8_t v_kind_boxed_3556_; lean_object* v_res_3557_; 
v_kind_boxed_3556_ = lean_unbox(v_kind_3552_);
v_res_3557_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2(v_validate_3546_, v_snd_3547_, v_a_3548_, v_fst_3549_, v_decl_3550_, v_stx_3551_, v_kind_boxed_3556_, v___y_3553_, v___y_3554_);
lean_dec(v___y_3554_);
lean_dec_ref(v___y_3553_);
return v_res_3557_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(lean_object* v_fst_3558_, lean_object* v_decl_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_){
_start:
{
lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; 
v___x_3563_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__1);
v___x_3564_ = l_Lean_MessageData_ofName(v_fst_3558_);
v___x_3565_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3565_, 0, v___x_3563_);
lean_ctor_set(v___x_3565_, 1, v___x_3564_);
v___x_3566_ = lean_obj_once(&l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3, &l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3_once, _init_l_Lean_instInhabitedAttributeImpl_default___lam__2___closed__3);
v___x_3567_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3567_, 0, v___x_3565_);
lean_ctor_set(v___x_3567_, 1, v___x_3566_);
v___x_3568_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_3567_, v___y_3560_, v___y_3561_);
return v___x_3568_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1___boxed(lean_object* v_fst_3569_, lean_object* v_decl_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_){
_start:
{
lean_object* v_res_3574_; 
v_res_3574_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1(v_fst_3569_, v_decl_3570_, v___y_3571_, v___y_3572_);
lean_dec(v___y_3572_);
lean_dec_ref(v___y_3571_);
lean_dec(v_decl_3570_);
return v_res_3574_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(lean_object* v_validate_3575_, lean_object* v_a_3576_, lean_object* v_ref_3577_, uint8_t v_applicationTime_3578_, lean_object* v_a_3579_, lean_object* v_a_3580_){
_start:
{
if (lean_obj_tag(v_a_3579_) == 0)
{
lean_object* v___x_3581_; 
lean_dec(v_ref_3577_);
lean_dec_ref(v_a_3576_);
lean_dec_ref(v_validate_3575_);
v___x_3581_ = l_List_reverse___redArg(v_a_3580_);
return v___x_3581_;
}
else
{
lean_object* v_head_3582_; lean_object* v_snd_3583_; lean_object* v_tail_3584_; lean_object* v___x_3586_; uint8_t v_isShared_3587_; uint8_t v_isSharedCheck_3600_; 
v_head_3582_ = lean_ctor_get(v_a_3579_, 0);
lean_inc(v_head_3582_);
v_snd_3583_ = lean_ctor_get(v_head_3582_, 1);
lean_inc(v_snd_3583_);
v_tail_3584_ = lean_ctor_get(v_a_3579_, 1);
v_isSharedCheck_3600_ = !lean_is_exclusive(v_a_3579_);
if (v_isSharedCheck_3600_ == 0)
{
lean_object* v_unused_3601_; 
v_unused_3601_ = lean_ctor_get(v_a_3579_, 0);
lean_dec(v_unused_3601_);
v___x_3586_ = v_a_3579_;
v_isShared_3587_ = v_isSharedCheck_3600_;
goto v_resetjp_3585_;
}
else
{
lean_inc(v_tail_3584_);
lean_dec(v_a_3579_);
v___x_3586_ = lean_box(0);
v_isShared_3587_ = v_isSharedCheck_3600_;
goto v_resetjp_3585_;
}
v_resetjp_3585_:
{
lean_object* v_fst_3588_; lean_object* v_fst_3589_; lean_object* v_snd_3590_; lean_object* v___f_3591_; lean_object* v___f_3592_; lean_object* v___f_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3597_; 
v_fst_3588_ = lean_ctor_get(v_head_3582_, 0);
lean_inc_n(v_fst_3588_, 3);
lean_dec(v_head_3582_);
v_fst_3589_ = lean_ctor_get(v_snd_3583_, 0);
lean_inc(v_fst_3589_);
v_snd_3590_ = lean_ctor_get(v_snd_3583_, 1);
lean_inc(v_snd_3590_);
lean_dec(v_snd_3583_);
v___f_3591_ = ((lean_object*)(l_Lean_instInhabitedAttributeImpl_default___closed__1));
v___f_3592_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_3592_, 0, v_fst_3588_);
lean_inc_ref(v_a_3576_);
lean_inc_ref(v_validate_3575_);
v___f_3593_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__2___boxed), 10, 4);
lean_closure_set(v___f_3593_, 0, v_validate_3575_);
lean_closure_set(v___f_3593_, 1, v_snd_3590_);
lean_closure_set(v___f_3593_, 2, v_a_3576_);
lean_closure_set(v___f_3593_, 3, v_fst_3588_);
lean_inc(v_ref_3577_);
v___x_3594_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3594_, 0, v_ref_3577_);
lean_ctor_set(v___x_3594_, 1, v_fst_3588_);
lean_ctor_set(v___x_3594_, 2, v_fst_3589_);
lean_ctor_set_uint8(v___x_3594_, sizeof(void*)*3, v_applicationTime_3578_);
v___x_3595_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3595_, 0, v___x_3594_);
lean_ctor_set(v___x_3595_, 1, v___f_3593_);
lean_ctor_set(v___x_3595_, 2, v___f_3592_);
lean_ctor_set(v___x_3595_, 3, v___f_3591_);
if (v_isShared_3587_ == 0)
{
lean_ctor_set(v___x_3586_, 1, v_a_3580_);
lean_ctor_set(v___x_3586_, 0, v___x_3595_);
v___x_3597_ = v___x_3586_;
goto v_reusejp_3596_;
}
else
{
lean_object* v_reuseFailAlloc_3599_; 
v_reuseFailAlloc_3599_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3599_, 0, v___x_3595_);
lean_ctor_set(v_reuseFailAlloc_3599_, 1, v_a_3580_);
v___x_3597_ = v_reuseFailAlloc_3599_;
goto v_reusejp_3596_;
}
v_reusejp_3596_:
{
v_a_3579_ = v_tail_3584_;
v_a_3580_ = v___x_3597_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___boxed(lean_object* v_validate_3602_, lean_object* v_a_3603_, lean_object* v_ref_3604_, lean_object* v_applicationTime_3605_, lean_object* v_a_3606_, lean_object* v_a_3607_){
_start:
{
uint8_t v_applicationTime_boxed_3608_; lean_object* v_res_3609_; 
v_applicationTime_boxed_3608_ = lean_unbox(v_applicationTime_3605_);
v_res_3609_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3602_, v_a_3603_, v_ref_3604_, v_applicationTime_boxed_3608_, v_a_3606_, v_a_3607_);
return v_res_3609_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg(lean_object* v_attrDescrs_3623_, lean_object* v_validate_3624_, uint8_t v_applicationTime_3625_, lean_object* v_ref_3626_){
_start:
{
lean_object* v___f_3628_; lean_object* v___f_3629_; lean_object* v___f_3630_; lean_object* v___f_3631_; lean_object* v___f_3632_; lean_object* v___f_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; uint8_t v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; 
v___f_3628_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__0));
v___f_3629_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__2));
v___f_3630_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__3));
v___f_3631_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__4));
v___f_3632_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__5));
v___f_3633_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__6));
v___x_3634_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__7));
v___x_3635_ = ((lean_object*)(l_Lean_registerEnumAttributes___redArg___closed__8));
v___x_3636_ = 0;
lean_inc(v_ref_3626_);
v___x_3637_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_3637_, 0, v_ref_3626_);
lean_ctor_set(v___x_3637_, 1, v___f_3632_);
lean_ctor_set(v___x_3637_, 2, v___f_3633_);
lean_ctor_set(v___x_3637_, 3, v___f_3631_);
lean_ctor_set(v___x_3637_, 4, v___f_3630_);
lean_ctor_set(v___x_3637_, 5, v___f_3629_);
lean_ctor_set(v___x_3637_, 6, v___x_3634_);
lean_ctor_set(v___x_3637_, 7, v___x_3635_);
lean_ctor_set_uint8(v___x_3637_, sizeof(void*)*8, v___x_3636_);
lean_ctor_set_uint8(v___x_3637_, sizeof(void*)*8 + 1, v___x_3636_);
v___x_3638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3638_, 0, v___x_3637_);
lean_ctor_set(v___x_3638_, 1, v___f_3628_);
v___x_3639_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_3638_);
if (lean_obj_tag(v___x_3639_) == 0)
{
lean_object* v_a_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; 
v_a_3640_ = lean_ctor_get(v___x_3639_, 0);
lean_inc_n(v_a_3640_, 2);
lean_dec_ref_known(v___x_3639_, 1);
v___x_3641_ = lean_box(0);
v___x_3642_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3624_, v_a_3640_, v_ref_3626_, v_applicationTime_3625_, v_attrDescrs_3623_, v___x_3641_);
lean_inc(v___x_3642_);
v___x_3643_ = l_List_forM___at___00Lean_registerEnumAttributes_spec__3(v___x_3642_);
if (lean_obj_tag(v___x_3643_) == 0)
{
lean_object* v___x_3645_; uint8_t v_isShared_3646_; uint8_t v_isSharedCheck_3651_; 
v_isSharedCheck_3651_ = !lean_is_exclusive(v___x_3643_);
if (v_isSharedCheck_3651_ == 0)
{
lean_object* v_unused_3652_; 
v_unused_3652_ = lean_ctor_get(v___x_3643_, 0);
lean_dec(v_unused_3652_);
v___x_3645_ = v___x_3643_;
v_isShared_3646_ = v_isSharedCheck_3651_;
goto v_resetjp_3644_;
}
else
{
lean_dec(v___x_3643_);
v___x_3645_ = lean_box(0);
v_isShared_3646_ = v_isSharedCheck_3651_;
goto v_resetjp_3644_;
}
v_resetjp_3644_:
{
lean_object* v___x_3647_; lean_object* v___x_3649_; 
v___x_3647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3647_, 0, v___x_3642_);
lean_ctor_set(v___x_3647_, 1, v_a_3640_);
if (v_isShared_3646_ == 0)
{
lean_ctor_set(v___x_3645_, 0, v___x_3647_);
v___x_3649_ = v___x_3645_;
goto v_reusejp_3648_;
}
else
{
lean_object* v_reuseFailAlloc_3650_; 
v_reuseFailAlloc_3650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3650_, 0, v___x_3647_);
v___x_3649_ = v_reuseFailAlloc_3650_;
goto v_reusejp_3648_;
}
v_reusejp_3648_:
{
return v___x_3649_;
}
}
}
else
{
lean_object* v_a_3653_; lean_object* v___x_3655_; uint8_t v_isShared_3656_; uint8_t v_isSharedCheck_3660_; 
lean_dec(v___x_3642_);
lean_dec(v_a_3640_);
v_a_3653_ = lean_ctor_get(v___x_3643_, 0);
v_isSharedCheck_3660_ = !lean_is_exclusive(v___x_3643_);
if (v_isSharedCheck_3660_ == 0)
{
v___x_3655_ = v___x_3643_;
v_isShared_3656_ = v_isSharedCheck_3660_;
goto v_resetjp_3654_;
}
else
{
lean_inc(v_a_3653_);
lean_dec(v___x_3643_);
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
else
{
lean_object* v_a_3661_; lean_object* v___x_3663_; uint8_t v_isShared_3664_; uint8_t v_isSharedCheck_3668_; 
lean_dec(v_ref_3626_);
lean_dec_ref(v_validate_3624_);
lean_dec(v_attrDescrs_3623_);
v_a_3661_ = lean_ctor_get(v___x_3639_, 0);
v_isSharedCheck_3668_ = !lean_is_exclusive(v___x_3639_);
if (v_isSharedCheck_3668_ == 0)
{
v___x_3663_ = v___x_3639_;
v_isShared_3664_ = v_isSharedCheck_3668_;
goto v_resetjp_3662_;
}
else
{
lean_inc(v_a_3661_);
lean_dec(v___x_3639_);
v___x_3663_ = lean_box(0);
v_isShared_3664_ = v_isSharedCheck_3668_;
goto v_resetjp_3662_;
}
v_resetjp_3662_:
{
lean_object* v___x_3666_; 
if (v_isShared_3664_ == 0)
{
v___x_3666_ = v___x_3663_;
goto v_reusejp_3665_;
}
else
{
lean_object* v_reuseFailAlloc_3667_; 
v_reuseFailAlloc_3667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3667_, 0, v_a_3661_);
v___x_3666_ = v_reuseFailAlloc_3667_;
goto v_reusejp_3665_;
}
v_reusejp_3665_:
{
return v___x_3666_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___redArg___boxed(lean_object* v_attrDescrs_3669_, lean_object* v_validate_3670_, lean_object* v_applicationTime_3671_, lean_object* v_ref_3672_, lean_object* v_a_3673_){
_start:
{
uint8_t v_applicationTime_boxed_3674_; lean_object* v_res_3675_; 
v_applicationTime_boxed_3674_ = lean_unbox(v_applicationTime_3671_);
v_res_3675_ = l_Lean_registerEnumAttributes___redArg(v_attrDescrs_3669_, v_validate_3670_, v_applicationTime_boxed_3674_, v_ref_3672_);
return v_res_3675_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes(lean_object* v_00_u03b1_3676_, lean_object* v_attrDescrs_3677_, lean_object* v_validate_3678_, uint8_t v_applicationTime_3679_, lean_object* v_ref_3680_){
_start:
{
lean_object* v___x_3682_; 
v___x_3682_ = l_Lean_registerEnumAttributes___redArg(v_attrDescrs_3677_, v_validate_3678_, v_applicationTime_3679_, v_ref_3680_);
return v___x_3682_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerEnumAttributes___boxed(lean_object* v_00_u03b1_3683_, lean_object* v_attrDescrs_3684_, lean_object* v_validate_3685_, lean_object* v_applicationTime_3686_, lean_object* v_ref_3687_, lean_object* v_a_3688_){
_start:
{
uint8_t v_applicationTime_boxed_3689_; lean_object* v_res_3690_; 
v_applicationTime_boxed_3689_ = lean_unbox(v_applicationTime_3686_);
v_res_3690_ = l_Lean_registerEnumAttributes(v_00_u03b1_3683_, v_attrDescrs_3684_, v_validate_3685_, v_applicationTime_boxed_3689_, v_ref_3687_);
return v_res_3690_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(lean_object* v_00_u03b1_3691_, lean_object* v_env_3692_, lean_object* v_as_3693_, size_t v_i_3694_, size_t v_stop_3695_, lean_object* v_b_3696_){
_start:
{
lean_object* v___x_3697_; 
v___x_3697_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___redArg(v_env_3692_, v_as_3693_, v_i_3694_, v_stop_3695_, v_b_3696_);
return v___x_3697_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0___boxed(lean_object* v_00_u03b1_3698_, lean_object* v_env_3699_, lean_object* v_as_3700_, lean_object* v_i_3701_, lean_object* v_stop_3702_, lean_object* v_b_3703_){
_start:
{
size_t v_i_boxed_3704_; size_t v_stop_boxed_3705_; lean_object* v_res_3706_; 
v_i_boxed_3704_ = lean_unbox_usize(v_i_3701_);
lean_dec(v_i_3701_);
v_stop_boxed_3705_ = lean_unbox_usize(v_stop_3702_);
lean_dec(v_stop_3702_);
v_res_3706_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_registerEnumAttributes_spec__0(v_00_u03b1_3698_, v_env_3699_, v_as_3700_, v_i_boxed_3704_, v_stop_boxed_3705_, v_b_3703_);
lean_dec_ref(v_as_3700_);
return v_res_3706_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(lean_object* v_00_u03b1_3707_, lean_object* v_newState_3708_, lean_object* v_x_3709_, lean_object* v_x_3710_){
_start:
{
lean_object* v___x_3711_; 
v___x_3711_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___redArg(v_newState_3708_, v_x_3709_, v_x_3710_);
return v___x_3711_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_registerEnumAttributes_spec__1___boxed(lean_object* v_00_u03b1_3712_, lean_object* v_newState_3713_, lean_object* v_x_3714_, lean_object* v_x_3715_){
_start:
{
lean_object* v_res_3716_; 
v_res_3716_ = l_List_foldl___at___00Lean_registerEnumAttributes_spec__1(v_00_u03b1_3712_, v_newState_3713_, v_x_3714_, v_x_3715_);
lean_dec(v_newState_3713_);
return v_res_3716_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(lean_object* v_00_u03b1_3717_, lean_object* v_validate_3718_, lean_object* v_a_3719_, lean_object* v_ref_3720_, uint8_t v_applicationTime_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_){
_start:
{
lean_object* v___x_3724_; 
v___x_3724_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg(v_validate_3718_, v_a_3719_, v_ref_3720_, v_applicationTime_3721_, v_a_3722_, v_a_3723_);
return v___x_3724_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___boxed(lean_object* v_00_u03b1_3725_, lean_object* v_validate_3726_, lean_object* v_a_3727_, lean_object* v_ref_3728_, lean_object* v_applicationTime_3729_, lean_object* v_a_3730_, lean_object* v_a_3731_){
_start:
{
uint8_t v_applicationTime_boxed_3732_; lean_object* v_res_3733_; 
v_applicationTime_boxed_3732_ = lean_unbox(v_applicationTime_3729_);
v_res_3733_ = l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2(v_00_u03b1_3725_, v_validate_3726_, v_a_3727_, v_ref_3728_, v_applicationTime_boxed_3732_, v_a_3730_, v_a_3731_);
return v_res_3733_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue___redArg(lean_object* v_inst_3734_, lean_object* v_attr_3735_, lean_object* v_env_3736_, lean_object* v_decl_3737_){
_start:
{
lean_object* v___x_3738_; lean_object* v___x_3739_; 
v___x_3738_ = lean_box(1);
v___x_3739_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3736_, v_decl_3737_);
if (lean_obj_tag(v___x_3739_) == 0)
{
lean_object* v_ext_3740_; lean_object* v_toEnvExtension_3741_; lean_object* v_asyncMode_3742_; uint8_t v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; 
lean_dec(v_inst_3734_);
v_ext_3740_ = lean_ctor_get(v_attr_3735_, 1);
lean_inc_ref(v_ext_3740_);
lean_dec_ref(v_attr_3735_);
v_toEnvExtension_3741_ = lean_ctor_get(v_ext_3740_, 0);
v_asyncMode_3742_ = lean_ctor_get(v_toEnvExtension_3741_, 2);
lean_inc(v_asyncMode_3742_);
v___x_3743_ = 0;
lean_inc(v_decl_3737_);
v___x_3744_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_3738_, v_ext_3740_, v_env_3736_, v_asyncMode_3742_, v_decl_3737_, v___x_3743_);
lean_dec(v_asyncMode_3742_);
lean_dec_ref(v_ext_3740_);
v___x_3745_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_3744_, v_decl_3737_);
lean_dec(v_decl_3737_);
lean_dec(v___x_3744_);
return v___x_3745_;
}
else
{
lean_object* v_val_3746_; lean_object* v_ext_3747_; lean_object* v___x_3749_; uint8_t v_isShared_3750_; uint8_t v_isSharedCheck_3777_; 
v_val_3746_ = lean_ctor_get(v___x_3739_, 0);
lean_inc(v_val_3746_);
lean_dec_ref_known(v___x_3739_, 1);
v_ext_3747_ = lean_ctor_get(v_attr_3735_, 1);
v_isSharedCheck_3777_ = !lean_is_exclusive(v_attr_3735_);
if (v_isSharedCheck_3777_ == 0)
{
lean_object* v_unused_3778_; 
v_unused_3778_ = lean_ctor_get(v_attr_3735_, 0);
lean_dec(v_unused_3778_);
v___x_3749_ = v_attr_3735_;
v_isShared_3750_ = v_isSharedCheck_3777_;
goto v_resetjp_3748_;
}
else
{
lean_inc(v_ext_3747_);
lean_dec(v_attr_3735_);
v___x_3749_ = lean_box(0);
v_isShared_3750_ = v_isSharedCheck_3777_;
goto v_resetjp_3748_;
}
v_resetjp_3748_:
{
uint8_t v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; uint8_t v___x_3755_; 
v___x_3751_ = 0;
v___x_3752_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_3738_, v_ext_3747_, v_env_3736_, v_val_3746_, v___x_3751_);
lean_dec(v_val_3746_);
lean_dec_ref(v_env_3736_);
lean_dec_ref(v_ext_3747_);
v___x_3753_ = lean_unsigned_to_nat(0u);
v___x_3754_ = lean_array_get_size(v___x_3752_);
v___x_3755_ = lean_nat_dec_lt(v___x_3753_, v___x_3754_);
if (v___x_3755_ == 0)
{
lean_object* v___x_3756_; 
lean_dec_ref(v___x_3752_);
lean_del_object(v___x_3749_);
lean_dec(v_decl_3737_);
lean_dec(v_inst_3734_);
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
lean_dec(v_decl_3737_);
lean_dec(v_inst_3734_);
v___x_3760_ = lean_box(0);
return v___x_3760_;
}
else
{
lean_object* v___f_3761_; lean_object* v___x_3763_; 
v___f_3761_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__1));
if (v_isShared_3750_ == 0)
{
lean_ctor_set(v___x_3749_, 1, v_inst_3734_);
lean_ctor_set(v___x_3749_, 0, v_decl_3737_);
v___x_3763_ = v___x_3749_;
goto v_reusejp_3762_;
}
else
{
lean_object* v_reuseFailAlloc_3776_; 
v_reuseFailAlloc_3776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3776_, 0, v_decl_3737_);
lean_ctor_set(v_reuseFailAlloc_3776_, 1, v_inst_3734_);
v___x_3763_ = v_reuseFailAlloc_3776_;
goto v_reusejp_3762_;
}
v_reusejp_3762_:
{
lean_object* v___x_3764_; lean_object* v___x_3765_; 
v___x_3764_ = ((lean_object*)(l_Lean_ParametricAttribute_getParamFromExt_x3f___redArg___closed__2));
v___x_3765_ = l_Array_binSearchAux___redArg(v___f_3761_, v___x_3764_, v___x_3752_, v___x_3763_, v___x_3753_, v___x_3758_);
lean_dec_ref(v___x_3752_);
if (lean_obj_tag(v___x_3765_) == 0)
{
lean_object* v___x_3766_; 
v___x_3766_ = lean_box(0);
return v___x_3766_;
}
else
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
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_getValue(lean_object* v_00_u03b1_3779_, lean_object* v_inst_3780_, lean_object* v_attr_3781_, lean_object* v_env_3782_, lean_object* v_decl_3783_){
_start:
{
lean_object* v___x_3784_; 
v___x_3784_ = l_Lean_EnumAttributes_getValue___redArg(v_inst_3780_, v_attr_3781_, v_env_3782_, v_decl_3783_);
return v___x_3784_;
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue___redArg(lean_object* v_attrs_3793_, lean_object* v_env_3794_, lean_object* v_decl_3795_, lean_object* v_val_3796_){
_start:
{
lean_object* v_ext_3797_; lean_object* v___x_3799_; uint8_t v_isShared_3800_; uint8_t v_isSharedCheck_3867_; 
v_ext_3797_ = lean_ctor_get(v_attrs_3793_, 1);
v_isSharedCheck_3867_ = !lean_is_exclusive(v_attrs_3793_);
if (v_isSharedCheck_3867_ == 0)
{
lean_object* v_unused_3868_; 
v_unused_3868_ = lean_ctor_get(v_attrs_3793_, 0);
lean_dec(v_unused_3868_);
v___x_3799_ = v_attrs_3793_;
v_isShared_3800_ = v_isSharedCheck_3867_;
goto v_resetjp_3798_;
}
else
{
lean_inc(v_ext_3797_);
lean_dec(v_attrs_3793_);
v___x_3799_ = lean_box(0);
v_isShared_3800_ = v_isSharedCheck_3867_;
goto v_resetjp_3798_;
}
v_resetjp_3798_:
{
lean_object* v_toEnvExtension_3801_; lean_object* v_name_3802_; lean_object* v_addEntryFn_3803_; lean_object* v___x_3804_; uint8_t v___x_3805_; lean_object* v___x_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; lean_object* v___x_3809_; lean_object* v___x_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v_pfx_3813_; lean_object* v___x_3814_; 
v_toEnvExtension_3801_ = lean_ctor_get(v_ext_3797_, 0);
lean_inc_ref(v_toEnvExtension_3801_);
v_name_3802_ = lean_ctor_get(v_ext_3797_, 1);
v_addEntryFn_3803_ = lean_ctor_get(v_ext_3797_, 3);
lean_inc(v_addEntryFn_3803_);
v___x_3804_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__0));
v___x_3805_ = 1;
lean_inc(v_name_3802_);
v___x_3806_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3802_, v___x_3805_);
v___x_3807_ = lean_string_append(v___x_3804_, v___x_3806_);
lean_dec_ref(v___x_3806_);
v___x_3808_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__1));
v___x_3809_ = lean_string_append(v___x_3807_, v___x_3808_);
lean_inc(v_decl_3795_);
v___x_3810_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_decl_3795_, v___x_3805_);
v___x_3811_ = lean_string_append(v___x_3809_, v___x_3810_);
lean_dec_ref(v___x_3810_);
v___x_3812_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v_pfx_3813_ = lean_string_append(v___x_3811_, v___x_3812_);
v___x_3814_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_3794_, v_decl_3795_);
if (lean_obj_tag(v___x_3814_) == 0)
{
lean_object* v_asyncMode_3815_; uint8_t v_logWrites_3816_; uint8_t v___x_3817_; 
v_asyncMode_3815_ = lean_ctor_get(v_toEnvExtension_3801_, 2);
lean_inc(v_asyncMode_3815_);
v_logWrites_3816_ = lean_ctor_get_uint8(v_toEnvExtension_3801_, sizeof(void*)*6);
lean_inc(v_decl_3795_);
lean_inc_ref(v_env_3794_);
v___x_3817_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_3794_, v_decl_3795_, v_asyncMode_3815_);
if (v___x_3817_ == 0)
{
lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___y_3821_; lean_object* v___x_3825_; 
lean_dec(v_asyncMode_3815_);
lean_dec(v_addEntryFn_3803_);
lean_dec_ref(v_toEnvExtension_3801_);
lean_del_object(v___x_3799_);
lean_dec_ref(v_ext_3797_);
lean_dec(v_val_3796_);
lean_dec(v_decl_3795_);
v___x_3818_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__2));
v___x_3819_ = lean_string_append(v_pfx_3813_, v___x_3818_);
v___x_3825_ = l_Lean_Environment_asyncPrefix_x3f(v_env_3794_);
if (lean_obj_tag(v___x_3825_) == 0)
{
lean_object* v___x_3826_; 
v___x_3826_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__3));
v___y_3821_ = v___x_3826_;
goto v___jp_3820_;
}
else
{
lean_object* v_val_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; lean_object* v___x_3833_; 
v_val_3827_ = lean_ctor_get(v___x_3825_, 0);
lean_inc(v_val_3827_);
lean_dec_ref_known(v___x_3825_, 1);
v___x_3828_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__4));
v___x_3829_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_val_3827_, v___x_3805_);
v___x_3830_ = l_addParenHeuristic(v___x_3829_);
v___x_3831_ = lean_string_append(v___x_3828_, v___x_3830_);
lean_dec_ref(v___x_3830_);
v___x_3832_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__5));
v___x_3833_ = lean_string_append(v___x_3831_, v___x_3832_);
v___y_3821_ = v___x_3833_;
goto v___jp_3820_;
}
v___jp_3820_:
{
lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; 
v___x_3822_ = lean_string_append(v___x_3819_, v___y_3821_);
lean_dec_ref(v___y_3821_);
v___x_3823_ = lean_string_append(v___x_3822_, v___x_3812_);
v___x_3824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3824_, 0, v___x_3823_);
return v___x_3824_;
}
}
else
{
lean_object* v___x_3834_; uint8_t v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; 
v___x_3834_ = lean_box(1);
v___x_3835_ = 0;
lean_inc(v_decl_3795_);
lean_inc_ref(v_env_3794_);
v___x_3836_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_3834_, v_ext_3797_, v_env_3794_, v_asyncMode_3815_, v_decl_3795_, v___x_3835_);
lean_dec_ref(v_ext_3797_);
v___x_3837_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_3836_, v_decl_3795_);
lean_dec(v___x_3836_);
if (lean_obj_tag(v___x_3837_) == 0)
{
lean_object* v___x_3839_; 
lean_dec_ref(v_pfx_3813_);
lean_inc(v_decl_3795_);
if (v_isShared_3800_ == 0)
{
lean_ctor_set(v___x_3799_, 1, v_val_3796_);
lean_ctor_set(v___x_3799_, 0, v_decl_3795_);
v___x_3839_ = v___x_3799_;
goto v_reusejp_3838_;
}
else
{
lean_object* v_reuseFailAlloc_3846_; 
v_reuseFailAlloc_3846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3846_, 0, v_decl_3795_);
lean_ctor_set(v_reuseFailAlloc_3846_, 1, v_val_3796_);
v___x_3839_ = v_reuseFailAlloc_3846_;
goto v_reusejp_3838_;
}
v_reusejp_3838_:
{
lean_object* v___f_3840_; 
v___f_3840_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_registerEnumAttributes_spec__2___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3840_, 0, v_addEntryFn_3803_);
lean_closure_set(v___f_3840_, 1, v___x_3839_);
if (v_logWrites_3816_ == 0)
{
lean_object* v___x_3841_; lean_object* v___x_3842_; 
v___x_3841_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3801_, v_env_3794_, v___f_3840_, v_asyncMode_3815_, v_decl_3795_, v___x_3817_);
lean_dec(v_asyncMode_3815_);
v___x_3842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3842_, 0, v___x_3841_);
return v___x_3842_;
}
else
{
lean_object* v___x_3843_; lean_object* v___x_3844_; lean_object* v___x_3845_; 
lean_inc_ref(v_toEnvExtension_3801_);
v___x_3843_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_3801_, v_env_3794_);
lean_dec_ref(v_env_3794_);
v___x_3844_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_3801_, v___x_3843_, v___f_3840_, v_asyncMode_3815_, v_decl_3795_, v___x_3817_);
lean_dec(v_asyncMode_3815_);
v___x_3845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3845_, 0, v___x_3844_);
return v___x_3845_;
}
}
}
else
{
lean_object* v___x_3848_; uint8_t v_isShared_3849_; uint8_t v_isSharedCheck_3855_; 
lean_dec(v_asyncMode_3815_);
lean_dec(v_addEntryFn_3803_);
lean_dec_ref(v_toEnvExtension_3801_);
lean_del_object(v___x_3799_);
lean_dec(v_val_3796_);
lean_dec(v_decl_3795_);
lean_dec_ref(v_env_3794_);
v_isSharedCheck_3855_ = !lean_is_exclusive(v___x_3837_);
if (v_isSharedCheck_3855_ == 0)
{
lean_object* v_unused_3856_; 
v_unused_3856_ = lean_ctor_get(v___x_3837_, 0);
lean_dec(v_unused_3856_);
v___x_3848_ = v___x_3837_;
v_isShared_3849_ = v_isSharedCheck_3855_;
goto v_resetjp_3847_;
}
else
{
lean_dec(v___x_3837_);
v___x_3848_ = lean_box(0);
v_isShared_3849_ = v_isSharedCheck_3855_;
goto v_resetjp_3847_;
}
v_resetjp_3847_:
{
lean_object* v___x_3850_; lean_object* v___x_3851_; lean_object* v___x_3853_; 
v___x_3850_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__6));
v___x_3851_ = lean_string_append(v_pfx_3813_, v___x_3850_);
if (v_isShared_3849_ == 0)
{
lean_ctor_set_tag(v___x_3848_, 0);
lean_ctor_set(v___x_3848_, 0, v___x_3851_);
v___x_3853_ = v___x_3848_;
goto v_reusejp_3852_;
}
else
{
lean_object* v_reuseFailAlloc_3854_; 
v_reuseFailAlloc_3854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3854_, 0, v___x_3851_);
v___x_3853_ = v_reuseFailAlloc_3854_;
goto v_reusejp_3852_;
}
v_reusejp_3852_:
{
return v___x_3853_;
}
}
}
}
}
else
{
lean_object* v___x_3858_; uint8_t v_isShared_3859_; uint8_t v_isSharedCheck_3865_; 
lean_dec(v_addEntryFn_3803_);
lean_dec_ref(v_toEnvExtension_3801_);
lean_del_object(v___x_3799_);
lean_dec_ref(v_ext_3797_);
lean_dec(v_val_3796_);
lean_dec(v_decl_3795_);
lean_dec_ref(v_env_3794_);
v_isSharedCheck_3865_ = !lean_is_exclusive(v___x_3814_);
if (v_isSharedCheck_3865_ == 0)
{
lean_object* v_unused_3866_; 
v_unused_3866_ = lean_ctor_get(v___x_3814_, 0);
lean_dec(v_unused_3866_);
v___x_3858_ = v___x_3814_;
v_isShared_3859_ = v_isSharedCheck_3865_;
goto v_resetjp_3857_;
}
else
{
lean_dec(v___x_3814_);
v___x_3858_ = lean_box(0);
v_isShared_3859_ = v_isSharedCheck_3865_;
goto v_resetjp_3857_;
}
v_resetjp_3857_:
{
lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3863_; 
v___x_3860_ = ((lean_object*)(l_Lean_EnumAttributes_setValue___redArg___closed__7));
v___x_3861_ = lean_string_append(v_pfx_3813_, v___x_3860_);
if (v_isShared_3859_ == 0)
{
lean_ctor_set_tag(v___x_3858_, 0);
lean_ctor_set(v___x_3858_, 0, v___x_3861_);
v___x_3863_ = v___x_3858_;
goto v_reusejp_3862_;
}
else
{
lean_object* v_reuseFailAlloc_3864_; 
v_reuseFailAlloc_3864_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3864_, 0, v___x_3861_);
v___x_3863_ = v_reuseFailAlloc_3864_;
goto v_reusejp_3862_;
}
v_reusejp_3862_:
{
return v___x_3863_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_EnumAttributes_setValue(lean_object* v_00_u03b1_3869_, lean_object* v_attrs_3870_, lean_object* v_env_3871_, lean_object* v_decl_3872_, lean_object* v_val_3873_){
_start:
{
lean_object* v___x_3874_; 
v___x_3874_ = l_Lean_EnumAttributes_setValue___redArg(v_attrs_3870_, v_env_3871_, v_decl_3872_, v_val_3873_);
return v___x_3874_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; 
v___x_3876_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_3877_ = lean_st_mk_ref(v___x_3876_);
v___x_3878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3878_, 0, v___x_3877_);
return v___x_3878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2____boxed(lean_object* v_a_3879_){
_start:
{
lean_object* v_res_3880_; 
v_res_3880_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_2990505691____hygCtx___hyg_2_();
return v_res_3880_;
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder(lean_object* v_builderId_3883_, lean_object* v_builder_3884_){
_start:
{
lean_object* v___x_3886_; lean_object* v___x_3887_; uint8_t v___x_3888_; 
v___x_3886_ = l_Lean_attributeImplBuilderTableRef;
v___x_3887_ = lean_st_ref_get(v___x_3886_);
v___x_3888_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_3887_, v_builderId_3883_);
lean_dec(v___x_3887_);
if (v___x_3888_ == 0)
{
lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; 
v___x_3889_ = lean_st_ref_take(v___x_3886_);
v___x_3890_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v___x_3889_, v_builderId_3883_, v_builder_3884_);
v___x_3891_ = lean_st_ref_put(v___x_3886_, v___x_3890_);
v___x_3892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3892_, 0, v___x_3891_);
return v___x_3892_;
}
else
{
lean_object* v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; lean_object* v___x_3899_; 
lean_dec_ref(v_builder_3884_);
v___x_3893_ = ((lean_object*)(l_Lean_registerAttributeImplBuilder___closed__0));
v___x_3894_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_builderId_3883_, v___x_3888_);
v___x_3895_ = lean_string_append(v___x_3893_, v___x_3894_);
lean_dec_ref(v___x_3894_);
v___x_3896_ = ((lean_object*)(l_Lean_registerAttributeImplBuilder___closed__1));
v___x_3897_ = lean_string_append(v___x_3895_, v___x_3896_);
v___x_3898_ = lean_mk_io_user_error(v___x_3897_);
v___x_3899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3899_, 0, v___x_3898_);
return v___x_3899_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeImplBuilder___boxed(lean_object* v_builderId_3900_, lean_object* v_builder_3901_, lean_object* v_a_3902_){
_start:
{
lean_object* v_res_3903_; 
v_res_3903_ = l_Lean_registerAttributeImplBuilder(v_builderId_3900_, v_builder_3901_);
return v_res_3903_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(lean_object* v_e_3904_){
_start:
{
if (lean_obj_tag(v_e_3904_) == 0)
{
lean_object* v_a_3906_; lean_object* v___x_3908_; uint8_t v_isShared_3909_; uint8_t v_isSharedCheck_3914_; 
v_a_3906_ = lean_ctor_get(v_e_3904_, 0);
v_isSharedCheck_3914_ = !lean_is_exclusive(v_e_3904_);
if (v_isSharedCheck_3914_ == 0)
{
v___x_3908_ = v_e_3904_;
v_isShared_3909_ = v_isSharedCheck_3914_;
goto v_resetjp_3907_;
}
else
{
lean_inc(v_a_3906_);
lean_dec(v_e_3904_);
v___x_3908_ = lean_box(0);
v_isShared_3909_ = v_isSharedCheck_3914_;
goto v_resetjp_3907_;
}
v_resetjp_3907_:
{
lean_object* v___x_3910_; lean_object* v___x_3912_; 
v___x_3910_ = lean_mk_io_user_error(v_a_3906_);
if (v_isShared_3909_ == 0)
{
lean_ctor_set_tag(v___x_3908_, 1);
lean_ctor_set(v___x_3908_, 0, v___x_3910_);
v___x_3912_ = v___x_3908_;
goto v_reusejp_3911_;
}
else
{
lean_object* v_reuseFailAlloc_3913_; 
v_reuseFailAlloc_3913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3913_, 0, v___x_3910_);
v___x_3912_ = v_reuseFailAlloc_3913_;
goto v_reusejp_3911_;
}
v_reusejp_3911_:
{
return v___x_3912_;
}
}
}
else
{
lean_object* v_a_3915_; lean_object* v___x_3917_; uint8_t v_isShared_3918_; uint8_t v_isSharedCheck_3922_; 
v_a_3915_ = lean_ctor_get(v_e_3904_, 0);
v_isSharedCheck_3922_ = !lean_is_exclusive(v_e_3904_);
if (v_isSharedCheck_3922_ == 0)
{
v___x_3917_ = v_e_3904_;
v_isShared_3918_ = v_isSharedCheck_3922_;
goto v_resetjp_3916_;
}
else
{
lean_inc(v_a_3915_);
lean_dec(v_e_3904_);
v___x_3917_ = lean_box(0);
v_isShared_3918_ = v_isSharedCheck_3922_;
goto v_resetjp_3916_;
}
v_resetjp_3916_:
{
lean_object* v___x_3920_; 
if (v_isShared_3918_ == 0)
{
lean_ctor_set_tag(v___x_3917_, 0);
v___x_3920_ = v___x_3917_;
goto v_reusejp_3919_;
}
else
{
lean_object* v_reuseFailAlloc_3921_; 
v_reuseFailAlloc_3921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3921_, 0, v_a_3915_);
v___x_3920_ = v_reuseFailAlloc_3921_;
goto v_reusejp_3919_;
}
v_reusejp_3919_:
{
return v___x_3920_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg___boxed(lean_object* v_e_3923_, lean_object* v_a_3924_){
_start:
{
lean_object* v_res_3925_; 
v_res_3925_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v_e_3923_);
return v_res_3925_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(lean_object* v_00_u03b1_3926_, lean_object* v_e_3927_){
_start:
{
lean_object* v___x_3929_; 
v___x_3929_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v_e_3927_);
return v___x_3929_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___boxed(lean_object* v_00_u03b1_3930_, lean_object* v_e_3931_, lean_object* v_a_3932_){
_start:
{
lean_object* v_res_3933_; 
v_res_3933_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1(v_00_u03b1_3930_, v_e_3931_);
return v_res_3933_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(lean_object* v_a_3934_, lean_object* v_x_3935_){
_start:
{
if (lean_obj_tag(v_x_3935_) == 0)
{
lean_object* v___x_3936_; 
v___x_3936_ = lean_box(0);
return v___x_3936_;
}
else
{
lean_object* v_key_3937_; lean_object* v_value_3938_; lean_object* v_tail_3939_; uint8_t v___x_3940_; 
v_key_3937_ = lean_ctor_get(v_x_3935_, 0);
v_value_3938_ = lean_ctor_get(v_x_3935_, 1);
v_tail_3939_ = lean_ctor_get(v_x_3935_, 2);
v___x_3940_ = lean_name_eq(v_key_3937_, v_a_3934_);
if (v___x_3940_ == 0)
{
v_x_3935_ = v_tail_3939_;
goto _start;
}
else
{
lean_object* v___x_3942_; 
lean_inc(v_value_3938_);
v___x_3942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3942_, 0, v_value_3938_);
return v___x_3942_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg___boxed(lean_object* v_a_3943_, lean_object* v_x_3944_){
_start:
{
lean_object* v_res_3945_; 
v_res_3945_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3943_, v_x_3944_);
lean_dec(v_x_3944_);
lean_dec(v_a_3943_);
return v_res_3945_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(lean_object* v_m_3946_, lean_object* v_a_3947_){
_start:
{
lean_object* v_buckets_3948_; lean_object* v___x_3949_; uint64_t v___y_3951_; 
v_buckets_3948_ = lean_ctor_get(v_m_3946_, 1);
v___x_3949_ = lean_array_get_size(v_buckets_3948_);
if (lean_obj_tag(v_a_3947_) == 0)
{
uint64_t v___x_3965_; 
v___x_3965_ = 1723ULL;
v___y_3951_ = v___x_3965_;
goto v___jp_3950_;
}
else
{
uint64_t v_hash_3966_; 
v_hash_3966_ = lean_ctor_get_uint64(v_a_3947_, sizeof(void*)*2);
v___y_3951_ = v_hash_3966_;
goto v___jp_3950_;
}
v___jp_3950_:
{
uint64_t v___x_3952_; uint64_t v___x_3953_; uint64_t v_fold_3954_; uint64_t v___x_3955_; uint64_t v___x_3956_; uint64_t v___x_3957_; size_t v___x_3958_; size_t v___x_3959_; size_t v___x_3960_; size_t v___x_3961_; size_t v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; 
v___x_3952_ = 32ULL;
v___x_3953_ = lean_uint64_shift_right(v___y_3951_, v___x_3952_);
v_fold_3954_ = lean_uint64_xor(v___y_3951_, v___x_3953_);
v___x_3955_ = 16ULL;
v___x_3956_ = lean_uint64_shift_right(v_fold_3954_, v___x_3955_);
v___x_3957_ = lean_uint64_xor(v_fold_3954_, v___x_3956_);
v___x_3958_ = lean_uint64_to_usize(v___x_3957_);
v___x_3959_ = lean_usize_of_nat(v___x_3949_);
v___x_3960_ = ((size_t)1ULL);
v___x_3961_ = lean_usize_sub(v___x_3959_, v___x_3960_);
v___x_3962_ = lean_usize_land(v___x_3958_, v___x_3961_);
v___x_3963_ = lean_array_uget_borrowed(v_buckets_3948_, v___x_3962_);
v___x_3964_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_3947_, v___x_3963_);
return v___x_3964_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg___boxed(lean_object* v_m_3967_, lean_object* v_a_3968_){
_start:
{
lean_object* v_res_3969_; 
v_res_3969_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_m_3967_, v_a_3968_);
lean_dec(v_a_3968_);
lean_dec_ref(v_m_3967_);
return v_res_3969_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry(lean_object* v_e_3971_){
_start:
{
lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v_builderId_3975_; lean_object* v_ref_3976_; lean_object* v_args_3977_; lean_object* v___x_3978_; 
v___x_3973_ = l_Lean_attributeImplBuilderTableRef;
v___x_3974_ = lean_st_ref_get(v___x_3973_);
v_builderId_3975_ = lean_ctor_get(v_e_3971_, 0);
lean_inc(v_builderId_3975_);
v_ref_3976_ = lean_ctor_get(v_e_3971_, 1);
lean_inc(v_ref_3976_);
v_args_3977_ = lean_ctor_get(v_e_3971_, 2);
lean_inc(v_args_3977_);
lean_dec_ref(v_e_3971_);
v___x_3978_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v___x_3974_, v_builderId_3975_);
lean_dec(v___x_3974_);
if (lean_obj_tag(v___x_3978_) == 0)
{
lean_object* v___x_3979_; uint8_t v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; 
lean_dec(v_args_3977_);
lean_dec(v_ref_3976_);
v___x_3979_ = ((lean_object*)(l_Lean_mkAttributeImplOfEntry___closed__0));
v___x_3980_ = 1;
v___x_3981_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_builderId_3975_, v___x_3980_);
v___x_3982_ = lean_string_append(v___x_3979_, v___x_3981_);
lean_dec_ref(v___x_3981_);
v___x_3983_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_3984_ = lean_string_append(v___x_3982_, v___x_3983_);
v___x_3985_ = lean_mk_io_user_error(v___x_3984_);
v___x_3986_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3986_, 0, v___x_3985_);
return v___x_3986_;
}
else
{
lean_object* v_val_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; 
lean_dec(v_builderId_3975_);
v_val_3987_ = lean_ctor_get(v___x_3978_, 0);
lean_inc(v_val_3987_);
lean_dec_ref_known(v___x_3978_, 1);
v___x_3988_ = lean_apply_2(v_val_3987_, v_ref_3976_, v_args_3977_);
v___x_3989_ = l_IO_ofExcept___at___00Lean_mkAttributeImplOfEntry_spec__1___redArg(v___x_3988_);
return v___x_3989_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfEntry___boxed(lean_object* v_e_3990_, lean_object* v_a_3991_){
_start:
{
lean_object* v_res_3992_; 
v_res_3992_ = l_Lean_mkAttributeImplOfEntry(v_e_3990_);
return v_res_3992_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(lean_object* v_00_u03b2_3993_, lean_object* v_m_3994_, lean_object* v_a_3995_){
_start:
{
lean_object* v___x_3996_; 
v___x_3996_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_m_3994_, v_a_3995_);
return v___x_3996_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___boxed(lean_object* v_00_u03b2_3997_, lean_object* v_m_3998_, lean_object* v_a_3999_){
_start:
{
lean_object* v_res_4000_; 
v_res_4000_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0(v_00_u03b2_3997_, v_m_3998_, v_a_3999_);
lean_dec(v_a_3999_);
lean_dec_ref(v_m_3998_);
return v_res_4000_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(lean_object* v_00_u03b2_4001_, lean_object* v_a_4002_, lean_object* v_x_4003_){
_start:
{
lean_object* v___x_4004_; 
v___x_4004_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___redArg(v_a_4002_, v_x_4003_);
return v___x_4004_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4005_, lean_object* v_a_4006_, lean_object* v_x_4007_){
_start:
{
lean_object* v_res_4008_; 
v_res_4008_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0_spec__0(v_00_u03b2_4005_, v_a_4006_, v_x_4007_);
lean_dec(v_x_4007_);
lean_dec(v_a_4006_);
return v_res_4008_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState_default___closed__0(void){
_start:
{
lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; 
v___x_4009_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_285812513____hygCtx___hyg_2_);
v___x_4010_ = lean_box(0);
v___x_4011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4011_, 0, v___x_4010_);
lean_ctor_set(v___x_4011_, 1, v___x_4009_);
return v___x_4011_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState_default(void){
_start:
{
lean_object* v___x_4012_; 
v___x_4012_ = lean_obj_once(&l_Lean_instInhabitedAttributeExtensionState_default___closed__0, &l_Lean_instInhabitedAttributeExtensionState_default___closed__0_once, _init_l_Lean_instInhabitedAttributeExtensionState_default___closed__0);
return v___x_4012_;
}
}
static lean_object* _init_l_Lean_instInhabitedAttributeExtensionState(void){
_start:
{
lean_object* v___x_4013_; 
v___x_4013_ = l_Lean_instInhabitedAttributeExtensionState_default;
return v___x_4013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial(){
_start:
{
lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; 
v___x_4015_ = l_Lean_attributeMapRef;
v___x_4016_ = lean_st_ref_get(v___x_4015_);
v___x_4017_ = lean_box(0);
v___x_4018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4018_, 0, v___x_4017_);
lean_ctor_set(v___x_4018_, 1, v___x_4016_);
v___x_4019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4019_, 0, v___x_4018_);
return v___x_4019_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed(lean_object* v_a_4020_){
_start:
{
lean_object* v_res_4021_; 
v_res_4021_ = l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial();
return v_res_4021_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe(lean_object* v_env_4027_, lean_object* v_opts_4028_, lean_object* v_declName_4029_){
_start:
{
uint8_t v___x_4032_; lean_object* v___x_4033_; 
v___x_4032_ = 0;
lean_inc(v_declName_4029_);
lean_inc_ref(v_env_4027_);
v___x_4033_ = l_Lean_Environment_find_x3f(v_env_4027_, v_declName_4029_, v___x_4032_);
if (lean_obj_tag(v___x_4033_) == 0)
{
lean_object* v___x_4034_; uint8_t v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; 
lean_dec_ref(v_env_4027_);
v___x_4034_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__2));
v___x_4035_ = 1;
v___x_4036_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_declName_4029_, v___x_4035_);
v___x_4037_ = lean_string_append(v___x_4034_, v___x_4036_);
lean_dec_ref(v___x_4036_);
v___x_4038_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4039_ = lean_string_append(v___x_4037_, v___x_4038_);
v___x_4040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4040_, 0, v___x_4039_);
return v___x_4040_;
}
else
{
lean_object* v_val_4041_; lean_object* v___x_4042_; 
v_val_4041_ = lean_ctor_get(v___x_4033_, 0);
lean_inc(v_val_4041_);
lean_dec_ref_known(v___x_4033_, 1);
v___x_4042_ = l_Lean_ConstantInfo_type(v_val_4041_);
lean_dec(v_val_4041_);
if (lean_obj_tag(v___x_4042_) == 4)
{
lean_object* v_declName_4043_; 
v_declName_4043_ = lean_ctor_get(v___x_4042_, 0);
lean_inc(v_declName_4043_);
lean_dec_ref_known(v___x_4042_, 2);
if (lean_obj_tag(v_declName_4043_) == 1)
{
lean_object* v_pre_4044_; 
v_pre_4044_ = lean_ctor_get(v_declName_4043_, 0);
lean_inc(v_pre_4044_);
if (lean_obj_tag(v_pre_4044_) == 1)
{
lean_object* v_pre_4045_; 
v_pre_4045_ = lean_ctor_get(v_pre_4044_, 0);
if (lean_obj_tag(v_pre_4045_) == 0)
{
lean_object* v_str_4046_; lean_object* v_str_4047_; lean_object* v___x_4048_; uint8_t v___x_4049_; 
v_str_4046_ = lean_ctor_get(v_declName_4043_, 1);
lean_inc_ref(v_str_4046_);
lean_dec_ref_known(v_declName_4043_, 2);
v_str_4047_ = lean_ctor_get(v_pre_4044_, 1);
lean_inc_ref(v_str_4047_);
lean_dec_ref_known(v_pre_4044_, 2);
v___x_4048_ = ((lean_object*)(l_Lean_AttributeImplCore_ref___autoParam___closed__0));
v___x_4049_ = lean_string_dec_eq(v_str_4047_, v___x_4048_);
lean_dec_ref(v_str_4047_);
if (v___x_4049_ == 0)
{
lean_dec_ref(v_str_4046_);
lean_dec(v_declName_4029_);
lean_dec_ref(v_env_4027_);
goto v___jp_4030_;
}
else
{
lean_object* v___x_4050_; uint8_t v___x_4051_; 
v___x_4050_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__3));
v___x_4051_ = lean_string_dec_eq(v_str_4046_, v___x_4050_);
lean_dec_ref(v_str_4046_);
if (v___x_4051_ == 0)
{
lean_dec(v_declName_4029_);
lean_dec_ref(v_env_4027_);
goto v___jp_4030_;
}
else
{
lean_object* v___x_4052_; 
v___x_4052_ = l_Lean_Environment_evalConst___redArg(v_env_4027_, v_opts_4028_, v_declName_4029_, v___x_4051_);
lean_dec(v_declName_4029_);
lean_dec_ref(v_env_4027_);
return v___x_4052_;
}
}
}
else
{
lean_dec_ref_known(v_pre_4044_, 2);
lean_dec_ref_known(v_declName_4043_, 2);
lean_dec(v_declName_4029_);
lean_dec_ref(v_env_4027_);
goto v___jp_4030_;
}
}
else
{
lean_dec(v_pre_4044_);
lean_dec_ref_known(v_declName_4043_, 2);
lean_dec(v_declName_4029_);
lean_dec_ref(v_env_4027_);
goto v___jp_4030_;
}
}
else
{
lean_dec(v_declName_4043_);
lean_dec(v_declName_4029_);
lean_dec_ref(v_env_4027_);
goto v___jp_4030_;
}
}
else
{
lean_dec_ref(v___x_4042_);
lean_dec(v_declName_4029_);
lean_dec_ref(v_env_4027_);
goto v___jp_4030_;
}
}
v___jp_4030_:
{
lean_object* v___x_4031_; 
v___x_4031_ = ((lean_object*)(l_Lean_mkAttributeImplOfConstantUnsafe___closed__1));
return v___x_4031_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAttributeImplOfConstantUnsafe___boxed(lean_object* v_env_4053_, lean_object* v_opts_4054_, lean_object* v_declName_4055_){
_start:
{
lean_object* v_res_4056_; 
v_res_4056_ = l_Lean_mkAttributeImplOfConstantUnsafe(v_env_4053_, v_opts_4054_, v_declName_4055_);
lean_dec_ref(v_opts_4054_);
return v_res_4056_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(lean_object* v_as_4057_, size_t v_i_4058_, size_t v_stop_4059_, lean_object* v_b_4060_){
_start:
{
uint8_t v___x_4062_; 
v___x_4062_ = lean_usize_dec_eq(v_i_4058_, v_stop_4059_);
if (v___x_4062_ == 0)
{
lean_object* v___x_4063_; lean_object* v___x_4064_; 
v___x_4063_ = lean_array_uget_borrowed(v_as_4057_, v_i_4058_);
lean_inc(v___x_4063_);
v___x_4064_ = l_Lean_mkAttributeImplOfEntry(v___x_4063_);
if (lean_obj_tag(v___x_4064_) == 0)
{
lean_object* v_a_4065_; lean_object* v_toAttributeImplCore_4066_; lean_object* v_name_4067_; lean_object* v___x_4068_; size_t v___x_4069_; size_t v___x_4070_; 
v_a_4065_ = lean_ctor_get(v___x_4064_, 0);
lean_inc(v_a_4065_);
lean_dec_ref_known(v___x_4064_, 1);
v_toAttributeImplCore_4066_ = lean_ctor_get(v_a_4065_, 0);
v_name_4067_ = lean_ctor_get(v_toAttributeImplCore_4066_, 1);
lean_inc(v_name_4067_);
v___x_4068_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_b_4060_, v_name_4067_, v_a_4065_);
v___x_4069_ = ((size_t)1ULL);
v___x_4070_ = lean_usize_add(v_i_4058_, v___x_4069_);
v_i_4058_ = v___x_4070_;
v_b_4060_ = v___x_4068_;
goto _start;
}
else
{
lean_object* v_a_4072_; lean_object* v___x_4074_; uint8_t v_isShared_4075_; uint8_t v_isSharedCheck_4079_; 
lean_dec_ref(v_b_4060_);
v_a_4072_ = lean_ctor_get(v___x_4064_, 0);
v_isSharedCheck_4079_ = !lean_is_exclusive(v___x_4064_);
if (v_isSharedCheck_4079_ == 0)
{
v___x_4074_ = v___x_4064_;
v_isShared_4075_ = v_isSharedCheck_4079_;
goto v_resetjp_4073_;
}
else
{
lean_inc(v_a_4072_);
lean_dec(v___x_4064_);
v___x_4074_ = lean_box(0);
v_isShared_4075_ = v_isSharedCheck_4079_;
goto v_resetjp_4073_;
}
v_resetjp_4073_:
{
lean_object* v___x_4077_; 
if (v_isShared_4075_ == 0)
{
v___x_4077_ = v___x_4074_;
goto v_reusejp_4076_;
}
else
{
lean_object* v_reuseFailAlloc_4078_; 
v_reuseFailAlloc_4078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4078_, 0, v_a_4072_);
v___x_4077_ = v_reuseFailAlloc_4078_;
goto v_reusejp_4076_;
}
v_reusejp_4076_:
{
return v___x_4077_;
}
}
}
}
else
{
lean_object* v___x_4080_; 
v___x_4080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4080_, 0, v_b_4060_);
return v___x_4080_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg___boxed(lean_object* v_as_4081_, lean_object* v_i_4082_, lean_object* v_stop_4083_, lean_object* v_b_4084_, lean_object* v___y_4085_){
_start:
{
size_t v_i_boxed_4086_; size_t v_stop_boxed_4087_; lean_object* v_res_4088_; 
v_i_boxed_4086_ = lean_unbox_usize(v_i_4082_);
lean_dec(v_i_4082_);
v_stop_boxed_4087_ = lean_unbox_usize(v_stop_4083_);
lean_dec(v_stop_4083_);
v_res_4088_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v_as_4081_, v_i_boxed_4086_, v_stop_boxed_4087_, v_b_4084_);
lean_dec_ref(v_as_4081_);
return v_res_4088_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(lean_object* v_as_4089_, size_t v_i_4090_, size_t v_stop_4091_, lean_object* v_b_4092_, lean_object* v___y_4093_){
_start:
{
lean_object* v_a_4096_; uint8_t v___x_4100_; 
v___x_4100_ = lean_usize_dec_eq(v_i_4090_, v_stop_4091_);
if (v___x_4100_ == 0)
{
lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; uint8_t v___x_4104_; 
v___x_4101_ = lean_array_uget_borrowed(v_as_4089_, v_i_4090_);
v___x_4102_ = lean_unsigned_to_nat(0u);
v___x_4103_ = lean_array_get_size(v___x_4101_);
v___x_4104_ = lean_nat_dec_lt(v___x_4102_, v___x_4103_);
if (v___x_4104_ == 0)
{
v_a_4096_ = v_b_4092_;
goto v___jp_4095_;
}
else
{
size_t v___x_4105_; size_t v___x_4106_; lean_object* v___x_4107_; 
v___x_4105_ = ((size_t)0ULL);
v___x_4106_ = lean_usize_of_nat(v___x_4103_);
v___x_4107_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v___x_4101_, v___x_4105_, v___x_4106_, v_b_4092_);
if (lean_obj_tag(v___x_4107_) == 0)
{
lean_object* v_a_4108_; 
v_a_4108_ = lean_ctor_get(v___x_4107_, 0);
lean_inc(v_a_4108_);
lean_dec_ref_known(v___x_4107_, 1);
v_a_4096_ = v_a_4108_;
goto v___jp_4095_;
}
else
{
return v___x_4107_;
}
}
}
else
{
lean_object* v___x_4109_; 
v___x_4109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4109_, 0, v_b_4092_);
return v___x_4109_;
}
v___jp_4095_:
{
size_t v___x_4097_; size_t v___x_4098_; 
v___x_4097_ = ((size_t)1ULL);
v___x_4098_ = lean_usize_add(v_i_4090_, v___x_4097_);
v_i_4090_ = v___x_4098_;
v_b_4092_ = v_a_4096_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1___boxed(lean_object* v_as_4110_, lean_object* v_i_4111_, lean_object* v_stop_4112_, lean_object* v_b_4113_, lean_object* v___y_4114_, lean_object* v___y_4115_){
_start:
{
size_t v_i_boxed_4116_; size_t v_stop_boxed_4117_; lean_object* v_res_4118_; 
v_i_boxed_4116_ = lean_unbox_usize(v_i_4111_);
lean_dec(v_i_4111_);
v_stop_boxed_4117_ = lean_unbox_usize(v_stop_4112_);
lean_dec(v_stop_4112_);
v_res_4118_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(v_as_4110_, v_i_boxed_4116_, v_stop_boxed_4117_, v_b_4113_, v___y_4114_);
lean_dec_ref(v___y_4114_);
lean_dec_ref(v_as_4110_);
return v_res_4118_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(lean_object* v_es_4119_, lean_object* v_a_4120_){
_start:
{
lean_object* v_a_4123_; lean_object* v___x_4127_; lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v___x_4130_; uint8_t v___x_4131_; 
v___x_4127_ = l_Lean_attributeMapRef;
v___x_4128_ = lean_st_ref_get(v___x_4127_);
v___x_4129_ = lean_unsigned_to_nat(0u);
v___x_4130_ = lean_array_get_size(v_es_4119_);
v___x_4131_ = lean_nat_dec_lt(v___x_4129_, v___x_4130_);
if (v___x_4131_ == 0)
{
v_a_4123_ = v___x_4128_;
goto v___jp_4122_;
}
else
{
size_t v___x_4132_; size_t v___x_4133_; lean_object* v___x_4134_; 
v___x_4132_ = ((size_t)0ULL);
v___x_4133_ = lean_usize_of_nat(v___x_4130_);
v___x_4134_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__1(v_es_4119_, v___x_4132_, v___x_4133_, v___x_4128_, v_a_4120_);
if (lean_obj_tag(v___x_4134_) == 0)
{
lean_object* v_a_4135_; 
v_a_4135_ = lean_ctor_get(v___x_4134_, 0);
lean_inc(v_a_4135_);
lean_dec_ref_known(v___x_4134_, 1);
v_a_4123_ = v_a_4135_;
goto v___jp_4122_;
}
else
{
lean_object* v_a_4136_; lean_object* v___x_4138_; uint8_t v_isShared_4139_; uint8_t v_isSharedCheck_4143_; 
v_a_4136_ = lean_ctor_get(v___x_4134_, 0);
v_isSharedCheck_4143_ = !lean_is_exclusive(v___x_4134_);
if (v_isSharedCheck_4143_ == 0)
{
v___x_4138_ = v___x_4134_;
v_isShared_4139_ = v_isSharedCheck_4143_;
goto v_resetjp_4137_;
}
else
{
lean_inc(v_a_4136_);
lean_dec(v___x_4134_);
v___x_4138_ = lean_box(0);
v_isShared_4139_ = v_isSharedCheck_4143_;
goto v_resetjp_4137_;
}
v_resetjp_4137_:
{
lean_object* v___x_4141_; 
if (v_isShared_4139_ == 0)
{
v___x_4141_ = v___x_4138_;
goto v_reusejp_4140_;
}
else
{
lean_object* v_reuseFailAlloc_4142_; 
v_reuseFailAlloc_4142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4142_, 0, v_a_4136_);
v___x_4141_ = v_reuseFailAlloc_4142_;
goto v_reusejp_4140_;
}
v_reusejp_4140_:
{
return v___x_4141_;
}
}
}
}
v___jp_4122_:
{
lean_object* v___x_4124_; lean_object* v___x_4125_; lean_object* v___x_4126_; 
v___x_4124_ = lean_box(0);
v___x_4125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4125_, 0, v___x_4124_);
lean_ctor_set(v___x_4125_, 1, v_a_4123_);
v___x_4126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4126_, 0, v___x_4125_);
return v___x_4126_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported___boxed(lean_object* v_es_4144_, lean_object* v_a_4145_, lean_object* v_a_4146_){
_start:
{
lean_object* v_res_4147_; 
v_res_4147_ = l___private_Lean_Attributes_0__Lean_AttributeExtension_addImported(v_es_4144_, v_a_4145_);
lean_dec_ref(v_a_4145_);
lean_dec_ref(v_es_4144_);
return v_res_4147_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(lean_object* v_as_4148_, size_t v_i_4149_, size_t v_stop_4150_, lean_object* v_b_4151_, lean_object* v___y_4152_){
_start:
{
lean_object* v___x_4154_; 
v___x_4154_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___redArg(v_as_4148_, v_i_4149_, v_stop_4150_, v_b_4151_);
return v___x_4154_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0___boxed(lean_object* v_as_4155_, lean_object* v_i_4156_, lean_object* v_stop_4157_, lean_object* v_b_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_){
_start:
{
size_t v_i_boxed_4161_; size_t v_stop_boxed_4162_; lean_object* v_res_4163_; 
v_i_boxed_4161_ = lean_unbox_usize(v_i_4156_);
lean_dec(v_i_4156_);
v_stop_boxed_4162_ = lean_unbox_usize(v_stop_4157_);
lean_dec(v_stop_4157_);
v_res_4163_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Attributes_0__Lean_AttributeExtension_addImported_spec__0(v_as_4155_, v_i_boxed_4161_, v_stop_boxed_4162_, v_b_4158_, v___y_4159_);
lean_dec_ref(v___y_4159_);
lean_dec_ref(v_as_4155_);
return v_res_4163_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_addAttrEntry(lean_object* v_s_4164_, lean_object* v_e_4165_){
_start:
{
lean_object* v_snd_4166_; lean_object* v_toAttributeImplCore_4167_; lean_object* v_fst_4168_; lean_object* v___x_4170_; uint8_t v_isShared_4171_; uint8_t v_isSharedCheck_4186_; 
v_snd_4166_ = lean_ctor_get(v_e_4165_, 1);
lean_inc(v_snd_4166_);
v_toAttributeImplCore_4167_ = lean_ctor_get(v_snd_4166_, 0);
v_fst_4168_ = lean_ctor_get(v_e_4165_, 0);
v_isSharedCheck_4186_ = !lean_is_exclusive(v_e_4165_);
if (v_isSharedCheck_4186_ == 0)
{
lean_object* v_unused_4187_; 
v_unused_4187_ = lean_ctor_get(v_e_4165_, 1);
lean_dec(v_unused_4187_);
v___x_4170_ = v_e_4165_;
v_isShared_4171_ = v_isSharedCheck_4186_;
goto v_resetjp_4169_;
}
else
{
lean_inc(v_fst_4168_);
lean_dec(v_e_4165_);
v___x_4170_ = lean_box(0);
v_isShared_4171_ = v_isSharedCheck_4186_;
goto v_resetjp_4169_;
}
v_resetjp_4169_:
{
lean_object* v_newEntries_4172_; lean_object* v_map_4173_; lean_object* v___x_4175_; uint8_t v_isShared_4176_; uint8_t v_isSharedCheck_4185_; 
v_newEntries_4172_ = lean_ctor_get(v_s_4164_, 0);
v_map_4173_ = lean_ctor_get(v_s_4164_, 1);
v_isSharedCheck_4185_ = !lean_is_exclusive(v_s_4164_);
if (v_isSharedCheck_4185_ == 0)
{
v___x_4175_ = v_s_4164_;
v_isShared_4176_ = v_isSharedCheck_4185_;
goto v_resetjp_4174_;
}
else
{
lean_inc(v_map_4173_);
lean_inc(v_newEntries_4172_);
lean_dec(v_s_4164_);
v___x_4175_ = lean_box(0);
v_isShared_4176_ = v_isSharedCheck_4185_;
goto v_resetjp_4174_;
}
v_resetjp_4174_:
{
lean_object* v_name_4177_; lean_object* v___x_4179_; 
v_name_4177_ = lean_ctor_get(v_toAttributeImplCore_4167_, 1);
lean_inc(v_name_4177_);
if (v_isShared_4171_ == 0)
{
lean_ctor_set_tag(v___x_4170_, 1);
lean_ctor_set(v___x_4170_, 1, v_newEntries_4172_);
v___x_4179_ = v___x_4170_;
goto v_reusejp_4178_;
}
else
{
lean_object* v_reuseFailAlloc_4184_; 
v_reuseFailAlloc_4184_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4184_, 0, v_fst_4168_);
lean_ctor_set(v_reuseFailAlloc_4184_, 1, v_newEntries_4172_);
v___x_4179_ = v_reuseFailAlloc_4184_;
goto v_reusejp_4178_;
}
v_reusejp_4178_:
{
lean_object* v___x_4180_; lean_object* v___x_4182_; 
v___x_4180_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_map_4173_, v_name_4177_, v_snd_4166_);
if (v_isShared_4176_ == 0)
{
lean_ctor_set(v___x_4175_, 1, v___x_4180_);
lean_ctor_set(v___x_4175_, 0, v___x_4179_);
v___x_4182_ = v___x_4175_;
goto v_reusejp_4181_;
}
else
{
lean_object* v_reuseFailAlloc_4183_; 
v_reuseFailAlloc_4183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4183_, 0, v___x_4179_);
lean_ctor_set(v_reuseFailAlloc_4183_, 1, v___x_4180_);
v___x_4182_ = v_reuseFailAlloc_4183_;
goto v_reusejp_4181_;
}
v_reusejp_4181_:
{
return v___x_4182_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_x_4188_, lean_object* v_s_4189_){
_start:
{
lean_object* v_newEntries_4190_; lean_object* v___x_4191_; lean_object* v___x_4192_; lean_object* v___x_4193_; 
v_newEntries_4190_ = lean_ctor_get(v_s_4189_, 0);
lean_inc(v_newEntries_4190_);
lean_dec_ref(v_s_4189_);
v___x_4191_ = l_List_reverse___redArg(v_newEntries_4190_);
v___x_4192_ = lean_array_mk(v___x_4191_);
lean_inc_ref_n(v___x_4192_, 2);
v___x_4193_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4193_, 0, v___x_4192_);
lean_ctor_set(v___x_4193_, 1, v___x_4192_);
lean_ctor_set(v___x_4193_, 2, v___x_4192_);
return v___x_4193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object* v_x_4194_, lean_object* v_s_4195_){
_start:
{
lean_object* v_res_4196_; 
v_res_4196_ = l___private_Lean_Attributes_0__Lean_initFn___lam__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(v_x_4194_, v_s_4195_);
lean_dec_ref(v_x_4194_);
return v_res_4196_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_s_4197_){
_start:
{
lean_object* v_newEntries_4198_; lean_object* v___x_4200_; uint8_t v_isShared_4201_; uint8_t v_isSharedCheck_4209_; 
v_newEntries_4198_ = lean_ctor_get(v_s_4197_, 0);
v_isSharedCheck_4209_ = !lean_is_exclusive(v_s_4197_);
if (v_isSharedCheck_4209_ == 0)
{
lean_object* v_unused_4210_; 
v_unused_4210_ = lean_ctor_get(v_s_4197_, 1);
lean_dec(v_unused_4210_);
v___x_4200_ = v_s_4197_;
v_isShared_4201_ = v_isSharedCheck_4209_;
goto v_resetjp_4199_;
}
else
{
lean_inc(v_newEntries_4198_);
lean_dec(v_s_4197_);
v___x_4200_ = lean_box(0);
v_isShared_4201_ = v_isSharedCheck_4209_;
goto v_resetjp_4199_;
}
v_resetjp_4199_:
{
lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___x_4207_; 
v___x_4202_ = ((lean_object*)(l_Lean_registerTagAttribute___lam__2___closed__4));
v___x_4203_ = l_List_lengthTR___redArg(v_newEntries_4198_);
lean_dec(v_newEntries_4198_);
v___x_4204_ = l_Nat_reprFast(v___x_4203_);
lean_dec(v___x_4203_);
v___x_4205_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4205_, 0, v___x_4204_);
if (v_isShared_4201_ == 0)
{
lean_ctor_set_tag(v___x_4200_, 5);
lean_ctor_set(v___x_4200_, 1, v___x_4205_);
lean_ctor_set(v___x_4200_, 0, v___x_4202_);
v___x_4207_ = v___x_4200_;
goto v_reusejp_4206_;
}
else
{
lean_object* v_reuseFailAlloc_4208_; 
v_reuseFailAlloc_4208_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4208_, 0, v___x_4202_);
lean_ctor_set(v_reuseFailAlloc_4208_, 1, v___x_4205_);
v___x_4207_ = v_reuseFailAlloc_4208_;
goto v_reusejp_4206_;
}
v_reusejp_4206_:
{
return v___x_4207_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn___lam__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(lean_object* v_s_4211_){
_start:
{
lean_object* v_newEntries_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; 
v_newEntries_4212_ = lean_ctor_get(v_s_4211_, 0);
lean_inc(v_newEntries_4212_);
lean_dec_ref(v_s_4211_);
v___x_4213_ = l_List_reverse___redArg(v_newEntries_4212_);
v___x_4214_ = lean_array_mk(v___x_4213_);
return v___x_4214_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(void){
_start:
{
uint8_t v___x_4224_; lean_object* v___x_4225_; lean_object* v___x_4226_; lean_object* v___f_4227_; lean_object* v___f_4228_; lean_object* v___x_4229_; lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; 
v___x_4224_ = 0;
v___x_4225_ = lean_box(0);
v___x_4226_ = lean_box(2);
v___f_4227_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__1_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___f_4228_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__0_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4229_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__6_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4230_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__5_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4231_ = lean_alloc_closure((void*)(l___private_Lean_Attributes_0__Lean_AttributeExtension_mkInitial___boxed), 1, 0);
v___x_4232_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__4_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4233_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_4233_, 0, v___x_4232_);
lean_ctor_set(v___x_4233_, 1, v___x_4231_);
lean_ctor_set(v___x_4233_, 2, v___x_4230_);
lean_ctor_set(v___x_4233_, 3, v___x_4229_);
lean_ctor_set(v___x_4233_, 4, v___f_4228_);
lean_ctor_set(v___x_4233_, 5, v___f_4227_);
lean_ctor_set(v___x_4233_, 6, v___x_4226_);
lean_ctor_set(v___x_4233_, 7, v___x_4225_);
lean_ctor_set_uint8(v___x_4233_, sizeof(void*)*8, v___x_4224_);
lean_ctor_set_uint8(v___x_4233_, sizeof(void*)*8 + 1, v___x_4224_);
return v___x_4233_;
}
}
static lean_object* _init_l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; 
v___f_4234_ = ((lean_object*)(l___private_Lean_Attributes_0__Lean_initFn___closed__2_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_));
v___x_4235_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__7_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_);
v___x_4236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4236_, 0, v___x_4235_);
lean_ctor_set(v___x_4236_, 1, v___f_4234_);
return v___x_4236_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4238_; lean_object* v___x_4239_; 
v___x_4238_ = lean_obj_once(&l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_, &l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2__once, _init_l___private_Lean_Attributes_0__Lean_initFn___closed__8_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_);
v___x_4239_ = l_Lean_registerPersistentEnvExtensionUnsafe___redArg(v___x_4238_);
return v___x_4239_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2____boxed(lean_object* v_a_4240_){
_start:
{
lean_object* v_res_4241_; 
v_res_4241_ = l___private_Lean_Attributes_0__Lean_initFn_00___x40_Lean_Attributes_3560353829____hygCtx___hyg_2_();
return v_res_4241_;
}
}
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute(lean_object* v_n_4242_){
_start:
{
lean_object* v___x_4244_; lean_object* v___x_4245_; uint8_t v___x_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; 
v___x_4244_ = l_Lean_attributeMapRef;
v___x_4245_ = lean_st_ref_get(v___x_4244_);
v___x_4246_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v___x_4245_, v_n_4242_);
lean_dec(v___x_4245_);
v___x_4247_ = lean_box(v___x_4246_);
v___x_4248_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4248_, 0, v___x_4247_);
return v___x_4248_;
}
}
LEAN_EXPORT lean_object* l_Lean_isBuiltinAttribute___boxed(lean_object* v_n_4249_, lean_object* v_a_4250_){
_start:
{
lean_object* v_res_4251_; 
v_res_4251_ = l_Lean_isBuiltinAttribute(v_n_4249_);
lean_dec(v_n_4249_);
return v_res_4251_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(lean_object* v_x_4252_, lean_object* v_x_4253_){
_start:
{
if (lean_obj_tag(v_x_4253_) == 0)
{
return v_x_4252_;
}
else
{
lean_object* v_key_4254_; lean_object* v_tail_4255_; lean_object* v___x_4256_; 
v_key_4254_ = lean_ctor_get(v_x_4253_, 0);
v_tail_4255_ = lean_ctor_get(v_x_4253_, 2);
lean_inc(v_key_4254_);
v___x_4256_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4256_, 0, v_key_4254_);
lean_ctor_set(v___x_4256_, 1, v_x_4252_);
v_x_4252_ = v___x_4256_;
v_x_4253_ = v_tail_4255_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0___boxed(lean_object* v_x_4258_, lean_object* v_x_4259_){
_start:
{
lean_object* v_res_4260_; 
v_res_4260_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(v_x_4258_, v_x_4259_);
lean_dec(v_x_4259_);
return v_res_4260_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(lean_object* v_as_4261_, size_t v_i_4262_, size_t v_stop_4263_, lean_object* v_b_4264_){
_start:
{
uint8_t v___x_4265_; 
v___x_4265_ = lean_usize_dec_eq(v_i_4262_, v_stop_4263_);
if (v___x_4265_ == 0)
{
lean_object* v___x_4266_; lean_object* v___x_4267_; size_t v___x_4268_; size_t v___x_4269_; 
v___x_4266_ = lean_array_uget_borrowed(v_as_4261_, v_i_4262_);
v___x_4267_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_getBuiltinAttributeNames_spec__0(v_b_4264_, v___x_4266_);
v___x_4268_ = ((size_t)1ULL);
v___x_4269_ = lean_usize_add(v_i_4262_, v___x_4268_);
v_i_4262_ = v___x_4269_;
v_b_4264_ = v___x_4267_;
goto _start;
}
else
{
return v_b_4264_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1___boxed(lean_object* v_as_4271_, lean_object* v_i_4272_, lean_object* v_stop_4273_, lean_object* v_b_4274_){
_start:
{
size_t v_i_boxed_4275_; size_t v_stop_boxed_4276_; lean_object* v_res_4277_; 
v_i_boxed_4275_ = lean_unbox_usize(v_i_4272_);
lean_dec(v_i_4272_);
v_stop_boxed_4276_ = lean_unbox_usize(v_stop_4273_);
lean_dec(v_stop_4273_);
v_res_4277_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_as_4271_, v_i_boxed_4275_, v_stop_boxed_4276_, v_b_4274_);
lean_dec_ref(v_as_4271_);
return v_res_4277_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames(){
_start:
{
lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v_buckets_4281_; lean_object* v___x_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; uint8_t v___x_4285_; 
v___x_4279_ = l_Lean_attributeMapRef;
v___x_4280_ = lean_st_ref_get(v___x_4279_);
v_buckets_4281_ = lean_ctor_get(v___x_4280_, 1);
lean_inc_ref(v_buckets_4281_);
lean_dec(v___x_4280_);
v___x_4282_ = lean_box(0);
v___x_4283_ = lean_unsigned_to_nat(0u);
v___x_4284_ = lean_array_get_size(v_buckets_4281_);
v___x_4285_ = lean_nat_dec_lt(v___x_4283_, v___x_4284_);
if (v___x_4285_ == 0)
{
lean_object* v___x_4286_; 
lean_dec_ref(v_buckets_4281_);
v___x_4286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4286_, 0, v___x_4282_);
return v___x_4286_;
}
else
{
size_t v___x_4287_; size_t v___x_4288_; lean_object* v___x_4289_; lean_object* v___x_4290_; 
v___x_4287_ = ((size_t)0ULL);
v___x_4288_ = lean_usize_of_nat(v___x_4284_);
v___x_4289_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_buckets_4281_, v___x_4287_, v___x_4288_, v___x_4282_);
lean_dec_ref(v_buckets_4281_);
v___x_4290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4290_, 0, v___x_4289_);
return v___x_4290_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeNames___boxed(lean_object* v_a_4291_){
_start:
{
lean_object* v_res_4292_; 
v_res_4292_ = l_Lean_getBuiltinAttributeNames();
return v_res_4292_;
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl(lean_object* v_attrName_4294_){
_start:
{
lean_object* v___x_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; 
v___x_4296_ = l_Lean_attributeMapRef;
v___x_4297_ = lean_st_ref_get(v___x_4296_);
v___x_4298_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v___x_4297_, v_attrName_4294_);
lean_dec(v___x_4297_);
if (lean_obj_tag(v___x_4298_) == 0)
{
lean_object* v___x_4299_; uint8_t v___x_4300_; lean_object* v___x_4301_; lean_object* v___x_4302_; lean_object* v___x_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; lean_object* v___x_4306_; 
v___x_4299_ = ((lean_object*)(l_Lean_getBuiltinAttributeImpl___closed__0));
v___x_4300_ = 1;
v___x_4301_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4294_, v___x_4300_);
v___x_4302_ = lean_string_append(v___x_4299_, v___x_4301_);
lean_dec_ref(v___x_4301_);
v___x_4303_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4304_ = lean_string_append(v___x_4302_, v___x_4303_);
v___x_4305_ = lean_mk_io_user_error(v___x_4304_);
v___x_4306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4306_, 0, v___x_4305_);
return v___x_4306_;
}
else
{
lean_object* v_val_4307_; lean_object* v___x_4309_; uint8_t v_isShared_4310_; uint8_t v_isSharedCheck_4314_; 
lean_dec(v_attrName_4294_);
v_val_4307_ = lean_ctor_get(v___x_4298_, 0);
v_isSharedCheck_4314_ = !lean_is_exclusive(v___x_4298_);
if (v_isSharedCheck_4314_ == 0)
{
v___x_4309_ = v___x_4298_;
v_isShared_4310_ = v_isSharedCheck_4314_;
goto v_resetjp_4308_;
}
else
{
lean_inc(v_val_4307_);
lean_dec(v___x_4298_);
v___x_4309_ = lean_box(0);
v_isShared_4310_ = v_isSharedCheck_4314_;
goto v_resetjp_4308_;
}
v_resetjp_4308_:
{
lean_object* v___x_4312_; 
if (v_isShared_4310_ == 0)
{
lean_ctor_set_tag(v___x_4309_, 0);
v___x_4312_ = v___x_4309_;
goto v_reusejp_4311_;
}
else
{
lean_object* v_reuseFailAlloc_4313_; 
v_reuseFailAlloc_4313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4313_, 0, v_val_4307_);
v___x_4312_ = v_reuseFailAlloc_4313_;
goto v_reusejp_4311_;
}
v_reusejp_4311_:
{
return v___x_4312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinAttributeImpl___boxed(lean_object* v_attrName_4315_, lean_object* v_a_4316_){
_start:
{
lean_object* v_res_4317_; 
v_res_4317_ = l_Lean_getBuiltinAttributeImpl(v_attrName_4315_);
return v_res_4317_;
}
}
LEAN_EXPORT uint8_t l_Lean_isAttribute(lean_object* v_env_4318_, lean_object* v_attrName_4319_){
_start:
{
lean_object* v___x_4320_; lean_object* v_toEnvExtension_4321_; lean_object* v_asyncMode_4322_; lean_object* v___x_4323_; lean_object* v___x_4324_; uint8_t v___x_4325_; lean_object* v___x_4326_; lean_object* v_map_4327_; uint8_t v___x_4328_; 
v___x_4320_ = l_Lean_attributeExtension;
v_toEnvExtension_4321_ = lean_ctor_get(v___x_4320_, 0);
v_asyncMode_4322_ = lean_ctor_get(v_toEnvExtension_4321_, 2);
v___x_4323_ = l_Lean_instInhabitedAttributeExtensionState_default;
v___x_4324_ = lean_box(0);
v___x_4325_ = 0;
v___x_4326_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_4323_, v___x_4320_, v_env_4318_, v_asyncMode_4322_, v___x_4324_, v___x_4325_);
v_map_4327_ = lean_ctor_get(v___x_4326_, 1);
lean_inc_ref(v_map_4327_);
lean_dec(v___x_4326_);
v___x_4328_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_map_4327_, v_attrName_4319_);
lean_dec_ref(v_map_4327_);
return v___x_4328_;
}
}
LEAN_EXPORT lean_object* l_Lean_isAttribute___boxed(lean_object* v_env_4329_, lean_object* v_attrName_4330_){
_start:
{
uint8_t v_res_4331_; lean_object* v_r_4332_; 
v_res_4331_ = l_Lean_isAttribute(v_env_4329_, v_attrName_4330_);
lean_dec(v_attrName_4330_);
v_r_4332_ = lean_box(v_res_4331_);
return v_r_4332_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeNames(lean_object* v_env_4333_){
_start:
{
lean_object* v___x_4334_; lean_object* v_toEnvExtension_4335_; lean_object* v_asyncMode_4336_; lean_object* v___x_4337_; lean_object* v___x_4338_; uint8_t v___x_4339_; lean_object* v___x_4340_; lean_object* v_map_4341_; lean_object* v_buckets_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; uint8_t v___x_4346_; 
v___x_4334_ = l_Lean_attributeExtension;
v_toEnvExtension_4335_ = lean_ctor_get(v___x_4334_, 0);
v_asyncMode_4336_ = lean_ctor_get(v_toEnvExtension_4335_, 2);
v___x_4337_ = l_Lean_instInhabitedAttributeExtensionState_default;
v___x_4338_ = lean_box(0);
v___x_4339_ = 0;
v___x_4340_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_4337_, v___x_4334_, v_env_4333_, v_asyncMode_4336_, v___x_4338_, v___x_4339_);
v_map_4341_ = lean_ctor_get(v___x_4340_, 1);
lean_inc_ref(v_map_4341_);
lean_dec(v___x_4340_);
v_buckets_4342_ = lean_ctor_get(v_map_4341_, 1);
lean_inc_ref(v_buckets_4342_);
lean_dec_ref(v_map_4341_);
v___x_4343_ = lean_box(0);
v___x_4344_ = lean_unsigned_to_nat(0u);
v___x_4345_ = lean_array_get_size(v_buckets_4342_);
v___x_4346_ = lean_nat_dec_lt(v___x_4344_, v___x_4345_);
if (v___x_4346_ == 0)
{
lean_dec_ref(v_buckets_4342_);
return v___x_4343_;
}
else
{
size_t v___x_4347_; size_t v___x_4348_; lean_object* v___x_4349_; 
v___x_4347_ = ((size_t)0ULL);
v___x_4348_ = lean_usize_of_nat(v___x_4345_);
v___x_4349_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_getBuiltinAttributeNames_spec__1(v_buckets_4342_, v___x_4347_, v___x_4348_, v___x_4343_);
lean_dec_ref(v_buckets_4342_);
return v___x_4349_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAttributeImpl(lean_object* v_env_4350_, lean_object* v_attrName_4351_){
_start:
{
lean_object* v___x_4352_; lean_object* v_toEnvExtension_4353_; lean_object* v_asyncMode_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; uint8_t v___x_4357_; lean_object* v___x_4358_; lean_object* v_map_4359_; lean_object* v___x_4360_; 
v___x_4352_ = l_Lean_attributeExtension;
v_toEnvExtension_4353_ = lean_ctor_get(v___x_4352_, 0);
v_asyncMode_4354_ = lean_ctor_get(v_toEnvExtension_4353_, 2);
v___x_4355_ = l_Lean_instInhabitedAttributeExtensionState_default;
v___x_4356_ = lean_box(0);
v___x_4357_ = 0;
v___x_4358_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_4355_, v___x_4352_, v_env_4350_, v_asyncMode_4354_, v___x_4356_, v___x_4357_);
v_map_4359_ = lean_ctor_get(v___x_4358_, 1);
lean_inc_ref(v_map_4359_);
lean_dec(v___x_4358_);
v___x_4360_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_mkAttributeImplOfEntry_spec__0___redArg(v_map_4359_, v_attrName_4351_);
lean_dec_ref(v_map_4359_);
if (lean_obj_tag(v___x_4360_) == 0)
{
lean_object* v___x_4361_; uint8_t v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; 
v___x_4361_ = ((lean_object*)(l_Lean_getBuiltinAttributeImpl___closed__0));
v___x_4362_ = 1;
v___x_4363_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4351_, v___x_4362_);
v___x_4364_ = lean_string_append(v___x_4361_, v___x_4363_);
lean_dec_ref(v___x_4363_);
v___x_4365_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___redArg___closed__4));
v___x_4366_ = lean_string_append(v___x_4364_, v___x_4365_);
v___x_4367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4367_, 0, v___x_4366_);
return v___x_4367_;
}
else
{
lean_object* v_val_4368_; lean_object* v___x_4370_; uint8_t v_isShared_4371_; uint8_t v_isSharedCheck_4375_; 
lean_dec(v_attrName_4351_);
v_val_4368_ = lean_ctor_get(v___x_4360_, 0);
v_isSharedCheck_4375_ = !lean_is_exclusive(v___x_4360_);
if (v_isSharedCheck_4375_ == 0)
{
v___x_4370_ = v___x_4360_;
v_isShared_4371_ = v_isSharedCheck_4375_;
goto v_resetjp_4369_;
}
else
{
lean_inc(v_val_4368_);
lean_dec(v___x_4360_);
v___x_4370_ = lean_box(0);
v_isShared_4371_ = v_isSharedCheck_4375_;
goto v_resetjp_4369_;
}
v_resetjp_4369_:
{
lean_object* v___x_4373_; 
if (v_isShared_4371_ == 0)
{
v___x_4373_ = v___x_4370_;
goto v_reusejp_4372_;
}
else
{
lean_object* v_reuseFailAlloc_4374_; 
v_reuseFailAlloc_4374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4374_, 0, v_val_4368_);
v___x_4373_ = v_reuseFailAlloc_4374_;
goto v_reusejp_4372_;
}
v_reusejp_4372_:
{
return v___x_4373_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___lam__0(lean_object* v_addEntryFn_4376_, lean_object* v___x_4377_, lean_object* v_s_4378_){
_start:
{
lean_object* v_importedEntries_4379_; lean_object* v_state_4380_; lean_object* v___x_4382_; uint8_t v_isShared_4383_; uint8_t v_isSharedCheck_4388_; 
v_importedEntries_4379_ = lean_ctor_get(v_s_4378_, 0);
v_state_4380_ = lean_ctor_get(v_s_4378_, 1);
v_isSharedCheck_4388_ = !lean_is_exclusive(v_s_4378_);
if (v_isSharedCheck_4388_ == 0)
{
v___x_4382_ = v_s_4378_;
v_isShared_4383_ = v_isSharedCheck_4388_;
goto v_resetjp_4381_;
}
else
{
lean_inc(v_state_4380_);
lean_inc(v_importedEntries_4379_);
lean_dec(v_s_4378_);
v___x_4382_ = lean_box(0);
v_isShared_4383_ = v_isSharedCheck_4388_;
goto v_resetjp_4381_;
}
v_resetjp_4381_:
{
lean_object* v_state_4384_; lean_object* v___x_4386_; 
v_state_4384_ = lean_apply_2(v_addEntryFn_4376_, v_state_4380_, v___x_4377_);
if (v_isShared_4383_ == 0)
{
lean_ctor_set(v___x_4382_, 1, v_state_4384_);
v___x_4386_ = v___x_4382_;
goto v_reusejp_4385_;
}
else
{
lean_object* v_reuseFailAlloc_4387_; 
v_reuseFailAlloc_4387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4387_, 0, v_importedEntries_4379_);
lean_ctor_set(v_reuseFailAlloc_4387_, 1, v_state_4384_);
v___x_4386_ = v_reuseFailAlloc_4387_;
goto v_reusejp_4385_;
}
v_reusejp_4385_:
{
return v___x_4386_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder(lean_object* v_env_4389_, lean_object* v_builderId_4390_, lean_object* v_ref_4391_, lean_object* v_args_4392_){
_start:
{
lean_object* v_entry_4394_; lean_object* v___x_4395_; 
v_entry_4394_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_entry_4394_, 0, v_builderId_4390_);
lean_ctor_set(v_entry_4394_, 1, v_ref_4391_);
lean_ctor_set(v_entry_4394_, 2, v_args_4392_);
lean_inc_ref(v_entry_4394_);
v___x_4395_ = l_Lean_mkAttributeImplOfEntry(v_entry_4394_);
if (lean_obj_tag(v___x_4395_) == 0)
{
lean_object* v_a_4396_; lean_object* v___x_4398_; uint8_t v_isShared_4399_; uint8_t v_isSharedCheck_4430_; 
v_a_4396_ = lean_ctor_get(v___x_4395_, 0);
v_isSharedCheck_4430_ = !lean_is_exclusive(v___x_4395_);
if (v_isSharedCheck_4430_ == 0)
{
v___x_4398_ = v___x_4395_;
v_isShared_4399_ = v_isSharedCheck_4430_;
goto v_resetjp_4397_;
}
else
{
lean_inc(v_a_4396_);
lean_dec(v___x_4395_);
v___x_4398_ = lean_box(0);
v_isShared_4399_ = v_isSharedCheck_4430_;
goto v_resetjp_4397_;
}
v_resetjp_4397_:
{
lean_object* v_toAttributeImplCore_4400_; lean_object* v_name_4401_; uint8_t v___x_4402_; 
v_toAttributeImplCore_4400_ = lean_ctor_get(v_a_4396_, 0);
v_name_4401_ = lean_ctor_get(v_toAttributeImplCore_4400_, 1);
lean_inc_ref(v_env_4389_);
v___x_4402_ = l_Lean_isAttribute(v_env_4389_, v_name_4401_);
if (v___x_4402_ == 0)
{
lean_object* v___x_4403_; lean_object* v_toEnvExtension_4404_; lean_object* v_addEntryFn_4405_; lean_object* v_asyncMode_4406_; uint8_t v_logWrites_4407_; lean_object* v___x_4408_; lean_object* v___f_4409_; lean_object* v___x_4410_; uint8_t v___x_4411_; 
v___x_4403_ = l_Lean_attributeExtension;
v_toEnvExtension_4404_ = lean_ctor_get(v___x_4403_, 0);
v_addEntryFn_4405_ = lean_ctor_get(v___x_4403_, 3);
v_asyncMode_4406_ = lean_ctor_get(v_toEnvExtension_4404_, 2);
v_logWrites_4407_ = lean_ctor_get_uint8(v_toEnvExtension_4404_, sizeof(void*)*6);
v___x_4408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4408_, 0, v_entry_4394_);
lean_ctor_set(v___x_4408_, 1, v_a_4396_);
lean_inc(v_addEntryFn_4405_);
v___f_4409_ = lean_alloc_closure((void*)(l_Lean_registerAttributeOfBuilder___lam__0), 3, 2);
lean_closure_set(v___f_4409_, 0, v_addEntryFn_4405_);
lean_closure_set(v___f_4409_, 1, v___x_4408_);
v___x_4410_ = lean_box(0);
v___x_4411_ = 1;
if (v_logWrites_4407_ == 0)
{
lean_object* v___x_4412_; lean_object* v___x_4414_; 
lean_inc_ref(v_toEnvExtension_4404_);
v___x_4412_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4404_, v_env_4389_, v___f_4409_, v_asyncMode_4406_, v___x_4410_, v___x_4411_);
if (v_isShared_4399_ == 0)
{
lean_ctor_set(v___x_4398_, 0, v___x_4412_);
v___x_4414_ = v___x_4398_;
goto v_reusejp_4413_;
}
else
{
lean_object* v_reuseFailAlloc_4415_; 
v_reuseFailAlloc_4415_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4415_, 0, v___x_4412_);
v___x_4414_ = v_reuseFailAlloc_4415_;
goto v_reusejp_4413_;
}
v_reusejp_4413_:
{
return v___x_4414_;
}
}
else
{
lean_object* v___x_4416_; lean_object* v___x_4417_; lean_object* v___x_4419_; 
lean_inc_ref_n(v_toEnvExtension_4404_, 2);
v___x_4416_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4404_, v_env_4389_);
lean_dec_ref(v_env_4389_);
v___x_4417_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4404_, v___x_4416_, v___f_4409_, v_asyncMode_4406_, v___x_4410_, v___x_4411_);
if (v_isShared_4399_ == 0)
{
lean_ctor_set(v___x_4398_, 0, v___x_4417_);
v___x_4419_ = v___x_4398_;
goto v_reusejp_4418_;
}
else
{
lean_object* v_reuseFailAlloc_4420_; 
v_reuseFailAlloc_4420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4420_, 0, v___x_4417_);
v___x_4419_ = v_reuseFailAlloc_4420_;
goto v_reusejp_4418_;
}
v_reusejp_4418_:
{
return v___x_4419_;
}
}
}
else
{
lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4428_; 
lean_inc(v_name_4401_);
lean_dec(v_a_4396_);
lean_dec_ref_known(v_entry_4394_, 3);
lean_dec_ref(v_env_4389_);
v___x_4421_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__2));
v___x_4422_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_4401_, v___x_4402_);
v___x_4423_ = lean_string_append(v___x_4421_, v___x_4422_);
lean_dec_ref(v___x_4422_);
v___x_4424_ = ((lean_object*)(l_Lean_registerBuiltinAttribute___closed__3));
v___x_4425_ = lean_string_append(v___x_4423_, v___x_4424_);
v___x_4426_ = lean_mk_io_user_error(v___x_4425_);
if (v_isShared_4399_ == 0)
{
lean_ctor_set_tag(v___x_4398_, 1);
lean_ctor_set(v___x_4398_, 0, v___x_4426_);
v___x_4428_ = v___x_4398_;
goto v_reusejp_4427_;
}
else
{
lean_object* v_reuseFailAlloc_4429_; 
v_reuseFailAlloc_4429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4429_, 0, v___x_4426_);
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
else
{
lean_object* v_a_4431_; lean_object* v___x_4433_; uint8_t v_isShared_4434_; uint8_t v_isSharedCheck_4438_; 
lean_dec_ref_known(v_entry_4394_, 3);
lean_dec_ref(v_env_4389_);
v_a_4431_ = lean_ctor_get(v___x_4395_, 0);
v_isSharedCheck_4438_ = !lean_is_exclusive(v___x_4395_);
if (v_isSharedCheck_4438_ == 0)
{
v___x_4433_ = v___x_4395_;
v_isShared_4434_ = v_isSharedCheck_4438_;
goto v_resetjp_4432_;
}
else
{
lean_inc(v_a_4431_);
lean_dec(v___x_4395_);
v___x_4433_ = lean_box(0);
v_isShared_4434_ = v_isSharedCheck_4438_;
goto v_resetjp_4432_;
}
v_resetjp_4432_:
{
lean_object* v___x_4436_; 
if (v_isShared_4434_ == 0)
{
v___x_4436_ = v___x_4433_;
goto v_reusejp_4435_;
}
else
{
lean_object* v_reuseFailAlloc_4437_; 
v_reuseFailAlloc_4437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4437_, 0, v_a_4431_);
v___x_4436_ = v_reuseFailAlloc_4437_;
goto v_reusejp_4435_;
}
v_reusejp_4435_:
{
return v___x_4436_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerAttributeOfBuilder___boxed(lean_object* v_env_4439_, lean_object* v_builderId_4440_, lean_object* v_ref_4441_, lean_object* v_args_4442_, lean_object* v_a_4443_){
_start:
{
lean_object* v_res_4444_; 
v_res_4444_ = l_Lean_registerAttributeOfBuilder(v_env_4439_, v_builderId_4440_, v_ref_4441_, v_args_4442_);
return v_res_4444_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(lean_object* v_x_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_){
_start:
{
if (lean_obj_tag(v_x_4445_) == 0)
{
lean_object* v_a_4449_; lean_object* v___x_4450_; lean_object* v___x_4451_; 
v_a_4449_ = lean_ctor_get(v_x_4445_, 0);
lean_inc(v_a_4449_);
lean_dec_ref_known(v_x_4445_, 1);
v___x_4450_ = l_Lean_stringToMessageData(v_a_4449_);
v___x_4451_ = l_Lean_throwError___at___00Lean_instInhabitedAttributeImpl_default_spec__0___redArg(v___x_4450_, v___y_4446_, v___y_4447_);
return v___x_4451_;
}
else
{
lean_object* v_a_4452_; lean_object* v___x_4454_; uint8_t v_isShared_4455_; uint8_t v_isSharedCheck_4459_; 
v_a_4452_ = lean_ctor_get(v_x_4445_, 0);
v_isSharedCheck_4459_ = !lean_is_exclusive(v_x_4445_);
if (v_isSharedCheck_4459_ == 0)
{
v___x_4454_ = v_x_4445_;
v_isShared_4455_ = v_isSharedCheck_4459_;
goto v_resetjp_4453_;
}
else
{
lean_inc(v_a_4452_);
lean_dec(v_x_4445_);
v___x_4454_ = lean_box(0);
v_isShared_4455_ = v_isSharedCheck_4459_;
goto v_resetjp_4453_;
}
v_resetjp_4453_:
{
lean_object* v___x_4457_; 
if (v_isShared_4455_ == 0)
{
lean_ctor_set_tag(v___x_4454_, 0);
v___x_4457_ = v___x_4454_;
goto v_reusejp_4456_;
}
else
{
lean_object* v_reuseFailAlloc_4458_; 
v_reuseFailAlloc_4458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4458_, 0, v_a_4452_);
v___x_4457_ = v_reuseFailAlloc_4458_;
goto v_reusejp_4456_;
}
v_reusejp_4456_:
{
return v___x_4457_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg___boxed(lean_object* v_x_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_){
_start:
{
lean_object* v_res_4464_; 
v_res_4464_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v_x_4460_, v___y_4461_, v___y_4462_);
lean_dec(v___y_4462_);
lean_dec_ref(v___y_4461_);
return v_res_4464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_add(lean_object* v_declName_4465_, lean_object* v_attrName_4466_, lean_object* v_stx_4467_, uint8_t v_kind_4468_, lean_object* v_a_4469_, lean_object* v_a_4470_){
_start:
{
lean_object* v___x_4472_; lean_object* v_env_4473_; lean_object* v___x_4474_; lean_object* v___x_4475_; 
v___x_4472_ = lean_st_ref_get(v_a_4470_);
v_env_4473_ = lean_ctor_get(v___x_4472_, 0);
lean_inc_ref(v_env_4473_);
lean_dec(v___x_4472_);
v___x_4474_ = l_Lean_getAttributeImpl(v_env_4473_, v_attrName_4466_);
v___x_4475_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v___x_4474_, v_a_4469_, v_a_4470_);
if (lean_obj_tag(v___x_4475_) == 0)
{
lean_object* v_a_4476_; lean_object* v_add_4477_; lean_object* v___x_4478_; lean_object* v___x_4479_; 
v_a_4476_ = lean_ctor_get(v___x_4475_, 0);
lean_inc(v_a_4476_);
lean_dec_ref_known(v___x_4475_, 1);
v_add_4477_ = lean_ctor_get(v_a_4476_, 1);
lean_inc_ref(v_add_4477_);
lean_dec(v_a_4476_);
v___x_4478_ = lean_box(v_kind_4468_);
lean_inc(v_a_4470_);
lean_inc_ref(v_a_4469_);
v___x_4479_ = lean_apply_6(v_add_4477_, v_declName_4465_, v_stx_4467_, v___x_4478_, v_a_4469_, v_a_4470_, lean_box(0));
return v___x_4479_;
}
else
{
lean_object* v_a_4480_; lean_object* v___x_4482_; uint8_t v_isShared_4483_; uint8_t v_isSharedCheck_4487_; 
lean_dec(v_stx_4467_);
lean_dec(v_declName_4465_);
v_a_4480_ = lean_ctor_get(v___x_4475_, 0);
v_isSharedCheck_4487_ = !lean_is_exclusive(v___x_4475_);
if (v_isSharedCheck_4487_ == 0)
{
v___x_4482_ = v___x_4475_;
v_isShared_4483_ = v_isSharedCheck_4487_;
goto v_resetjp_4481_;
}
else
{
lean_inc(v_a_4480_);
lean_dec(v___x_4475_);
v___x_4482_ = lean_box(0);
v_isShared_4483_ = v_isSharedCheck_4487_;
goto v_resetjp_4481_;
}
v_resetjp_4481_:
{
lean_object* v___x_4485_; 
if (v_isShared_4483_ == 0)
{
v___x_4485_ = v___x_4482_;
goto v_reusejp_4484_;
}
else
{
lean_object* v_reuseFailAlloc_4486_; 
v_reuseFailAlloc_4486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4486_, 0, v_a_4480_);
v___x_4485_ = v_reuseFailAlloc_4486_;
goto v_reusejp_4484_;
}
v_reusejp_4484_:
{
return v___x_4485_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_add___boxed(lean_object* v_declName_4488_, lean_object* v_attrName_4489_, lean_object* v_stx_4490_, lean_object* v_kind_4491_, lean_object* v_a_4492_, lean_object* v_a_4493_, lean_object* v_a_4494_){
_start:
{
uint8_t v_kind_boxed_4495_; lean_object* v_res_4496_; 
v_kind_boxed_4495_ = lean_unbox(v_kind_4491_);
v_res_4496_ = l_Lean_Attribute_add(v_declName_4488_, v_attrName_4489_, v_stx_4490_, v_kind_boxed_4495_, v_a_4492_, v_a_4493_);
lean_dec(v_a_4493_);
lean_dec_ref(v_a_4492_);
return v_res_4496_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(lean_object* v_00_u03b1_4497_, lean_object* v_x_4498_, lean_object* v___y_4499_, lean_object* v___y_4500_){
_start:
{
lean_object* v___x_4502_; 
v___x_4502_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v_x_4498_, v___y_4499_, v___y_4500_);
return v___x_4502_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___boxed(lean_object* v_00_u03b1_4503_, lean_object* v_x_4504_, lean_object* v___y_4505_, lean_object* v___y_4506_, lean_object* v___y_4507_){
_start:
{
lean_object* v_res_4508_; 
v_res_4508_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0(v_00_u03b1_4503_, v_x_4504_, v___y_4505_, v___y_4506_);
lean_dec(v___y_4506_);
lean_dec_ref(v___y_4505_);
return v_res_4508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Attribute_erase(lean_object* v_declName_4509_, lean_object* v_attrName_4510_, lean_object* v_a_4511_, lean_object* v_a_4512_){
_start:
{
lean_object* v___x_4514_; lean_object* v_env_4515_; lean_object* v___x_4516_; lean_object* v___x_4517_; 
v___x_4514_ = lean_st_ref_get(v_a_4512_);
v_env_4515_ = lean_ctor_get(v___x_4514_, 0);
lean_inc_ref(v_env_4515_);
lean_dec(v___x_4514_);
v___x_4516_ = l_Lean_getAttributeImpl(v_env_4515_, v_attrName_4510_);
v___x_4517_ = l_Lean_ofExcept___at___00Lean_Attribute_add_spec__0___redArg(v___x_4516_, v_a_4511_, v_a_4512_);
if (lean_obj_tag(v___x_4517_) == 0)
{
lean_object* v_a_4518_; lean_object* v_erase_4519_; lean_object* v___x_4520_; 
v_a_4518_ = lean_ctor_get(v___x_4517_, 0);
lean_inc(v_a_4518_);
lean_dec_ref_known(v___x_4517_, 1);
v_erase_4519_ = lean_ctor_get(v_a_4518_, 2);
lean_inc_ref(v_erase_4519_);
lean_dec(v_a_4518_);
lean_inc(v_a_4512_);
lean_inc_ref(v_a_4511_);
v___x_4520_ = lean_apply_4(v_erase_4519_, v_declName_4509_, v_a_4511_, v_a_4512_, lean_box(0));
return v___x_4520_;
}
else
{
lean_object* v_a_4521_; lean_object* v___x_4523_; uint8_t v_isShared_4524_; uint8_t v_isSharedCheck_4528_; 
lean_dec(v_declName_4509_);
v_a_4521_ = lean_ctor_get(v___x_4517_, 0);
v_isSharedCheck_4528_ = !lean_is_exclusive(v___x_4517_);
if (v_isSharedCheck_4528_ == 0)
{
v___x_4523_ = v___x_4517_;
v_isShared_4524_ = v_isSharedCheck_4528_;
goto v_resetjp_4522_;
}
else
{
lean_inc(v_a_4521_);
lean_dec(v___x_4517_);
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
LEAN_EXPORT lean_object* l_Lean_Attribute_erase___boxed(lean_object* v_declName_4529_, lean_object* v_attrName_4530_, lean_object* v_a_4531_, lean_object* v_a_4532_, lean_object* v_a_4533_){
_start:
{
lean_object* v_res_4534_; 
v_res_4534_ = l_Lean_Attribute_erase(v_declName_4529_, v_attrName_4530_, v_a_4531_, v_a_4532_);
lean_dec(v_a_4532_);
lean_dec_ref(v_a_4531_);
return v_res_4534_;
}
}
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___lam__0(lean_object* v___y_4535_, lean_object* v_ps_4536_){
_start:
{
lean_object* v_importedEntries_4537_; lean_object* v___x_4539_; uint8_t v_isShared_4540_; uint8_t v_isSharedCheck_4544_; 
v_importedEntries_4537_ = lean_ctor_get(v_ps_4536_, 0);
v_isSharedCheck_4544_ = !lean_is_exclusive(v_ps_4536_);
if (v_isSharedCheck_4544_ == 0)
{
lean_object* v_unused_4545_; 
v_unused_4545_ = lean_ctor_get(v_ps_4536_, 1);
lean_dec(v_unused_4545_);
v___x_4539_ = v_ps_4536_;
v_isShared_4540_ = v_isSharedCheck_4544_;
goto v_resetjp_4538_;
}
else
{
lean_inc(v_importedEntries_4537_);
lean_dec(v_ps_4536_);
v___x_4539_ = lean_box(0);
v_isShared_4540_ = v_isSharedCheck_4544_;
goto v_resetjp_4538_;
}
v_resetjp_4538_:
{
lean_object* v___x_4542_; 
if (v_isShared_4540_ == 0)
{
lean_ctor_set(v___x_4539_, 1, v___y_4535_);
v___x_4542_ = v___x_4539_;
goto v_reusejp_4541_;
}
else
{
lean_object* v_reuseFailAlloc_4543_; 
v_reuseFailAlloc_4543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4543_, 0, v_importedEntries_4537_);
lean_ctor_set(v_reuseFailAlloc_4543_, 1, v___y_4535_);
v___x_4542_ = v_reuseFailAlloc_4543_;
goto v_reusejp_4541_;
}
v_reusejp_4541_:
{
return v___x_4542_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(lean_object* v_x_4546_, lean_object* v_x_4547_){
_start:
{
if (lean_obj_tag(v_x_4547_) == 0)
{
return v_x_4546_;
}
else
{
lean_object* v_key_4548_; lean_object* v_value_4549_; lean_object* v_tail_4550_; lean_object* v_newEntries_4551_; lean_object* v_map_4552_; uint8_t v___x_4553_; 
v_key_4548_ = lean_ctor_get(v_x_4547_, 0);
lean_inc(v_key_4548_);
v_value_4549_ = lean_ctor_get(v_x_4547_, 1);
lean_inc(v_value_4549_);
v_tail_4550_ = lean_ctor_get(v_x_4547_, 2);
lean_inc(v_tail_4550_);
lean_dec_ref_known(v_x_4547_, 3);
v_newEntries_4551_ = lean_ctor_get(v_x_4546_, 0);
v_map_4552_ = lean_ctor_get(v_x_4546_, 1);
v___x_4553_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_registerBuiltinAttribute_spec__0___redArg(v_map_4552_, v_key_4548_);
if (v___x_4553_ == 0)
{
lean_object* v___x_4555_; uint8_t v_isShared_4556_; uint8_t v_isSharedCheck_4562_; 
lean_inc_ref(v_map_4552_);
lean_inc(v_newEntries_4551_);
v_isSharedCheck_4562_ = !lean_is_exclusive(v_x_4546_);
if (v_isSharedCheck_4562_ == 0)
{
lean_object* v_unused_4563_; lean_object* v_unused_4564_; 
v_unused_4563_ = lean_ctor_get(v_x_4546_, 1);
lean_dec(v_unused_4563_);
v_unused_4564_ = lean_ctor_get(v_x_4546_, 0);
lean_dec(v_unused_4564_);
v___x_4555_ = v_x_4546_;
v_isShared_4556_ = v_isSharedCheck_4562_;
goto v_resetjp_4554_;
}
else
{
lean_dec(v_x_4546_);
v___x_4555_ = lean_box(0);
v_isShared_4556_ = v_isSharedCheck_4562_;
goto v_resetjp_4554_;
}
v_resetjp_4554_:
{
lean_object* v___x_4557_; lean_object* v___x_4559_; 
v___x_4557_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_registerBuiltinAttribute_spec__1___redArg(v_map_4552_, v_key_4548_, v_value_4549_);
if (v_isShared_4556_ == 0)
{
lean_ctor_set(v___x_4555_, 1, v___x_4557_);
v___x_4559_ = v___x_4555_;
goto v_reusejp_4558_;
}
else
{
lean_object* v_reuseFailAlloc_4561_; 
v_reuseFailAlloc_4561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4561_, 0, v_newEntries_4551_);
lean_ctor_set(v_reuseFailAlloc_4561_, 1, v___x_4557_);
v___x_4559_ = v_reuseFailAlloc_4561_;
goto v_reusejp_4558_;
}
v_reusejp_4558_:
{
v_x_4546_ = v___x_4559_;
v_x_4547_ = v_tail_4550_;
goto _start;
}
}
}
else
{
lean_dec(v_value_4549_);
lean_dec(v_key_4548_);
v_x_4547_ = v_tail_4550_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(lean_object* v_as_4566_, size_t v_i_4567_, size_t v_stop_4568_, lean_object* v_b_4569_){
_start:
{
uint8_t v___x_4570_; 
v___x_4570_ = lean_usize_dec_eq(v_i_4567_, v_stop_4568_);
if (v___x_4570_ == 0)
{
lean_object* v___x_4571_; lean_object* v___x_4572_; size_t v___x_4573_; size_t v___x_4574_; 
v___x_4571_ = lean_array_uget_borrowed(v_as_4566_, v_i_4567_);
lean_inc(v___x_4571_);
v___x_4572_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_updateEnvAttributesImpl_spec__0(v_b_4569_, v___x_4571_);
v___x_4573_ = ((size_t)1ULL);
v___x_4574_ = lean_usize_add(v_i_4567_, v___x_4573_);
v_i_4567_ = v___x_4574_;
v_b_4569_ = v___x_4572_;
goto _start;
}
else
{
return v_b_4569_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1___boxed(lean_object* v_as_4576_, lean_object* v_i_4577_, lean_object* v_stop_4578_, lean_object* v_b_4579_){
_start:
{
size_t v_i_boxed_4580_; size_t v_stop_boxed_4581_; lean_object* v_res_4582_; 
v_i_boxed_4580_ = lean_unbox_usize(v_i_4577_);
lean_dec(v_i_4577_);
v_stop_boxed_4581_ = lean_unbox_usize(v_stop_4578_);
lean_dec(v_stop_4578_);
v_res_4582_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(v_as_4576_, v_i_boxed_4580_, v_stop_boxed_4581_, v_b_4579_);
lean_dec_ref(v_as_4576_);
return v_res_4582_;
}
}
LEAN_EXPORT lean_object* lean_update_env_attributes(lean_object* v_env_4583_){
_start:
{
lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v_toEnvExtension_4589_; lean_object* v_asyncMode_4590_; uint8_t v_logWrites_4591_; lean_object* v___y_4593_; lean_object* v_buckets_4602_; lean_object* v___x_4603_; uint8_t v___x_4604_; lean_object* v___x_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; uint8_t v___x_4608_; 
v___x_4585_ = l_Lean_instInhabitedAttributeExtensionState_default;
v___x_4586_ = l_Lean_attributeMapRef;
v___x_4587_ = lean_st_ref_get(v___x_4586_);
v___x_4588_ = l_Lean_attributeExtension;
v_toEnvExtension_4589_ = lean_ctor_get(v___x_4588_, 0);
v_asyncMode_4590_ = lean_ctor_get(v_toEnvExtension_4589_, 2);
v_logWrites_4591_ = lean_ctor_get_uint8(v_toEnvExtension_4589_, sizeof(void*)*6);
v_buckets_4602_ = lean_ctor_get(v___x_4587_, 1);
lean_inc_ref(v_buckets_4602_);
lean_dec(v___x_4587_);
v___x_4603_ = lean_box(0);
v___x_4604_ = 0;
lean_inc_ref(v_env_4583_);
v___x_4605_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_4585_, v___x_4588_, v_env_4583_, v_asyncMode_4590_, v___x_4603_, v___x_4604_);
v___x_4606_ = lean_unsigned_to_nat(0u);
v___x_4607_ = lean_array_get_size(v_buckets_4602_);
v___x_4608_ = lean_nat_dec_lt(v___x_4606_, v___x_4607_);
if (v___x_4608_ == 0)
{
lean_dec_ref(v_buckets_4602_);
v___y_4593_ = v___x_4605_;
goto v___jp_4592_;
}
else
{
size_t v___x_4609_; size_t v___x_4610_; lean_object* v___x_4611_; 
v___x_4609_ = ((size_t)0ULL);
v___x_4610_ = lean_usize_of_nat(v___x_4607_);
v___x_4611_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_updateEnvAttributesImpl_spec__1(v_buckets_4602_, v___x_4609_, v___x_4610_, v___x_4605_);
lean_dec_ref(v_buckets_4602_);
v___y_4593_ = v___x_4611_;
goto v___jp_4592_;
}
v___jp_4592_:
{
lean_object* v___f_4594_; lean_object* v___x_4595_; uint8_t v___x_4596_; 
v___f_4594_ = lean_alloc_closure((void*)(l_Lean_updateEnvAttributesImpl___lam__0), 2, 1);
lean_closure_set(v___f_4594_, 0, v___y_4593_);
v___x_4595_ = lean_box(0);
v___x_4596_ = 1;
if (v_logWrites_4591_ == 0)
{
lean_object* v___x_4597_; lean_object* v___x_4598_; 
lean_inc_ref(v_toEnvExtension_4589_);
v___x_4597_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4589_, v_env_4583_, v___f_4594_, v_asyncMode_4590_, v___x_4595_, v___x_4596_);
v___x_4598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4598_, 0, v___x_4597_);
return v___x_4598_;
}
else
{
lean_object* v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; 
lean_inc_ref_n(v_toEnvExtension_4589_, 2);
v___x_4599_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4589_, v_env_4583_);
lean_dec_ref(v_env_4583_);
v___x_4600_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4589_, v___x_4599_, v___f_4594_, v_asyncMode_4590_, v___x_4595_, v___x_4596_);
v___x_4601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4601_, 0, v___x_4600_);
return v___x_4601_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_updateEnvAttributesImpl___boxed(lean_object* v_env_4612_, lean_object* v_a_4613_){
_start:
{
lean_object* v_res_4614_; 
v_res_4614_ = lean_update_env_attributes(v_env_4612_);
return v_res_4614_;
}
}
LEAN_EXPORT lean_object* lean_get_num_attributes(){
_start:
{
lean_object* v___x_4616_; lean_object* v___x_4617_; lean_object* v_size_4618_; lean_object* v___x_4619_; 
v___x_4616_ = l_Lean_attributeMapRef;
v___x_4617_ = lean_st_ref_get(v___x_4616_);
v_size_4618_ = lean_ctor_get(v___x_4617_, 0);
lean_inc(v_size_4618_);
lean_dec(v___x_4617_);
v___x_4619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4619_, 0, v_size_4618_);
return v___x_4619_;
}
}
LEAN_EXPORT lean_object* l_Lean_getNumBuiltinAttributesImpl___boxed(lean_object* v_a_4620_){
_start:
{
lean_object* v_res_4621_; 
v_res_4621_ = lean_get_num_attributes();
return v_res_4621_;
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
