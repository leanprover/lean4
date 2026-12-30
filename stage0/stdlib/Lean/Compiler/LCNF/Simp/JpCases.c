// Lean compiler output
// Module: Lean.Compiler.LCNF.Simp.JpCases
// Imports: public import Lean.Compiler.LCNF.DependsOn public import Lean.Compiler.LCNF.Internalize public import Lean.Compiler.LCNF.Simp.DiscrM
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_Lean_Compiler_LCNF_instInhabitedCases_default__1___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_DiscrM_0__Lean_Compiler_LCNF_Simp_withDiscrCtorImp_updateCtx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_findCtor_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_CtorInfo_getName(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeParam(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Internalize_internalizeCode(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_attachCodeDecls___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxJpDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instSingletonFVarIdFVarIdSet___lam__0(lean_object*);
uint8_t l_Lean_Compiler_LCNF_Code_dependsOn(uint8_t, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t l_Lean_Compiler_LCNF_CodeDecl_dependsOn(uint8_t, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Cases_getCtorNames___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getConfig___redArg(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_findCtorName_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_isJpCases_x3f_go_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_isJpCases_x3f_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_isJpCases_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_isJpCases_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isJpCases_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isJpCases_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isJpCases_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isJpCases_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo_default;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__1_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__1_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__2_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0___closed__0;
static lean_once_cell_t l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0___closed__1;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Compiler.LCNF.Simp.JpCases"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 85, .m_capacity = 85, .m_length = 84, .m_data = "_private.Lean.Compiler.LCNF.Simp.JpCases.0.Lean.Compiler.LCNF.Simp.extractJpCases.go"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__3(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__0(size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__1(size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__0;
static const lean_array_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "_jp"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__2_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(89, 69, 15, 56, 172, 246, 212, 179)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___boxed(lean_object**);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___closed__0;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpNewArgs(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpNewArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases___closed__0_value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases___closed__0_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f___closed__0_value)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__0;
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__1;
static const lean_string_object l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__2_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__3 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = " ↦ "};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "jpCases"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__3_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(5, 122, 96, 221, 209, 205, 68, 156)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__3_value_aux_1),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(12, 92, 220, 8, 204, 108, 198, 7)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__3_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__4_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__5_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__6;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "candidates"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__7_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__7_value)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__8_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__8_value)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Simp"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(65, 104, 221, 94, 203, 189, 176, 167)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "JpCases"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(36, 200, 62, 252, 228, 198, 151, 109)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(5, 181, 89, 208, 84, 141, 174, 108)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(80, 114, 224, 6, 181, 131, 133, 238)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(202, 91, 150, 74, 170, 27, 158, 82)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(139, 85, 119, 190, 56, 191, 107, 84)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(58, 95, 208, 21, 155, 197, 36, 224)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(179, 99, 113, 108, 82, 177, 202, 32)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(158, 149, 154, 42, 73, 148, 172, 49)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(92, 98, 9, 182, 57, 248, 25, 88)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(61, 117, 18, 175, 69, 86, 64, 169)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(53, 8, 88, 168, 116, 51, 112, 53)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(96, 128, 156, 153, 203, 13, 202, 211)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)(((size_t)(862626027) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(79, 69, 117, 196, 237, 244, 183, 219)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(4, 169, 91, 210, 237, 254, 196, 180)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(144, 70, 154, 134, 24, 16, 151, 30)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 209, 167, 183, 214, 28, 157, 252)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_isJpCases_x3f_go_spec__0(lean_object* v_cases_1_, lean_object* v_as_2_, lean_object* v_j_3_){
_start:
{
lean_object* v___x_4_; uint8_t v___x_5_; 
v___x_4_ = lean_array_get_size(v_as_2_);
v___x_5_ = lean_nat_dec_lt(v_j_3_, v___x_4_);
if (v___x_5_ == 0)
{
lean_object* v___x_6_; 
lean_dec(v_j_3_);
v___x_6_ = lean_box(0);
return v___x_6_;
}
else
{
lean_object* v_discr_7_; lean_object* v___x_8_; lean_object* v_fvarId_9_; uint8_t v___x_10_; 
v_discr_7_ = lean_ctor_get(v_cases_1_, 2);
v___x_8_ = lean_array_fget_borrowed(v_as_2_, v_j_3_);
v_fvarId_9_ = lean_ctor_get(v___x_8_, 0);
v___x_10_ = l_Lean_instBEqFVarId_beq(v_discr_7_, v_fvarId_9_);
if (v___x_10_ == 0)
{
lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_11_ = lean_unsigned_to_nat(1u);
v___x_12_ = lean_nat_add(v_j_3_, v___x_11_);
lean_dec(v_j_3_);
v_j_3_ = v___x_12_;
goto _start;
}
else
{
lean_object* v___x_14_; 
v___x_14_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_14_, 0, v_j_3_);
return v___x_14_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_isJpCases_x3f_go_spec__0___boxed(lean_object* v_cases_15_, lean_object* v_as_16_, lean_object* v_j_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_isJpCases_x3f_go_spec__0(v_cases_15_, v_as_16_, v_j_17_);
lean_dec_ref(v_as_16_);
lean_dec_ref(v_cases_15_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_isJpCases_x3f_go(lean_object* v_decl_19_, lean_object* v_small_20_, lean_object* v_code_21_, lean_object* v_prefixSize_22_){
_start:
{
uint8_t v___x_23_; 
v___x_23_ = lean_nat_dec_lt(v_small_20_, v_prefixSize_22_);
if (v___x_23_ == 0)
{
switch(lean_ptr_tag(v_code_21_))
{
case 0:
{
lean_object* v_k_24_; lean_object* v___x_25_; lean_object* v___x_26_; 
v_k_24_ = lean_ctor_get(v_code_21_, 1);
v___x_25_ = lean_unsigned_to_nat(1u);
v___x_26_ = lean_nat_add(v_prefixSize_22_, v___x_25_);
lean_dec(v_prefixSize_22_);
v_code_21_ = v_k_24_;
v_prefixSize_22_ = v___x_26_;
goto _start;
}
case 4:
{
lean_object* v_cases_28_; lean_object* v_params_29_; lean_object* v___x_30_; lean_object* v___x_31_; 
lean_dec(v_prefixSize_22_);
v_cases_28_ = lean_ctor_get(v_code_21_, 0);
v_params_29_ = lean_ctor_get(v_decl_19_, 2);
v___x_30_ = lean_unsigned_to_nat(0u);
v___x_31_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_isJpCases_x3f_go_spec__0(v_cases_28_, v_params_29_, v___x_30_);
return v___x_31_;
}
default: 
{
lean_object* v___x_32_; 
lean_dec(v_prefixSize_22_);
v___x_32_ = lean_box(0);
return v___x_32_;
}
}
}
else
{
lean_object* v___x_33_; 
lean_dec(v_prefixSize_22_);
v___x_33_ = lean_box(0);
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_isJpCases_x3f_go___boxed(lean_object* v_decl_34_, lean_object* v_small_35_, lean_object* v_code_36_, lean_object* v_prefixSize_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_isJpCases_x3f_go(v_decl_34_, v_small_35_, v_code_36_, v_prefixSize_37_);
lean_dec_ref(v_code_36_);
lean_dec(v_small_35_);
lean_dec_ref(v_decl_34_);
return v_res_38_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isJpCases_x3f___redArg(lean_object* v_decl_39_, lean_object* v_a_40_){
_start:
{
lean_object* v_params_42_; lean_object* v_value_43_; lean_object* v___x_44_; lean_object* v___x_45_; uint8_t v___x_46_; 
v_params_42_ = lean_ctor_get(v_decl_39_, 2);
v_value_43_ = lean_ctor_get(v_decl_39_, 4);
v___x_44_ = lean_array_get_size(v_params_42_);
v___x_45_ = lean_unsigned_to_nat(0u);
v___x_46_ = lean_nat_dec_eq(v___x_44_, v___x_45_);
if (v___x_46_ == 0)
{
lean_object* v___y_47_; uint8_t v___y_48_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_40_);
v___y_47_ = _res.v0;
v___y_48_ = _res.v1;
}
if (v___y_48_ == 0)
{
lean_object* v_smallThreshold_49_; lean_object* v___x_50_; uint8_t v_tag_51_; 
v_smallThreshold_49_ = lean_ctor_get(v___y_47_, 0);
lean_inc(v_smallThreshold_49_);
lean_dec(v___y_47_);
v___x_50_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_isJpCases_x3f_go(v_decl_39_, v_smallThreshold_49_, v_value_43_, v___x_45_);
lean_dec(v_smallThreshold_49_);
v_tag_51_ = 0;
struct lean_results_1 _res = {v___x_50_, v_tag_51_};
return _res;
}
else
{
uint8_t v_tag_52_; 
v_tag_52_ = 1;
struct lean_results_1 _res = {v___y_47_, v_tag_52_};
return _res;
}
}
else
{
lean_object* v___x_53_; uint8_t v_tag_54_; 
v___x_53_ = lean_box(0);
v_tag_54_ = 0;
struct lean_results_1 _res = {v___x_53_, v_tag_54_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isJpCases_x3f___redArg___boxed(lean_object* v_decl_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isJpCases_x3f___redArg(v_decl_55_, v_a_56_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec_ref(v_a_56_);
lean_dec_ref(v_decl_55_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isJpCases_x3f(lean_object* v_decl_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_isJpCases_x3f___redArg(v_decl_59_, v_a_60_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isJpCases_x3f___boxed(lean_object* v_decl_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
lean_object* v_res_73_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isJpCases_x3f(v_decl_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_);
v_res_73_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_73_, 0, _res.v0);
}
lean_dec(v_a_71_);
lean_dec_ref(v_a_70_);
lean_dec(v_a_69_);
lean_dec_ref(v_a_68_);
lean_dec_ref(v_decl_67_);
return v_res_73_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo_default___closed__0(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_74_ = l_Lean_NameSet_empty;
v___x_75_ = lean_unsigned_to_nat(0u);
v___x_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
lean_ctor_set(v___x_76_, 1, v___x_74_);
return v___x_76_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo_default(void){
_start:
{
lean_object* v___x_77_; 
v___x_77_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo_default___closed__0, &l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo_default___closed__0_once, _init_l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo_default___closed__0);
return v___x_77_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo(void){
_start:
{
lean_object* v___x_78_; 
v___x_78_ = l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo_default;
return v___x_78_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0(lean_object* v_init_90_, lean_object* v_x_91_){
_start:
{
if (!lean_is_scalar(v_x_91_))
{
lean_object* v_v_92_; lean_object* v_l_93_; lean_object* v_r_94_; lean_object* v___x_95_; 
v_v_92_ = lean_ctor_get(v_x_91_, 2);
v_l_93_ = lean_ctor_get(v_x_91_, 3);
v_r_94_ = lean_ctor_get(v_x_91_, 4);
v___x_95_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0(v_init_90_, v_l_93_);
if (lean_ptr_tag(v___x_95_) == 0)
{
return v___x_95_;
}
else
{
lean_object* v_ctorNames_96_; 
lean_dec_ref_known(v___x_95_, 1);
v_ctorNames_96_ = lean_ctor_get(v_v_92_, 1);
if (!lean_is_scalar(v_ctorNames_96_))
{
lean_object* v___x_97_; 
v___x_97_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__2));
return v___x_97_;
}
else
{
lean_object* v___x_98_; 
v___x_98_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__3));
v_init_90_ = v___x_98_;
v_x_91_ = v_r_94_;
goto _start;
}
}
}
else
{
lean_object* v___x_100_; 
v___x_100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_100_, 0, v_init_90_);
return v___x_100_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___boxed(lean_object* v_init_101_, lean_object* v_x_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0(v_init_101_, v_x_102_);
lean_dec(v_x_102_);
return v_res_103_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate(lean_object* v_info_104_){
_start:
{
lean_object* v___y_106_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v_a_113_; 
v___x_111_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__3));
v___x_112_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0(v___x_111_, v_info_104_);
v_a_113_ = lean_ctor_get(v___x_112_, 0);
lean_inc(v_a_113_);
lean_dec_ref(v___x_112_);
v___y_106_ = v_a_113_;
goto v___jp_105_;
v___jp_105_:
{
lean_object* v_fst_107_; 
v_fst_107_ = lean_ctor_get(v___y_106_, 0);
lean_inc(v_fst_107_);
lean_dec_ref(v___y_106_);
if (!lean_is_scalar(v_fst_107_))
{
lean_object* v_val_109_; uint8_t v___x_110_; 
v_val_109_ = lean_ctor_get(v_fst_107_, 0);
lean_inc(v_val_109_);
lean_dec_ref_known(v_fst_107_, 1);
v___x_110_ = lean_unbox(v_val_109_);
lean_dec(v_val_109_);
return v___x_110_;
}
else
{
uint8_t v___x_108_; 
v___x_108_ = 0;
return v___x_108_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate___boxed(lean_object* v_info_114_){
_start:
{
uint8_t v_res_115_; lean_object* v_r_116_; 
v_res_115_ = l_Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate(v_info_114_);
lean_dec(v_info_114_);
v_r_116_ = lean_box(v_res_115_);
return v_r_116_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0___redArg(lean_object* v_t_117_, lean_object* v_k_118_){
_start:
{
if (!lean_is_scalar(v_t_117_))
{
lean_object* v_k_119_; lean_object* v_v_120_; lean_object* v_l_121_; lean_object* v_r_122_; uint8_t v___x_123_; 
v_k_119_ = lean_ctor_get(v_t_117_, 1);
v_v_120_ = lean_ctor_get(v_t_117_, 2);
v_l_121_ = lean_ctor_get(v_t_117_, 3);
v_r_122_ = lean_ctor_get(v_t_117_, 4);
v___x_123_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_118_, v_k_119_);
switch(v___x_123_)
{
case 0:
{
v_t_117_ = v_l_121_;
goto _start;
}
case 1:
{
lean_object* v___x_125_; 
lean_inc(v_v_120_);
v___x_125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_125_, 0, v_v_120_);
return v___x_125_;
}
case 2:
{
v_t_117_ = v_r_122_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_127_; 
v___x_127_ = lean_box(0);
return v___x_127_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0___redArg___boxed(lean_object* v_t_128_, lean_object* v_k_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0___redArg(v_t_128_, v_k_129_);
lean_dec(v_k_129_);
lean_dec(v_t_128_);
return v_res_130_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go(lean_object* v_code_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
switch(lean_ptr_tag(v_code_131_))
{
case 0:
{
lean_object* v_k_139_; 
v_k_139_ = lean_ctor_get(v_code_131_, 1);
lean_inc_ref(v_k_139_);
lean_dec_ref_known(v_code_131_, 2);
v_code_131_ = v_k_139_;
goto _start;
}
case 1:
{
lean_object* v_decl_142_; lean_object* v_k_143_; lean_object* v_value_144_; lean_object* v___y_145_; uint8_t v___y_146_; 
v_decl_142_ = lean_ctor_get(v_code_131_, 0);
lean_inc_ref(v_decl_142_);
v_k_143_ = lean_ctor_get(v_code_131_, 1);
lean_inc_ref(v_k_143_);
lean_dec_ref_known(v_code_131_, 2);
v_value_144_ = lean_ctor_get(v_decl_142_, 4);
lean_inc_ref(v_value_144_);
lean_dec_ref(v_decl_142_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go(v_value_144_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
v___y_145_ = _res.v0;
v___y_146_ = _res.v1;
}
if (v___y_146_ == 0)
{
lean_dec(v___y_145_);
v_code_131_ = v_k_143_;
goto _start;
}
else
{
lean_dec_ref(v_k_143_);
struct lean_results_1 _res = {v___y_145_, v___y_146_};
return _res;
}
}
case 2:
{
lean_object* v_decl_149_; lean_object* v_k_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_178_; 
v_decl_149_ = lean_ctor_get(v_code_131_, 0);
v_k_150_ = lean_ctor_get(v_code_131_, 1);
v_isSharedCheck_178_ = !lean_is_exclusive(v_code_131_);
if (v_isSharedCheck_178_ == 0)
{
v___x_152_ = v_code_131_;
v_isShared_153_ = v_isSharedCheck_178_;
goto v_resetjp_151_;
}
else
{
lean_inc(v_k_150_);
lean_inc(v_decl_149_);
lean_dec(v_code_131_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_178_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
lean_object* v___y_155_; lean_object* v___y_156_; lean_object* v___y_157_; lean_object* v___y_158_; lean_object* v___y_159_; lean_object* v___y_160_; lean_object* v___y_166_; uint8_t v___y_167_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isJpCases_x3f___redArg(v_decl_149_, v_a_134_);
v___y_166_ = _res.v0;
v___y_167_ = _res.v1;
}
if (v___y_167_ == 0)
{
if (lean_obj_tag(v___y_166_) == 1)
{
lean_object* v_val_168_; lean_object* v___x_169_; lean_object* v_fvarId_170_; lean_object* v___x_171_; lean_object* v___x_173_; 
v_val_168_ = lean_ctor_get(v___y_166_, 0);
lean_inc(v_val_168_);
lean_dec_ref_known(v___y_166_, 1);
v___x_169_ = lean_st_ref_take(v_a_132_);
v_fvarId_170_ = lean_ctor_get(v_decl_149_, 0);
v___x_171_ = l_Lean_NameSet_empty;
if (v_isShared_153_ == 0)
{
lean_ctor_set_tag(v___x_152_, 0);
lean_ctor_set(v___x_152_, 1, v___x_171_);
lean_ctor_set(v___x_152_, 0, v_val_168_);
v___x_173_ = v___x_152_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v_val_168_);
lean_ctor_set(v_reuseFailAlloc_176_, 1, v___x_171_);
v___x_173_ = v_reuseFailAlloc_176_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
lean_object* v___x_174_; lean_object* v___x_175_; 
lean_inc(v_fvarId_170_);
v___x_174_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_170_, v___x_173_, v___x_169_);
v___x_175_ = lean_st_ref_put(v_a_132_, v___x_174_);
v___y_155_ = v_a_132_;
v___y_156_ = v_a_133_;
v___y_157_ = v_a_134_;
v___y_158_ = v_a_135_;
v___y_159_ = v_a_136_;
v___y_160_ = v_a_137_;
goto v___jp_154_;
}
}
else
{
lean_dec(v___y_166_);
lean_del_object(v___x_152_);
v___y_155_ = v_a_132_;
v___y_156_ = v_a_133_;
v___y_157_ = v_a_134_;
v___y_158_ = v_a_135_;
v___y_159_ = v_a_136_;
v___y_160_ = v_a_137_;
goto v___jp_154_;
}
}
else
{
uint8_t v_tag_177_; 
lean_del_object(v___x_152_);
lean_dec_ref(v_k_150_);
lean_dec_ref(v_decl_149_);
v_tag_177_ = 1;
struct lean_results_1 _res = {v___y_166_, v_tag_177_};
return _res;
}
v___jp_154_:
{
lean_object* v_value_161_; lean_object* v___y_162_; uint8_t v___y_163_; 
v_value_161_ = lean_ctor_get(v_decl_149_, 4);
lean_inc_ref(v_value_161_);
lean_dec_ref(v_decl_149_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go(v_value_161_, v___y_155_, v___y_156_, v___y_157_, v___y_158_, v___y_159_, v___y_160_);
v___y_162_ = _res.v0;
v___y_163_ = _res.v1;
}
if (v___y_163_ == 0)
{
lean_dec(v___y_162_);
v_code_131_ = v_k_150_;
v_a_132_ = v___y_155_;
v_a_133_ = v___y_156_;
v_a_134_ = v___y_157_;
v_a_135_ = v___y_158_;
v_a_136_ = v___y_159_;
v_a_137_ = v___y_160_;
goto _start;
}
else
{
lean_dec_ref(v_k_150_);
struct lean_results_1 _res = {v___y_162_, v___y_163_};
return _res;
}
}
}
}
case 3:
{
lean_object* v_fvarId_179_; lean_object* v_args_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v_fvarId_179_ = lean_ctor_get(v_code_131_, 0);
lean_inc(v_fvarId_179_);
v_args_180_ = lean_ctor_get(v_code_131_, 1);
lean_inc_ref(v_args_180_);
lean_dec_ref_known(v_code_131_, 2);
v___x_181_ = lean_st_ref_get(v_a_132_);
v___x_182_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0___redArg(v___x_181_, v_fvarId_179_);
lean_dec(v___x_181_);
if (lean_obj_tag(v___x_182_) == 1)
{
lean_object* v_val_183_; lean_object* v_paramIdx_184_; lean_object* v_ctorNames_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_209_; 
v_val_183_ = lean_ctor_get(v___x_182_, 0);
lean_inc(v_val_183_);
lean_dec_ref_known(v___x_182_, 1);
v_paramIdx_184_ = lean_ctor_get(v_val_183_, 0);
v_ctorNames_185_ = lean_ctor_get(v_val_183_, 1);
v_isSharedCheck_209_ = !lean_is_exclusive(v_val_183_);
if (v_isSharedCheck_209_ == 0)
{
v___x_187_ = v_val_183_;
v_isShared_188_ = v_isSharedCheck_209_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_ctorNames_185_);
lean_inc(v_paramIdx_184_);
lean_dec(v_val_183_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_209_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = lean_box(0);
v___x_190_ = lean_array_get(v___x_189_, v_args_180_, v_paramIdx_184_);
lean_dec_ref(v_args_180_);
if (lean_obj_tag(v___x_190_) == 1)
{
lean_object* v_fvarId_191_; lean_object* v___y_192_; uint8_t v___y_193_; 
v_fvarId_191_ = lean_ctor_get(v___x_190_, 0);
lean_inc(v_fvarId_191_);
lean_dec_ref_known(v___x_190_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_findCtorName_x3f___redArg(v_fvarId_191_, v_a_133_, v_a_135_, v_a_137_);
v___y_192_ = _res.v0;
v___y_193_ = _res.v1;
}
lean_dec(v_fvarId_191_);
if (v___y_193_ == 0)
{
if (lean_obj_tag(v___y_192_) == 1)
{
lean_object* v_val_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_199_; 
v_val_194_ = lean_ctor_get(v___y_192_, 0);
lean_inc(v_val_194_);
lean_dec_ref_known(v___y_192_, 1);
v___x_195_ = lean_st_ref_take(v_a_132_);
v___x_196_ = lean_box(0);
v___x_197_ = l_Lean_NameSet_insert(v_ctorNames_185_, v_val_194_);
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 1, v___x_197_);
v___x_199_ = v___x_187_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v_paramIdx_184_);
lean_ctor_set(v_reuseFailAlloc_203_, 1, v___x_197_);
v___x_199_ = v_reuseFailAlloc_203_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_200_; lean_object* v___x_201_; uint8_t v_tag_202_; 
v___x_200_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_179_, v___x_199_, v___x_195_);
v___x_201_ = lean_st_ref_put(v_a_132_, v___x_200_);
v_tag_202_ = 0;
struct lean_results_1 _res = {v___x_196_, v_tag_202_};
return _res;
}
}
else
{
lean_object* v___x_204_; uint8_t v_tag_205_; 
lean_dec(v___y_192_);
lean_del_object(v___x_187_);
lean_dec(v_ctorNames_185_);
lean_dec(v_paramIdx_184_);
lean_dec(v_fvarId_179_);
v___x_204_ = lean_box(0);
v_tag_205_ = 0;
struct lean_results_1 _res = {v___x_204_, v_tag_205_};
return _res;
}
}
else
{
uint8_t v_tag_206_; 
lean_del_object(v___x_187_);
lean_dec(v_ctorNames_185_);
lean_dec(v_paramIdx_184_);
lean_dec(v_fvarId_179_);
v_tag_206_ = 1;
struct lean_results_1 _res = {v___y_192_, v_tag_206_};
return _res;
}
}
else
{
lean_object* v___x_207_; uint8_t v_tag_208_; 
lean_dec(v___x_190_);
lean_del_object(v___x_187_);
lean_dec(v_ctorNames_185_);
lean_dec(v_paramIdx_184_);
lean_dec(v_fvarId_179_);
v___x_207_ = lean_box(0);
v_tag_208_ = 0;
struct lean_results_1 _res = {v___x_207_, v_tag_208_};
return _res;
}
}
}
else
{
lean_object* v___x_210_; uint8_t v_tag_211_; 
lean_dec(v___x_182_);
lean_dec_ref(v_args_180_);
lean_dec(v_fvarId_179_);
v___x_210_ = lean_box(0);
v_tag_211_ = 0;
struct lean_results_1 _res = {v___x_210_, v_tag_211_};
return _res;
}
}
case 4:
{
lean_object* v_cases_212_; lean_object* v_discr_213_; lean_object* v_alts_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; uint8_t v___x_218_; 
v_cases_212_ = lean_ctor_get(v_code_131_, 0);
lean_inc_ref(v_cases_212_);
lean_dec_ref_known(v_code_131_, 1);
v_discr_213_ = lean_ctor_get(v_cases_212_, 2);
lean_inc(v_discr_213_);
v_alts_214_ = lean_ctor_get(v_cases_212_, 3);
lean_inc_ref(v_alts_214_);
lean_dec_ref(v_cases_212_);
v___x_215_ = lean_unsigned_to_nat(0u);
v___x_216_ = lean_array_get_size(v_alts_214_);
v___x_217_ = lean_box(0);
v___x_218_ = lean_nat_dec_lt(v___x_215_, v___x_216_);
if (v___x_218_ == 0)
{
uint8_t v_tag_219_; 
lean_dec_ref(v_alts_214_);
lean_dec(v_discr_213_);
v_tag_219_ = 0;
struct lean_results_1 _res = {v___x_217_, v_tag_219_};
return _res;
}
else
{
size_t v___x_220_; size_t v___x_221_; lean_object* v___y_222_; uint8_t v___y_223_; 
v___x_220_ = ((size_t)0ULL);
v___x_221_ = lean_usize_of_nat(v___x_216_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__1(v_discr_213_, v_alts_214_, v___x_220_, v___x_221_, v___x_217_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_, v_a_137_);
v___y_222_ = _res.v0;
v___y_223_ = _res.v1;
}
lean_dec_ref(v_alts_214_);
struct lean_results_1 _res = {v___y_222_, v___y_223_};
return _res;
}
}
default: 
{
lean_object* v___x_224_; uint8_t v_tag_225_; 
lean_dec_ref(v_code_131_);
v___x_224_ = lean_box(0);
v_tag_225_ = 0;
struct lean_results_1 _res = {v___x_224_, v_tag_225_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__1(lean_object* v_discr_226_, lean_object* v_as_227_, size_t v_i_228_, size_t v_stop_229_, lean_object* v_b_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_){
_start:
{
lean_object* v___y_239_; uint8_t v___x_245_; 
v___x_245_ = lean_usize_dec_eq(v_i_228_, v_stop_229_);
if (v___x_245_ == 0)
{
lean_object* v___x_246_; 
v___x_246_ = lean_array_uget_borrowed(v_as_227_, v_i_228_);
if (lean_obj_tag(v___x_246_) == 0)
{
lean_object* v_ctorName_247_; lean_object* v_params_248_; lean_object* v_code_249_; lean_object* v___y_250_; uint8_t v___y_251_; 
v_ctorName_247_ = lean_ctor_get(v___x_246_, 0);
v_params_248_ = lean_ctor_get(v___x_246_, 1);
v_code_249_ = lean_ctor_get(v___x_246_, 2);
lean_inc_ref(v_params_248_);
lean_inc(v_ctorName_247_);
lean_inc(v_discr_226_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_DiscrM_0__Lean_Compiler_LCNF_Simp_withDiscrCtorImp_updateCtx(v_discr_226_, v_ctorName_247_, v_params_248_, v___y_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_);
v___y_250_ = _res.v0;
v___y_251_ = _res.v1;
}
if (v___y_251_ == 0)
{
lean_object* v___x_252_; 
lean_inc_ref(v_code_249_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go(v_code_249_, v___y_231_, v___y_250_, v___y_233_, v___y_234_, v___y_235_, v___y_236_);
v___x_252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_252_, 0, _res.v0);
}
lean_dec(v___y_250_);
v___y_239_ = v___x_252_;
goto v___jp_238_;
}
else
{
uint8_t v_tag_253_; 
lean_dec(v_discr_226_);
v_tag_253_ = 1;
struct lean_results_1 _res = {v___y_250_, v_tag_253_};
return _res;
}
}
else
{
lean_object* v_code_254_; lean_object* v___x_255_; 
v_code_254_ = lean_ctor_get(v___x_246_, 0);
lean_inc_ref(v_code_254_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go(v_code_254_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_);
v___x_255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_255_, 0, _res.v0);
}
v___y_239_ = v___x_255_;
goto v___jp_238_;
}
}
else
{
uint8_t v_tag_256_; 
lean_dec(v_discr_226_);
v_tag_256_ = 0;
struct lean_results_1 _res = {v_b_230_, v_tag_256_};
return _res;
}
v___jp_238_:
{
if (lean_ptr_tag(v___y_239_) == 0)
{
lean_object* v_a_240_; size_t v___x_241_; size_t v___x_242_; 
v_a_240_ = lean_ctor_get(v___y_239_, 0);
lean_inc(v_a_240_);
lean_dec_ref_known(v___y_239_, 1);
v___x_241_ = ((size_t)1ULL);
v___x_242_ = lean_usize_add(v_i_228_, v___x_241_);
v_i_228_ = v___x_242_;
v_b_230_ = v_a_240_;
goto _start;
}
else
{
lean_dec(v_discr_226_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_239_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_239_);
lean_dec_ref(v___y_239_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__1___boxed(lean_object* v_discr_257_, lean_object* v_as_258_, lean_object* v_i_259_, lean_object* v_stop_260_, lean_object* v_b_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_){
_start:
{
size_t v_i_boxed_269_; size_t v_stop_boxed_270_; lean_object* v_res_271_; 
v_i_boxed_269_ = lean_unbox_usize(v_i_259_);
lean_dec(v_i_259_);
v_stop_boxed_270_ = lean_unbox_usize(v_stop_260_);
lean_dec(v_stop_260_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__1(v_discr_257_, v_as_258_, v_i_boxed_269_, v_stop_boxed_270_, v_b_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_);
v_res_271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_271_, 0, _res.v0);
}
lean_dec(v___y_267_);
lean_dec_ref(v___y_266_);
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
lean_dec_ref(v___y_263_);
lean_dec(v___y_262_);
lean_dec_ref(v_as_258_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go___boxed(lean_object* v_code_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_){
_start:
{
lean_object* v_res_280_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go(v_code_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_);
v_res_280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_280_, 0, _res.v0);
}
lean_dec(v_a_278_);
lean_dec_ref(v_a_277_);
lean_dec(v_a_276_);
lean_dec_ref(v_a_275_);
lean_dec_ref(v_a_274_);
lean_dec(v_a_273_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0(lean_object* v_00_u03b4_281_, lean_object* v_t_282_, lean_object* v_k_283_){
_start:
{
lean_object* v___x_284_; 
v___x_284_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0___redArg(v_t_282_, v_k_283_);
return v___x_284_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0___boxed(lean_object* v_00_u03b4_285_, lean_object* v_t_286_, lean_object* v_k_287_){
_start:
{
lean_object* v_res_288_; 
v_res_288_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0(v_00_u03b4_285_, v_t_286_, v_k_287_);
lean_dec(v_k_287_);
lean_dec(v_t_286_);
return v_res_288_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__0(void){
_start:
{
lean_object* v___x_289_; 
v___x_289_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_289_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__1(void){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__0, &l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__0_once, _init_l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__0);
v___x_291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_291_, 0, v___x_290_);
return v___x_291_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__2(void){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_292_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__1, &l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__1_once, _init_l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__1);
v___x_293_ = lean_box(1);
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
lean_ctor_set(v___x_294_, 1, v___x_292_);
return v___x_294_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo(lean_object* v_code_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_){
_start:
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___y_304_; uint8_t v___y_305_; 
v___x_301_ = lean_box(1);
v___x_302_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__2, &l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__2_once, _init_l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__2);
v___x_303_ = lean_st_mk_ref(v___x_301_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go(v_code_295_, v___x_303_, v___x_302_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v___y_304_ = _res.v0;
v___y_305_ = _res.v1;
}
if (v___y_305_ == 0)
{
lean_object* v___x_306_; uint8_t v_tag_307_; 
lean_dec(v___y_304_);
v___x_306_ = lean_st_ref_get(v___x_303_);
lean_dec(v___x_303_);
v_tag_307_ = 0;
struct lean_results_1 _res = {v___x_306_, v_tag_307_};
return _res;
}
else
{
uint8_t v_tag_308_; 
lean_dec(v___x_303_);
v_tag_308_ = 1;
struct lean_results_1 _res = {v___y_304_, v_tag_308_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___boxed(lean_object* v_code_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_){
_start:
{
lean_object* v_res_315_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo(v_code_309_, v_a_310_, v_a_311_, v_a_312_, v_a_313_);
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
lean_dec(v_a_313_);
lean_dec_ref(v_a_312_);
lean_dec(v_a_311_);
lean_dec_ref(v_a_310_);
return v_res_315_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0___closed__0(void){
_start:
{
lean_object* v___x_316_; 
v___x_316_ = l_Array_instInhabited___redArg();
return v___x_316_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0___closed__1(void){
_start:
{
lean_object* v___x_317_; 
v___x_317_ = l_Lean_Compiler_LCNF_instInhabitedCases_default__1___redArg();
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0(lean_object* v_msg_318_){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_319_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0___closed__0, &l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0___closed__0);
v___x_320_ = lean_obj_once(&l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0___closed__1, &l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0___closed__1_once, _init_l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0___closed__1);
v___x_321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_321_, 0, v___x_319_);
lean_ctor_set(v___x_321_, 1, v___x_320_);
v___x_322_ = lean_panic_fn_borrowed(v___x_321_, v_msg_318_);
lean_dec_ref_known(v___x_321_, 2);
return v___x_322_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__3(void){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_326_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__2));
v___x_327_ = lean_unsigned_to_nat(11u);
v___x_328_ = lean_unsigned_to_nat(100u);
v___x_329_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__1));
v___x_330_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__0));
v___x_331_ = l_mkPanicMessageWithDecl(v___x_330_, v___x_329_, v___x_328_, v___x_327_, v___x_326_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go(lean_object* v_code_332_, lean_object* v_decls_333_){
_start:
{
switch(lean_ptr_tag(v_code_332_))
{
case 0:
{
lean_object* v_decl_334_; lean_object* v_k_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
v_decl_334_ = lean_ctor_get(v_code_332_, 0);
v_k_335_ = lean_ctor_get(v_code_332_, 1);
lean_inc_ref(v_decl_334_);
v___x_336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_336_, 0, v_decl_334_);
v___x_337_ = lean_array_push(v_decls_333_, v___x_336_);
v_code_332_ = v_k_335_;
v_decls_333_ = v___x_337_;
goto _start;
}
case 4:
{
lean_object* v_cases_339_; lean_object* v___x_340_; 
v_cases_339_ = lean_ctor_get(v_code_332_, 0);
lean_inc_ref(v_cases_339_);
v___x_340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_340_, 0, v_decls_333_);
lean_ctor_set(v___x_340_, 1, v_cases_339_);
return v___x_340_;
}
default: 
{
lean_object* v___x_341_; lean_object* v___x_342_; 
lean_dec_ref(v_decls_333_);
v___x_341_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__3, &l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___closed__3);
v___x_342_ = l_panic___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go_spec__0(v___x_341_);
return v___x_342_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go___boxed(lean_object* v_code_343_, lean_object* v_decls_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go(v_code_343_, v_decls_344_);
lean_dec_ref(v_code_343_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases(lean_object* v_code_348_){
_start:
{
lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_349_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases___closed__0));
v___x_350_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases_go(v_code_348_, v___x_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases___boxed(lean_object* v_code_351_){
_start:
{
lean_object* v_res_352_; 
v_res_352_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases(v_code_351_);
lean_dec_ref(v_code_351_);
return v_res_352_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__3(lean_object* v_singleton_353_, lean_object* v_as_354_, size_t v_i_355_, size_t v_stop_356_){
_start:
{
uint8_t v___x_357_; 
v___x_357_ = lean_usize_dec_eq(v_i_355_, v_stop_356_);
if (v___x_357_ == 0)
{
uint8_t v___x_358_; lean_object* v___x_359_; uint8_t v___x_360_; 
v___x_358_ = 0;
v___x_359_ = lean_array_uget_borrowed(v_as_354_, v_i_355_);
v___x_360_ = l_Lean_Compiler_LCNF_CodeDecl_dependsOn(v___x_358_, v___x_359_, v_singleton_353_);
if (v___x_360_ == 0)
{
size_t v___x_361_; size_t v___x_362_; 
v___x_361_ = ((size_t)1ULL);
v___x_362_ = lean_usize_add(v_i_355_, v___x_361_);
v_i_355_ = v___x_362_;
goto _start;
}
else
{
return v___x_360_;
}
}
else
{
uint8_t v___x_364_; 
v___x_364_ = 0;
return v___x_364_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__3___boxed(lean_object* v_singleton_365_, lean_object* v_as_366_, lean_object* v_i_367_, lean_object* v_stop_368_){
_start:
{
size_t v_i_boxed_369_; size_t v_stop_boxed_370_; uint8_t v_res_371_; lean_object* v_r_372_; 
v_i_boxed_369_ = lean_unbox_usize(v_i_367_);
lean_dec(v_i_367_);
v_stop_boxed_370_ = lean_unbox_usize(v_stop_368_);
lean_dec(v_stop_368_);
v_res_371_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__3(v_singleton_365_, v_as_366_, v_i_boxed_369_, v_stop_boxed_370_);
lean_dec_ref(v_as_366_);
lean_dec(v_singleton_365_);
v_r_372_ = lean_box(v_res_371_);
return v_r_372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__0(size_t v_sz_373_, size_t v_i_374_, lean_object* v_bs_375_, uint8_t v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
uint8_t v___x_383_; 
v___x_383_ = lean_usize_dec_lt(v_i_374_, v_sz_373_);
if (v___x_383_ == 0)
{
uint8_t v_tag_384_; 
v_tag_384_ = 0;
struct lean_results_1 _res = {v_bs_375_, v_tag_384_};
return _res;
}
else
{
uint8_t v___x_385_; lean_object* v_v_386_; lean_object* v___x_387_; lean_object* v_bs_x27_388_; lean_object* v___y_389_; uint8_t v___y_390_; 
v___x_385_ = 0;
v_v_386_ = lean_array_uget(v_bs_375_, v_i_374_);
v___x_387_ = lean_unsigned_to_nat(0u);
v_bs_x27_388_ = lean_array_uset(v_bs_375_, v_i_374_, v___x_387_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeParam(v___x_385_, v_v_386_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_);
v___y_389_ = _res.v0;
v___y_390_ = _res.v1;
}
if (v___y_390_ == 0)
{
size_t v___x_391_; size_t v___x_392_; lean_object* v___x_393_; 
v___x_391_ = ((size_t)1ULL);
v___x_392_ = lean_usize_add(v_i_374_, v___x_391_);
v___x_393_ = lean_array_uset(v_bs_x27_388_, v_i_374_, v___y_389_);
v_i_374_ = v___x_392_;
v_bs_375_ = v___x_393_;
goto _start;
}
else
{
uint8_t v_tag_396_; 
lean_dec_ref(v_bs_x27_388_);
v_tag_396_ = 1;
struct lean_results_1 _res = {v___y_389_, v_tag_396_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__0___boxed(lean_object* v_sz_397_, lean_object* v_i_398_, lean_object* v_bs_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
size_t v_sz_boxed_407_; size_t v_i_boxed_408_; uint8_t v___y_4099__boxed_409_; lean_object* v_res_410_; 
v_sz_boxed_407_ = lean_unbox_usize(v_sz_397_);
lean_dec(v_sz_397_);
v_i_boxed_408_ = lean_unbox_usize(v_i_398_);
lean_dec(v_i_398_);
v___y_4099__boxed_409_ = lean_unbox(v___y_400_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__0(v_sz_boxed_407_, v_i_boxed_408_, v_bs_399_, v___y_4099__boxed_409_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
v_res_410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_410_, 0, _res.v0);
}
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
lean_dec(v___y_403_);
lean_dec_ref(v___y_402_);
lean_dec(v___y_401_);
return v_res_410_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg___lam__0(lean_object* v_fields_411_, lean_object* v_____r_412_, lean_object* v_paramsNew_413_, uint8_t v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
size_t v_sz_421_; size_t v___x_422_; lean_object* v___y_423_; uint8_t v___y_424_; 
v_sz_421_ = lean_array_size(v_fields_411_);
v___x_422_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__0(v_sz_421_, v___x_422_, v_fields_411_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_);
v___y_423_ = _res.v0;
v___y_424_ = _res.v1;
}
if (v___y_424_ == 0)
{
lean_object* v___x_425_; lean_object* v___x_426_; uint8_t v_tag_427_; 
v___x_425_ = l_Array_append___redArg(v_paramsNew_413_, v___y_423_);
lean_dec(v___y_423_);
v___x_426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
v_tag_427_ = 0;
struct lean_results_1 _res = {v___x_426_, v_tag_427_};
return _res;
}
else
{
uint8_t v_tag_428_; 
lean_dec_ref(v_paramsNew_413_);
v_tag_428_ = 1;
struct lean_results_1 _res = {v___y_423_, v_tag_428_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg___lam__0___boxed(lean_object* v_fields_429_, lean_object* v_____r_430_, lean_object* v_paramsNew_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
uint8_t v___y_4149__boxed_439_; lean_object* v_res_440_; 
v___y_4149__boxed_439_ = lean_unbox(v___y_432_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg___lam__0(v_fields_429_, v_____r_430_, v_paramsNew_431_, v___y_4149__boxed_439_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
v_res_440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_440_, 0, _res.v0);
}
lean_dec(v___y_437_);
lean_dec_ref(v___y_436_);
lean_dec(v___y_435_);
lean_dec_ref(v___y_434_);
lean_dec(v___y_433_);
return v_res_440_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg(lean_object* v_upperBound_441_, lean_object* v_params_442_, lean_object* v_targetParamIdx_443_, uint8_t v___y_444_, lean_object* v_fields_445_, lean_object* v_a_446_, lean_object* v_b_447_, uint8_t v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
lean_object* v_a_456_; lean_object* v___y_462_; uint8_t v___x_469_; 
v___x_469_ = lean_nat_dec_lt(v_a_446_, v_upperBound_441_);
if (v___x_469_ == 0)
{
uint8_t v_tag_470_; 
lean_dec(v_a_446_);
lean_dec_ref(v_fields_445_);
v_tag_470_ = 0;
struct lean_results_1 _res = {v_b_447_, v_tag_470_};
return _res;
}
else
{
uint8_t v___x_471_; lean_object* v___x_472_; uint8_t v___x_473_; 
v___x_471_ = 0;
v___x_472_ = lean_array_fget_borrowed(v_params_442_, v_a_446_);
v___x_473_ = lean_nat_dec_eq(v_targetParamIdx_443_, v_a_446_);
if (v___x_473_ == 0)
{
lean_object* v___y_474_; uint8_t v___y_475_; 
lean_inc(v___x_472_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeParam(v___x_471_, v___x_472_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
v___y_474_ = _res.v0;
v___y_475_ = _res.v1;
}
if (v___y_475_ == 0)
{
lean_object* v___x_476_; 
v___x_476_ = lean_array_push(v_b_447_, v___y_474_);
v_a_456_ = v___x_476_;
goto v___jp_455_;
}
else
{
uint8_t v_tag_477_; 
lean_dec_ref(v_b_447_);
lean_dec(v_a_446_);
lean_dec_ref(v_fields_445_);
v_tag_477_ = 1;
struct lean_results_1 _res = {v___y_474_, v_tag_477_};
return _res;
}
}
else
{
if (v___y_444_ == 0)
{
lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_478_ = lean_box(0);
lean_inc_ref(v_fields_445_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg___lam__0(v_fields_445_, v___x_478_, v_b_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
v___x_479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_479_, 0, _res.v0);
}
v___y_462_ = v___x_479_;
goto v___jp_461_;
}
else
{
lean_object* v___y_480_; uint8_t v___y_481_; 
lean_inc(v___x_472_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeParam(v___x_471_, v___x_472_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
v___y_480_ = _res.v0;
v___y_481_ = _res.v1;
}
if (v___y_481_ == 0)
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_482_ = lean_array_push(v_b_447_, v___y_480_);
v___x_483_ = lean_box(0);
lean_inc_ref(v_fields_445_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg___lam__0(v_fields_445_, v___x_483_, v___x_482_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
v___x_484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_484_, 0, _res.v0);
}
v___y_462_ = v___x_484_;
goto v___jp_461_;
}
else
{
uint8_t v_tag_485_; 
lean_dec_ref(v_b_447_);
lean_dec(v_a_446_);
lean_dec_ref(v_fields_445_);
v_tag_485_ = 1;
struct lean_results_1 _res = {v___y_480_, v_tag_485_};
return _res;
}
}
}
}
v___jp_455_:
{
lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_457_ = lean_unsigned_to_nat(1u);
v___x_458_ = lean_nat_add(v_a_446_, v___x_457_);
lean_dec(v_a_446_);
v_a_446_ = v___x_458_;
v_b_447_ = v_a_456_;
goto _start;
}
v___jp_461_:
{
if (lean_ptr_tag(v___y_462_) == 0)
{
lean_object* v_a_463_; 
v_a_463_ = lean_ctor_get(v___y_462_, 0);
lean_inc(v_a_463_);
lean_dec_ref_known(v___y_462_, 1);
if (lean_obj_tag(v_a_463_) == 0)
{
lean_object* v_a_464_; uint8_t v_tag_465_; 
lean_dec(v_a_446_);
lean_dec_ref(v_fields_445_);
v_a_464_ = lean_ctor_get(v_a_463_, 0);
lean_inc(v_a_464_);
lean_dec_ref_known(v_a_463_, 1);
v_tag_465_ = 0;
struct lean_results_1 _res = {v_a_464_, v_tag_465_};
return _res;
}
else
{
lean_object* v_a_466_; 
v_a_466_ = lean_ctor_get(v_a_463_, 0);
lean_inc(v_a_466_);
lean_dec_ref_known(v_a_463_, 1);
v_a_456_ = v_a_466_;
goto v___jp_455_;
}
}
else
{
lean_object* v_a_467_; uint8_t v_tag_468_; 
lean_dec(v_a_446_);
lean_dec_ref(v_fields_445_);
v_a_467_ = lean_ctor_get(v___y_462_, 0);
lean_inc(v_a_467_);
lean_dec_ref_known(v___y_462_, 1);
v_tag_468_ = 1;
struct lean_results_1 _res = {v_a_467_, v_tag_468_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg___boxed(lean_object* v_upperBound_486_, lean_object* v_params_487_, lean_object* v_targetParamIdx_488_, lean_object* v___y_489_, lean_object* v_fields_490_, lean_object* v_a_491_, lean_object* v_b_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_){
_start:
{
uint8_t v___y_4198__boxed_500_; uint8_t v___y_4199__boxed_501_; lean_object* v_res_502_; 
v___y_4198__boxed_500_ = lean_unbox(v___y_489_);
v___y_4199__boxed_501_ = lean_unbox(v___y_493_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg(v_upperBound_486_, v_params_487_, v_targetParamIdx_488_, v___y_4198__boxed_500_, v_fields_490_, v_a_491_, v_b_492_, v___y_4199__boxed_501_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v_res_502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_502_, 0, _res.v0);
}
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
lean_dec(v___y_496_);
lean_dec_ref(v___y_495_);
lean_dec(v___y_494_);
lean_dec(v_targetParamIdx_488_);
lean_dec_ref(v_params_487_);
lean_dec(v_upperBound_486_);
return v_res_502_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__1(size_t v_sz_503_, size_t v_i_504_, lean_object* v_bs_505_, uint8_t v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_){
_start:
{
uint8_t v___x_513_; 
v___x_513_ = lean_usize_dec_lt(v_i_504_, v_sz_503_);
if (v___x_513_ == 0)
{
uint8_t v_tag_514_; 
v_tag_514_ = 0;
struct lean_results_1 _res = {v_bs_505_, v_tag_514_};
return _res;
}
else
{
uint8_t v___x_515_; lean_object* v_v_516_; lean_object* v___x_517_; lean_object* v_bs_x27_518_; lean_object* v___y_519_; uint8_t v___y_520_; 
v___x_515_ = 0;
v_v_516_ = lean_array_uget(v_bs_505_, v_i_504_);
v___x_517_ = lean_unsigned_to_nat(0u);
v_bs_x27_518_ = lean_array_uset(v_bs_505_, v_i_504_, v___x_517_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCodeDecl(v___x_515_, v_v_516_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_);
v___y_519_ = _res.v0;
v___y_520_ = _res.v1;
}
if (v___y_520_ == 0)
{
size_t v___x_521_; size_t v___x_522_; lean_object* v___x_523_; 
v___x_521_ = ((size_t)1ULL);
v___x_522_ = lean_usize_add(v_i_504_, v___x_521_);
v___x_523_ = lean_array_uset(v_bs_x27_518_, v_i_504_, v___y_519_);
v_i_504_ = v___x_522_;
v_bs_505_ = v___x_523_;
goto _start;
}
else
{
uint8_t v_tag_526_; 
lean_dec_ref(v_bs_x27_518_);
v_tag_526_ = 1;
struct lean_results_1 _res = {v___y_519_, v_tag_526_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__1___boxed(lean_object* v_sz_527_, lean_object* v_i_528_, lean_object* v_bs_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_){
_start:
{
size_t v_sz_boxed_537_; size_t v_i_boxed_538_; uint8_t v___y_4292__boxed_539_; lean_object* v_res_540_; 
v_sz_boxed_537_ = lean_unbox_usize(v_sz_527_);
lean_dec(v_sz_527_);
v_i_boxed_538_ = lean_unbox_usize(v_i_528_);
lean_dec(v_i_528_);
v___y_4292__boxed_539_ = lean_unbox(v___y_530_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__1(v_sz_boxed_537_, v_i_boxed_538_, v_bs_529_, v___y_4292__boxed_539_, v___y_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_);
v_res_540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_540_, 0, _res.v0);
}
lean_dec(v___y_535_);
lean_dec_ref(v___y_534_);
lean_dec(v___y_533_);
lean_dec_ref(v___y_532_);
lean_dec(v___y_531_);
return v_res_540_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__0(void){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = l_Lean_Compiler_LCNF_instInhabitedParam_default___redArg();
return v___x_541_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go(lean_object* v_decls_547_, lean_object* v_params_548_, lean_object* v_targetParamIdx_549_, lean_object* v_fields_550_, lean_object* v_k_551_, uint8_t v_default_552_, uint8_t v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_){
_start:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v_fvarId_562_; lean_object* v___x_563_; lean_object* v_paramsNew_564_; uint8_t v___x_565_; uint8_t v___y_567_; lean_object* v_singleton_587_; uint8_t v___x_588_; 
v___x_560_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__0, &l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__0_once, _init_l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__0);
v___x_561_ = lean_array_get_borrowed(v___x_560_, v_params_548_, v_targetParamIdx_549_);
v_fvarId_562_ = lean_ctor_get(v___x_561_, 0);
v___x_563_ = lean_unsigned_to_nat(0u);
v_paramsNew_564_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__1));
v___x_565_ = 0;
lean_inc(v_fvarId_562_);
v_singleton_587_ = l_Lean_instSingletonFVarIdFVarIdSet___lam__0(v_fvarId_562_);
v___x_588_ = l_Lean_Compiler_LCNF_Code_dependsOn(v___x_565_, v_k_551_, v_singleton_587_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; uint8_t v___x_590_; 
v___x_589_ = lean_array_get_size(v_decls_547_);
v___x_590_ = lean_nat_dec_lt(v___x_563_, v___x_589_);
if (v___x_590_ == 0)
{
lean_dec(v_singleton_587_);
v___y_567_ = v___x_590_;
goto v___jp_566_;
}
else
{
if (v___x_590_ == 0)
{
lean_dec(v_singleton_587_);
v___y_567_ = v___x_590_;
goto v___jp_566_;
}
else
{
size_t v___x_591_; size_t v___x_592_; uint8_t v___x_593_; 
v___x_591_ = ((size_t)0ULL);
v___x_592_ = lean_usize_of_nat(v___x_589_);
v___x_593_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__3(v_singleton_587_, v_decls_547_, v___x_591_, v___x_592_);
lean_dec(v_singleton_587_);
v___y_567_ = v___x_593_;
goto v___jp_566_;
}
}
}
else
{
lean_dec(v_singleton_587_);
v___y_567_ = v___x_588_;
goto v___jp_566_;
}
v___jp_566_:
{
lean_object* v___x_568_; lean_object* v___y_569_; uint8_t v___y_570_; 
v___x_568_ = lean_array_get_size(v_params_548_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg(v___x_568_, v_params_548_, v_targetParamIdx_549_, v___y_567_, v_fields_550_, v___x_563_, v_paramsNew_564_, v_a_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_);
v___y_569_ = _res.v0;
v___y_570_ = _res.v1;
}
if (v___y_570_ == 0)
{
size_t v_sz_571_; size_t v___x_572_; lean_object* v___y_573_; uint8_t v___y_574_; 
v_sz_571_ = lean_array_size(v_decls_547_);
v___x_572_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__1(v_sz_571_, v___x_572_, v_decls_547_, v_a_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_);
v___y_573_ = _res.v0;
v___y_574_ = _res.v1;
}
if (v___y_574_ == 0)
{
lean_object* v___y_575_; uint8_t v___y_576_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Internalize_internalizeCode(v___x_565_, v_k_551_, v_a_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_);
v___y_575_ = _res.v0;
v___y_576_ = _res.v1;
}
if (v___y_576_ == 0)
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___y_579_; uint8_t v___y_580_; 
v___x_577_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___y_573_, v___y_575_);
lean_dec(v___y_573_);
v___x_578_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__3));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxJpDecl(v___x_565_, v___y_569_, v___x_577_, v___x_578_, v_a_555_, v_a_556_, v_a_557_, v_a_558_);
v___y_579_ = _res.v0;
v___y_580_ = _res.v1;
}
if (v___y_580_ == 0)
{
lean_object* v___x_581_; uint8_t v_tag_582_; 
v___x_581_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_581_, 0, v___y_579_);
lean_ctor_set_uint8(v___x_581_, sizeof(void*)*1, v_default_552_);
lean_ctor_set_uint8(v___x_581_, sizeof(void*)*1 + 1, v___y_567_);
v_tag_582_ = 0;
struct lean_results_1 _res = {v___x_581_, v_tag_582_};
return _res;
}
else
{
uint8_t v_tag_583_; 
v_tag_583_ = 1;
struct lean_results_1 _res = {v___y_579_, v_tag_583_};
return _res;
}
}
else
{
uint8_t v_tag_584_; 
lean_dec(v___y_573_);
lean_dec(v___y_569_);
v_tag_584_ = 1;
struct lean_results_1 _res = {v___y_575_, v_tag_584_};
return _res;
}
}
else
{
uint8_t v_tag_585_; 
lean_dec(v___y_569_);
lean_dec_ref(v_k_551_);
v_tag_585_ = 1;
struct lean_results_1 _res = {v___y_573_, v_tag_585_};
return _res;
}
}
else
{
uint8_t v_tag_586_; 
lean_dec_ref(v_k_551_);
lean_dec_ref(v_decls_547_);
v_tag_586_ = 1;
struct lean_results_1 _res = {v___y_569_, v_tag_586_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___boxed(lean_object* v_decls_594_, lean_object* v_params_595_, lean_object* v_targetParamIdx_596_, lean_object* v_fields_597_, lean_object* v_k_598_, lean_object* v_default_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_){
_start:
{
uint8_t v_default_boxed_607_; uint8_t v_a_boxed_608_; lean_object* v_res_609_; 
v_default_boxed_607_ = lean_unbox(v_default_599_);
v_a_boxed_608_ = lean_unbox(v_a_600_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go(v_decls_594_, v_params_595_, v_targetParamIdx_596_, v_fields_597_, v_k_598_, v_default_boxed_607_, v_a_boxed_608_, v_a_601_, v_a_602_, v_a_603_, v_a_604_, v_a_605_);
v_res_609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_609_, 0, _res.v0);
}
lean_dec(v_a_605_);
lean_dec_ref(v_a_604_);
lean_dec(v_a_603_);
lean_dec_ref(v_a_602_);
lean_dec(v_a_601_);
lean_dec(v_targetParamIdx_596_);
lean_dec_ref(v_params_595_);
return v_res_609_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2(lean_object* v_upperBound_610_, lean_object* v_params_611_, lean_object* v_targetParamIdx_612_, uint8_t v___y_613_, lean_object* v_fields_614_, lean_object* v_inst_615_, lean_object* v_R_616_, lean_object* v_a_617_, lean_object* v_b_618_, lean_object* v_c_619_, uint8_t v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___redArg(v_upperBound_610_, v_params_611_, v_targetParamIdx_612_, v___y_613_, v_fields_614_, v_a_617_, v_b_618_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2___boxed(lean_object** _args){
lean_object* v_upperBound_629_ = _args[0];
lean_object* v_params_630_ = _args[1];
lean_object* v_targetParamIdx_631_ = _args[2];
lean_object* v___y_632_ = _args[3];
lean_object* v_fields_633_ = _args[4];
lean_object* v_inst_634_ = _args[5];
lean_object* v_R_635_ = _args[6];
lean_object* v_a_636_ = _args[7];
lean_object* v_b_637_ = _args[8];
lean_object* v_c_638_ = _args[9];
lean_object* v___y_639_ = _args[10];
lean_object* v___y_640_ = _args[11];
lean_object* v___y_641_ = _args[12];
lean_object* v___y_642_ = _args[13];
lean_object* v___y_643_ = _args[14];
lean_object* v___y_644_ = _args[15];
lean_object* v___y_645_ = _args[16];
_start:
{
uint8_t v___y_4431__boxed_646_; uint8_t v___y_4433__boxed_647_; lean_object* v_res_648_; 
v___y_4431__boxed_646_ = lean_unbox(v___y_632_);
v___y_4433__boxed_647_ = lean_unbox(v___y_639_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go_spec__2(v_upperBound_629_, v_params_630_, v_targetParamIdx_631_, v___y_4431__boxed_646_, v_fields_633_, v_inst_634_, v_R_635_, v_a_636_, v_b_637_, v_c_638_, v___y_4433__boxed_647_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_);
v_res_648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_648_, 0, _res.v0);
}
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
lean_dec(v___y_642_);
lean_dec_ref(v___y_641_);
lean_dec(v___y_640_);
lean_dec(v_targetParamIdx_631_);
lean_dec_ref(v_params_630_);
lean_dec(v_upperBound_629_);
return v_res_648_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___closed__0(void){
_start:
{
lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v___x_649_ = lean_box(0);
v___x_650_ = lean_unsigned_to_nat(16u);
v___x_651_ = lean_mk_array(v___x_650_, v___x_649_);
return v___x_651_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___closed__1(void){
_start:
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_652_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___closed__0, &l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___closed__0_once, _init_l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___closed__0);
v___x_653_ = lean_unsigned_to_nat(0u);
v___x_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_654_, 0, v___x_653_);
lean_ctor_set(v___x_654_, 1, v___x_652_);
return v___x_654_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt(lean_object* v_decls_655_, lean_object* v_params_656_, lean_object* v_targetParamIdx_657_, lean_object* v_fields_658_, lean_object* v_k_659_, uint8_t v_default_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_){
_start:
{
lean_object* v___x_666_; uint8_t v___x_667_; lean_object* v___x_668_; lean_object* v___y_669_; uint8_t v___y_670_; 
v___x_666_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___closed__1, &l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___closed__1_once, _init_l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___closed__1);
v___x_667_ = 0;
v___x_668_ = lean_st_mk_ref(v___x_666_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go(v_decls_655_, v_params_656_, v_targetParamIdx_657_, v_fields_658_, v_k_659_, v_default_660_, v___x_667_, v___x_668_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
v___y_669_ = _res.v0;
v___y_670_ = _res.v1;
}
if (v___y_670_ == 0)
{
lean_object* v___x_671_; uint8_t v_tag_672_; 
v___x_671_ = lean_st_ref_get(v___x_668_);
lean_dec(v___x_668_);
lean_dec(v___x_671_);
v_tag_672_ = 0;
struct lean_results_1 _res = {v___y_669_, v_tag_672_};
return _res;
}
else
{
lean_dec(v___x_668_);
struct lean_results_1 _res = {v___y_669_, v___y_670_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt___boxed(lean_object* v_decls_673_, lean_object* v_params_674_, lean_object* v_targetParamIdx_675_, lean_object* v_fields_676_, lean_object* v_k_677_, lean_object* v_default_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_){
_start:
{
uint8_t v_default_boxed_684_; lean_object* v_res_685_; 
v_default_boxed_684_ = lean_unbox(v_default_678_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt(v_decls_673_, v_params_674_, v_targetParamIdx_675_, v_fields_676_, v_k_677_, v_default_boxed_684_, v_a_679_, v_a_680_, v_a_681_, v_a_682_);
v_res_685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_685_, 0, _res.v0);
}
lean_dec(v_a_682_);
lean_dec_ref(v_a_681_);
lean_dec(v_a_680_);
lean_dec_ref(v_a_679_);
lean_dec(v_targetParamIdx_675_);
lean_dec_ref(v_params_674_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpNewArgs(lean_object* v_args_686_, lean_object* v_targetParamIdx_687_, lean_object* v_fields_688_, uint8_t v_dependsOnTarget_689_){
_start:
{
if (v_dependsOnTarget_689_ == 0)
{
lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v_lower_695_; lean_object* v_upper_696_; lean_object* v___x_700_; uint8_t v___x_701_; 
v___x_690_ = lean_unsigned_to_nat(0u);
lean_inc(v_targetParamIdx_687_);
lean_inc_ref(v_args_686_);
v___x_691_ = l_Array_toSubarray___redArg(v_args_686_, v___x_690_, v_targetParamIdx_687_);
v___x_692_ = l_Subarray_copy___redArg(v___x_691_);
v___x_693_ = l_Array_append___redArg(v___x_692_, v_fields_688_);
v___x_700_ = lean_array_get_size(v_args_686_);
v___x_701_ = lean_nat_dec_lt(v_targetParamIdx_687_, v___x_690_);
if (v___x_701_ == 0)
{
lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_702_ = lean_unsigned_to_nat(1u);
v___x_703_ = lean_nat_add(v_targetParamIdx_687_, v___x_702_);
lean_dec(v_targetParamIdx_687_);
v_lower_695_ = v___x_703_;
v_upper_696_ = v___x_700_;
goto v___jp_694_;
}
else
{
lean_dec(v_targetParamIdx_687_);
v_lower_695_ = v___x_690_;
v_upper_696_ = v___x_700_;
goto v___jp_694_;
}
v___jp_694_:
{
lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_697_ = l_Array_toSubarray___redArg(v_args_686_, v_lower_695_, v_upper_696_);
v___x_698_ = l_Subarray_copy___redArg(v___x_697_);
v___x_699_ = l_Array_append___redArg(v___x_693_, v___x_698_);
lean_dec_ref(v___x_698_);
return v___x_699_;
}
}
else
{
lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v_lower_711_; lean_object* v_upper_712_; lean_object* v___x_716_; uint8_t v___x_717_; 
v___x_704_ = lean_unsigned_to_nat(0u);
v___x_705_ = lean_unsigned_to_nat(1u);
v___x_706_ = lean_nat_add(v_targetParamIdx_687_, v___x_705_);
lean_inc(v___x_706_);
lean_inc_ref(v_args_686_);
v___x_707_ = l_Array_toSubarray___redArg(v_args_686_, v___x_704_, v___x_706_);
v___x_708_ = l_Subarray_copy___redArg(v___x_707_);
v___x_709_ = l_Array_append___redArg(v___x_708_, v_fields_688_);
v___x_716_ = lean_array_get_size(v_args_686_);
v___x_717_ = lean_nat_dec_lt(v_targetParamIdx_687_, v___x_704_);
lean_dec(v_targetParamIdx_687_);
if (v___x_717_ == 0)
{
v_lower_711_ = v___x_706_;
v_upper_712_ = v___x_716_;
goto v___jp_710_;
}
else
{
lean_dec(v___x_706_);
v_lower_711_ = v___x_704_;
v_upper_712_ = v___x_716_;
goto v___jp_710_;
}
v___jp_710_:
{
lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; 
v___x_713_ = l_Array_toSubarray___redArg(v_args_686_, v_lower_711_, v_upper_712_);
v___x_714_ = l_Subarray_copy___redArg(v___x_713_);
v___x_715_ = l_Array_append___redArg(v___x_709_, v___x_714_);
lean_dec_ref(v___x_714_);
return v___x_715_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpNewArgs___boxed(lean_object* v_args_718_, lean_object* v_targetParamIdx_719_, lean_object* v_fields_720_, lean_object* v_dependsOnTarget_721_){
_start:
{
uint8_t v_dependsOnTarget_boxed_722_; lean_object* v_res_723_; 
v_dependsOnTarget_boxed_722_ = lean_unbox(v_dependsOnTarget_721_);
v_res_723_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpNewArgs(v_args_718_, v_targetParamIdx_719_, v_fields_720_, v_dependsOnTarget_boxed_722_);
lean_dec_ref(v_fields_720_);
return v_res_723_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0_spec__0(size_t v_sz_724_, size_t v_i_725_, lean_object* v_bs_726_){
_start:
{
uint8_t v___x_727_; 
v___x_727_ = lean_usize_dec_lt(v_i_725_, v_sz_724_);
if (v___x_727_ == 0)
{
return v_bs_726_;
}
else
{
lean_object* v_v_728_; lean_object* v_fvarId_729_; lean_object* v___x_730_; lean_object* v_bs_x27_731_; lean_object* v___x_732_; size_t v___x_733_; size_t v___x_734_; lean_object* v___x_735_; 
v_v_728_ = lean_array_uget_borrowed(v_bs_726_, v_i_725_);
v_fvarId_729_ = lean_ctor_get(v_v_728_, 0);
lean_inc(v_fvarId_729_);
v___x_730_ = lean_unsigned_to_nat(0u);
v_bs_x27_731_ = lean_array_uset(v_bs_726_, v_i_725_, v___x_730_);
v___x_732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_732_, 0, v_fvarId_729_);
v___x_733_ = ((size_t)1ULL);
v___x_734_ = lean_usize_add(v_i_725_, v___x_733_);
v___x_735_ = lean_array_uset(v_bs_x27_731_, v_i_725_, v___x_732_);
v_i_725_ = v___x_734_;
v_bs_726_ = v___x_735_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0_spec__0___boxed(lean_object* v_sz_737_, lean_object* v_i_738_, lean_object* v_bs_739_){
_start:
{
size_t v_sz_boxed_740_; size_t v_i_boxed_741_; lean_object* v_res_742_; 
v_sz_boxed_740_ = lean_unbox_usize(v_sz_737_);
lean_dec(v_sz_737_);
v_i_boxed_741_ = lean_unbox_usize(v_i_738_);
lean_dec(v_i_738_);
v_res_742_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0_spec__0(v_sz_boxed_740_, v_i_boxed_741_, v_bs_739_);
return v_res_742_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0(size_t v_sz_743_, size_t v_i_744_, lean_object* v_bs_745_){
_start:
{
uint8_t v___x_746_; 
v___x_746_ = lean_usize_dec_lt(v_i_744_, v_sz_743_);
if (v___x_746_ == 0)
{
return v_bs_745_;
}
else
{
lean_object* v_v_747_; lean_object* v_fvarId_748_; lean_object* v___x_749_; lean_object* v_bs_x27_750_; lean_object* v___x_751_; size_t v___x_752_; size_t v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; 
v_v_747_ = lean_array_uget_borrowed(v_bs_745_, v_i_744_);
v_fvarId_748_ = lean_ctor_get(v_v_747_, 0);
lean_inc(v_fvarId_748_);
v___x_749_ = lean_unsigned_to_nat(0u);
v_bs_x27_750_ = lean_array_uset(v_bs_745_, v_i_744_, v___x_749_);
v___x_751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_751_, 0, v_fvarId_748_);
v___x_752_ = ((size_t)1ULL);
v___x_753_ = lean_usize_add(v_i_744_, v___x_752_);
v___x_754_ = lean_array_uset(v_bs_x27_750_, v_i_744_, v___x_751_);
v___x_755_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0_spec__0(v_sz_743_, v___x_753_, v___x_754_);
return v___x_755_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0___boxed(lean_object* v_sz_756_, lean_object* v_i_757_, lean_object* v_bs_758_){
_start:
{
size_t v_sz_boxed_759_; size_t v_i_boxed_760_; lean_object* v_res_761_; 
v_sz_boxed_759_ = lean_unbox_usize(v_sz_756_);
lean_dec(v_sz_756_);
v_i_boxed_760_ = lean_unbox_usize(v_i_757_);
lean_dec(v_i_757_);
v_res_761_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0(v_sz_boxed_759_, v_i_boxed_760_, v_bs_758_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp(lean_object* v_params_762_, lean_object* v_targetParamIdx_763_, lean_object* v_fields_764_, uint8_t v_dependsOnTarget_765_){
_start:
{
size_t v_sz_766_; size_t v___x_767_; lean_object* v___x_768_; size_t v_sz_769_; lean_object* v___x_770_; lean_object* v___x_771_; 
v_sz_766_ = lean_array_size(v_params_762_);
v___x_767_ = ((size_t)0ULL);
v___x_768_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0(v_sz_766_, v___x_767_, v_params_762_);
v_sz_769_ = lean_array_size(v_fields_764_);
v___x_770_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp_spec__0(v_sz_769_, v___x_767_, v_fields_764_);
v___x_771_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpNewArgs(v___x_768_, v_targetParamIdx_763_, v___x_770_, v_dependsOnTarget_765_);
lean_dec_ref(v___x_770_);
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp___boxed(lean_object* v_params_772_, lean_object* v_targetParamIdx_773_, lean_object* v_fields_774_, lean_object* v_dependsOnTarget_775_){
_start:
{
uint8_t v_dependsOnTarget_boxed_776_; lean_object* v_res_777_; 
v_dependsOnTarget_boxed_776_ = lean_unbox(v_dependsOnTarget_775_);
v_res_777_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp(v_params_772_, v_targetParamIdx_773_, v_fields_774_, v_dependsOnTarget_boxed_776_);
return v_res_777_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f(lean_object* v_fvarId_783_, lean_object* v_args_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_){
_start:
{
lean_object* v___x_793_; lean_object* v___x_794_; 
v___x_793_ = lean_st_ref_get(v_a_786_);
v___x_794_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0___redArg(v___x_793_, v_fvarId_783_);
lean_dec(v___x_793_);
if (lean_obj_tag(v___x_794_) == 1)
{
lean_object* v_val_795_; lean_object* v___x_796_; 
v_val_795_ = lean_ctor_get(v___x_794_, 0);
lean_inc(v_val_795_);
lean_dec_ref_known(v___x_794_, 1);
v___x_796_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0___redArg(v_a_785_, v_fvarId_783_);
if (lean_obj_tag(v___x_796_) == 1)
{
lean_object* v_val_797_; lean_object* v_paramIdx_798_; lean_object* v___x_800_; uint8_t v_isShared_801_; uint8_t v_isSharedCheck_928_; 
v_val_797_ = lean_ctor_get(v___x_796_, 0);
lean_inc(v_val_797_);
lean_dec_ref_known(v___x_796_, 1);
v_paramIdx_798_ = lean_ctor_get(v_val_797_, 0);
v_isSharedCheck_928_ = !lean_is_exclusive(v_val_797_);
if (v_isSharedCheck_928_ == 0)
{
lean_object* v_unused_929_; 
v_unused_929_ = lean_ctor_get(v_val_797_, 1);
lean_dec(v_unused_929_);
v___x_800_ = v_val_797_;
v_isShared_801_ = v_isSharedCheck_928_;
goto v_resetjp_799_;
}
else
{
lean_inc(v_paramIdx_798_);
lean_dec(v_val_797_);
v___x_800_ = lean_box(0);
v_isShared_801_ = v_isSharedCheck_928_;
goto v_resetjp_799_;
}
v_resetjp_799_:
{
lean_object* v___x_802_; lean_object* v___x_803_; 
v___x_802_ = lean_box(0);
v___x_803_ = lean_array_get(v___x_802_, v_args_784_, v_paramIdx_798_);
if (lean_obj_tag(v___x_803_) == 1)
{
lean_object* v_fvarId_804_; lean_object* v___x_806_; uint8_t v_isShared_807_; uint8_t v_isSharedCheck_925_; 
v_fvarId_804_ = lean_ctor_get(v___x_803_, 0);
v_isSharedCheck_925_ = !lean_is_exclusive(v___x_803_);
if (v_isSharedCheck_925_ == 0)
{
v___x_806_ = v___x_803_;
v_isShared_807_ = v_isSharedCheck_925_;
goto v_resetjp_805_;
}
else
{
lean_inc(v_fvarId_804_);
lean_dec(v___x_803_);
v___x_806_ = lean_box(0);
v_isShared_807_ = v_isSharedCheck_925_;
goto v_resetjp_805_;
}
v_resetjp_805_:
{
uint8_t v___x_808_; lean_object* v___y_809_; uint8_t v___y_810_; 
v___x_808_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_findCtor_x3f___redArg(v_fvarId_804_, v_a_787_, v_a_789_, v_a_791_);
v___y_809_ = _res.v0;
v___y_810_ = _res.v1;
}
lean_dec(v_fvarId_804_);
if (v___y_810_ == 0)
{
if (lean_obj_tag(v___y_809_) == 1)
{
lean_object* v_val_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_921_; 
v_val_811_ = lean_ctor_get(v___y_809_, 0);
v_isSharedCheck_921_ = !lean_is_exclusive(v___y_809_);
if (v_isSharedCheck_921_ == 0)
{
v___x_813_ = v___y_809_;
v_isShared_814_ = v_isSharedCheck_921_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_val_811_);
lean_dec(v___y_809_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_921_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_815_ = l_Lean_Compiler_LCNF_Simp_CtorInfo_getName(v_val_811_);
v___x_816_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_val_795_, v___x_815_);
lean_dec(v___x_815_);
lean_dec(v_val_795_);
if (lean_obj_tag(v___x_816_) == 1)
{
lean_object* v_val_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_918_; 
v_val_817_ = lean_ctor_get(v___x_816_, 0);
v_isSharedCheck_918_ = !lean_is_exclusive(v___x_816_);
if (v_isSharedCheck_918_ == 0)
{
v___x_819_ = v___x_816_;
v_isShared_820_ = v_isSharedCheck_918_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_val_817_);
lean_dec(v___x_816_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_918_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
uint8_t v_default_821_; 
v_default_821_ = lean_ctor_get_uint8(v_val_817_, sizeof(void*)*1);
if (v_default_821_ == 0)
{
if (lean_obj_tag(v_val_811_) == 0)
{
lean_object* v_decl_822_; uint8_t v_dependsOnDiscr_823_; lean_object* v_val_824_; lean_object* v_args_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_858_; 
lean_del_object(v___x_813_);
lean_del_object(v___x_806_);
lean_del_object(v___x_800_);
v_decl_822_ = lean_ctor_get(v_val_817_, 0);
lean_inc_ref(v_decl_822_);
v_dependsOnDiscr_823_ = lean_ctor_get_uint8(v_val_817_, sizeof(void*)*1 + 1);
lean_dec(v_val_817_);
v_val_824_ = lean_ctor_get(v_val_811_, 0);
v_args_825_ = lean_ctor_get(v_val_811_, 1);
v_isSharedCheck_858_ = !lean_is_exclusive(v_val_811_);
if (v_isSharedCheck_858_ == 0)
{
v___x_827_ = v_val_811_;
v_isShared_828_ = v_isSharedCheck_858_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_args_825_);
lean_inc(v_val_824_);
lean_dec(v_val_811_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_858_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v___y_830_; lean_object* v_numParams_848_; lean_object* v___x_849_; lean_object* v___x_850_; uint8_t v___x_851_; 
v_numParams_848_ = lean_ctor_get(v_val_824_, 3);
lean_inc(v_numParams_848_);
lean_dec_ref(v_val_824_);
v___x_849_ = lean_unsigned_to_nat(0u);
v___x_850_ = lean_array_get_size(v_args_825_);
v___x_851_ = lean_nat_dec_le(v_numParams_848_, v___x_849_);
if (v___x_851_ == 0)
{
lean_object* v___x_853_; 
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 1, v___x_850_);
lean_ctor_set(v___x_827_, 0, v_numParams_848_);
v___x_853_ = v___x_827_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_numParams_848_);
lean_ctor_set(v_reuseFailAlloc_854_, 1, v___x_850_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
v___y_830_ = v___x_853_;
goto v___jp_829_;
}
}
else
{
lean_object* v___x_856_; 
lean_dec(v_numParams_848_);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 1, v___x_850_);
lean_ctor_set(v___x_827_, 0, v___x_849_);
v___x_856_ = v___x_827_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v___x_849_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v___x_850_);
v___x_856_ = v_reuseFailAlloc_857_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
v___y_830_ = v___x_856_;
goto v___jp_829_;
}
}
v___jp_829_:
{
lean_object* v_fvarId_831_; lean_object* v_lower_832_; lean_object* v_upper_833_; lean_object* v___x_835_; uint8_t v_isShared_836_; uint8_t v_isSharedCheck_847_; 
v_fvarId_831_ = lean_ctor_get(v_decl_822_, 0);
lean_inc(v_fvarId_831_);
lean_dec_ref(v_decl_822_);
v_lower_832_ = lean_ctor_get(v___y_830_, 0);
v_upper_833_ = lean_ctor_get(v___y_830_, 1);
v_isSharedCheck_847_ = !lean_is_exclusive(v___y_830_);
if (v_isSharedCheck_847_ == 0)
{
v___x_835_ = v___y_830_;
v_isShared_836_ = v_isSharedCheck_847_;
goto v_resetjp_834_;
}
else
{
lean_inc(v_upper_833_);
lean_inc(v_lower_832_);
lean_dec(v___y_830_);
v___x_835_ = lean_box(0);
v_isShared_836_ = v_isSharedCheck_847_;
goto v_resetjp_834_;
}
v_resetjp_834_:
{
lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_841_; 
v___x_837_ = l_Array_toSubarray___redArg(v_args_825_, v_lower_832_, v_upper_833_);
v___x_838_ = l_Subarray_copy___redArg(v___x_837_);
v___x_839_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpNewArgs(v_args_784_, v_paramIdx_798_, v___x_838_, v_dependsOnDiscr_823_);
lean_dec_ref(v___x_838_);
if (v_isShared_836_ == 0)
{
lean_ctor_set_tag(v___x_835_, 3);
lean_ctor_set(v___x_835_, 1, v___x_839_);
lean_ctor_set(v___x_835_, 0, v_fvarId_831_);
v___x_841_ = v___x_835_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_846_; 
v_reuseFailAlloc_846_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_846_, 0, v_fvarId_831_);
lean_ctor_set(v_reuseFailAlloc_846_, 1, v___x_839_);
v___x_841_ = v_reuseFailAlloc_846_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
lean_object* v___x_843_; 
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 0, v___x_841_);
v___x_843_ = v___x_819_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v___x_841_);
v___x_843_ = v_reuseFailAlloc_845_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
uint8_t v_tag_844_; 
v_tag_844_ = 0;
struct lean_results_1 _res = {v___x_843_, v_tag_844_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_decl_859_; uint8_t v_dependsOnDiscr_860_; lean_object* v_n_861_; lean_object* v___x_863_; uint8_t v_isShared_864_; uint8_t v_isSharedCheck_905_; 
v_decl_859_ = lean_ctor_get(v_val_817_, 0);
lean_inc_ref(v_decl_859_);
v_dependsOnDiscr_860_ = lean_ctor_get_uint8(v_val_817_, sizeof(void*)*1 + 1);
lean_dec(v_val_817_);
v_n_861_ = lean_ctor_get(v_val_811_, 0);
v_isSharedCheck_905_ = !lean_is_exclusive(v_val_811_);
if (v_isSharedCheck_905_ == 0)
{
v___x_863_ = v_val_811_;
v_isShared_864_ = v_isSharedCheck_905_;
goto v_resetjp_862_;
}
else
{
lean_inc(v_n_861_);
lean_dec(v_val_811_);
v___x_863_ = lean_box(0);
v_isShared_864_ = v_isSharedCheck_905_;
goto v_resetjp_862_;
}
v_resetjp_862_:
{
lean_object* v_zero_865_; uint8_t v_isZero_866_; 
v_zero_865_ = lean_unsigned_to_nat(0u);
v_isZero_866_ = lean_nat_dec_eq(v_n_861_, v_zero_865_);
if (v_isZero_866_ == 1)
{
lean_object* v_fvarId_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_871_; 
lean_del_object(v___x_863_);
lean_dec(v_n_861_);
lean_del_object(v___x_813_);
lean_del_object(v___x_806_);
v_fvarId_867_ = lean_ctor_get(v_decl_859_, 0);
lean_inc(v_fvarId_867_);
lean_dec_ref(v_decl_859_);
v___x_868_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__0));
v___x_869_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpNewArgs(v_args_784_, v_paramIdx_798_, v___x_868_, v_dependsOnDiscr_860_);
if (v_isShared_801_ == 0)
{
lean_ctor_set_tag(v___x_800_, 3);
lean_ctor_set(v___x_800_, 1, v___x_869_);
lean_ctor_set(v___x_800_, 0, v_fvarId_867_);
v___x_871_ = v___x_800_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_fvarId_867_);
lean_ctor_set(v_reuseFailAlloc_876_, 1, v___x_869_);
v___x_871_ = v_reuseFailAlloc_876_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
lean_object* v___x_873_; 
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 0, v___x_871_);
v___x_873_ = v___x_819_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v___x_871_);
v___x_873_ = v_reuseFailAlloc_875_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
uint8_t v_tag_874_; 
v_tag_874_ = 0;
struct lean_results_1 _res = {v___x_873_, v_tag_874_};
return _res;
}
}
}
else
{
lean_object* v_one_877_; lean_object* v_n_878_; lean_object* v___x_880_; 
v_one_877_ = lean_unsigned_to_nat(1u);
v_n_878_ = lean_nat_sub(v_n_861_, v_one_877_);
lean_dec(v_n_861_);
if (v_isShared_864_ == 0)
{
lean_ctor_set_tag(v___x_863_, 0);
lean_ctor_set(v___x_863_, 0, v_n_878_);
v___x_880_ = v___x_863_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v_n_878_);
v___x_880_ = v_reuseFailAlloc_904_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
lean_object* v___x_882_; 
if (v_isShared_814_ == 0)
{
lean_ctor_set_tag(v___x_813_, 0);
lean_ctor_set(v___x_813_, 0, v___x_880_);
v___x_882_ = v___x_813_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_880_);
v___x_882_ = v_reuseFailAlloc_903_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
lean_object* v___x_883_; lean_object* v___y_884_; uint8_t v___y_885_; 
v___x_883_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__2));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_808_, v___x_882_, v___x_883_, v_a_788_, v_a_789_, v_a_790_, v_a_791_);
v___y_884_ = _res.v0;
v___y_885_ = _res.v1;
}
if (v___y_885_ == 0)
{
lean_object* v_fvarId_886_; lean_object* v_fvarId_887_; lean_object* v___x_889_; 
v_fvarId_886_ = lean_ctor_get(v_decl_859_, 0);
lean_inc(v_fvarId_886_);
lean_dec_ref(v_decl_859_);
v_fvarId_887_ = lean_ctor_get(v___y_884_, 0);
lean_inc(v_fvarId_887_);
if (v_isShared_807_ == 0)
{
lean_ctor_set(v___x_806_, 0, v_fvarId_887_);
v___x_889_ = v___x_806_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_fvarId_887_);
v___x_889_ = v_reuseFailAlloc_901_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_894_; 
v___x_890_ = lean_mk_empty_array_with_capacity(v_one_877_);
v___x_891_ = lean_array_push(v___x_890_, v___x_889_);
v___x_892_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpNewArgs(v_args_784_, v_paramIdx_798_, v___x_891_, v_dependsOnDiscr_860_);
lean_dec_ref(v___x_891_);
if (v_isShared_801_ == 0)
{
lean_ctor_set_tag(v___x_800_, 3);
lean_ctor_set(v___x_800_, 1, v___x_892_);
lean_ctor_set(v___x_800_, 0, v_fvarId_886_);
v___x_894_ = v___x_800_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v_fvarId_886_);
lean_ctor_set(v_reuseFailAlloc_900_, 1, v___x_892_);
v___x_894_ = v_reuseFailAlloc_900_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
lean_object* v___x_895_; lean_object* v___x_897_; 
v___x_895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_895_, 0, v___y_884_);
lean_ctor_set(v___x_895_, 1, v___x_894_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 0, v___x_895_);
v___x_897_ = v___x_819_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v___x_895_);
v___x_897_ = v_reuseFailAlloc_899_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
uint8_t v_tag_898_; 
v_tag_898_ = 0;
struct lean_results_1 _res = {v___x_897_, v_tag_898_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_902_; 
lean_dec_ref(v_decl_859_);
lean_del_object(v___x_819_);
lean_del_object(v___x_806_);
lean_del_object(v___x_800_);
lean_dec(v_paramIdx_798_);
lean_dec_ref(v_args_784_);
v_tag_902_ = 1;
struct lean_results_1 _res = {v___y_884_, v_tag_902_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v_decl_906_; uint8_t v_dependsOnDiscr_907_; lean_object* v_fvarId_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_912_; 
lean_del_object(v___x_813_);
lean_dec(v_val_811_);
lean_del_object(v___x_806_);
v_decl_906_ = lean_ctor_get(v_val_817_, 0);
lean_inc_ref(v_decl_906_);
v_dependsOnDiscr_907_ = lean_ctor_get_uint8(v_val_817_, sizeof(void*)*1 + 1);
lean_dec(v_val_817_);
v_fvarId_908_ = lean_ctor_get(v_decl_906_, 0);
lean_inc(v_fvarId_908_);
lean_dec_ref(v_decl_906_);
v___x_909_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___closed__0));
v___x_910_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpNewArgs(v_args_784_, v_paramIdx_798_, v___x_909_, v_dependsOnDiscr_907_);
if (v_isShared_801_ == 0)
{
lean_ctor_set_tag(v___x_800_, 3);
lean_ctor_set(v___x_800_, 1, v___x_910_);
lean_ctor_set(v___x_800_, 0, v_fvarId_908_);
v___x_912_ = v___x_800_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v_fvarId_908_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v___x_910_);
v___x_912_ = v_reuseFailAlloc_917_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
lean_object* v___x_914_; 
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 0, v___x_912_);
v___x_914_ = v___x_819_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v___x_912_);
v___x_914_ = v_reuseFailAlloc_916_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
uint8_t v_tag_915_; 
v_tag_915_ = 0;
struct lean_results_1 _res = {v___x_914_, v_tag_915_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_919_; uint8_t v_tag_920_; 
lean_dec(v___x_816_);
lean_del_object(v___x_813_);
lean_dec(v_val_811_);
lean_del_object(v___x_806_);
lean_del_object(v___x_800_);
lean_dec(v_paramIdx_798_);
lean_dec_ref(v_args_784_);
v___x_919_ = lean_box(0);
v_tag_920_ = 0;
struct lean_results_1 _res = {v___x_919_, v_tag_920_};
return _res;
}
}
}
else
{
lean_object* v___x_922_; uint8_t v_tag_923_; 
lean_dec(v___y_809_);
lean_del_object(v___x_806_);
lean_del_object(v___x_800_);
lean_dec(v_paramIdx_798_);
lean_dec(v_val_795_);
lean_dec_ref(v_args_784_);
v___x_922_ = lean_box(0);
v_tag_923_ = 0;
struct lean_results_1 _res = {v___x_922_, v_tag_923_};
return _res;
}
}
else
{
uint8_t v_tag_924_; 
lean_del_object(v___x_806_);
lean_del_object(v___x_800_);
lean_dec(v_paramIdx_798_);
lean_dec(v_val_795_);
lean_dec_ref(v_args_784_);
v_tag_924_ = 1;
struct lean_results_1 _res = {v___y_809_, v_tag_924_};
return _res;
}
}
}
else
{
lean_object* v___x_926_; uint8_t v_tag_927_; 
lean_dec(v___x_803_);
lean_del_object(v___x_800_);
lean_dec(v_paramIdx_798_);
lean_dec(v_val_795_);
lean_dec_ref(v_args_784_);
v___x_926_ = lean_box(0);
v_tag_927_ = 0;
struct lean_results_1 _res = {v___x_926_, v_tag_927_};
return _res;
}
}
}
else
{
lean_object* v___x_930_; uint8_t v_tag_931_; 
lean_dec(v___x_796_);
lean_dec(v_val_795_);
lean_dec_ref(v_args_784_);
v___x_930_ = lean_box(0);
v_tag_931_ = 0;
struct lean_results_1 _res = {v___x_930_, v_tag_931_};
return _res;
}
}
else
{
lean_object* v___x_932_; uint8_t v_tag_933_; 
lean_dec(v___x_794_);
lean_dec_ref(v_args_784_);
v___x_932_ = lean_box(0);
v_tag_933_ = 0;
struct lean_results_1 _res = {v___x_932_, v_tag_933_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f___boxed(lean_object* v_fvarId_934_, lean_object* v_args_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_){
_start:
{
lean_object* v_res_944_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f(v_fvarId_934_, v_args_935_, v_a_936_, v_a_937_, v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_);
v_res_944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_944_, 0, _res.v0);
}
lean_dec(v_a_942_);
lean_dec_ref(v_a_941_);
lean_dec(v_a_940_);
lean_dec_ref(v_a_939_);
lean_dec_ref(v_a_938_);
lean_dec(v_a_937_);
lean_dec(v_a_936_);
lean_dec(v_fvarId_934_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__3(lean_object* v___x_945_, lean_object* v_init_946_, lean_object* v_x_947_){
_start:
{
if (!lean_is_scalar(v_x_947_))
{
lean_object* v_k_948_; lean_object* v_l_949_; lean_object* v_r_950_; lean_object* v___x_951_; 
v_k_948_ = lean_ctor_get(v_x_947_, 1);
v_l_949_ = lean_ctor_get(v_x_947_, 3);
v_r_950_ = lean_ctor_get(v_x_947_, 4);
v___x_951_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__3(v___x_945_, v_init_946_, v_l_949_);
if (lean_ptr_tag(v___x_951_) == 0)
{
return v___x_951_;
}
else
{
uint8_t v___x_952_; 
lean_dec_ref_known(v___x_951_, 1);
v___x_952_ = l_Lean_NameSet_contains(v___x_945_, v_k_948_);
if (v___x_952_ == 0)
{
lean_object* v___x_953_; 
v___x_953_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__2));
return v___x_953_;
}
else
{
lean_object* v___x_954_; 
v___x_954_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__3));
v_init_946_ = v___x_954_;
v_x_947_ = v_r_950_;
goto _start;
}
}
}
else
{
lean_object* v___x_956_; 
v___x_956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_956_, 0, v_init_946_);
return v___x_956_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__3___boxed(lean_object* v___x_957_, lean_object* v_init_958_, lean_object* v_x_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__3(v___x_957_, v_init_958_, v_x_959_);
lean_dec(v_x_959_);
lean_dec(v___x_957_);
return v_res_960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2___redArg(lean_object* v___x_961_, lean_object* v_a_962_, lean_object* v_init_963_, lean_object* v_x_964_){
_start:
{
if (!lean_is_scalar(v_x_964_))
{
lean_object* v_k_966_; lean_object* v_l_967_; lean_object* v_r_968_; lean_object* v___y_969_; uint8_t v___y_970_; lean_object* v_a_971_; uint8_t v___x_972_; 
v_k_966_ = lean_ctor_get(v_x_964_, 1);
lean_inc(v_k_966_);
v_l_967_ = lean_ctor_get(v_x_964_, 3);
lean_inc(v_l_967_);
v_r_968_ = lean_ctor_get(v_x_964_, 4);
lean_inc(v_r_968_);
lean_dec_ref_known(v_x_964_, 5);
lean_inc_ref(v_a_962_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2___redArg(v___x_961_, v_a_962_, v_init_963_, v_l_967_);
v___y_969_ = _res.v0;
v___y_970_ = _res.v1;
}
v_a_971_ = lean_ctor_get(v___y_969_, 0);
lean_inc(v_a_971_);
lean_dec(v___y_969_);
v___x_972_ = l_Lean_NameSet_contains(v___x_961_, v_k_966_);
if (v___x_972_ == 0)
{
lean_object* v___x_973_; 
lean_inc_ref(v_a_962_);
v___x_973_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_966_, v_a_962_, v_a_971_);
v_init_963_ = v___x_973_;
v_x_964_ = v_r_968_;
goto _start;
}
else
{
lean_dec(v_k_966_);
v_init_963_ = v_a_971_;
v_x_964_ = v_r_968_;
goto _start;
}
}
else
{
lean_object* v___x_978_; uint8_t v_tag_979_; 
lean_dec_ref(v_a_962_);
v___x_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_978_, 0, v_init_963_);
v_tag_979_ = 0;
struct lean_results_1 _res = {v___x_978_, v_tag_979_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2___redArg___boxed(lean_object* v___x_980_, lean_object* v_a_981_, lean_object* v_init_982_, lean_object* v_x_983_, lean_object* v___y_984_){
_start:
{
lean_object* v_res_985_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2___redArg(v___x_980_, v_a_981_, v_init_982_, v_x_983_);
v_res_985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_985_, 0, _res.v0);
}
lean_dec(v___x_980_);
return v_res_985_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__4(lean_object* v_discr_991_, lean_object* v___x_992_, lean_object* v_val_993_, lean_object* v_fst_994_, lean_object* v_params_995_, lean_object* v_snd_996_, lean_object* v_as_997_, size_t v_sz_998_, size_t v_i_999_, lean_object* v_b_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_){
_start:
{
lean_object* v_a_1010_; uint8_t v___x_1015_; 
v___x_1015_ = lean_usize_dec_lt(v_i_999_, v_sz_998_);
if (v___x_1015_ == 0)
{
uint8_t v_tag_1016_; 
lean_dec_ref(v_params_995_);
lean_dec_ref(v_fst_994_);
lean_dec_ref(v_val_993_);
lean_dec(v___x_992_);
lean_dec(v_discr_991_);
v_tag_1016_ = 0;
struct lean_results_1 _res = {v_b_1000_, v_tag_1016_};
return _res;
}
else
{
lean_object* v_snd_1017_; lean_object* v_fst_1018_; lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1122_; 
v_snd_1017_ = lean_ctor_get(v_b_1000_, 1);
v_fst_1018_ = lean_ctor_get(v_b_1000_, 0);
v_isSharedCheck_1122_ = !lean_is_exclusive(v_b_1000_);
if (v_isSharedCheck_1122_ == 0)
{
v___x_1020_ = v_b_1000_;
v_isShared_1021_ = v_isSharedCheck_1122_;
goto v_resetjp_1019_;
}
else
{
lean_inc(v_snd_1017_);
lean_inc(v_fst_1018_);
lean_dec(v_b_1000_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1122_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
lean_object* v_fst_1022_; lean_object* v_snd_1023_; lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1121_; 
v_fst_1022_ = lean_ctor_get(v_snd_1017_, 0);
v_snd_1023_ = lean_ctor_get(v_snd_1017_, 1);
v_isSharedCheck_1121_ = !lean_is_exclusive(v_snd_1017_);
if (v_isSharedCheck_1121_ == 0)
{
v___x_1025_ = v_snd_1017_;
v_isShared_1026_ = v_isSharedCheck_1121_;
goto v_resetjp_1024_;
}
else
{
lean_inc(v_snd_1023_);
lean_inc(v_fst_1022_);
lean_dec(v_snd_1017_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1121_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
uint8_t v___x_1027_; lean_object* v_a_1028_; lean_object* v___y_1030_; lean_object* v___y_1031_; uint8_t v___y_1032_; lean_object* v___y_1033_; lean_object* v___y_1034_; lean_object* v_a_1035_; 
v___x_1027_ = 0;
v_a_1028_ = lean_array_uget_borrowed(v_as_997_, v_i_999_);
if (lean_obj_tag(v_a_1028_) == 0)
{
lean_object* v_ctorName_1047_; lean_object* v_params_1048_; lean_object* v_code_1049_; uint8_t v___x_1050_; lean_object* v___y_1051_; uint8_t v___y_1052_; 
lean_del_object(v___x_1025_);
lean_del_object(v___x_1020_);
v_ctorName_1047_ = lean_ctor_get(v_a_1028_, 0);
v_params_1048_ = lean_ctor_get(v_a_1028_, 1);
v_code_1049_ = lean_ctor_get(v_a_1028_, 2);
v___x_1050_ = 0;
lean_inc_ref(v_params_1048_);
lean_inc(v_ctorName_1047_);
lean_inc(v_discr_991_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_DiscrM_0__Lean_Compiler_LCNF_Simp_withDiscrCtorImp_updateCtx(v_discr_991_, v_ctorName_1047_, v_params_1048_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_);
v___y_1051_ = _res.v0;
v___y_1052_ = _res.v1;
}
if (v___y_1052_ == 0)
{
lean_object* v___y_1053_; uint8_t v___y_1054_; 
lean_inc_ref(v_code_1049_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(v_code_1049_, v___y_1001_, v___y_1002_, v___y_1051_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
lean_dec(v___y_1051_);
if (v___y_1054_ == 0)
{
uint8_t v___x_1055_; 
v___x_1055_ = l_Lean_NameSet_contains(v___x_992_, v_ctorName_1047_);
if (v___x_1055_ == 0)
{
lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; 
lean_inc_ref(v_a_1028_);
v___x_1056_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1028_, v___y_1053_);
v___x_1057_ = lean_array_push(v_snd_1023_, v___x_1056_);
v___x_1058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1058_, 0, v_fst_1022_);
lean_ctor_set(v___x_1058_, 1, v___x_1057_);
v___x_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1059_, 0, v_fst_1018_);
lean_ctor_set(v___x_1059_, 1, v___x_1058_);
v_a_1010_ = v___x_1059_;
goto v___jp_1009_;
}
else
{
lean_object* v_paramIdx_1060_; lean_object* v___y_1061_; uint8_t v___y_1062_; 
v_paramIdx_1060_ = lean_ctor_get(v_val_993_, 0);
lean_inc(v___y_1053_);
lean_inc_ref(v_params_1048_);
lean_inc_ref(v_fst_994_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt(v_fst_994_, v_params_995_, v_paramIdx_1060_, v_params_1048_, v___y_1053_, v___x_1050_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_);
v___y_1061_ = _res.v0;
v___y_1062_ = _res.v1;
}
if (v___y_1062_ == 0)
{
lean_object* v_decl_1063_; uint8_t v_dependsOnDiscr_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___y_1069_; uint8_t v___y_1070_; 
v_decl_1063_ = lean_ctor_get(v___y_1061_, 0);
lean_inc_ref_n(v_decl_1063_, 2);
v_dependsOnDiscr_1064_ = lean_ctor_get_uint8(v___y_1061_, sizeof(void*)*1 + 1);
v___x_1065_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1065_, 0, v_decl_1063_);
v___x_1066_ = lean_array_push(v_fst_1022_, v___x_1065_);
lean_inc(v_ctorName_1047_);
v___x_1067_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_ctorName_1047_, v___y_1061_, v_fst_1018_);
lean_inc_ref(v_params_1048_);
lean_inc(v_paramIdx_1060_);
lean_inc_ref(v_params_995_);
v___x_1068_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp(v_params_995_, v_paramIdx_1060_, v_params_1048_, v_dependsOnDiscr_1064_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_1027_, v___y_1053_, v___y_1005_);
v___y_1069_ = _res.v0;
v___y_1070_ = _res.v1;
}
lean_dec(v___y_1053_);
if (v___y_1070_ == 0)
{
lean_object* v_fvarId_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
lean_dec(v___y_1069_);
v_fvarId_1071_ = lean_ctor_get(v_decl_1063_, 0);
lean_inc(v_fvarId_1071_);
lean_dec_ref(v_decl_1063_);
v___x_1072_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1072_, 0, v_fvarId_1071_);
lean_ctor_set(v___x_1072_, 1, v___x_1068_);
lean_inc_ref(v_a_1028_);
v___x_1073_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1028_, v___x_1072_);
v___x_1074_ = lean_array_push(v_snd_1023_, v___x_1073_);
v___x_1075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1066_);
lean_ctor_set(v___x_1075_, 1, v___x_1074_);
v___x_1076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1076_, 0, v___x_1067_);
lean_ctor_set(v___x_1076_, 1, v___x_1075_);
v_a_1010_ = v___x_1076_;
goto v___jp_1009_;
}
else
{
uint8_t v_tag_1077_; 
lean_dec_ref(v___x_1068_);
lean_dec(v___x_1067_);
lean_dec_ref(v___x_1066_);
lean_dec_ref(v_decl_1063_);
lean_dec(v_snd_1023_);
lean_dec_ref(v_params_995_);
lean_dec_ref(v_fst_994_);
lean_dec_ref(v_val_993_);
lean_dec(v___x_992_);
lean_dec(v_discr_991_);
v_tag_1077_ = 1;
struct lean_results_1 _res = {v___y_1069_, v_tag_1077_};
return _res;
}
}
else
{
uint8_t v_tag_1078_; 
lean_dec(v___y_1053_);
lean_dec(v_snd_1023_);
lean_dec(v_fst_1022_);
lean_dec(v_fst_1018_);
lean_dec_ref(v_params_995_);
lean_dec_ref(v_fst_994_);
lean_dec_ref(v_val_993_);
lean_dec(v___x_992_);
lean_dec(v_discr_991_);
v_tag_1078_ = 1;
struct lean_results_1 _res = {v___y_1061_, v_tag_1078_};
return _res;
}
}
}
else
{
uint8_t v_tag_1079_; 
lean_dec(v_snd_1023_);
lean_dec(v_fst_1022_);
lean_dec(v_fst_1018_);
lean_dec_ref(v_params_995_);
lean_dec_ref(v_fst_994_);
lean_dec_ref(v_val_993_);
lean_dec(v___x_992_);
lean_dec(v_discr_991_);
v_tag_1079_ = 1;
struct lean_results_1 _res = {v___y_1053_, v_tag_1079_};
return _res;
}
}
else
{
uint8_t v_tag_1080_; 
lean_dec(v_snd_1023_);
lean_dec(v_fst_1022_);
lean_dec(v_fst_1018_);
lean_dec_ref(v_params_995_);
lean_dec_ref(v_fst_994_);
lean_dec_ref(v_val_993_);
lean_dec(v___x_992_);
lean_dec(v_discr_991_);
v_tag_1080_ = 1;
struct lean_results_1 _res = {v___y_1051_, v_tag_1080_};
return _res;
}
}
else
{
lean_object* v_code_1081_; lean_object* v___y_1082_; uint8_t v___y_1083_; 
v_code_1081_ = lean_ctor_get(v_a_1028_, 0);
lean_inc_ref(v_code_1081_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(v_code_1081_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_);
v___y_1082_ = _res.v0;
v___y_1083_ = _res.v1;
}
if (v___y_1083_ == 0)
{
lean_object* v___x_1089_; lean_object* v___y_1091_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v_a_1119_; 
v___x_1089_ = l_Lean_Compiler_LCNF_Cases_getCtorNames___redArg(v_snd_996_);
v___x_1117_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate_spec__0___closed__3));
v___x_1118_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__3(v___x_1089_, v___x_1117_, v___x_992_);
v_a_1119_ = lean_ctor_get(v___x_1118_, 0);
lean_inc(v_a_1119_);
lean_dec_ref(v___x_1118_);
v___y_1091_ = v_a_1119_;
goto v___jp_1090_;
v___jp_1084_:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
lean_inc_ref(v_a_1028_);
v___x_1085_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1028_, v___y_1082_);
v___x_1086_ = lean_array_push(v_snd_1023_, v___x_1085_);
v___x_1087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1087_, 0, v_fst_1022_);
lean_ctor_set(v___x_1087_, 1, v___x_1086_);
v___x_1088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1088_, 0, v_fst_1018_);
lean_ctor_set(v___x_1088_, 1, v___x_1087_);
v_a_1010_ = v___x_1088_;
goto v___jp_1009_;
}
v___jp_1090_:
{
lean_object* v_fst_1092_; 
v_fst_1092_ = lean_ctor_get(v___y_1091_, 0);
lean_inc(v_fst_1092_);
lean_dec_ref(v___y_1091_);
if (!lean_is_scalar(v_fst_1092_))
{
lean_object* v_val_1093_; lean_object* v___x_1095_; uint8_t v_isShared_1096_; uint8_t v_isSharedCheck_1116_; 
v_val_1093_ = lean_ctor_get(v_fst_1092_, 0);
v_isSharedCheck_1116_ = !lean_is_exclusive(v_fst_1092_);
if (v_isSharedCheck_1116_ == 0)
{
v___x_1095_ = v_fst_1092_;
v_isShared_1096_ = v_isSharedCheck_1116_;
goto v_resetjp_1094_;
}
else
{
lean_inc(v_val_1093_);
lean_dec(v_fst_1092_);
v___x_1095_ = lean_box(0);
v_isShared_1096_ = v_isSharedCheck_1116_;
goto v_resetjp_1094_;
}
v_resetjp_1094_:
{
uint8_t v___x_1097_; 
v___x_1097_ = lean_unbox(v_val_1093_);
lean_dec(v_val_1093_);
if (v___x_1097_ == 0)
{
lean_del_object(v___x_1095_);
lean_dec(v___x_1089_);
lean_del_object(v___x_1025_);
lean_del_object(v___x_1020_);
goto v___jp_1084_;
}
else
{
lean_object* v_paramIdx_1098_; lean_object* v___x_1099_; lean_object* v___y_1100_; uint8_t v___y_1101_; 
v_paramIdx_1098_ = lean_ctor_get(v_val_993_, 0);
v___x_1099_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt_go___closed__1));
lean_inc(v___y_1082_);
lean_inc_ref(v_fst_994_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJpAlt(v_fst_994_, v_params_995_, v_paramIdx_1098_, v___x_1099_, v___y_1082_, v___x_1015_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_);
v___y_1100_ = _res.v0;
v___y_1101_ = _res.v1;
}
if (v___y_1101_ == 0)
{
lean_object* v_decl_1102_; uint8_t v_dependsOnDiscr_1103_; lean_object* v___x_1105_; 
v_decl_1102_ = lean_ctor_get(v___y_1100_, 0);
lean_inc_ref_n(v_decl_1102_, 2);
v_dependsOnDiscr_1103_ = lean_ctor_get_uint8(v___y_1100_, sizeof(void*)*1 + 1);
if (v_isShared_1096_ == 0)
{
lean_ctor_set_tag(v___x_1095_, 2);
lean_ctor_set(v___x_1095_, 0, v_decl_1102_);
v___x_1105_ = v___x_1095_;
goto v_reusejp_1104_;
}
else
{
lean_object* v_reuseFailAlloc_1114_; 
v_reuseFailAlloc_1114_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1114_, 0, v_decl_1102_);
v___x_1105_ = v_reuseFailAlloc_1114_;
goto v_reusejp_1104_;
}
v_reusejp_1104_:
{
lean_object* v___x_1106_; lean_object* v___y_1107_; uint8_t v___y_1108_; 
v___x_1106_ = lean_array_push(v_fst_1022_, v___x_1105_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCode___redArg(v___x_1027_, v___y_1082_, v___y_1005_);
v___y_1107_ = _res.v0;
v___y_1108_ = _res.v1;
}
lean_dec(v___y_1082_);
if (v___y_1108_ == 0)
{
lean_object* v___y_1109_; uint8_t v___y_1110_; 
lean_dec(v___y_1107_);
lean_inc(v___x_992_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2___redArg(v___x_1089_, v___y_1100_, v_fst_1018_, v___x_992_);
v___y_1109_ = _res.v0;
v___y_1110_ = _res.v1;
}
lean_dec(v___x_1089_);
if (v___y_1110_ == 0)
{
lean_object* v_a_1111_; 
v_a_1111_ = lean_ctor_get(v___y_1109_, 0);
lean_inc(v_a_1111_);
lean_dec(v___y_1109_);
lean_inc(v_paramIdx_1098_);
v___y_1030_ = v_decl_1102_;
v___y_1031_ = v___x_1106_;
v___y_1032_ = v_dependsOnDiscr_1103_;
v___y_1033_ = v___x_1099_;
v___y_1034_ = v_paramIdx_1098_;
v_a_1035_ = v_a_1111_;
goto v___jp_1029_;
}
else
{
uint8_t v_tag_1112_; 
lean_dec_ref(v___x_1106_);
lean_dec_ref(v_decl_1102_);
lean_del_object(v___x_1025_);
lean_dec(v_snd_1023_);
lean_del_object(v___x_1020_);
lean_dec_ref(v_params_995_);
lean_dec_ref(v_fst_994_);
lean_dec_ref(v_val_993_);
lean_dec(v___x_992_);
lean_dec(v_discr_991_);
v_tag_1112_ = 1;
struct lean_results_1 _res = {v___y_1109_, v_tag_1112_};
return _res;
}
}
else
{
uint8_t v_tag_1113_; 
lean_dec_ref(v___x_1106_);
lean_dec_ref(v_decl_1102_);
lean_dec(v___y_1100_);
lean_dec(v___x_1089_);
lean_del_object(v___x_1025_);
lean_dec(v_snd_1023_);
lean_del_object(v___x_1020_);
lean_dec(v_fst_1018_);
lean_dec_ref(v_params_995_);
lean_dec_ref(v_fst_994_);
lean_dec_ref(v_val_993_);
lean_dec(v___x_992_);
lean_dec(v_discr_991_);
v_tag_1113_ = 1;
struct lean_results_1 _res = {v___y_1107_, v_tag_1113_};
return _res;
}
}
}
else
{
uint8_t v_tag_1115_; 
lean_del_object(v___x_1095_);
lean_dec(v___x_1089_);
lean_dec(v___y_1082_);
lean_del_object(v___x_1025_);
lean_dec(v_snd_1023_);
lean_dec(v_fst_1022_);
lean_del_object(v___x_1020_);
lean_dec(v_fst_1018_);
lean_dec_ref(v_params_995_);
lean_dec_ref(v_fst_994_);
lean_dec_ref(v_val_993_);
lean_dec(v___x_992_);
lean_dec(v_discr_991_);
v_tag_1115_ = 1;
struct lean_results_1 _res = {v___y_1100_, v_tag_1115_};
return _res;
}
}
}
}
else
{
lean_dec(v___x_1089_);
lean_del_object(v___x_1025_);
lean_del_object(v___x_1020_);
goto v___jp_1084_;
}
}
}
else
{
uint8_t v_tag_1120_; 
lean_del_object(v___x_1025_);
lean_dec(v_snd_1023_);
lean_dec(v_fst_1022_);
lean_del_object(v___x_1020_);
lean_dec(v_fst_1018_);
lean_dec_ref(v_params_995_);
lean_dec_ref(v_fst_994_);
lean_dec_ref(v_val_993_);
lean_dec(v___x_992_);
lean_dec(v_discr_991_);
v_tag_1120_ = 1;
struct lean_results_1 _res = {v___y_1082_, v_tag_1120_};
return _res;
}
}
v___jp_1029_:
{
lean_object* v_fvarId_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1042_; 
v_fvarId_1036_ = lean_ctor_get(v___y_1030_, 0);
lean_inc(v_fvarId_1036_);
lean_dec_ref(v___y_1030_);
lean_inc_ref(v_params_995_);
v___x_1037_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_mkJmpArgsAtJp(v_params_995_, v___y_1034_, v___y_1033_, v___y_1032_);
v___x_1038_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1038_, 0, v_fvarId_1036_);
lean_ctor_set(v___x_1038_, 1, v___x_1037_);
lean_inc(v_a_1028_);
v___x_1039_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1028_, v___x_1038_);
v___x_1040_ = lean_array_push(v_snd_1023_, v___x_1039_);
if (v_isShared_1026_ == 0)
{
lean_ctor_set(v___x_1025_, 1, v___x_1040_);
lean_ctor_set(v___x_1025_, 0, v___y_1031_);
v___x_1042_ = v___x_1025_;
goto v_reusejp_1041_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v___y_1031_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v___x_1040_);
v___x_1042_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1041_;
}
v_reusejp_1041_:
{
lean_object* v___x_1044_; 
if (v_isShared_1021_ == 0)
{
lean_ctor_set(v___x_1020_, 1, v___x_1042_);
lean_ctor_set(v___x_1020_, 0, v_a_1035_);
v___x_1044_ = v___x_1020_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v_a_1035_);
lean_ctor_set(v_reuseFailAlloc_1045_, 1, v___x_1042_);
v___x_1044_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
v_a_1010_ = v___x_1044_;
goto v___jp_1009_;
}
}
}
}
}
}
v___jp_1009_:
{
size_t v___x_1011_; size_t v___x_1012_; 
v___x_1011_ = ((size_t)1ULL);
v___x_1012_ = lean_usize_add(v_i_999_, v___x_1011_);
v_i_999_ = v___x_1012_;
v_b_1000_ = v_a_1010_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f(lean_object* v_decl_1123_, lean_object* v_k_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_){
_start:
{
lean_object* v_fvarId_1133_; lean_object* v_params_1134_; lean_object* v_type_1135_; lean_object* v_value_1136_; lean_object* v___x_1137_; 
v_fvarId_1133_ = lean_ctor_get(v_decl_1123_, 0);
v_params_1134_ = lean_ctor_get(v_decl_1123_, 2);
lean_inc_ref(v_params_1134_);
v_type_1135_ = lean_ctor_get(v_decl_1123_, 3);
lean_inc_ref(v_type_1135_);
v_value_1136_ = lean_ctor_get(v_decl_1123_, 4);
v___x_1137_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_collectJpCasesInfo_go_spec__0___redArg(v_a_1125_, v_fvarId_1133_);
if (lean_obj_tag(v___x_1137_) == 1)
{
lean_object* v_val_1138_; lean_object* v___x_1140_; uint8_t v_isShared_1141_; uint8_t v_isSharedCheck_1187_; 
v_val_1138_ = lean_ctor_get(v___x_1137_, 0);
v_isSharedCheck_1187_ = !lean_is_exclusive(v___x_1137_);
if (v_isSharedCheck_1187_ == 0)
{
v___x_1140_ = v___x_1137_;
v_isShared_1141_ = v_isSharedCheck_1187_;
goto v_resetjp_1139_;
}
else
{
lean_inc(v_val_1138_);
lean_dec(v___x_1137_);
v___x_1140_ = lean_box(0);
v_isShared_1141_ = v_isSharedCheck_1187_;
goto v_resetjp_1139_;
}
v_resetjp_1139_:
{
lean_object* v_ctorNames_1142_; 
v_ctorNames_1142_ = lean_ctor_get(v_val_1138_, 1);
lean_inc(v_ctorNames_1142_);
if (!lean_is_scalar(v_ctorNames_1142_))
{
lean_object* v___x_1143_; lean_object* v_snd_1144_; lean_object* v_fst_1145_; lean_object* v_typeName_1146_; lean_object* v_resultType_1147_; lean_object* v_discr_1148_; lean_object* v_alts_1149_; uint8_t v___x_1150_; lean_object* v___x_1151_; size_t v_sz_1152_; size_t v___x_1153_; lean_object* v___y_1154_; uint8_t v___y_1155_; 
v___x_1143_ = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_extractJpCases(v_value_1136_);
v_snd_1144_ = lean_ctor_get(v___x_1143_, 1);
lean_inc(v_snd_1144_);
v_fst_1145_ = lean_ctor_get(v___x_1143_, 0);
lean_inc_n(v_fst_1145_, 2);
lean_dec_ref(v___x_1143_);
v_typeName_1146_ = lean_ctor_get(v_snd_1144_, 0);
lean_inc(v_typeName_1146_);
v_resultType_1147_ = lean_ctor_get(v_snd_1144_, 1);
lean_inc_ref(v_resultType_1147_);
v_discr_1148_ = lean_ctor_get(v_snd_1144_, 2);
lean_inc_n(v_discr_1148_, 2);
v_alts_1149_ = lean_ctor_get(v_snd_1144_, 3);
lean_inc_ref(v_alts_1149_);
v___x_1150_ = 0;
v___x_1151_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f___closed__1));
v_sz_1152_ = lean_array_size(v_alts_1149_);
v___x_1153_ = ((size_t)0ULL);
lean_inc_ref(v_params_1134_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__4(v_discr_1148_, v_ctorNames_1142_, v_val_1138_, v_fst_1145_, v_params_1134_, v_snd_1144_, v_alts_1149_, v_sz_1152_, v___x_1153_, v___x_1151_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1154_ = _res.v0;
v___y_1155_ = _res.v1;
}
lean_dec_ref(v_alts_1149_);
lean_dec(v_snd_1144_);
if (v___y_1155_ == 0)
{
lean_object* v_snd_1156_; lean_object* v_fst_1157_; lean_object* v_fst_1158_; lean_object* v_snd_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1183_; 
v_snd_1156_ = lean_ctor_get(v___y_1154_, 1);
lean_inc(v_snd_1156_);
v_fst_1157_ = lean_ctor_get(v___y_1154_, 0);
lean_inc(v_fst_1157_);
lean_dec(v___y_1154_);
v_fst_1158_ = lean_ctor_get(v_snd_1156_, 0);
v_snd_1159_ = lean_ctor_get(v_snd_1156_, 1);
v_isSharedCheck_1183_ = !lean_is_exclusive(v_snd_1156_);
if (v_isSharedCheck_1183_ == 0)
{
v___x_1161_ = v_snd_1156_;
v_isShared_1162_ = v_isSharedCheck_1183_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_snd_1159_);
lean_inc(v_fst_1158_);
lean_dec(v_snd_1156_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1183_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___y_1169_; uint8_t v___y_1170_; 
v___x_1163_ = lean_st_ref_take(v_a_1126_);
lean_inc(v_fvarId_1133_);
v___x_1164_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_1133_, v_fst_1157_, v___x_1163_);
v___x_1165_ = lean_st_ref_put(v_a_1126_, v___x_1164_);
v___x_1166_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1166_, 0, v_typeName_1146_);
lean_ctor_set(v___x_1166_, 1, v_resultType_1147_);
lean_ctor_set(v___x_1166_, 2, v_discr_1148_);
lean_ctor_set(v___x_1166_, 3, v_snd_1159_);
v___x_1167_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1166_);
v___x_1168_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_fst_1145_, v___x_1167_);
lean_dec(v_fst_1145_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_1150_, v_decl_1123_, v_type_1135_, v_params_1134_, v___x_1168_, v_a_1129_);
v___y_1169_ = _res.v0;
v___y_1170_ = _res.v1;
}
if (v___y_1170_ == 0)
{
lean_object* v___y_1171_; uint8_t v___y_1172_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(v_k_1124_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1171_ = _res.v0;
v___y_1172_ = _res.v1;
}
if (v___y_1172_ == 0)
{
lean_object* v___x_1174_; 
if (v_isShared_1162_ == 0)
{
lean_ctor_set_tag(v___x_1161_, 2);
lean_ctor_set(v___x_1161_, 1, v___y_1171_);
lean_ctor_set(v___x_1161_, 0, v___y_1169_);
v___x_1174_ = v___x_1161_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v___y_1169_);
lean_ctor_set(v_reuseFailAlloc_1180_, 1, v___y_1171_);
v___x_1174_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
lean_object* v___x_1175_; lean_object* v___x_1177_; 
v___x_1175_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v_fst_1158_, v___x_1174_);
lean_dec(v_fst_1158_);
if (v_isShared_1141_ == 0)
{
lean_ctor_set(v___x_1140_, 0, v___x_1175_);
v___x_1177_ = v___x_1140_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v___x_1175_);
v___x_1177_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
uint8_t v_tag_1178_; 
v_tag_1178_ = 0;
struct lean_results_1 _res = {v___x_1177_, v_tag_1178_};
return _res;
}
}
}
else
{
uint8_t v_tag_1181_; 
lean_dec(v___y_1169_);
lean_del_object(v___x_1161_);
lean_dec(v_fst_1158_);
lean_del_object(v___x_1140_);
v_tag_1181_ = 1;
struct lean_results_1 _res = {v___y_1171_, v_tag_1181_};
return _res;
}
}
else
{
uint8_t v_tag_1182_; 
lean_del_object(v___x_1161_);
lean_dec(v_fst_1158_);
lean_del_object(v___x_1140_);
lean_dec_ref(v_k_1124_);
v_tag_1182_ = 1;
struct lean_results_1 _res = {v___y_1169_, v_tag_1182_};
return _res;
}
}
}
else
{
uint8_t v_tag_1184_; 
lean_dec(v_discr_1148_);
lean_dec_ref(v_resultType_1147_);
lean_dec(v_typeName_1146_);
lean_dec(v_fst_1145_);
lean_del_object(v___x_1140_);
lean_dec_ref(v_type_1135_);
lean_dec_ref(v_params_1134_);
lean_dec_ref(v_k_1124_);
lean_dec_ref(v_decl_1123_);
v_tag_1184_ = 1;
struct lean_results_1 _res = {v___y_1154_, v_tag_1184_};
return _res;
}
}
else
{
lean_object* v___x_1185_; uint8_t v_tag_1186_; 
lean_del_object(v___x_1140_);
lean_dec(v_val_1138_);
lean_dec_ref(v_type_1135_);
lean_dec_ref(v_params_1134_);
lean_dec_ref(v_k_1124_);
lean_dec_ref(v_decl_1123_);
v___x_1185_ = lean_box(0);
v_tag_1186_ = 0;
struct lean_results_1 _res = {v___x_1185_, v_tag_1186_};
return _res;
}
}
}
else
{
lean_object* v___x_1188_; uint8_t v_tag_1189_; 
lean_dec(v___x_1137_);
lean_dec_ref(v_type_1135_);
lean_dec_ref(v_params_1134_);
lean_dec_ref(v_k_1124_);
lean_dec_ref(v_decl_1123_);
v___x_1188_ = lean_box(0);
v_tag_1189_ = 0;
struct lean_results_1 _res = {v___x_1188_, v_tag_1189_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(lean_object* v_code_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_){
_start:
{
switch(lean_ptr_tag(v_code_1190_))
{
case 0:
{
lean_object* v_decl_1199_; lean_object* v_k_1200_; lean_object* v___y_1201_; uint8_t v___y_1202_; 
v_decl_1199_ = lean_ctor_get(v_code_1190_, 0);
v_k_1200_ = lean_ctor_get(v_code_1190_, 1);
lean_inc_ref(v_k_1200_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(v_k_1200_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_);
v___y_1201_ = _res.v0;
v___y_1202_ = _res.v1;
}
if (v___y_1202_ == 0)
{
size_t v___x_1203_; size_t v___x_1204_; uint8_t v___x_1205_; 
v___x_1203_ = lean_ptr_addr(v_k_1200_);
v___x_1204_ = lean_ptr_addr(v___y_1201_);
v___x_1205_ = lean_usize_dec_eq(v___x_1203_, v___x_1204_);
if (v___x_1205_ == 0)
{
lean_object* v___x_1207_; uint8_t v_isShared_1208_; uint8_t v_isSharedCheck_1213_; 
lean_inc_ref(v_decl_1199_);
v_isSharedCheck_1213_ = !lean_is_exclusive(v_code_1190_);
if (v_isSharedCheck_1213_ == 0)
{
lean_object* v_unused_1214_; lean_object* v_unused_1215_; 
v_unused_1214_ = lean_ctor_get(v_code_1190_, 1);
lean_dec(v_unused_1214_);
v_unused_1215_ = lean_ctor_get(v_code_1190_, 0);
lean_dec(v_unused_1215_);
v___x_1207_ = v_code_1190_;
v_isShared_1208_ = v_isSharedCheck_1213_;
goto v_resetjp_1206_;
}
else
{
lean_dec(v_code_1190_);
v___x_1207_ = lean_box(0);
v_isShared_1208_ = v_isSharedCheck_1213_;
goto v_resetjp_1206_;
}
v_resetjp_1206_:
{
lean_object* v___x_1210_; 
if (v_isShared_1208_ == 0)
{
lean_ctor_set(v___x_1207_, 1, v___y_1201_);
v___x_1210_ = v___x_1207_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v_decl_1199_);
lean_ctor_set(v_reuseFailAlloc_1212_, 1, v___y_1201_);
v___x_1210_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
uint8_t v_tag_1211_; 
v_tag_1211_ = 0;
struct lean_results_1 _res = {v___x_1210_, v_tag_1211_};
return _res;
}
}
}
else
{
size_t v___x_1216_; size_t v___x_1217_; uint8_t v___x_1218_; 
v___x_1216_ = lean_ptr_addr(v_decl_1199_);
v___x_1217_ = lean_ptr_addr(v_decl_1199_);
v___x_1218_ = lean_usize_dec_eq(v___x_1216_, v___x_1217_);
if (v___x_1218_ == 0)
{
lean_object* v___x_1220_; uint8_t v_isShared_1221_; uint8_t v_isSharedCheck_1226_; 
lean_inc_ref(v_decl_1199_);
v_isSharedCheck_1226_ = !lean_is_exclusive(v_code_1190_);
if (v_isSharedCheck_1226_ == 0)
{
lean_object* v_unused_1227_; lean_object* v_unused_1228_; 
v_unused_1227_ = lean_ctor_get(v_code_1190_, 1);
lean_dec(v_unused_1227_);
v_unused_1228_ = lean_ctor_get(v_code_1190_, 0);
lean_dec(v_unused_1228_);
v___x_1220_ = v_code_1190_;
v_isShared_1221_ = v_isSharedCheck_1226_;
goto v_resetjp_1219_;
}
else
{
lean_dec(v_code_1190_);
v___x_1220_ = lean_box(0);
v_isShared_1221_ = v_isSharedCheck_1226_;
goto v_resetjp_1219_;
}
v_resetjp_1219_:
{
lean_object* v___x_1223_; 
if (v_isShared_1221_ == 0)
{
lean_ctor_set(v___x_1220_, 1, v___y_1201_);
v___x_1223_ = v___x_1220_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v_decl_1199_);
lean_ctor_set(v_reuseFailAlloc_1225_, 1, v___y_1201_);
v___x_1223_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
uint8_t v_tag_1224_; 
v_tag_1224_ = 0;
struct lean_results_1 _res = {v___x_1223_, v_tag_1224_};
return _res;
}
}
}
else
{
uint8_t v_tag_1229_; 
lean_dec(v___y_1201_);
v_tag_1229_ = 0;
struct lean_results_1 _res = {v_code_1190_, v_tag_1229_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_code_1190_, 2);
struct lean_results_1 _res = {v___y_1201_, v___y_1202_};
return _res;
}
}
case 1:
{
lean_object* v_decl_1230_; lean_object* v_k_1231_; lean_object* v_params_1232_; lean_object* v_type_1233_; lean_object* v_value_1234_; uint8_t v___x_1235_; lean_object* v___y_1236_; uint8_t v___y_1237_; 
v_decl_1230_ = lean_ctor_get(v_code_1190_, 0);
v_k_1231_ = lean_ctor_get(v_code_1190_, 1);
v_params_1232_ = lean_ctor_get(v_decl_1230_, 2);
v_type_1233_ = lean_ctor_get(v_decl_1230_, 3);
v_value_1234_ = lean_ctor_get(v_decl_1230_, 4);
v___x_1235_ = 0;
lean_inc_ref(v_value_1234_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(v_value_1234_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_);
v___y_1236_ = _res.v0;
v___y_1237_ = _res.v1;
}
if (v___y_1237_ == 0)
{
lean_object* v___y_1238_; uint8_t v___y_1239_; 
lean_inc_ref(v_params_1232_);
lean_inc_ref(v_type_1233_);
lean_inc_ref(v_decl_1230_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_1235_, v_decl_1230_, v_type_1233_, v_params_1232_, v___y_1236_, v_a_1195_);
v___y_1238_ = _res.v0;
v___y_1239_ = _res.v1;
}
if (v___y_1239_ == 0)
{
lean_object* v___y_1240_; uint8_t v___y_1241_; 
lean_inc_ref(v_k_1231_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(v_k_1231_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_);
v___y_1240_ = _res.v0;
v___y_1241_ = _res.v1;
}
if (v___y_1241_ == 0)
{
size_t v___x_1242_; size_t v___x_1243_; uint8_t v___x_1244_; 
v___x_1242_ = lean_ptr_addr(v_k_1231_);
v___x_1243_ = lean_ptr_addr(v___y_1240_);
v___x_1244_ = lean_usize_dec_eq(v___x_1242_, v___x_1243_);
if (v___x_1244_ == 0)
{
lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1252_; 
v_isSharedCheck_1252_ = !lean_is_exclusive(v_code_1190_);
if (v_isSharedCheck_1252_ == 0)
{
lean_object* v_unused_1253_; lean_object* v_unused_1254_; 
v_unused_1253_ = lean_ctor_get(v_code_1190_, 1);
lean_dec(v_unused_1253_);
v_unused_1254_ = lean_ctor_get(v_code_1190_, 0);
lean_dec(v_unused_1254_);
v___x_1246_ = v_code_1190_;
v_isShared_1247_ = v_isSharedCheck_1252_;
goto v_resetjp_1245_;
}
else
{
lean_dec(v_code_1190_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1252_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1249_; 
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 1, v___y_1240_);
lean_ctor_set(v___x_1246_, 0, v___y_1238_);
v___x_1249_ = v___x_1246_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v___y_1238_);
lean_ctor_set(v_reuseFailAlloc_1251_, 1, v___y_1240_);
v___x_1249_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
uint8_t v_tag_1250_; 
v_tag_1250_ = 0;
struct lean_results_1 _res = {v___x_1249_, v_tag_1250_};
return _res;
}
}
}
else
{
size_t v___x_1255_; size_t v___x_1256_; uint8_t v___x_1257_; 
v___x_1255_ = lean_ptr_addr(v_decl_1230_);
v___x_1256_ = lean_ptr_addr(v___y_1238_);
v___x_1257_ = lean_usize_dec_eq(v___x_1255_, v___x_1256_);
if (v___x_1257_ == 0)
{
lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1265_; 
v_isSharedCheck_1265_ = !lean_is_exclusive(v_code_1190_);
if (v_isSharedCheck_1265_ == 0)
{
lean_object* v_unused_1266_; lean_object* v_unused_1267_; 
v_unused_1266_ = lean_ctor_get(v_code_1190_, 1);
lean_dec(v_unused_1266_);
v_unused_1267_ = lean_ctor_get(v_code_1190_, 0);
lean_dec(v_unused_1267_);
v___x_1259_ = v_code_1190_;
v_isShared_1260_ = v_isSharedCheck_1265_;
goto v_resetjp_1258_;
}
else
{
lean_dec(v_code_1190_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1265_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v___x_1262_; 
if (v_isShared_1260_ == 0)
{
lean_ctor_set(v___x_1259_, 1, v___y_1240_);
lean_ctor_set(v___x_1259_, 0, v___y_1238_);
v___x_1262_ = v___x_1259_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v___y_1238_);
lean_ctor_set(v_reuseFailAlloc_1264_, 1, v___y_1240_);
v___x_1262_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
uint8_t v_tag_1263_; 
v_tag_1263_ = 0;
struct lean_results_1 _res = {v___x_1262_, v_tag_1263_};
return _res;
}
}
}
else
{
uint8_t v_tag_1268_; 
lean_dec(v___y_1240_);
lean_dec(v___y_1238_);
v_tag_1268_ = 0;
struct lean_results_1 _res = {v_code_1190_, v_tag_1268_};
return _res;
}
}
}
else
{
lean_dec(v___y_1238_);
lean_dec_ref_known(v_code_1190_, 2);
struct lean_results_1 _res = {v___y_1240_, v___y_1241_};
return _res;
}
}
else
{
uint8_t v_tag_1269_; 
lean_dec_ref_known(v_code_1190_, 2);
v_tag_1269_ = 1;
struct lean_results_1 _res = {v___y_1238_, v_tag_1269_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1190_, 2);
struct lean_results_1 _res = {v___y_1236_, v___y_1237_};
return _res;
}
}
case 2:
{
lean_object* v_decl_1270_; lean_object* v_k_1271_; lean_object* v___y_1272_; uint8_t v___y_1273_; 
v_decl_1270_ = lean_ctor_get(v_code_1190_, 0);
v_k_1271_ = lean_ctor_get(v_code_1190_, 1);
lean_inc_ref(v_k_1271_);
lean_inc_ref(v_decl_1270_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f(v_decl_1270_, v_k_1271_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_);
v___y_1272_ = _res.v0;
v___y_1273_ = _res.v1;
}
if (v___y_1273_ == 0)
{
if (lean_obj_tag(v___y_1272_) == 1)
{
lean_object* v_val_1274_; uint8_t v_tag_1275_; 
lean_dec_ref_known(v_code_1190_, 2);
v_val_1274_ = lean_ctor_get(v___y_1272_, 0);
lean_inc(v_val_1274_);
lean_dec_ref_known(v___y_1272_, 1);
v_tag_1275_ = 0;
struct lean_results_1 _res = {v_val_1274_, v_tag_1275_};
return _res;
}
else
{
lean_object* v_params_1276_; lean_object* v_type_1277_; lean_object* v_value_1278_; uint8_t v___x_1279_; lean_object* v___y_1280_; uint8_t v___y_1281_; 
lean_dec(v___y_1272_);
v_params_1276_ = lean_ctor_get(v_decl_1270_, 2);
v_type_1277_ = lean_ctor_get(v_decl_1270_, 3);
v_value_1278_ = lean_ctor_get(v_decl_1270_, 4);
v___x_1279_ = 0;
lean_inc_ref(v_value_1278_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(v_value_1278_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_);
v___y_1280_ = _res.v0;
v___y_1281_ = _res.v1;
}
if (v___y_1281_ == 0)
{
lean_object* v___y_1282_; uint8_t v___y_1283_; 
lean_inc_ref(v_params_1276_);
lean_inc_ref(v_type_1277_);
lean_inc_ref(v_decl_1270_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_1279_, v_decl_1270_, v_type_1277_, v_params_1276_, v___y_1280_, v_a_1195_);
v___y_1282_ = _res.v0;
v___y_1283_ = _res.v1;
}
if (v___y_1283_ == 0)
{
lean_object* v___y_1284_; uint8_t v___y_1285_; 
lean_inc_ref(v_k_1271_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(v_k_1271_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_);
v___y_1284_ = _res.v0;
v___y_1285_ = _res.v1;
}
if (v___y_1285_ == 0)
{
size_t v___x_1286_; size_t v___x_1287_; uint8_t v___x_1288_; 
v___x_1286_ = lean_ptr_addr(v_k_1271_);
v___x_1287_ = lean_ptr_addr(v___y_1284_);
v___x_1288_ = lean_usize_dec_eq(v___x_1286_, v___x_1287_);
if (v___x_1288_ == 0)
{
lean_object* v___x_1290_; uint8_t v_isShared_1291_; uint8_t v_isSharedCheck_1296_; 
v_isSharedCheck_1296_ = !lean_is_exclusive(v_code_1190_);
if (v_isSharedCheck_1296_ == 0)
{
lean_object* v_unused_1297_; lean_object* v_unused_1298_; 
v_unused_1297_ = lean_ctor_get(v_code_1190_, 1);
lean_dec(v_unused_1297_);
v_unused_1298_ = lean_ctor_get(v_code_1190_, 0);
lean_dec(v_unused_1298_);
v___x_1290_ = v_code_1190_;
v_isShared_1291_ = v_isSharedCheck_1296_;
goto v_resetjp_1289_;
}
else
{
lean_dec(v_code_1190_);
v___x_1290_ = lean_box(0);
v_isShared_1291_ = v_isSharedCheck_1296_;
goto v_resetjp_1289_;
}
v_resetjp_1289_:
{
lean_object* v___x_1293_; 
if (v_isShared_1291_ == 0)
{
lean_ctor_set(v___x_1290_, 1, v___y_1284_);
lean_ctor_set(v___x_1290_, 0, v___y_1282_);
v___x_1293_ = v___x_1290_;
goto v_reusejp_1292_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v___y_1282_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v___y_1284_);
v___x_1293_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1292_;
}
v_reusejp_1292_:
{
uint8_t v_tag_1294_; 
v_tag_1294_ = 0;
struct lean_results_1 _res = {v___x_1293_, v_tag_1294_};
return _res;
}
}
}
else
{
size_t v___x_1299_; size_t v___x_1300_; uint8_t v___x_1301_; 
v___x_1299_ = lean_ptr_addr(v_decl_1270_);
v___x_1300_ = lean_ptr_addr(v___y_1282_);
v___x_1301_ = lean_usize_dec_eq(v___x_1299_, v___x_1300_);
if (v___x_1301_ == 0)
{
lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1309_; 
v_isSharedCheck_1309_ = !lean_is_exclusive(v_code_1190_);
if (v_isSharedCheck_1309_ == 0)
{
lean_object* v_unused_1310_; lean_object* v_unused_1311_; 
v_unused_1310_ = lean_ctor_get(v_code_1190_, 1);
lean_dec(v_unused_1310_);
v_unused_1311_ = lean_ctor_get(v_code_1190_, 0);
lean_dec(v_unused_1311_);
v___x_1303_ = v_code_1190_;
v_isShared_1304_ = v_isSharedCheck_1309_;
goto v_resetjp_1302_;
}
else
{
lean_dec(v_code_1190_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1309_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
lean_object* v___x_1306_; 
if (v_isShared_1304_ == 0)
{
lean_ctor_set(v___x_1303_, 1, v___y_1284_);
lean_ctor_set(v___x_1303_, 0, v___y_1282_);
v___x_1306_ = v___x_1303_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v___y_1282_);
lean_ctor_set(v_reuseFailAlloc_1308_, 1, v___y_1284_);
v___x_1306_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
uint8_t v_tag_1307_; 
v_tag_1307_ = 0;
struct lean_results_1 _res = {v___x_1306_, v_tag_1307_};
return _res;
}
}
}
else
{
uint8_t v_tag_1312_; 
lean_dec(v___y_1284_);
lean_dec(v___y_1282_);
v_tag_1312_ = 0;
struct lean_results_1 _res = {v_code_1190_, v_tag_1312_};
return _res;
}
}
}
else
{
lean_dec(v___y_1282_);
lean_dec_ref_known(v_code_1190_, 2);
struct lean_results_1 _res = {v___y_1284_, v___y_1285_};
return _res;
}
}
else
{
uint8_t v_tag_1313_; 
lean_dec_ref_known(v_code_1190_, 2);
v_tag_1313_ = 1;
struct lean_results_1 _res = {v___y_1282_, v_tag_1313_};
return _res;
}
}
else
{
lean_dec_ref_known(v_code_1190_, 2);
struct lean_results_1 _res = {v___y_1280_, v___y_1281_};
return _res;
}
}
}
else
{
uint8_t v_tag_1314_; 
lean_dec_ref_known(v_code_1190_, 2);
v_tag_1314_ = 1;
struct lean_results_1 _res = {v___y_1272_, v_tag_1314_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_1315_; lean_object* v_args_1316_; lean_object* v___y_1317_; uint8_t v___y_1318_; 
v_fvarId_1315_ = lean_ctor_get(v_code_1190_, 0);
v_args_1316_ = lean_ctor_get(v_code_1190_, 1);
lean_inc_ref(v_args_1316_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJmp_x3f(v_fvarId_1315_, v_args_1316_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_);
v___y_1317_ = _res.v0;
v___y_1318_ = _res.v1;
}
if (v___y_1318_ == 0)
{
if (lean_obj_tag(v___y_1317_) == 1)
{
lean_object* v_val_1319_; uint8_t v_tag_1320_; 
lean_dec_ref_known(v_code_1190_, 2);
v_val_1319_ = lean_ctor_get(v___y_1317_, 0);
lean_inc(v_val_1319_);
lean_dec_ref_known(v___y_1317_, 1);
v_tag_1320_ = 0;
struct lean_results_1 _res = {v_val_1319_, v_tag_1320_};
return _res;
}
else
{
uint8_t v_tag_1321_; 
lean_dec(v___y_1317_);
v_tag_1321_ = 0;
struct lean_results_1 _res = {v_code_1190_, v_tag_1321_};
return _res;
}
}
else
{
uint8_t v_tag_1322_; 
lean_dec_ref_known(v_code_1190_, 2);
v_tag_1322_ = 1;
struct lean_results_1 _res = {v___y_1317_, v_tag_1322_};
return _res;
}
}
case 4:
{
lean_object* v_cases_1323_; lean_object* v_typeName_1324_; lean_object* v_resultType_1325_; lean_object* v_discr_1326_; lean_object* v_alts_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1351_; 
v_cases_1323_ = lean_ctor_get(v_code_1190_, 0);
lean_inc_ref(v_cases_1323_);
v_typeName_1324_ = lean_ctor_get(v_cases_1323_, 0);
v_resultType_1325_ = lean_ctor_get(v_cases_1323_, 1);
v_discr_1326_ = lean_ctor_get(v_cases_1323_, 2);
v_alts_1327_ = lean_ctor_get(v_cases_1323_, 3);
v_isSharedCheck_1351_ = !lean_is_exclusive(v_cases_1323_);
if (v_isSharedCheck_1351_ == 0)
{
v___x_1329_ = v_cases_1323_;
v_isShared_1330_ = v_isSharedCheck_1351_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_alts_1327_);
lean_inc(v_discr_1326_);
lean_inc(v_resultType_1325_);
lean_inc(v_typeName_1324_);
lean_dec(v_cases_1323_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1351_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1331_; lean_object* v___y_1332_; uint8_t v___y_1333_; 
v___x_1331_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_1327_);
lean_inc(v_discr_1326_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit_spec__0(v_discr_1326_, v___x_1331_, v_alts_1327_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_);
v___y_1332_ = _res.v0;
v___y_1333_ = _res.v1;
}
if (v___y_1333_ == 0)
{
size_t v___x_1334_; size_t v___x_1335_; uint8_t v___x_1336_; 
v___x_1334_ = lean_ptr_addr(v_alts_1327_);
lean_dec_ref(v_alts_1327_);
v___x_1335_ = lean_ptr_addr(v___y_1332_);
v___x_1336_ = lean_usize_dec_eq(v___x_1334_, v___x_1335_);
if (v___x_1336_ == 0)
{
lean_object* v___x_1338_; uint8_t v_isShared_1339_; uint8_t v_isSharedCheck_1347_; 
v_isSharedCheck_1347_ = !lean_is_exclusive(v_code_1190_);
if (v_isSharedCheck_1347_ == 0)
{
lean_object* v_unused_1348_; 
v_unused_1348_ = lean_ctor_get(v_code_1190_, 0);
lean_dec(v_unused_1348_);
v___x_1338_ = v_code_1190_;
v_isShared_1339_ = v_isSharedCheck_1347_;
goto v_resetjp_1337_;
}
else
{
lean_dec(v_code_1190_);
v___x_1338_ = lean_box(0);
v_isShared_1339_ = v_isSharedCheck_1347_;
goto v_resetjp_1337_;
}
v_resetjp_1337_:
{
lean_object* v___x_1341_; 
if (v_isShared_1330_ == 0)
{
lean_ctor_set(v___x_1329_, 3, v___y_1332_);
v___x_1341_ = v___x_1329_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v_typeName_1324_);
lean_ctor_set(v_reuseFailAlloc_1346_, 1, v_resultType_1325_);
lean_ctor_set(v_reuseFailAlloc_1346_, 2, v_discr_1326_);
lean_ctor_set(v_reuseFailAlloc_1346_, 3, v___y_1332_);
v___x_1341_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
lean_object* v___x_1343_; 
if (v_isShared_1339_ == 0)
{
lean_ctor_set(v___x_1338_, 0, v___x_1341_);
v___x_1343_ = v___x_1338_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___x_1341_);
v___x_1343_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
uint8_t v_tag_1344_; 
v_tag_1344_ = 0;
struct lean_results_1 _res = {v___x_1343_, v_tag_1344_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1349_; 
lean_dec(v___y_1332_);
lean_del_object(v___x_1329_);
lean_dec(v_discr_1326_);
lean_dec_ref(v_resultType_1325_);
lean_dec(v_typeName_1324_);
v_tag_1349_ = 0;
struct lean_results_1 _res = {v_code_1190_, v_tag_1349_};
return _res;
}
}
else
{
uint8_t v_tag_1350_; 
lean_del_object(v___x_1329_);
lean_dec_ref(v_alts_1327_);
lean_dec(v_discr_1326_);
lean_dec_ref(v_resultType_1325_);
lean_dec(v_typeName_1324_);
lean_dec_ref_known(v_code_1190_, 1);
v_tag_1350_ = 1;
struct lean_results_1 _res = {v___y_1332_, v_tag_1350_};
return _res;
}
}
}
default: 
{
uint8_t v_tag_1352_; 
v_tag_1352_ = 0;
struct lean_results_1 _res = {v_code_1190_, v_tag_1352_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit_spec__0(lean_object* v_discr_1353_, lean_object* v_i_1354_, lean_object* v_as_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_){
_start:
{
lean_object* v___x_1364_; uint8_t v___x_1365_; 
v___x_1364_ = lean_array_get_size(v_as_1355_);
v___x_1365_ = lean_nat_dec_lt(v_i_1354_, v___x_1364_);
if (v___x_1365_ == 0)
{
uint8_t v_tag_1366_; 
lean_dec(v_i_1354_);
lean_dec(v_discr_1353_);
v_tag_1366_ = 0;
struct lean_results_1 _res = {v_as_1355_, v_tag_1366_};
return _res;
}
else
{
lean_object* v_a_1367_; lean_object* v_a_1369_; 
v_a_1367_ = lean_array_fget_borrowed(v_as_1355_, v_i_1354_);
if (lean_obj_tag(v_a_1367_) == 0)
{
lean_object* v_ctorName_1382_; lean_object* v_params_1383_; lean_object* v_code_1384_; lean_object* v___y_1385_; uint8_t v___y_1386_; 
v_ctorName_1382_ = lean_ctor_get(v_a_1367_, 0);
v_params_1383_ = lean_ctor_get(v_a_1367_, 1);
v_code_1384_ = lean_ctor_get(v_a_1367_, 2);
lean_inc_ref(v_params_1383_);
lean_inc(v_ctorName_1382_);
lean_inc(v_discr_1353_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_DiscrM_0__Lean_Compiler_LCNF_Simp_withDiscrCtorImp_updateCtx(v_discr_1353_, v_ctorName_1382_, v_params_1383_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_);
v___y_1385_ = _res.v0;
v___y_1386_ = _res.v1;
}
if (v___y_1386_ == 0)
{
lean_object* v___y_1387_; uint8_t v___y_1388_; 
lean_inc_ref(v_code_1384_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(v_code_1384_, v___y_1356_, v___y_1357_, v___y_1385_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_);
v___y_1387_ = _res.v0;
v___y_1388_ = _res.v1;
}
lean_dec(v___y_1385_);
if (v___y_1388_ == 0)
{
lean_object* v___x_1389_; 
lean_inc_ref(v_a_1367_);
v___x_1389_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1367_, v___y_1387_);
v_a_1369_ = v___x_1389_;
goto v___jp_1368_;
}
else
{
uint8_t v_tag_1390_; 
lean_dec_ref(v_as_1355_);
lean_dec(v_i_1354_);
lean_dec(v_discr_1353_);
v_tag_1390_ = 1;
struct lean_results_1 _res = {v___y_1387_, v_tag_1390_};
return _res;
}
}
else
{
uint8_t v_tag_1391_; 
lean_dec_ref(v_as_1355_);
lean_dec(v_i_1354_);
lean_dec(v_discr_1353_);
v_tag_1391_ = 1;
struct lean_results_1 _res = {v___y_1385_, v_tag_1391_};
return _res;
}
}
else
{
lean_object* v_code_1392_; lean_object* v___y_1393_; uint8_t v___y_1394_; 
v_code_1392_ = lean_ctor_get(v_a_1367_, 0);
lean_inc_ref(v_code_1392_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(v_code_1392_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_);
v___y_1393_ = _res.v0;
v___y_1394_ = _res.v1;
}
if (v___y_1394_ == 0)
{
lean_object* v___x_1395_; 
lean_inc_ref(v_a_1367_);
v___x_1395_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_1367_, v___y_1393_);
v_a_1369_ = v___x_1395_;
goto v___jp_1368_;
}
else
{
uint8_t v_tag_1396_; 
lean_dec_ref(v_as_1355_);
lean_dec(v_i_1354_);
lean_dec(v_discr_1353_);
v_tag_1396_ = 1;
struct lean_results_1 _res = {v___y_1393_, v_tag_1396_};
return _res;
}
}
v___jp_1368_:
{
size_t v___x_1370_; size_t v___x_1371_; uint8_t v___x_1372_; 
v___x_1370_ = lean_ptr_addr(v_a_1367_);
v___x_1371_ = lean_ptr_addr(v_a_1369_);
v___x_1372_ = lean_usize_dec_eq(v___x_1370_, v___x_1371_);
if (v___x_1372_ == 0)
{
lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; 
v___x_1373_ = lean_unsigned_to_nat(1u);
v___x_1374_ = lean_nat_add(v_i_1354_, v___x_1373_);
v___x_1375_ = lean_array_fset(v_as_1355_, v_i_1354_, v_a_1369_);
lean_dec(v_i_1354_);
v_i_1354_ = v___x_1374_;
v_as_1355_ = v___x_1375_;
goto _start;
}
else
{
lean_object* v___x_1378_; lean_object* v___x_1379_; 
lean_dec_ref(v_a_1369_);
v___x_1378_ = lean_unsigned_to_nat(1u);
v___x_1379_ = lean_nat_add(v_i_1354_, v___x_1378_);
lean_dec(v_i_1354_);
v_i_1354_ = v___x_1379_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit_spec__0___boxed(lean_object* v_discr_1397_, lean_object* v_i_1398_, lean_object* v_as_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_){
_start:
{
lean_object* v_res_1408_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit_spec__0(v_discr_1397_, v_i_1398_, v_as_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_);
v_res_1408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1408_, 0, _res.v0);
}
lean_dec(v___y_1406_);
lean_dec_ref(v___y_1405_);
lean_dec(v___y_1404_);
lean_dec_ref(v___y_1403_);
lean_dec_ref(v___y_1402_);
lean_dec(v___y_1401_);
lean_dec(v___y_1400_);
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f___boxed(lean_object* v_decl_1409_, lean_object* v_k_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_){
_start:
{
lean_object* v_res_1419_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f(v_decl_1409_, v_k_1410_, v_a_1411_, v_a_1412_, v_a_1413_, v_a_1414_, v_a_1415_, v_a_1416_, v_a_1417_);
v_res_1419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1419_, 0, _res.v0);
}
lean_dec(v_a_1417_);
lean_dec_ref(v_a_1416_);
lean_dec(v_a_1415_);
lean_dec_ref(v_a_1414_);
lean_dec_ref(v_a_1413_);
lean_dec(v_a_1412_);
lean_dec(v_a_1411_);
return v_res_1419_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__4___boxed(lean_object** _args){
lean_object* v_discr_1420_ = _args[0];
lean_object* v___x_1421_ = _args[1];
lean_object* v_val_1422_ = _args[2];
lean_object* v_fst_1423_ = _args[3];
lean_object* v_params_1424_ = _args[4];
lean_object* v_snd_1425_ = _args[5];
lean_object* v_as_1426_ = _args[6];
lean_object* v_sz_1427_ = _args[7];
lean_object* v_i_1428_ = _args[8];
lean_object* v_b_1429_ = _args[9];
lean_object* v___y_1430_ = _args[10];
lean_object* v___y_1431_ = _args[11];
lean_object* v___y_1432_ = _args[12];
lean_object* v___y_1433_ = _args[13];
lean_object* v___y_1434_ = _args[14];
lean_object* v___y_1435_ = _args[15];
lean_object* v___y_1436_ = _args[16];
lean_object* v___y_1437_ = _args[17];
_start:
{
size_t v_sz_boxed_1438_; size_t v_i_boxed_1439_; lean_object* v_res_1440_; 
v_sz_boxed_1438_ = lean_unbox_usize(v_sz_1427_);
lean_dec(v_sz_1427_);
v_i_boxed_1439_ = lean_unbox_usize(v_i_1428_);
lean_dec(v_i_1428_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__4(v_discr_1420_, v___x_1421_, v_val_1422_, v_fst_1423_, v_params_1424_, v_snd_1425_, v_as_1426_, v_sz_boxed_1438_, v_i_boxed_1439_, v_b_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
v_res_1440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1440_, 0, _res.v0);
}
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec(v___y_1430_);
lean_dec_ref(v_as_1426_);
lean_dec_ref(v_snd_1425_);
return v_res_1440_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit___boxed(lean_object* v_code_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_){
_start:
{
lean_object* v_res_1450_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(v_code_1441_, v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_);
v_res_1450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1450_, 0, _res.v0);
}
lean_dec(v_a_1448_);
lean_dec_ref(v_a_1447_);
lean_dec(v_a_1446_);
lean_dec_ref(v_a_1445_);
lean_dec_ref(v_a_1444_);
lean_dec(v_a_1443_);
lean_dec(v_a_1442_);
return v_res_1450_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2(lean_object* v___x_1451_, lean_object* v_a_1452_, lean_object* v_init_1453_, lean_object* v_x_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_){
_start:
{
return l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2___redArg(v___x_1451_, v_a_1452_, v_init_1453_, v_x_1454_);
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2___boxed(lean_object* v___x_1465_, lean_object* v_a_1466_, lean_object* v_init_1467_, lean_object* v_x_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_){
_start:
{
lean_object* v_res_1477_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visitJp_x3f_spec__2(v___x_1465_, v_a_1466_, v_init_1467_, v_x_1468_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
v_res_1477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1477_, 0, _res.v0);
}
lean_dec(v___y_1475_);
lean_dec_ref(v___y_1474_);
lean_dec(v___y_1473_);
lean_dec_ref(v___y_1472_);
lean_dec_ref(v___y_1471_);
lean_dec(v___y_1470_);
lean_dec(v___y_1469_);
lean_dec(v___x_1465_);
return v_res_1477_;
}
}
static lean_object* _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
v___x_1478_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__0, &l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__0_once, _init_l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__0);
v___x_1479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1479_, 0, v___x_1478_);
return v___x_1479_;
}
}
static lean_object* _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; 
v___x_1480_ = lean_obj_once(&l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__0, &l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__0_once, _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__0);
v___x_1481_ = lean_unsigned_to_nat(0u);
v___x_1482_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1481_);
lean_ctor_set(v___x_1482_, 1, v___x_1481_);
lean_ctor_set(v___x_1482_, 2, v___x_1481_);
lean_ctor_set(v___x_1482_, 3, v___x_1481_);
lean_ctor_set(v___x_1482_, 4, v___x_1480_);
lean_ctor_set(v___x_1482_, 5, v___x_1480_);
lean_ctor_set(v___x_1482_, 6, v___x_1480_);
lean_ctor_set(v___x_1482_, 7, v___x_1480_);
lean_ctor_set(v___x_1482_, 8, v___x_1480_);
lean_ctor_set(v___x_1482_, 9, v___x_1480_);
lean_ctor_set(v___x_1482_, 10, v___x_1480_);
return v___x_1482_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4(lean_object* v_cls_1486_, lean_object* v_msg_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_){
_start:
{
lean_object* v_ref_1493_; lean_object* v___x_1494_; lean_object* v_env_1495_; lean_object* v___x_1496_; lean_object* v___y_1497_; uint8_t v___y_1498_; 
v_ref_1493_ = lean_ctor_get(v___y_1490_, 2);
v___x_1494_ = lean_st_ref_get(v___y_1491_);
v_env_1495_ = lean_ctor_get(v___x_1494_, 0);
lean_inc_ref(v_env_1495_);
lean_dec(v___x_1494_);
v___x_1496_ = lean_st_ref_get(v___y_1489_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_1488_);
v___y_1497_ = _res.v0;
v___y_1498_ = _res.v1;
}
if (v___y_1498_ == 0)
{
lean_object* v_lctx_1499_; lean_object* v___x_1501_; uint8_t v_isShared_1502_; uint8_t v_isSharedCheck_1550_; 
v_lctx_1499_ = lean_ctor_get(v___x_1496_, 0);
v_isSharedCheck_1550_ = !lean_is_exclusive(v___x_1496_);
if (v_isSharedCheck_1550_ == 0)
{
lean_object* v_unused_1551_; 
v_unused_1551_ = lean_ctor_get(v___x_1496_, 1);
lean_dec(v_unused_1551_);
v___x_1501_ = v___x_1496_;
v_isShared_1502_ = v_isSharedCheck_1550_;
goto v_resetjp_1500_;
}
else
{
lean_inc(v_lctx_1499_);
lean_dec(v___x_1496_);
v___x_1501_ = lean_box(0);
v_isShared_1502_ = v_isSharedCheck_1550_;
goto v_resetjp_1500_;
}
v_resetjp_1500_:
{
uint8_t v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1509_; 
v___x_1503_ = lean_unbox(v___y_1497_);
lean_dec(v___y_1497_);
v___x_1504_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_1499_, v___x_1503_);
lean_dec_ref(v_lctx_1499_);
v___x_1505_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1490_);
v___x_1506_ = lean_obj_once(&l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__1, &l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__1_once, _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__1);
v___x_1507_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1507_, 0, v_env_1495_);
lean_ctor_set(v___x_1507_, 1, v___x_1506_);
lean_ctor_set(v___x_1507_, 2, v___x_1504_);
lean_ctor_set(v___x_1507_, 3, v___x_1505_);
if (v_isShared_1502_ == 0)
{
lean_ctor_set_tag(v___x_1501_, 4);
lean_ctor_set(v___x_1501_, 1, v_msg_1487_);
lean_ctor_set(v___x_1501_, 0, v___x_1507_);
v___x_1509_ = v___x_1501_;
goto v_reusejp_1508_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___x_1507_);
lean_ctor_set(v_reuseFailAlloc_1549_, 1, v_msg_1487_);
v___x_1509_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1508_;
}
v_reusejp_1508_:
{
lean_object* v___x_1510_; lean_object* v_traceState_1511_; lean_object* v_env_1512_; lean_object* v_nextMacroScope_1513_; lean_object* v_ngen_1514_; lean_object* v_auxDeclNGen_1515_; lean_object* v_cache_1516_; lean_object* v_recordedDeps_1517_; lean_object* v_messages_1518_; lean_object* v_infoState_1519_; lean_object* v_snapshotTasks_1520_; lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1548_; 
v___x_1510_ = lean_st_ref_take(v___y_1491_);
v_traceState_1511_ = lean_ctor_get(v___x_1510_, 4);
v_env_1512_ = lean_ctor_get(v___x_1510_, 0);
v_nextMacroScope_1513_ = lean_ctor_get(v___x_1510_, 1);
v_ngen_1514_ = lean_ctor_get(v___x_1510_, 2);
v_auxDeclNGen_1515_ = lean_ctor_get(v___x_1510_, 3);
v_cache_1516_ = lean_ctor_get(v___x_1510_, 5);
v_recordedDeps_1517_ = lean_ctor_get(v___x_1510_, 6);
v_messages_1518_ = lean_ctor_get(v___x_1510_, 7);
v_infoState_1519_ = lean_ctor_get(v___x_1510_, 8);
v_snapshotTasks_1520_ = lean_ctor_get(v___x_1510_, 9);
v_isSharedCheck_1548_ = !lean_is_exclusive(v___x_1510_);
if (v_isSharedCheck_1548_ == 0)
{
v___x_1522_ = v___x_1510_;
v_isShared_1523_ = v_isSharedCheck_1548_;
goto v_resetjp_1521_;
}
else
{
lean_inc(v_snapshotTasks_1520_);
lean_inc(v_infoState_1519_);
lean_inc(v_messages_1518_);
lean_inc(v_recordedDeps_1517_);
lean_inc(v_cache_1516_);
lean_inc(v_traceState_1511_);
lean_inc(v_auxDeclNGen_1515_);
lean_inc(v_ngen_1514_);
lean_inc(v_nextMacroScope_1513_);
lean_inc(v_env_1512_);
lean_dec(v___x_1510_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1548_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
uint64_t v_tid_1524_; lean_object* v_traces_1525_; lean_object* v___x_1527_; uint8_t v_isShared_1528_; uint8_t v_isSharedCheck_1547_; 
v_tid_1524_ = lean_ctor_get_uint64(v_traceState_1511_, sizeof(void*)*1);
v_traces_1525_ = lean_ctor_get(v_traceState_1511_, 0);
v_isSharedCheck_1547_ = !lean_is_exclusive(v_traceState_1511_);
if (v_isSharedCheck_1547_ == 0)
{
v___x_1527_ = v_traceState_1511_;
v_isShared_1528_ = v_isSharedCheck_1547_;
goto v_resetjp_1526_;
}
else
{
lean_inc(v_traces_1525_);
lean_dec(v_traceState_1511_);
v___x_1527_ = lean_box(0);
v_isShared_1528_ = v_isSharedCheck_1547_;
goto v_resetjp_1526_;
}
v_resetjp_1526_:
{
lean_object* v___x_1529_; lean_object* v___x_1530_; double v___x_1531_; uint8_t v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1540_; 
v___x_1529_ = lean_box(0);
v___x_1530_ = lean_box(0);
v___x_1531_ = lean_float_of_bits(0ULL);
v___x_1532_ = 0;
v___x_1533_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__2));
v___x_1534_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1534_, 0, v_cls_1486_);
lean_ctor_set(v___x_1534_, 1, v___x_1530_);
lean_ctor_set(v___x_1534_, 2, v___x_1533_);
lean_ctor_set_float(v___x_1534_, sizeof(void*)*3, v___x_1531_);
lean_ctor_set_float(v___x_1534_, sizeof(void*)*3 + 8, v___x_1531_);
lean_ctor_set_uint8(v___x_1534_, sizeof(void*)*3 + 16, v___x_1532_);
v___x_1535_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___closed__3));
v___x_1536_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1536_, 0, v___x_1534_);
lean_ctor_set(v___x_1536_, 1, v___x_1509_);
lean_ctor_set(v___x_1536_, 2, v___x_1535_);
lean_inc(v_ref_1493_);
v___x_1537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1537_, 0, v_ref_1493_);
lean_ctor_set(v___x_1537_, 1, v___x_1536_);
v___x_1538_ = l_Lean_PersistentArray_push___redArg(v_traces_1525_, v___x_1537_);
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 0, v___x_1538_);
v___x_1540_ = v___x_1527_;
goto v_reusejp_1539_;
}
else
{
lean_object* v_reuseFailAlloc_1546_; 
v_reuseFailAlloc_1546_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1546_, 0, v___x_1538_);
lean_ctor_set_uint64(v_reuseFailAlloc_1546_, sizeof(void*)*1, v_tid_1524_);
v___x_1540_ = v_reuseFailAlloc_1546_;
goto v_reusejp_1539_;
}
v_reusejp_1539_:
{
lean_object* v___x_1542_; 
if (v_isShared_1523_ == 0)
{
lean_ctor_set(v___x_1522_, 4, v___x_1540_);
v___x_1542_ = v___x_1522_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v_env_1512_);
lean_ctor_set(v_reuseFailAlloc_1545_, 1, v_nextMacroScope_1513_);
lean_ctor_set(v_reuseFailAlloc_1545_, 2, v_ngen_1514_);
lean_ctor_set(v_reuseFailAlloc_1545_, 3, v_auxDeclNGen_1515_);
lean_ctor_set(v_reuseFailAlloc_1545_, 4, v___x_1540_);
lean_ctor_set(v_reuseFailAlloc_1545_, 5, v_cache_1516_);
lean_ctor_set(v_reuseFailAlloc_1545_, 6, v_recordedDeps_1517_);
lean_ctor_set(v_reuseFailAlloc_1545_, 7, v_messages_1518_);
lean_ctor_set(v_reuseFailAlloc_1545_, 8, v_infoState_1519_);
lean_ctor_set(v_reuseFailAlloc_1545_, 9, v_snapshotTasks_1520_);
v___x_1542_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
lean_object* v___x_1543_; uint8_t v_tag_1544_; 
v___x_1543_ = lean_st_ref_put(v___y_1491_, v___x_1542_);
v_tag_1544_ = 0;
struct lean_results_1 _res = {v___x_1529_, v_tag_1544_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1552_; 
lean_dec(v___x_1496_);
lean_dec_ref(v_env_1495_);
lean_dec_ref(v_msg_1487_);
lean_dec(v_cls_1486_);
v_tag_1552_ = 1;
struct lean_results_1 _res = {v___y_1497_, v_tag_1552_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4___boxed(lean_object* v_cls_1553_, lean_object* v_msg_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_){
_start:
{
lean_object* v_res_1560_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4(v_cls_1553_, v_msg_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_);
v_res_1560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1560_, 0, _res.v0);
}
lean_dec(v___y_1558_);
lean_dec_ref(v___y_1557_);
lean_dec(v___y_1556_);
lean_dec_ref(v___y_1555_);
return v_res_1560_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__2(lean_object* v_init_1561_, lean_object* v_x_1562_){
_start:
{
if (!lean_is_scalar(v_x_1562_))
{
lean_object* v_k_1563_; lean_object* v_v_1564_; lean_object* v_l_1565_; lean_object* v_r_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; 
v_k_1563_ = lean_ctor_get(v_x_1562_, 1);
v_v_1564_ = lean_ctor_get(v_x_1562_, 2);
v_l_1565_ = lean_ctor_get(v_x_1562_, 3);
v_r_1566_ = lean_ctor_get(v_x_1562_, 4);
v___x_1567_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__2(v_init_1561_, v_r_1566_);
lean_inc(v_v_1564_);
lean_inc(v_k_1563_);
v___x_1568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1568_, 0, v_k_1563_);
lean_ctor_set(v___x_1568_, 1, v_v_1564_);
v___x_1569_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1569_, 0, v___x_1568_);
lean_ctor_set(v___x_1569_, 1, v___x_1567_);
v_init_1561_ = v___x_1569_;
v_x_1562_ = v_l_1565_;
goto _start;
}
else
{
return v_init_1561_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__2___boxed(lean_object* v_init_1571_, lean_object* v_x_1572_){
_start:
{
lean_object* v_res_1573_; 
v_res_1573_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__2(v_init_1571_, v_x_1572_);
lean_dec(v_x_1572_);
return v_res_1573_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__1(lean_object* v_a_1574_, lean_object* v_a_1575_){
_start:
{
if (!lean_is_scalar(v_a_1574_))
{
lean_object* v_head_1577_; lean_object* v_tail_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1587_; 
v_head_1577_ = lean_ctor_get(v_a_1574_, 0);
v_tail_1578_ = lean_ctor_get(v_a_1574_, 1);
v_isSharedCheck_1587_ = !lean_is_exclusive(v_a_1574_);
if (v_isSharedCheck_1587_ == 0)
{
v___x_1580_ = v_a_1574_;
v_isShared_1581_ = v_isSharedCheck_1587_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_tail_1578_);
lean_inc(v_head_1577_);
lean_dec(v_a_1574_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1587_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1582_; lean_object* v___x_1584_; 
v___x_1582_ = l_Lean_MessageData_ofName(v_head_1577_);
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 1, v_a_1575_);
lean_ctor_set(v___x_1580_, 0, v___x_1582_);
v___x_1584_ = v___x_1580_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v___x_1582_);
lean_ctor_set(v_reuseFailAlloc_1586_, 1, v_a_1575_);
v___x_1584_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
v_a_1574_ = v_tail_1578_;
v_a_1575_ = v___x_1584_;
goto _start;
}
}
}
else
{
lean_object* v___x_1576_; 
v___x_1576_ = l_List_reverse___redArg(v_a_1575_);
return v___x_1576_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__0(lean_object* v_init_1588_, lean_object* v_x_1589_){
_start:
{
if (!lean_is_scalar(v_x_1589_))
{
lean_object* v_k_1590_; lean_object* v_l_1591_; lean_object* v_r_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; 
v_k_1590_ = lean_ctor_get(v_x_1589_, 1);
v_l_1591_ = lean_ctor_get(v_x_1589_, 3);
v_r_1592_ = lean_ctor_get(v_x_1589_, 4);
v___x_1593_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__0(v_init_1588_, v_r_1592_);
lean_inc(v_k_1590_);
v___x_1594_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1594_, 0, v_k_1590_);
lean_ctor_set(v___x_1594_, 1, v___x_1593_);
v_init_1588_ = v___x_1594_;
v_x_1589_ = v_l_1591_;
goto _start;
}
else
{
return v_init_1588_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__0___boxed(lean_object* v_init_1596_, lean_object* v_x_1597_){
_start:
{
lean_object* v_res_1598_; 
v_res_1598_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__0(v_init_1596_, v_x_1597_);
lean_dec(v_x_1597_);
return v_res_1598_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_1600_; lean_object* v___x_1601_; 
v___x_1600_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg___closed__0));
v___x_1601_ = l_Lean_stringToMessageData(v___x_1600_);
return v___x_1601_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg(lean_object* v_as_x27_1602_, lean_object* v_b_1603_){
_start:
{
if (!lean_is_scalar(v_as_x27_1602_))
{
lean_object* v_head_1606_; lean_object* v_snd_1607_; lean_object* v_tail_1608_; lean_object* v_fst_1609_; lean_object* v_ctorNames_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; 
v_head_1606_ = lean_ctor_get(v_as_x27_1602_, 0);
v_snd_1607_ = lean_ctor_get(v_head_1606_, 1);
v_tail_1608_ = lean_ctor_get(v_as_x27_1602_, 1);
v_fst_1609_ = lean_ctor_get(v_head_1606_, 0);
v_ctorNames_1610_ = lean_ctor_get(v_snd_1607_, 1);
lean_inc(v_fst_1609_);
v___x_1611_ = l_Lean_mkFVar(v_fst_1609_);
v___x_1612_ = l_Lean_MessageData_ofExpr(v___x_1611_);
v___x_1613_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg___closed__1, &l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg___closed__1);
v___x_1614_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1614_, 0, v___x_1612_);
lean_ctor_set(v___x_1614_, 1, v___x_1613_);
v___x_1615_ = lean_box(0);
v___x_1616_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__0(v___x_1615_, v_ctorNames_1610_);
v___x_1617_ = l_List_mapTR_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__1(v___x_1616_, v___x_1615_);
v___x_1618_ = l_Lean_MessageData_ofList(v___x_1617_);
v___x_1619_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1619_, 0, v___x_1614_);
lean_ctor_set(v___x_1619_, 1, v___x_1618_);
v___x_1620_ = l_Lean_indentD(v___x_1619_);
v___x_1621_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1621_, 0, v_b_1603_);
lean_ctor_set(v___x_1621_, 1, v___x_1620_);
v_as_x27_1602_ = v_tail_1608_;
v_b_1603_ = v___x_1621_;
goto _start;
}
else
{
uint8_t v_tag_1605_; 
v_tag_1605_ = 0;
struct lean_results_1 _res = {v_b_1603_, v_tag_1605_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg___boxed(lean_object* v_as_x27_1624_, lean_object* v_b_1625_, lean_object* v___y_1626_){
_start:
{
lean_object* v_res_1627_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg(v_as_x27_1624_, v_b_1625_);
v_res_1627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1627_, 0, _res.v0);
}
lean_dec(v_as_x27_1624_);
return v_res_1627_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__6(void){
_start:
{
lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; 
v___x_1638_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__3));
v___x_1639_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__5));
v___x_1640_ = l_Lean_Name_append(v___x_1639_, v___x_1638_);
return v___x_1640_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f(lean_object* v_code_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_){
_start:
{
lean_object* v___y_1652_; uint8_t v___y_1653_; 
lean_inc_ref(v_code_1646_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo(v_code_1646_, v_a_1647_, v_a_1648_, v_a_1649_, v_a_1650_);
v___y_1652_ = _res.v0;
v___y_1653_ = _res.v1;
}
if (v___y_1653_ == 0)
{
uint8_t v___x_1664_; 
v___x_1664_ = l_Lean_Compiler_LCNF_Simp_JpCasesInfoMap_isCandidate(v___y_1652_);
if (v___x_1664_ == 0)
{
lean_object* v___x_1665_; uint8_t v_tag_1666_; 
lean_dec(v___y_1652_);
lean_dec_ref(v_code_1646_);
v___x_1665_ = lean_box(0);
v_tag_1666_ = 0;
struct lean_results_1 _res = {v___x_1665_, v_tag_1666_};
return _res;
}
else
{
lean_object* v_toCold_1667_; lean_object* v_options_1668_; uint8_t v_hasTrace_1669_; 
v_toCold_1667_ = lean_ctor_get(v_a_1649_, 0);
v_options_1668_ = lean_ctor_get(v_toCold_1667_, 2);
v_hasTrace_1669_ = lean_ctor_get_uint8(v_options_1668_, sizeof(void*)*1);
if (v_hasTrace_1669_ == 0)
{
goto v___jp_1654_;
}
else
{
lean_object* v_inheritedTraceOptions_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; uint8_t v___x_1673_; 
v_inheritedTraceOptions_1670_ = lean_ctor_get(v_toCold_1667_, 11);
v___x_1671_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__3));
v___x_1672_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__6, &l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__6_once, _init_l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__6);
v___x_1673_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1670_, v_options_1668_, v___x_1672_);
if (v___x_1673_ == 0)
{
goto v___jp_1654_;
}
else
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___y_1677_; uint8_t v___y_1678_; lean_object* v___y_1679_; uint8_t v___y_1680_; 
v___x_1674_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__9));
v___x_1675_ = lean_box(0);
v___x_1676_ = l_Std_DTreeMap_Internal_Impl_foldrM___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__2(v___x_1675_, v___y_1652_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg(v___x_1676_, v___x_1674_);
v___y_1677_ = _res.v0;
v___y_1678_ = _res.v1;
}
lean_dec(v___x_1676_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__4(v___x_1671_, v___y_1677_, v_a_1647_, v_a_1648_, v_a_1649_, v_a_1650_);
v___y_1679_ = _res.v0;
v___y_1680_ = _res.v1;
}
if (v___y_1680_ == 0)
{
lean_dec(v___y_1679_);
goto v___jp_1654_;
}
else
{
uint8_t v_tag_1681_; 
lean_dec(v___y_1652_);
lean_dec_ref(v_code_1646_);
v_tag_1681_ = 1;
struct lean_results_1 _res = {v___y_1679_, v_tag_1681_};
return _res;
}
}
}
}
v___jp_1654_:
{
lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___y_1658_; uint8_t v___y_1659_; 
v___x_1655_ = lean_box(1);
v___x_1656_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__2, &l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__2_once, _init_l_Lean_Compiler_LCNF_Simp_collectJpCasesInfo___closed__2);
v___x_1657_ = lean_st_mk_ref(v___x_1655_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_Simp_simpJpCases_x3f_visit(v_code_1646_, v___y_1652_, v___x_1657_, v___x_1656_, v_a_1647_, v_a_1648_, v_a_1649_, v_a_1650_);
v___y_1658_ = _res.v0;
v___y_1659_ = _res.v1;
}
lean_dec(v___y_1652_);
if (v___y_1659_ == 0)
{
lean_object* v___x_1660_; lean_object* v___x_1661_; uint8_t v_tag_1662_; 
v___x_1660_ = lean_st_ref_get(v___x_1657_);
lean_dec(v___x_1657_);
lean_dec(v___x_1660_);
v___x_1661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1661_, 0, v___y_1658_);
v_tag_1662_ = 0;
struct lean_results_1 _res = {v___x_1661_, v_tag_1662_};
return _res;
}
else
{
uint8_t v_tag_1663_; 
lean_dec(v___x_1657_);
v_tag_1663_ = 1;
struct lean_results_1 _res = {v___y_1658_, v_tag_1663_};
return _res;
}
}
}
else
{
uint8_t v_tag_1682_; 
lean_dec_ref(v_code_1646_);
v_tag_1682_ = 1;
struct lean_results_1 _res = {v___y_1652_, v_tag_1682_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___boxed(lean_object* v_code_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_){
_start:
{
lean_object* v_res_1689_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f(v_code_1683_, v_a_1684_, v_a_1685_, v_a_1686_, v_a_1687_);
v_res_1689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1689_, 0, _res.v0);
}
lean_dec(v_a_1687_);
lean_dec_ref(v_a_1686_);
lean_dec(v_a_1685_);
lean_dec_ref(v_a_1684_);
return v_res_1689_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3(lean_object* v_as_1690_, lean_object* v_as_x27_1691_, lean_object* v_b_1692_, lean_object* v_a_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___redArg(v_as_x27_1691_, v_b_1692_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3___boxed(lean_object* v_as_1701_, lean_object* v_as_x27_1702_, lean_object* v_b_1703_, lean_object* v_a_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_){
_start:
{
lean_object* v_res_1710_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Compiler_LCNF_Simp_simpJpCases_x3f_spec__3(v_as_1701_, v_as_x27_1702_, v_b_1703_, v_a_1704_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
v_res_1710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1710_, 0, _res.v0);
}
lean_dec(v___y_1708_);
lean_dec_ref(v___y_1707_);
lean_dec(v___y_1706_);
lean_dec_ref(v___y_1705_);
lean_dec(v_as_x27_1702_);
lean_dec(v_as_1701_);
return v_res_1710_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1784_; uint8_t v___x_1785_; lean_object* v___x_1786_; 
v___x_1784_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpJpCases_x3f___closed__3));
v___x_1785_ = 0;
v___x_1786_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_1784_, v___x_1785_, v___x_1786_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2____boxed(lean_object* v_a_1789_){
_start:
{
lean_object* v_res_1790_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2_();
v_res_1790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1790_, 0, _res.v0);
}
return v_res_1790_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_DependsOn(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Internalize(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_DiscrM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_JpCases(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_DependsOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_DiscrM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo_default = _init_l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo_default();
lean_mark_persistent(l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo_default);
l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo = _init_l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo();
lean_mark_persistent(l_Lean_Compiler_LCNF_Simp_instInhabitedJpCasesInfo);
res = l___private_Lean_Compiler_LCNF_Simp_JpCases_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_Simp_JpCases_862626027____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Simp_JpCases(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_DependsOn(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Internalize(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Simp_DiscrM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Simp_JpCases(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_DependsOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Simp_DiscrM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_JpCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Simp_JpCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Simp_JpCases(builtin);
}
#ifdef __cplusplus
}
#endif
