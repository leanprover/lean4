// Lean compiler output
// Module: Lean.Linter.TacticTypeCheck
// Imports: import Lean.Elab.Command import Lean.Linter.Util import Lean.Meta.Check import Lean.Meta.Diagnostics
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Command_getScope___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
extern lean_object* l_Lean_Linter_linterMessageTag;
lean_object* l_Lean_MetavarContext_findDecl_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_joinSep(lean_object*, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
extern lean_object* l_Lean_maxRecDepth;
struct lean_results_1 l_Lean_Meta_check(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_to_list(lean_object*);
uint8_t l_Lean_getReducibilityStatusCore(lean_object*, lean_object*);
uint8_t l_Lean_Meta_isInstanceCore(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_diagnostics;
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Elab_Command_instMonadCommandElabM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Command_instMonadCommandElabM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_updateContext_x3f(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_left(size_t, size_t);
struct lean_results_1 l_Lean_Elab_Command_addLinter(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "tacticCheckInstances"};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(62, 15, 63, 147, 29, 186, 208, 53)}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 81, .m_capacity = 81, .m_length = 80, .m_data = "enable the linter that type-checks every tactic goal at `.implicit` transparency"};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__9_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linter"};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__9_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__9_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__10_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__8_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__9_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(196, 60, 89, 104, 222, 184, 104, 61)}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__10_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__10_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__11_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "TacticTypeCheck"};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__11_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__11_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__12_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__10_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__11_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(49, 102, 193, 192, 84, 254, 215, 146)}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__12_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__12_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__13_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__12_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(116, 222, 67, 228, 15, 224, 52, 25)}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__13_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__13_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__14_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__13_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(117, 55, 50, 200, 193, 197, 82, 26)}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__14_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__14_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__15_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__14_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__9_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(55, 246, 95, 93, 100, 71, 27, 119)}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__15_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__15_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__16_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__15_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(54, 8, 58, 244, 180, 197, 6, 42)}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__16_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__16_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__17_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__16_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(18, 81, 58, 124, 13, 242, 246, 48)}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__17_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__17_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_linter_tacticCheckInstances;
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___lam__0___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6_spec__11___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6_spec__11___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6_spec__11(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__19_spec__24___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__19___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__20___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__29___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__29___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__28___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__28___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__33___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__33___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__32___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__32___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg___boxed(lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = " tactic goal is not type-correct at `.implicit` transparency; "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__1;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = " some of the following as `@[implicit_reducible]`:"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__3;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__4_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "\nFull error:"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__5 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__5_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__6;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "initial"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__7 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__7_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "consider using propositional rewriting or marking"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__8 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__8_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__8_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__9 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__9_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__9_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__10 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__10_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "consider rephrasing the goal or marking"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__11 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__11_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__11_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__12 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__12_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__12_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__13 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__13_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__14;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__15;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___closed__0_value;
static const lean_array_object l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__1(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "produced"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_instMonadCommandElabM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_instMonadCommandElabM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "unexpected context-free info tree node"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__2 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__2_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM'.go"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__1 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__1_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Elab.InfoTree.Util"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__0 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__3;
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__32(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__33(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__33___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___closed__0 = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___closed__0_value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__15_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(167, 120, 193, 102, 53, 18, 184, 230)}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___closed__1 = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___closed__1_value;
static const lean_ctor_object l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___closed__0_value),((lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___closed__1_value)}};
static const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___closed__2 = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___closed__2_value;
LEAN_EXPORT const lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances = (const lean_object*)&l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__19(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__20(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__19_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__28(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__29(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__32(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__33(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__33___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_490307252____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_490307252____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_64_ = ((lean_object*)(l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_));
v___x_65_ = ((lean_object*)(l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_));
v___x_66_ = ((lean_object*)(l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn___closed__17_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4__spec__0(v___x_64_, v___x_65_, v___x_66_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4____boxed(lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4_();
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
return v_res_70_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__1___redArg(lean_object* v_e_71_, lean_object* v___y_72_){
_start:
{
uint8_t v___x_74_; 
v___x_74_ = l_Lean_Expr_hasMVar(v_e_71_);
if (v___x_74_ == 0)
{
uint8_t v_tag_75_; 
v_tag_75_ = 0;
struct lean_results_1 _res = {v_e_71_, v_tag_75_};
return _res;
}
else
{
lean_object* v___x_76_; lean_object* v_mctx_77_; lean_object* v___x_78_; lean_object* v_fst_79_; lean_object* v_snd_80_; lean_object* v___x_81_; lean_object* v_cache_82_; lean_object* v_zetaDeltaFVarIds_83_; lean_object* v_postponed_84_; lean_object* v_diag_85_; lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_94_; 
v___x_76_ = lean_st_ref_get(v___y_72_);
v_mctx_77_ = lean_ctor_get(v___x_76_, 0);
lean_inc_ref(v_mctx_77_);
lean_dec(v___x_76_);
v___x_78_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_71_, v_mctx_77_);
v_fst_79_ = lean_ctor_get(v___x_78_, 0);
lean_inc(v_fst_79_);
v_snd_80_ = lean_ctor_get(v___x_78_, 1);
lean_inc(v_snd_80_);
lean_dec_ref(v___x_78_);
v___x_81_ = lean_st_ref_take(v___y_72_);
v_cache_82_ = lean_ctor_get(v___x_81_, 1);
v_zetaDeltaFVarIds_83_ = lean_ctor_get(v___x_81_, 2);
v_postponed_84_ = lean_ctor_get(v___x_81_, 3);
v_diag_85_ = lean_ctor_get(v___x_81_, 4);
v_isSharedCheck_94_ = !lean_is_exclusive(v___x_81_);
if (v_isSharedCheck_94_ == 0)
{
lean_object* v_unused_95_; 
v_unused_95_ = lean_ctor_get(v___x_81_, 0);
lean_dec(v_unused_95_);
v___x_87_ = v___x_81_;
v_isShared_88_ = v_isSharedCheck_94_;
goto v_resetjp_86_;
}
else
{
lean_inc(v_diag_85_);
lean_inc(v_postponed_84_);
lean_inc(v_zetaDeltaFVarIds_83_);
lean_inc(v_cache_82_);
lean_dec(v___x_81_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_94_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v___x_90_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 0, v_snd_80_);
v___x_90_ = v___x_87_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v_snd_80_);
lean_ctor_set(v_reuseFailAlloc_93_, 1, v_cache_82_);
lean_ctor_set(v_reuseFailAlloc_93_, 2, v_zetaDeltaFVarIds_83_);
lean_ctor_set(v_reuseFailAlloc_93_, 3, v_postponed_84_);
lean_ctor_set(v_reuseFailAlloc_93_, 4, v_diag_85_);
v___x_90_ = v_reuseFailAlloc_93_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
lean_object* v___x_91_; uint8_t v_tag_92_; 
v___x_91_ = lean_st_ref_put(v___y_72_, v___x_90_);
v_tag_92_ = 0;
struct lean_results_1 _res = {v_fst_79_, v_tag_92_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__1___redArg___boxed(lean_object* v_e_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v_res_99_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__1___redArg(v_e_96_, v___y_97_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
lean_dec(v___y_97_);
return v_res_99_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__1(lean_object* v_e_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__1___redArg(v_e_100_, v___y_102_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__1___boxed(lean_object* v_e_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_){
_start:
{
lean_object* v_res_114_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__1(v_e_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_);
v_res_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_114_, 0, _res.v0);
}
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__2(lean_object* v_opts_115_, lean_object* v_opt_116_){
_start:
{
lean_object* v_name_117_; lean_object* v_defValue_118_; lean_object* v_map_119_; lean_object* v___x_120_; 
v_name_117_ = lean_ctor_get(v_opt_116_, 0);
v_defValue_118_ = lean_ctor_get(v_opt_116_, 1);
v_map_119_ = lean_ctor_get(v_opts_115_, 0);
v___x_120_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_119_, v_name_117_);
if (!lean_is_scalar(v___x_120_))
{
lean_object* v_val_121_; 
v_val_121_ = lean_ctor_get(v___x_120_, 0);
lean_inc(v_val_121_);
lean_dec_ref_known(v___x_120_, 1);
if (lean_obj_tag(v_val_121_) == 3)
{
lean_object* v_v_122_; 
v_v_122_ = lean_ctor_get(v_val_121_, 0);
lean_inc(v_v_122_);
lean_dec_ref_known(v_val_121_, 1);
return v_v_122_;
}
else
{
lean_dec(v_val_121_);
lean_inc(v_defValue_118_);
return v_defValue_118_;
}
}
else
{
lean_inc(v_defValue_118_);
return v_defValue_118_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__2___boxed(lean_object* v_opts_123_, lean_object* v_opt_124_){
_start:
{
lean_object* v_res_125_; 
v_res_125_ = l_Lean_Option_get___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__2(v_opts_123_, v_opt_124_);
lean_dec_ref(v_opt_124_);
lean_dec_ref(v_opts_123_);
return v_res_125_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__7___redArg(lean_object* v_lctx_126_, lean_object* v_localInsts_127_, lean_object* v_x_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_){
_start:
{
lean_object* v___y_134_; uint8_t v___y_135_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_126_, v_localInsts_127_, v_x_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_);
v___y_134_ = _res.v0;
v___y_135_ = _res.v1;
}
if (v___y_135_ == 0)
{
uint8_t v_tag_136_; 
v_tag_136_ = 0;
struct lean_results_1 _res = {v___y_134_, v_tag_136_};
return _res;
}
else
{
uint8_t v_tag_137_; 
v_tag_137_ = 1;
struct lean_results_1 _res = {v___y_134_, v_tag_137_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__7___redArg___boxed(lean_object* v_lctx_138_, lean_object* v_localInsts_139_, lean_object* v_x_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__7___redArg(v_lctx_138_, v_localInsts_139_, v_x_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
lean_dec(v___y_142_);
lean_dec_ref(v___y_141_);
return v_res_146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__7(lean_object* v_00_u03b1_147_, lean_object* v_lctx_148_, lean_object* v_localInsts_149_, lean_object* v_x_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
return l_Lean_Meta_withLCtx___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__7___redArg(v_lctx_148_, v_localInsts_149_, v_x_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__7___boxed(lean_object* v_00_u03b1_158_, lean_object* v_lctx_159_, lean_object* v_localInsts_160_, lean_object* v_x_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
lean_object* v_res_167_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__7(v_00_u03b1_158_, v_lctx_159_, v_localInsts_160_, v_x_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_);
v_res_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_167_, 0, _res.v0);
}
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
return v_res_167_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0_spec__0(lean_object* v_opts_168_, lean_object* v_opt_169_){
_start:
{
lean_object* v_name_170_; lean_object* v_defValue_171_; lean_object* v_map_172_; lean_object* v___x_173_; 
v_name_170_ = lean_ctor_get(v_opt_169_, 0);
v_defValue_171_ = lean_ctor_get(v_opt_169_, 1);
v_map_172_ = lean_ctor_get(v_opts_168_, 0);
v___x_173_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_172_, v_name_170_);
if (!lean_is_scalar(v___x_173_))
{
lean_object* v_val_175_; 
v_val_175_ = lean_ctor_get(v___x_173_, 0);
lean_inc(v_val_175_);
lean_dec_ref_known(v___x_173_, 1);
if (lean_obj_tag(v_val_175_) == 1)
{
uint8_t v_v_176_; 
v_v_176_ = lean_ctor_get_uint8(v_val_175_, 0);
lean_dec_ref_known(v_val_175_, 0);
return v_v_176_;
}
else
{
uint8_t v___x_177_; 
lean_dec(v_val_175_);
v___x_177_ = lean_unbox(v_defValue_171_);
return v___x_177_;
}
}
else
{
uint8_t v___x_174_; 
v___x_174_ = lean_unbox(v_defValue_171_);
return v___x_174_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0_spec__0___boxed(lean_object* v_opts_178_, lean_object* v_opt_179_){
_start:
{
uint8_t v_res_180_; lean_object* v_r_181_; 
v_res_180_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0_spec__0(v_opts_178_, v_opt_179_);
lean_dec_ref(v_opt_179_);
lean_dec_ref(v_opts_178_);
v_r_181_ = lean_box(v_res_180_);
return v_r_181_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0(void){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_182_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__1(void){
_start:
{
lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_183_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0);
v___x_184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_184_, 0, v___x_183_);
return v___x_184_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__2(void){
_start:
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_185_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__1);
v___x_186_ = lean_unsigned_to_nat(0u);
v___x_187_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_187_, 0, v___x_186_);
lean_ctor_set(v___x_187_, 1, v___x_186_);
lean_ctor_set(v___x_187_, 2, v___x_186_);
lean_ctor_set(v___x_187_, 3, v___x_186_);
lean_ctor_set(v___x_187_, 4, v___x_185_);
lean_ctor_set(v___x_187_, 5, v___x_185_);
lean_ctor_set(v___x_187_, 6, v___x_185_);
lean_ctor_set(v___x_187_, 7, v___x_185_);
lean_ctor_set(v___x_187_, 8, v___x_185_);
lean_ctor_set(v___x_187_, 9, v___x_185_);
lean_ctor_set(v___x_187_, 10, v___x_185_);
return v___x_187_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__3(void){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_188_ = lean_unsigned_to_nat(32u);
v___x_189_ = lean_mk_empty_array_with_capacity(v___x_188_);
v___x_190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_190_, 0, v___x_189_);
return v___x_190_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__4(void){
_start:
{
size_t v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_191_ = ((size_t)5ULL);
v___x_192_ = lean_unsigned_to_nat(0u);
v___x_193_ = lean_unsigned_to_nat(32u);
v___x_194_ = lean_mk_empty_array_with_capacity(v___x_193_);
v___x_195_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__3);
v___x_196_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_196_, 0, v___x_195_);
lean_ctor_set(v___x_196_, 1, v___x_194_);
lean_ctor_set(v___x_196_, 2, v___x_192_);
lean_ctor_set(v___x_196_, 3, v___x_192_);
lean_ctor_set_usize(v___x_196_, 4, v___x_191_);
return v___x_196_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__5(void){
_start:
{
lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_197_ = lean_box(1);
v___x_198_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__4);
v___x_199_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__1);
v___x_200_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
lean_ctor_set(v___x_200_, 1, v___x_198_);
lean_ctor_set(v___x_200_, 2, v___x_197_);
return v___x_200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg(lean_object* v_msgData_201_, lean_object* v___y_202_){
_start:
{
lean_object* v___x_204_; lean_object* v_env_205_; uint8_t v___x_206_; lean_object* v_env_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v_scopes_210_; lean_object* v___x_211_; lean_object* v_opts_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; uint8_t v_tag_217_; 
v___x_204_ = lean_st_ref_get(v___y_202_);
v_env_205_ = lean_ctor_get(v___x_204_, 0);
lean_inc_ref(v_env_205_);
lean_dec(v___x_204_);
v___x_206_ = 0;
v_env_207_ = l_Lean_Environment_setRecordingDeps(v_env_205_, v___x_206_);
v___x_208_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_209_ = lean_st_ref_get(v___y_202_);
v_scopes_210_ = lean_ctor_get(v___x_209_, 2);
lean_inc(v_scopes_210_);
lean_dec(v___x_209_);
v___x_211_ = l_List_head_x21___redArg(v___x_208_, v_scopes_210_);
lean_dec(v_scopes_210_);
v_opts_212_ = lean_ctor_get(v___x_211_, 1);
lean_inc_ref(v_opts_212_);
lean_dec(v___x_211_);
v___x_213_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__2);
v___x_214_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__5);
v___x_215_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_215_, 0, v_env_207_);
lean_ctor_set(v___x_215_, 1, v___x_213_);
lean_ctor_set(v___x_215_, 2, v___x_214_);
lean_ctor_set(v___x_215_, 3, v_opts_212_);
v___x_216_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_216_, 0, v___x_215_);
lean_ctor_set(v___x_216_, 1, v_msgData_201_);
v_tag_217_ = 0;
struct lean_results_1 _res = {v___x_216_, v_tag_217_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___boxed(lean_object* v_msgData_218_, lean_object* v___y_219_, lean_object* v___y_220_){
_start:
{
lean_object* v_res_221_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg(v_msgData_218_, v___y_219_);
v_res_221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_221_, 0, _res.v0);
}
lean_dec(v___y_219_);
return v_res_221_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___lam__0(uint8_t v_suppressElabErrors_223_, lean_object* v_x_224_){
_start:
{
if (lean_obj_tag(v_x_224_) == 1)
{
lean_object* v_pre_225_; 
v_pre_225_ = lean_ctor_get(v_x_224_, 0);
if (lean_obj_tag(v_pre_225_) == 0)
{
lean_object* v_str_226_; lean_object* v___x_227_; uint8_t v___x_228_; 
v_str_226_ = lean_ctor_get(v_x_224_, 1);
v___x_227_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___lam__0___closed__0));
v___x_228_ = lean_string_dec_eq(v_str_226_, v___x_227_);
if (v___x_228_ == 0)
{
return v___x_228_;
}
else
{
return v_suppressElabErrors_223_;
}
}
else
{
uint8_t v___x_229_; 
v___x_229_ = 0;
return v___x_229_;
}
}
else
{
uint8_t v___x_230_; 
v___x_230_ = 0;
return v___x_230_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___lam__0___boxed(lean_object* v_suppressElabErrors_231_, lean_object* v_x_232_){
_start:
{
uint8_t v_suppressElabErrors_boxed_233_; uint8_t v_res_234_; lean_object* v_r_235_; 
v_suppressElabErrors_boxed_233_ = lean_unbox(v_suppressElabErrors_231_);
v_res_234_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___lam__0(v_suppressElabErrors_boxed_233_, v_x_232_);
lean_dec(v_x_232_);
v_r_235_ = lean_box(v_res_234_);
return v_r_235_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20(lean_object* v_ref_237_, lean_object* v_msgData_238_, uint8_t v_severity_239_, uint8_t v_isSilent_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
uint8_t v___y_245_; uint8_t v___y_246_; lean_object* v___y_247_; lean_object* v___y_248_; lean_object* v___y_249_; lean_object* v___y_250_; lean_object* v___y_251_; lean_object* v___y_252_; uint8_t v___y_290_; uint8_t v___y_291_; lean_object* v___y_292_; lean_object* v___y_293_; uint8_t v___y_310_; uint8_t v___y_311_; lean_object* v___y_312_; lean_object* v___y_313_; uint8_t v___y_317_; uint8_t v___y_318_; uint8_t v___x_326_; uint8_t v___y_328_; uint8_t v___x_338_; 
v___x_326_ = 2;
v___x_338_ = l_Lean_instBEqMessageSeverity_beq(v_severity_239_, v___x_326_);
if (v___x_338_ == 0)
{
v___y_328_ = v___x_338_;
goto v___jp_327_;
}
else
{
uint8_t v___x_339_; 
lean_inc_ref(v_msgData_238_);
v___x_339_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_238_);
if (v___x_339_ == 0)
{
v___y_328_ = v___x_339_;
goto v___jp_327_;
}
else
{
lean_object* v___x_340_; uint8_t v_tag_341_; 
lean_dec_ref(v_msgData_238_);
v___x_340_ = lean_box(0);
v_tag_341_ = 0;
struct lean_results_1 _res = {v___x_340_, v_tag_341_};
return _res;
}
}
v___jp_244_:
{
lean_object* v___y_253_; uint8_t v___y_254_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_252_);
v___y_253_ = _res.v0;
v___y_254_ = _res.v1;
}
if (v___y_254_ == 0)
{
lean_object* v_currNamespace_255_; lean_object* v___y_256_; uint8_t v___y_257_; 
v_currNamespace_255_ = lean_ctor_get(v___y_253_, 2);
lean_inc(v_currNamespace_255_);
lean_dec(v___y_253_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_252_);
v___y_256_ = _res.v0;
v___y_257_ = _res.v1;
}
if (v___y_257_ == 0)
{
lean_object* v_openDecls_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v_env_263_; lean_object* v_messages_264_; lean_object* v_scopes_265_; lean_object* v_usedQuotCtxts_266_; lean_object* v_nextMacroScope_267_; lean_object* v_maxRecDepth_268_; lean_object* v_ngen_269_; lean_object* v_auxDeclNGen_270_; lean_object* v_infoState_271_; lean_object* v_traceState_272_; lean_object* v_snapshotTasks_273_; lean_object* v_prevLinterStates_274_; lean_object* v_codeQualityEntryTasks_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_286_; 
v_openDecls_258_ = lean_ctor_get(v___y_256_, 3);
lean_inc(v_openDecls_258_);
lean_dec(v___y_256_);
v___x_259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_259_, 0, v_currNamespace_255_);
lean_ctor_set(v___x_259_, 1, v_openDecls_258_);
v___x_260_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
lean_ctor_set(v___x_260_, 1, v___y_248_);
lean_inc_ref(v___y_251_);
lean_inc_ref(v___y_249_);
v___x_261_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_261_, 0, v___y_249_);
lean_ctor_set(v___x_261_, 1, v___y_247_);
lean_ctor_set(v___x_261_, 2, v___y_250_);
lean_ctor_set(v___x_261_, 3, v___y_251_);
lean_ctor_set(v___x_261_, 4, v___x_260_);
lean_ctor_set_uint8(v___x_261_, sizeof(void*)*5, v___y_246_);
lean_ctor_set_uint8(v___x_261_, sizeof(void*)*5 + 1, v___y_245_);
lean_ctor_set_uint8(v___x_261_, sizeof(void*)*5 + 2, v_isSilent_240_);
v___x_262_ = lean_st_ref_take(v___y_252_);
v_env_263_ = lean_ctor_get(v___x_262_, 0);
v_messages_264_ = lean_ctor_get(v___x_262_, 1);
v_scopes_265_ = lean_ctor_get(v___x_262_, 2);
v_usedQuotCtxts_266_ = lean_ctor_get(v___x_262_, 3);
v_nextMacroScope_267_ = lean_ctor_get(v___x_262_, 4);
v_maxRecDepth_268_ = lean_ctor_get(v___x_262_, 5);
v_ngen_269_ = lean_ctor_get(v___x_262_, 6);
v_auxDeclNGen_270_ = lean_ctor_get(v___x_262_, 7);
v_infoState_271_ = lean_ctor_get(v___x_262_, 8);
v_traceState_272_ = lean_ctor_get(v___x_262_, 9);
v_snapshotTasks_273_ = lean_ctor_get(v___x_262_, 10);
v_prevLinterStates_274_ = lean_ctor_get(v___x_262_, 11);
v_codeQualityEntryTasks_275_ = lean_ctor_get(v___x_262_, 12);
v_isSharedCheck_286_ = !lean_is_exclusive(v___x_262_);
if (v_isSharedCheck_286_ == 0)
{
v___x_277_ = v___x_262_;
v_isShared_278_ = v_isSharedCheck_286_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_codeQualityEntryTasks_275_);
lean_inc(v_prevLinterStates_274_);
lean_inc(v_snapshotTasks_273_);
lean_inc(v_traceState_272_);
lean_inc(v_infoState_271_);
lean_inc(v_auxDeclNGen_270_);
lean_inc(v_ngen_269_);
lean_inc(v_maxRecDepth_268_);
lean_inc(v_nextMacroScope_267_);
lean_inc(v_usedQuotCtxts_266_);
lean_inc(v_scopes_265_);
lean_inc(v_messages_264_);
lean_inc(v_env_263_);
lean_dec(v___x_262_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_286_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_282_; 
v___x_279_ = lean_box(0);
v___x_280_ = l_Lean_MessageLog_add(v___x_261_, v_messages_264_);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 1, v___x_280_);
v___x_282_ = v___x_277_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v_env_263_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v___x_280_);
lean_ctor_set(v_reuseFailAlloc_285_, 2, v_scopes_265_);
lean_ctor_set(v_reuseFailAlloc_285_, 3, v_usedQuotCtxts_266_);
lean_ctor_set(v_reuseFailAlloc_285_, 4, v_nextMacroScope_267_);
lean_ctor_set(v_reuseFailAlloc_285_, 5, v_maxRecDepth_268_);
lean_ctor_set(v_reuseFailAlloc_285_, 6, v_ngen_269_);
lean_ctor_set(v_reuseFailAlloc_285_, 7, v_auxDeclNGen_270_);
lean_ctor_set(v_reuseFailAlloc_285_, 8, v_infoState_271_);
lean_ctor_set(v_reuseFailAlloc_285_, 9, v_traceState_272_);
lean_ctor_set(v_reuseFailAlloc_285_, 10, v_snapshotTasks_273_);
lean_ctor_set(v_reuseFailAlloc_285_, 11, v_prevLinterStates_274_);
lean_ctor_set(v_reuseFailAlloc_285_, 12, v_codeQualityEntryTasks_275_);
v___x_282_ = v_reuseFailAlloc_285_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
lean_object* v___x_283_; uint8_t v_tag_284_; 
v___x_283_ = lean_st_ref_put(v___y_252_, v___x_282_);
v_tag_284_ = 0;
struct lean_results_1 _res = {v___x_279_, v_tag_284_};
return _res;
}
}
}
else
{
uint8_t v_tag_287_; 
lean_dec(v_currNamespace_255_);
lean_dec(v___y_250_);
lean_dec_ref(v___y_248_);
lean_dec_ref(v___y_247_);
v_tag_287_ = 1;
struct lean_results_1 _res = {v___y_256_, v_tag_287_};
return _res;
}
}
else
{
uint8_t v_tag_288_; 
lean_dec(v___y_250_);
lean_dec_ref(v___y_248_);
lean_dec_ref(v___y_247_);
v_tag_288_ = 1;
struct lean_results_1 _res = {v___y_253_, v_tag_288_};
return _res;
}
}
v___jp_289_:
{
lean_object* v_fileName_294_; lean_object* v_fileMap_295_; uint8_t v_suppressElabErrors_296_; lean_object* v___x_297_; lean_object* v___f_298_; lean_object* v___x_299_; lean_object* v___y_300_; uint8_t v___y_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
v_fileName_294_ = lean_ctor_get(v___y_241_, 0);
v_fileMap_295_ = lean_ctor_get(v___y_241_, 1);
v_suppressElabErrors_296_ = lean_ctor_get_uint8(v___y_241_, sizeof(void*)*10);
v___x_297_ = lean_box(v_suppressElabErrors_296_);
v___f_298_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___lam__0___boxed), 2, 1);
lean_closure_set(v___f_298_, 0, v___x_297_);
v___x_299_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_238_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg(v___x_299_, v___y_242_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_295_, 2);
v___x_302_ = l_Lean_FileMap_toPosition(v_fileMap_295_, v___y_292_);
lean_dec(v___y_292_);
v___x_303_ = l_Lean_FileMap_toPosition(v_fileMap_295_, v___y_293_);
lean_dec(v___y_293_);
v___x_304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
v___x_305_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___closed__0));
if (v_suppressElabErrors_296_ == 0)
{
lean_dec_ref(v___f_298_);
v___y_245_ = v___y_290_;
v___y_246_ = v___y_291_;
v___y_247_ = v___x_302_;
v___y_248_ = v___y_300_;
v___y_249_ = v_fileName_294_;
v___y_250_ = v___x_304_;
v___y_251_ = v___x_305_;
v___y_252_ = v___y_242_;
goto v___jp_244_;
}
else
{
uint8_t v___x_306_; 
lean_inc(v___y_300_);
v___x_306_ = l_Lean_MessageData_hasTag(v___f_298_, v___y_300_);
if (v___x_306_ == 0)
{
lean_object* v___x_307_; uint8_t v_tag_308_; 
lean_dec_ref_known(v___x_304_, 1);
lean_dec_ref(v___x_302_);
lean_dec(v___y_300_);
v___x_307_ = lean_box(0);
v_tag_308_ = 0;
struct lean_results_1 _res = {v___x_307_, v_tag_308_};
return _res;
}
else
{
v___y_245_ = v___y_290_;
v___y_246_ = v___y_291_;
v___y_247_ = v___x_302_;
v___y_248_ = v___y_300_;
v___y_249_ = v_fileName_294_;
v___y_250_ = v___x_304_;
v___y_251_ = v___x_305_;
v___y_252_ = v___y_242_;
goto v___jp_244_;
}
}
}
v___jp_309_:
{
lean_object* v___x_314_; 
v___x_314_ = l_Lean_Syntax_getTailPos_x3f(v___y_312_, v___y_311_);
lean_dec(v___y_312_);
if (!lean_is_scalar(v___x_314_))
{
lean_object* v_val_315_; 
v_val_315_ = lean_ctor_get(v___x_314_, 0);
lean_inc(v_val_315_);
lean_dec_ref_known(v___x_314_, 1);
v___y_290_ = v___y_310_;
v___y_291_ = v___y_311_;
v___y_292_ = v___y_313_;
v___y_293_ = v_val_315_;
goto v___jp_289_;
}
else
{
lean_inc(v___y_313_);
v___y_290_ = v___y_310_;
v___y_291_ = v___y_311_;
v___y_292_ = v___y_313_;
v___y_293_ = v___y_313_;
goto v___jp_289_;
}
}
v___jp_316_:
{
lean_object* v___y_319_; uint8_t v___y_320_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_241_);
v___y_319_ = _res.v0;
v___y_320_ = _res.v1;
}
if (v___y_320_ == 0)
{
lean_object* v_ref_321_; lean_object* v___x_322_; 
v_ref_321_ = l_Lean_replaceRef(v_ref_237_, v___y_319_);
lean_dec(v___y_319_);
v___x_322_ = l_Lean_Syntax_getPos_x3f(v_ref_321_, v___y_317_);
if (!lean_is_scalar(v___x_322_))
{
lean_object* v_val_324_; 
v_val_324_ = lean_ctor_get(v___x_322_, 0);
lean_inc(v_val_324_);
lean_dec_ref_known(v___x_322_, 1);
v___y_310_ = v___y_318_;
v___y_311_ = v___y_317_;
v___y_312_ = v_ref_321_;
v___y_313_ = v_val_324_;
goto v___jp_309_;
}
else
{
lean_object* v___x_323_; 
v___x_323_ = lean_unsigned_to_nat(0u);
v___y_310_ = v___y_318_;
v___y_311_ = v___y_317_;
v___y_312_ = v_ref_321_;
v___y_313_ = v___x_323_;
goto v___jp_309_;
}
}
else
{
uint8_t v_tag_325_; 
lean_dec_ref(v_msgData_238_);
v_tag_325_ = 1;
struct lean_results_1 _res = {v___y_319_, v_tag_325_};
return _res;
}
}
v___jp_327_:
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v_scopes_331_; lean_object* v___x_332_; lean_object* v_opts_333_; uint8_t v___x_334_; uint8_t v___x_335_; 
v___x_329_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_330_ = lean_st_ref_get(v___y_242_);
v_scopes_331_ = lean_ctor_get(v___x_330_, 2);
lean_inc(v_scopes_331_);
lean_dec(v___x_330_);
v___x_332_ = l_List_head_x21___redArg(v___x_329_, v_scopes_331_);
lean_dec(v_scopes_331_);
v_opts_333_ = lean_ctor_get(v___x_332_, 1);
lean_inc_ref(v_opts_333_);
lean_dec(v___x_332_);
v___x_334_ = 1;
v___x_335_ = l_Lean_instBEqMessageSeverity_beq(v_severity_239_, v___x_334_);
if (v___x_335_ == 0)
{
lean_dec_ref(v_opts_333_);
v___y_317_ = v___y_328_;
v___y_318_ = v_severity_239_;
goto v___jp_316_;
}
else
{
lean_object* v___x_336_; uint8_t v___x_337_; 
v___x_336_ = l_Lean_warningAsError;
v___x_337_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0_spec__0(v_opts_333_, v___x_336_);
lean_dec_ref(v_opts_333_);
if (v___x_337_ == 0)
{
v___y_317_ = v___y_328_;
v___y_318_ = v_severity_239_;
goto v___jp_316_;
}
else
{
v___y_317_ = v___y_328_;
v___y_318_ = v___x_326_;
goto v___jp_316_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20___boxed(lean_object* v_ref_342_, lean_object* v_msgData_343_, lean_object* v_severity_344_, lean_object* v_isSilent_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_){
_start:
{
uint8_t v_severity_boxed_349_; uint8_t v_isSilent_boxed_350_; lean_object* v_res_351_; 
v_severity_boxed_349_ = lean_unbox(v_severity_344_);
v_isSilent_boxed_350_ = lean_unbox(v_isSilent_345_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20(v_ref_342_, v_msgData_343_, v_severity_boxed_349_, v_isSilent_boxed_350_, v___y_346_, v___y_347_);
v_res_351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_351_, 0, _res.v0);
}
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v_ref_342_);
return v_res_351_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15(lean_object* v_ref_352_, lean_object* v_msgData_353_, lean_object* v___y_354_, lean_object* v___y_355_){
_start:
{
uint8_t v___x_357_; uint8_t v___x_358_; 
v___x_357_ = 1;
v___x_358_ = 0;
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20(v_ref_352_, v_msgData_353_, v___x_357_, v___x_358_, v___y_354_, v___y_355_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15___boxed(lean_object* v_ref_361_, lean_object* v_msgData_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
lean_object* v_res_366_; 
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15(v_ref_361_, v_msgData_362_, v___y_363_, v___y_364_);
v_res_366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_366_, 0, _res.v0);
}
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
lean_dec(v_ref_361_);
return v_res_366_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__1(void){
_start:
{
lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_368_ = ((lean_object*)(l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__0));
v___x_369_ = l_Lean_stringToMessageData(v___x_368_);
return v___x_369_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__3(void){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; 
v___x_371_ = ((lean_object*)(l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__2));
v___x_372_ = l_Lean_stringToMessageData(v___x_371_);
return v___x_372_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9(lean_object* v_linterOption_373_, lean_object* v_stx_374_, lean_object* v_msg_375_, lean_object* v___y_376_, lean_object* v___y_377_){
_start:
{
lean_object* v_name_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_398_; 
v_name_379_ = lean_ctor_get(v_linterOption_373_, 0);
v_isSharedCheck_398_ = !lean_is_exclusive(v_linterOption_373_);
if (v_isSharedCheck_398_ == 0)
{
lean_object* v_unused_399_; 
v_unused_399_ = lean_ctor_get(v_linterOption_373_, 1);
lean_dec(v_unused_399_);
v___x_381_ = v_linterOption_373_;
v_isShared_382_ = v_isSharedCheck_398_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_name_379_);
lean_dec(v_linterOption_373_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_398_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_386_; 
v___x_383_ = lean_obj_once(&l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__1, &l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__1_once, _init_l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__1);
lean_inc(v_name_379_);
v___x_384_ = l_Lean_MessageData_ofName(v_name_379_);
if (v_isShared_382_ == 0)
{
lean_ctor_set_tag(v___x_381_, 8);
lean_ctor_set(v___x_381_, 1, v___x_384_);
lean_ctor_set(v___x_381_, 0, v___x_383_);
v___x_386_ = v___x_381_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v___x_383_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v___x_384_);
v___x_386_ = v_reuseFailAlloc_397_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v_disable_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___y_395_; uint8_t v___y_396_; 
v___x_387_ = lean_obj_once(&l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__3, &l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__3_once, _init_l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___closed__3);
v___x_388_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_388_, 0, v___x_386_);
lean_ctor_set(v___x_388_, 1, v___x_387_);
v_disable_389_ = l_Lean_MessageData_note(v___x_388_);
v___x_390_ = l_Lean_Linter_linterMessageTag;
v___x_391_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_391_, 0, v_msg_375_);
lean_ctor_set(v___x_391_, 1, v_disable_389_);
v___x_392_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_392_, 0, v___x_390_);
lean_ctor_set(v___x_392_, 1, v___x_391_);
v___x_393_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_393_, 0, v_name_379_);
lean_ctor_set(v___x_393_, 1, v___x_392_);
lean_inc(v_stx_374_);
v___x_394_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_394_, 0, v_stx_374_);
lean_ctor_set(v___x_394_, 1, v___x_393_);
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15(v_stx_374_, v___x_394_, v___y_376_, v___y_377_);
v___y_395_ = _res.v0;
v___y_396_ = _res.v1;
}
lean_dec(v_stx_374_);
struct lean_results_1 _res = {v___y_395_, v___y_396_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9___boxed(lean_object* v_linterOption_400_, lean_object* v_stx_401_, lean_object* v_msg_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
lean_object* v_res_406_; 
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9(v_linterOption_400_, v_stx_401_, v_msg_402_, v___y_403_, v___y_404_);
v_res_406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_406_, 0, _res.v0);
}
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6_spec__11(lean_object* v_o_409_, lean_object* v_k_410_, uint8_t v_v_411_){
_start:
{
lean_object* v_map_412_; uint8_t v_hasTrace_413_; lean_object* v___x_415_; uint8_t v_isShared_416_; uint8_t v_isSharedCheck_427_; 
v_map_412_ = lean_ctor_get(v_o_409_, 0);
v_hasTrace_413_ = lean_ctor_get_uint8(v_o_409_, sizeof(void*)*1);
v_isSharedCheck_427_ = !lean_is_exclusive(v_o_409_);
if (v_isSharedCheck_427_ == 0)
{
v___x_415_ = v_o_409_;
v_isShared_416_ = v_isSharedCheck_427_;
goto v_resetjp_414_;
}
else
{
lean_inc(v_map_412_);
lean_dec(v_o_409_);
v___x_415_ = lean_box(0);
v_isShared_416_ = v_isSharedCheck_427_;
goto v_resetjp_414_;
}
v_resetjp_414_:
{
lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_417_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_417_, 0, v_v_411_);
lean_inc(v_k_410_);
v___x_418_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_410_, v___x_417_, v_map_412_);
if (v_hasTrace_413_ == 0)
{
lean_object* v___x_419_; uint8_t v___x_420_; lean_object* v___x_422_; 
v___x_419_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6_spec__11___closed__0));
v___x_420_ = l_Lean_Name_isPrefixOf(v___x_419_, v_k_410_);
lean_dec(v_k_410_);
if (v_isShared_416_ == 0)
{
lean_ctor_set(v___x_415_, 0, v___x_418_);
v___x_422_ = v___x_415_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_418_);
v___x_422_ = v_reuseFailAlloc_423_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
lean_ctor_set_uint8(v___x_422_, sizeof(void*)*1, v___x_420_);
return v___x_422_;
}
}
else
{
lean_object* v___x_425_; 
lean_dec(v_k_410_);
if (v_isShared_416_ == 0)
{
lean_ctor_set(v___x_415_, 0, v___x_418_);
v___x_425_ = v___x_415_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v___x_418_);
lean_ctor_set_uint8(v_reuseFailAlloc_426_, sizeof(void*)*1, v_hasTrace_413_);
v___x_425_ = v_reuseFailAlloc_426_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
return v___x_425_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6_spec__11___boxed(lean_object* v_o_428_, lean_object* v_k_429_, lean_object* v_v_430_){
_start:
{
uint8_t v_v_boxed_431_; lean_object* v_res_432_; 
v_v_boxed_431_ = lean_unbox(v_v_430_);
v_res_432_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6_spec__11(v_o_428_, v_k_429_, v_v_boxed_431_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6(lean_object* v_opts_433_, lean_object* v_opt_434_, uint8_t v_val_435_){
_start:
{
lean_object* v_name_436_; lean_object* v___x_437_; 
v_name_436_ = lean_ctor_get(v_opt_434_, 0);
lean_inc(v_name_436_);
lean_dec_ref(v_opt_434_);
v___x_437_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6_spec__11(v_opts_433_, v_name_436_, v_val_435_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6___boxed(lean_object* v_opts_438_, lean_object* v_opt_439_, lean_object* v_val_440_){
_start:
{
uint8_t v_val_boxed_441_; lean_object* v_res_442_; 
v_val_boxed_441_ = lean_unbox(v_val_440_);
v_res_442_ = l_Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6(v_opts_438_, v_opt_439_, v_val_boxed_441_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6_spec__16___redArg(lean_object* v_keys_443_, lean_object* v_vals_444_, lean_object* v_k_445_, lean_object* v_miss_446_, size_t v_i_447_){
_start:
{
size_t v___x_448_; uint8_t v___x_449_; 
v___x_448_ = lean_array_size(v_keys_443_);
v___x_449_ = lean_usize_dec_lt(v_i_447_, v___x_448_);
if (v___x_449_ == 0)
{
lean_inc(v_miss_446_);
return v_miss_446_;
}
else
{
lean_object* v_key_450_; uint8_t v___x_451_; 
v_key_450_ = lean_array_uget_borrowed(v_keys_443_, v_i_447_);
v___x_451_ = lean_name_eq(v_k_445_, v_key_450_);
if (v___x_451_ == 0)
{
size_t v___x_452_; size_t v___x_453_; 
v___x_452_ = ((size_t)1ULL);
v___x_453_ = lean_usize_add(v_i_447_, v___x_452_);
v_i_447_ = v___x_453_;
goto _start;
}
else
{
lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_455_ = lean_array_uget_borrowed(v_vals_444_, v_i_447_);
lean_inc(v___x_455_);
v___x_456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_456_, 0, v___x_455_);
return v___x_456_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6_spec__16___redArg___boxed(lean_object* v_keys_457_, lean_object* v_vals_458_, lean_object* v_k_459_, lean_object* v_miss_460_, lean_object* v_i_461_){
_start:
{
size_t v_i_boxed_462_; lean_object* v_res_463_; 
v_i_boxed_462_ = lean_unbox_usize(v_i_461_);
lean_dec(v_i_461_);
v_res_463_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6_spec__16___redArg(v_keys_457_, v_vals_458_, v_k_459_, v_miss_460_, v_i_boxed_462_);
lean_dec(v_miss_460_);
lean_dec(v_k_459_);
lean_dec_ref(v_vals_458_);
lean_dec_ref(v_keys_457_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6___redArg(lean_object* v_x_464_, size_t v_x_465_, lean_object* v_x_466_){
_start:
{
if (lean_ptr_tag(v_x_464_) == 0)
{
lean_object* v_es_467_; lean_object* v___x_468_; size_t v___x_469_; size_t v___x_470_; lean_object* v_j_471_; lean_object* v___x_472_; 
v_es_467_ = lean_ctor_get(v_x_464_, 0);
v___x_468_ = lean_box(2);
v___x_469_ = ((size_t)31ULL);
v___x_470_ = lean_usize_land(v_x_465_, v___x_469_);
v_j_471_ = lean_usize_to_nat(v___x_470_);
v___x_472_ = lean_array_get_borrowed(v___x_468_, v_es_467_, v_j_471_);
lean_dec(v_j_471_);
switch(lean_obj_tag(v___x_472_))
{
case 0:
{
lean_object* v_key_473_; lean_object* v_val_474_; uint8_t v___x_475_; 
v_key_473_ = lean_ctor_get(v___x_472_, 0);
v_val_474_ = lean_ctor_get(v___x_472_, 1);
v___x_475_ = lean_name_eq(v_x_466_, v_key_473_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; 
v___x_476_ = lean_box(0);
return v___x_476_;
}
else
{
lean_object* v___x_477_; 
lean_inc(v_val_474_);
v___x_477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_477_, 0, v_val_474_);
return v___x_477_;
}
}
case 1:
{
lean_object* v_node_478_; size_t v___x_479_; size_t v___x_480_; 
v_node_478_ = lean_ctor_get(v___x_472_, 0);
v___x_479_ = ((size_t)5ULL);
v___x_480_ = lean_usize_shift_right(v_x_465_, v___x_479_);
v_x_464_ = v_node_478_;
v_x_465_ = v___x_480_;
goto _start;
}
case 2:
{
lean_object* v___x_482_; 
v___x_482_ = lean_box(0);
return v___x_482_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_483_; lean_object* v_vs_484_; lean_object* v___x_485_; size_t v_i_486_; lean_object* v___x_487_; 
v_ks_483_ = lean_ctor_get(v_x_464_, 0);
v_vs_484_ = lean_ctor_get(v_x_464_, 1);
v___x_485_ = lean_box(0);
v_i_486_ = ((size_t)0ULL);
v___x_487_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6_spec__16___redArg(v_ks_483_, v_vs_484_, v_x_466_, v___x_485_, v_i_486_);
return v___x_487_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6___redArg___boxed(lean_object* v_x_488_, lean_object* v_x_489_, lean_object* v_x_490_){
_start:
{
size_t v_x_23510__boxed_491_; lean_object* v_res_492_; 
v_x_23510__boxed_491_ = lean_unbox_usize(v_x_489_);
lean_dec(v_x_489_);
v_res_492_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6___redArg(v_x_488_, v_x_23510__boxed_491_, v_x_490_);
lean_dec(v_x_490_);
lean_dec_ref(v_x_488_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4___redArg(lean_object* v_x_493_, lean_object* v_x_494_){
_start:
{
uint64_t v___y_496_; 
if (lean_obj_tag(v_x_494_) == 0)
{
uint64_t v___x_499_; 
v___x_499_ = 1723ULL;
v___y_496_ = v___x_499_;
goto v___jp_495_;
}
else
{
uint64_t v_hash_500_; 
v_hash_500_ = lean_ctor_get_uint64(v_x_494_, sizeof(void*)*2);
v___y_496_ = v_hash_500_;
goto v___jp_495_;
}
v___jp_495_:
{
size_t v___x_497_; lean_object* v___x_498_; 
v___x_497_ = lean_uint64_to_usize(v___y_496_);
v___x_498_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6___redArg(v_x_493_, v___x_497_, v_x_494_);
return v___x_498_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4___redArg___boxed(lean_object* v_x_501_, lean_object* v_x_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4___redArg(v_x_501_, v_x_502_);
lean_dec(v_x_502_);
lean_dec_ref(v_x_501_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__19_spec__24___redArg(lean_object* v_x_504_, lean_object* v_x_505_, lean_object* v_x_506_, lean_object* v_x_507_){
_start:
{
lean_object* v_ks_508_; lean_object* v_vs_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_533_; 
v_ks_508_ = lean_ctor_get(v_x_504_, 0);
v_vs_509_ = lean_ctor_get(v_x_504_, 1);
v_isSharedCheck_533_ = !lean_is_exclusive(v_x_504_);
if (v_isSharedCheck_533_ == 0)
{
v___x_511_ = v_x_504_;
v_isShared_512_ = v_isSharedCheck_533_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_vs_509_);
lean_inc(v_ks_508_);
lean_dec(v_x_504_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_533_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
lean_object* v___x_513_; uint8_t v___x_514_; 
v___x_513_ = lean_array_get_size(v_ks_508_);
v___x_514_ = lean_nat_dec_lt(v_x_505_, v___x_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_518_; 
lean_dec(v_x_505_);
v___x_515_ = lean_array_push(v_ks_508_, v_x_506_);
v___x_516_ = lean_array_push(v_vs_509_, v_x_507_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 1, v___x_516_);
lean_ctor_set(v___x_511_, 0, v___x_515_);
v___x_518_ = v___x_511_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v___x_515_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v___x_516_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
else
{
lean_object* v_k_x27_520_; uint8_t v___x_521_; 
v_k_x27_520_ = lean_array_fget_borrowed(v_ks_508_, v_x_505_);
v___x_521_ = lean_name_eq(v_x_506_, v_k_x27_520_);
if (v___x_521_ == 0)
{
lean_object* v___x_523_; 
if (v_isShared_512_ == 0)
{
v___x_523_ = v___x_511_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_ks_508_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v_vs_509_);
v___x_523_ = v_reuseFailAlloc_527_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_524_ = lean_unsigned_to_nat(1u);
v___x_525_ = lean_nat_add(v_x_505_, v___x_524_);
lean_dec(v_x_505_);
v_x_504_ = v___x_523_;
v_x_505_ = v___x_525_;
goto _start;
}
}
else
{
lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_531_; 
v___x_528_ = lean_array_fset(v_ks_508_, v_x_505_, v_x_506_);
v___x_529_ = lean_array_fset(v_vs_509_, v_x_505_, v_x_507_);
lean_dec(v_x_505_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 1, v___x_529_);
lean_ctor_set(v___x_511_, 0, v___x_528_);
v___x_531_ = v___x_511_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v___x_528_);
lean_ctor_set(v_reuseFailAlloc_532_, 1, v___x_529_);
v___x_531_ = v_reuseFailAlloc_532_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
return v___x_531_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__19___redArg(lean_object* v_n_534_, lean_object* v_k_535_, lean_object* v_v_536_){
_start:
{
lean_object* v___x_537_; lean_object* v___x_538_; 
v___x_537_ = lean_unsigned_to_nat(0u);
v___x_538_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__19_spec__24___redArg(v_n_534_, v___x_537_, v_k_535_, v_v_536_);
return v___x_538_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_539_; 
v___x_539_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg(lean_object* v_x_540_, size_t v_x_541_, size_t v_x_542_, lean_object* v_x_543_, lean_object* v_x_544_){
_start:
{
if (lean_ptr_tag(v_x_540_) == 0)
{
lean_object* v_es_545_; size_t v___x_546_; size_t v___x_547_; lean_object* v_j_548_; lean_object* v___x_549_; uint8_t v___x_550_; 
v_es_545_ = lean_ctor_get(v_x_540_, 0);
v___x_546_ = ((size_t)31ULL);
v___x_547_ = lean_usize_land(v_x_541_, v___x_546_);
v_j_548_ = lean_usize_to_nat(v___x_547_);
v___x_549_ = lean_array_get_size(v_es_545_);
v___x_550_ = lean_nat_dec_lt(v_j_548_, v___x_549_);
if (v___x_550_ == 0)
{
lean_dec(v_j_548_);
lean_dec(v_x_544_);
lean_dec(v_x_543_);
return v_x_540_;
}
else
{
lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_590_; 
lean_inc_ref(v_es_545_);
v_isSharedCheck_590_ = !lean_is_exclusive(v_x_540_);
if (v_isSharedCheck_590_ == 0)
{
lean_object* v_unused_591_; 
v_unused_591_ = lean_ctor_get(v_x_540_, 0);
lean_dec(v_unused_591_);
v___x_552_ = v_x_540_;
v_isShared_553_ = v_isSharedCheck_590_;
goto v_resetjp_551_;
}
else
{
lean_dec(v_x_540_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_590_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
lean_object* v_xs_554_; lean_object* v_v_555_; lean_object* v___x_556_; lean_object* v_xs_x27_557_; lean_object* v___y_559_; 
v_xs_554_ = lean_ensure_exclusive_array(v_es_545_);
v_v_555_ = lean_array_fget_borrowed(v_xs_554_, v_j_548_);
v___x_556_ = lean_box(0);
v_xs_x27_557_ = lean_array_fset_exclusive_no_dec(v_xs_554_, v_j_548_, v___x_556_);
switch(lean_obj_tag(v_v_555_))
{
case 0:
{
lean_object* v_key_564_; lean_object* v_val_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_575_; 
v_key_564_ = lean_ctor_get(v_v_555_, 0);
v_val_565_ = lean_ctor_get(v_v_555_, 1);
v_isSharedCheck_575_ = !lean_is_exclusive(v_v_555_);
if (v_isSharedCheck_575_ == 0)
{
v___x_567_ = v_v_555_;
v_isShared_568_ = v_isSharedCheck_575_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_val_565_);
lean_inc(v_key_564_);
lean_dec(v_v_555_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_575_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
uint8_t v___x_569_; 
v___x_569_ = lean_name_eq(v_x_543_, v_key_564_);
if (v___x_569_ == 0)
{
lean_object* v___x_570_; lean_object* v___x_571_; 
lean_del_object(v___x_567_);
v___x_570_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_564_, v_val_565_, v_x_543_, v_x_544_);
v___x_571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_571_, 0, v___x_570_);
v___y_559_ = v___x_571_;
goto v___jp_558_;
}
else
{
lean_object* v___x_573_; 
lean_dec(v_val_565_);
lean_dec(v_key_564_);
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 1, v_x_544_);
lean_ctor_set(v___x_567_, 0, v_x_543_);
v___x_573_ = v___x_567_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_574_; 
v_reuseFailAlloc_574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_574_, 0, v_x_543_);
lean_ctor_set(v_reuseFailAlloc_574_, 1, v_x_544_);
v___x_573_ = v_reuseFailAlloc_574_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
v___y_559_ = v___x_573_;
goto v___jp_558_;
}
}
}
}
case 1:
{
lean_object* v_node_576_; lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_588_; 
v_node_576_ = lean_ctor_get(v_v_555_, 0);
v_isSharedCheck_588_ = !lean_is_exclusive(v_v_555_);
if (v_isSharedCheck_588_ == 0)
{
v___x_578_ = v_v_555_;
v_isShared_579_ = v_isSharedCheck_588_;
goto v_resetjp_577_;
}
else
{
lean_inc(v_node_576_);
lean_dec(v_v_555_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_588_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
size_t v___x_580_; size_t v___x_581_; size_t v___x_582_; size_t v___x_583_; lean_object* v___x_584_; lean_object* v___x_586_; 
v___x_580_ = ((size_t)5ULL);
v___x_581_ = lean_usize_shift_right(v_x_541_, v___x_580_);
v___x_582_ = ((size_t)1ULL);
v___x_583_ = lean_usize_add(v_x_542_, v___x_582_);
v___x_584_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg(v_node_576_, v___x_581_, v___x_583_, v_x_543_, v_x_544_);
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 0, v___x_584_);
v___x_586_ = v___x_578_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v___x_584_);
v___x_586_ = v_reuseFailAlloc_587_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
v___y_559_ = v___x_586_;
goto v___jp_558_;
}
}
}
case 2:
{
lean_object* v___x_589_; 
v___x_589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_589_, 0, v_x_543_);
lean_ctor_set(v___x_589_, 1, v_x_544_);
v___y_559_ = v___x_589_;
goto v___jp_558_;
}
default: LEAN_UNREACHABLE();
}
v___jp_558_:
{
lean_object* v___x_560_; lean_object* v___x_562_; 
v___x_560_ = lean_array_fset(v_xs_x27_557_, v_j_548_, v___y_559_);
lean_dec(v_j_548_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 0, v___x_560_);
v___x_562_ = v___x_552_;
goto v_reusejp_561_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v___x_560_);
v___x_562_ = v_reuseFailAlloc_563_;
goto v_reusejp_561_;
}
v_reusejp_561_:
{
return v___x_562_;
}
}
}
}
}
else
{
lean_object* v_ks_592_; lean_object* v_vs_593_; lean_object* v___x_595_; uint8_t v_isShared_596_; uint8_t v_isSharedCheck_611_; 
v_ks_592_ = lean_ctor_get(v_x_540_, 0);
v_vs_593_ = lean_ctor_get(v_x_540_, 1);
v_isSharedCheck_611_ = !lean_is_exclusive(v_x_540_);
if (v_isSharedCheck_611_ == 0)
{
v___x_595_ = v_x_540_;
v_isShared_596_ = v_isSharedCheck_611_;
goto v_resetjp_594_;
}
else
{
lean_inc(v_vs_593_);
lean_inc(v_ks_592_);
lean_dec(v_x_540_);
v___x_595_ = lean_box(0);
v_isShared_596_ = v_isSharedCheck_611_;
goto v_resetjp_594_;
}
v_resetjp_594_:
{
lean_object* v___x_598_; 
if (v_isShared_596_ == 0)
{
v___x_598_ = v___x_595_;
goto v_reusejp_597_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v_ks_592_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_vs_593_);
v___x_598_ = v_reuseFailAlloc_610_;
goto v_reusejp_597_;
}
v_reusejp_597_:
{
lean_object* v_newNode_599_; size_t v___x_600_; uint8_t v___x_601_; 
v_newNode_599_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__19___redArg(v___x_598_, v_x_543_, v_x_544_);
v___x_600_ = ((size_t)7ULL);
v___x_601_ = lean_usize_dec_le(v___x_600_, v_x_542_);
if (v___x_601_ == 0)
{
lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_602_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_599_);
v___x_603_ = lean_unsigned_to_nat(4u);
v___x_604_ = lean_nat_dec_lt(v___x_602_, v___x_603_);
lean_dec(v___x_602_);
if (v___x_604_ == 0)
{
lean_object* v_ks_605_; lean_object* v_vs_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v_ks_605_ = lean_ctor_get(v_newNode_599_, 0);
lean_inc_ref(v_ks_605_);
v_vs_606_ = lean_ctor_get(v_newNode_599_, 1);
lean_inc_ref(v_vs_606_);
lean_dec_ref(v_newNode_599_);
v___x_607_ = lean_unsigned_to_nat(0u);
v___x_608_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg___closed__0);
v___x_609_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__20___redArg(v_x_542_, v_ks_605_, v_vs_606_, v___x_607_, v___x_608_);
lean_dec_ref(v_vs_606_);
lean_dec_ref(v_ks_605_);
return v___x_609_;
}
else
{
return v_newNode_599_;
}
}
else
{
return v_newNode_599_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__20___redArg(size_t v_depth_612_, lean_object* v_keys_613_, lean_object* v_vals_614_, lean_object* v_i_615_, lean_object* v_entries_616_){
_start:
{
lean_object* v___x_617_; uint8_t v___x_618_; 
v___x_617_ = lean_array_get_size(v_keys_613_);
v___x_618_ = lean_nat_dec_lt(v_i_615_, v___x_617_);
if (v___x_618_ == 0)
{
lean_dec(v_i_615_);
return v_entries_616_;
}
else
{
lean_object* v_k_619_; lean_object* v_v_620_; uint64_t v___y_622_; 
v_k_619_ = lean_array_fget_borrowed(v_keys_613_, v_i_615_);
v_v_620_ = lean_array_fget_borrowed(v_vals_614_, v_i_615_);
if (lean_obj_tag(v_k_619_) == 0)
{
uint64_t v___x_633_; 
v___x_633_ = 1723ULL;
v___y_622_ = v___x_633_;
goto v___jp_621_;
}
else
{
uint64_t v_hash_634_; 
v_hash_634_ = lean_ctor_get_uint64(v_k_619_, sizeof(void*)*2);
v___y_622_ = v_hash_634_;
goto v___jp_621_;
}
v___jp_621_:
{
size_t v_h_623_; size_t v___x_624_; lean_object* v___x_625_; size_t v___x_626_; size_t v___x_627_; size_t v___x_628_; size_t v_h_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v_h_623_ = lean_uint64_to_usize(v___y_622_);
v___x_624_ = ((size_t)5ULL);
v___x_625_ = lean_unsigned_to_nat(1u);
v___x_626_ = ((size_t)1ULL);
v___x_627_ = lean_usize_sub(v_depth_612_, v___x_626_);
v___x_628_ = lean_usize_mul(v___x_624_, v___x_627_);
v_h_629_ = lean_usize_shift_right(v_h_623_, v___x_628_);
v___x_630_ = lean_nat_add(v_i_615_, v___x_625_);
lean_dec(v_i_615_);
lean_inc(v_v_620_);
lean_inc(v_k_619_);
v___x_631_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg(v_entries_616_, v_h_629_, v_depth_612_, v_k_619_, v_v_620_);
v_i_615_ = v___x_630_;
v_entries_616_ = v___x_631_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__20___redArg___boxed(lean_object* v_depth_635_, lean_object* v_keys_636_, lean_object* v_vals_637_, lean_object* v_i_638_, lean_object* v_entries_639_){
_start:
{
size_t v_depth_boxed_640_; lean_object* v_res_641_; 
v_depth_boxed_640_ = lean_unbox_usize(v_depth_635_);
lean_dec(v_depth_635_);
v_res_641_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__20___redArg(v_depth_boxed_640_, v_keys_636_, v_vals_637_, v_i_638_, v_entries_639_);
lean_dec_ref(v_vals_637_);
lean_dec_ref(v_keys_636_);
return v_res_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg___boxed(lean_object* v_x_642_, lean_object* v_x_643_, lean_object* v_x_644_, lean_object* v_x_645_, lean_object* v_x_646_){
_start:
{
size_t v_x_23651__boxed_647_; size_t v_x_23652__boxed_648_; lean_object* v_res_649_; 
v_x_23651__boxed_647_ = lean_unbox_usize(v_x_643_);
lean_dec(v_x_643_);
v_x_23652__boxed_648_ = lean_unbox_usize(v_x_644_);
lean_dec(v_x_644_);
v_res_649_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg(v_x_642_, v_x_23651__boxed_647_, v_x_23652__boxed_648_, v_x_645_, v_x_646_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5___redArg(lean_object* v_x_650_, lean_object* v_x_651_, lean_object* v_x_652_){
_start:
{
uint64_t v___y_654_; 
if (lean_obj_tag(v_x_651_) == 0)
{
uint64_t v___x_658_; 
v___x_658_ = 1723ULL;
v___y_654_ = v___x_658_;
goto v___jp_653_;
}
else
{
uint64_t v_hash_659_; 
v_hash_659_ = lean_ctor_get_uint64(v_x_651_, sizeof(void*)*2);
v___y_654_ = v_hash_659_;
goto v___jp_653_;
}
v___jp_653_:
{
size_t v___x_655_; size_t v___x_656_; lean_object* v___x_657_; 
v___x_655_ = lean_uint64_to_usize(v___y_654_);
v___x_656_ = ((size_t)1ULL);
v___x_657_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg(v_x_650_, v___x_655_, v___x_656_, v_x_651_, v_x_652_);
return v___x_657_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___lam__0(lean_object* v_oldCounters_660_, lean_object* v_x_661_, lean_object* v_____s_662_){
_start:
{
lean_object* v_fst_663_; lean_object* v_snd_664_; lean_object* v___x_665_; 
v_fst_663_ = lean_ctor_get(v_x_661_, 0);
lean_inc(v_fst_663_);
v_snd_664_ = lean_ctor_get(v_x_661_, 1);
lean_inc(v_snd_664_);
lean_dec_ref(v_x_661_);
v___x_665_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4___redArg(v_oldCounters_660_, v_fst_663_);
if (lean_obj_tag(v___x_665_) == 1)
{
lean_object* v_val_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_675_; 
v_val_666_ = lean_ctor_get(v___x_665_, 0);
v_isSharedCheck_675_ = !lean_is_exclusive(v___x_665_);
if (v_isSharedCheck_675_ == 0)
{
v___x_668_ = v___x_665_;
v_isShared_669_ = v_isSharedCheck_675_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_val_666_);
lean_dec(v___x_665_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_675_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_670_; lean_object* v_result_671_; lean_object* v___x_673_; 
v___x_670_ = lean_nat_sub(v_snd_664_, v_val_666_);
lean_dec(v_val_666_);
lean_dec(v_snd_664_);
v_result_671_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5___redArg(v_____s_662_, v_fst_663_, v___x_670_);
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 0, v_result_671_);
v___x_673_ = v___x_668_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_result_671_);
v___x_673_ = v_reuseFailAlloc_674_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
return v___x_673_;
}
}
}
else
{
lean_object* v_result_676_; lean_object* v___x_677_; 
lean_dec(v___x_665_);
v_result_676_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5___redArg(v_____s_662_, v_fst_663_, v_snd_664_);
v___x_677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_677_, 0, v_result_676_);
return v___x_677_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___lam__0___boxed(lean_object* v_oldCounters_678_, lean_object* v_x_679_, lean_object* v_____s_680_){
_start:
{
lean_object* v_res_681_; 
v_res_681_ = l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___lam__0(v_oldCounters_678_, v_x_679_, v_____s_680_);
lean_dec_ref(v_oldCounters_678_);
return v_res_681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg___lam__0(lean_object* v_f_682_, lean_object* v_s_683_, lean_object* v_a_684_, lean_object* v_b_685_){
_start:
{
lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_686_, 0, v_a_684_);
lean_ctor_set(v___x_686_, 1, v_b_685_);
v___x_687_ = lean_apply_2(v_f_682_, v___x_686_, v_s_683_);
if (lean_ptr_tag(v___x_687_) == 0)
{
lean_object* v_a_688_; uint8_t v_tag_689_; 
v_a_688_ = lean_ctor_get(v___x_687_, 0);
lean_inc(v_a_688_);
lean_dec_ref_known(v___x_687_, 1);
v_tag_689_ = 0;
struct lean_results_1 _res = {v_a_688_, v_tag_689_};
return _res;
}
else
{
lean_object* v_a_690_; uint8_t v_tag_691_; 
v_a_690_ = lean_ctor_get(v___x_687_, 0);
lean_inc(v_a_690_);
lean_dec_ref_known(v___x_687_, 1);
v_tag_691_ = 1;
struct lean_results_1 _res = {v_a_690_, v_tag_691_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg___lam__0___boxed(lean_object* v_f_692_, lean_object* v_s_693_, lean_object* v_a_694_, lean_object* v_b_695_){
_start:
{
lean_object* v_res_696_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg___lam__0(v_f_692_, v_s_693_, v_a_694_, v_b_695_);
v_res_696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_696_, 0, _res.v0);
}
return v_res_696_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__29___redArg(lean_object* v_f_697_, lean_object* v_keys_698_, lean_object* v_vals_699_, lean_object* v_i_700_, lean_object* v_acc_701_){
_start:
{
lean_object* v___x_702_; uint8_t v___x_703_; 
v___x_702_ = lean_array_get_size(v_keys_698_);
v___x_703_ = lean_nat_dec_lt(v_i_700_, v___x_702_);
if (v___x_703_ == 0)
{
uint8_t v_tag_704_; 
lean_dec(v_i_700_);
lean_dec_ref(v_f_697_);
v_tag_704_ = 1;
struct lean_results_1 _res = {v_acc_701_, v_tag_704_};
return _res;
}
else
{
lean_object* v_k_705_; lean_object* v_v_706_; lean_object* v___x_707_; 
v_k_705_ = lean_array_fget_borrowed(v_keys_698_, v_i_700_);
v_v_706_ = lean_array_fget_borrowed(v_vals_699_, v_i_700_);
lean_inc_ref(v_f_697_);
lean_inc(v_v_706_);
lean_inc(v_k_705_);
v___x_707_ = lean_apply_3(v_f_697_, v_acc_701_, v_k_705_, v_v_706_);
if (lean_ptr_tag(v___x_707_) == 0)
{
lean_dec(v_i_700_);
lean_dec_ref(v_f_697_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_707_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_707_);
lean_dec_ref(v___x_707_);
return _res;
}
else
{
lean_object* v_a_708_; lean_object* v___x_709_; lean_object* v___x_710_; 
v_a_708_ = lean_ctor_get(v___x_707_, 0);
lean_inc(v_a_708_);
lean_dec_ref_known(v___x_707_, 1);
v___x_709_ = lean_unsigned_to_nat(1u);
v___x_710_ = lean_nat_add(v_i_700_, v___x_709_);
lean_dec(v_i_700_);
v_i_700_ = v___x_710_;
v_acc_701_ = v_a_708_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__29___redArg___boxed(lean_object* v_f_713_, lean_object* v_keys_714_, lean_object* v_vals_715_, lean_object* v_i_716_, lean_object* v_acc_717_){
_start:
{
lean_object* v_res_718_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__29___redArg(v_f_713_, v_keys_714_, v_vals_715_, v_i_716_, v_acc_717_);
v_res_718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_718_, 0, _res.v0);
}
lean_dec_ref(v_vals_715_);
lean_dec_ref(v_keys_714_);
return v_res_718_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__28___redArg(lean_object* v_f_719_, lean_object* v_as_720_, size_t v_i_721_, size_t v_stop_722_, lean_object* v_b_723_){
_start:
{
lean_object* v_a_725_; lean_object* v___y_731_; uint8_t v___x_733_; 
v___x_733_ = lean_usize_dec_eq(v_i_721_, v_stop_722_);
if (v___x_733_ == 0)
{
lean_object* v___x_734_; 
v___x_734_ = lean_array_uget_borrowed(v_as_720_, v_i_721_);
switch(lean_obj_tag(v___x_734_))
{
case 0:
{
lean_object* v_key_735_; lean_object* v_val_736_; lean_object* v___x_737_; 
v_key_735_ = lean_ctor_get(v___x_734_, 0);
v_val_736_ = lean_ctor_get(v___x_734_, 1);
lean_inc_ref(v_f_719_);
lean_inc(v_val_736_);
lean_inc(v_key_735_);
v___x_737_ = lean_apply_3(v_f_719_, v_b_723_, v_key_735_, v_val_736_);
v___y_731_ = v___x_737_;
goto v___jp_730_;
}
case 1:
{
lean_object* v_node_738_; lean_object* v___x_739_; 
v_node_738_ = lean_ctor_get(v___x_734_, 0);
lean_inc_ref(v_f_719_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23___redArg(v_f_719_, v_node_738_, v_b_723_);
v___x_739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_739_, 0, _res.v0);
}
v___y_731_ = v___x_739_;
goto v___jp_730_;
}
case 2:
{
v_a_725_ = v_b_723_;
goto v___jp_724_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_740_; 
lean_dec_ref(v_f_719_);
v_tag_740_ = 1;
struct lean_results_1 _res = {v_b_723_, v_tag_740_};
return _res;
}
v___jp_724_:
{
size_t v___x_726_; size_t v___x_727_; 
v___x_726_ = ((size_t)1ULL);
v___x_727_ = lean_usize_add(v_i_721_, v___x_726_);
v_i_721_ = v___x_727_;
v_b_723_ = v_a_725_;
goto _start;
}
v___jp_730_:
{
if (lean_ptr_tag(v___y_731_) == 0)
{
lean_dec_ref(v_f_719_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_731_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_731_);
lean_dec_ref(v___y_731_);
return _res;
}
else
{
lean_object* v_a_732_; 
v_a_732_ = lean_ctor_get(v___y_731_, 0);
lean_inc(v_a_732_);
lean_dec_ref_known(v___y_731_, 1);
v_a_725_ = v_a_732_;
goto v___jp_724_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23___redArg(lean_object* v_f_741_, lean_object* v_x_742_, lean_object* v_x_743_){
_start:
{
if (lean_ptr_tag(v_x_742_) == 0)
{
lean_object* v_es_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
v_es_744_ = lean_ctor_get(v_x_742_, 0);
v___x_745_ = lean_unsigned_to_nat(0u);
v___x_746_ = lean_array_get_size(v_es_744_);
v___x_747_ = lean_nat_dec_lt(v___x_745_, v___x_746_);
if (v___x_747_ == 0)
{
uint8_t v_tag_748_; 
lean_dec_ref(v_f_741_);
v_tag_748_ = 1;
struct lean_results_1 _res = {v_x_743_, v_tag_748_};
return _res;
}
else
{
size_t v___x_749_; size_t v___x_750_; 
v___x_749_ = ((size_t)0ULL);
v___x_750_ = lean_usize_of_nat(v___x_746_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__28___redArg(v_f_741_, v_es_744_, v___x_749_, v___x_750_, v_x_743_);
}
}
else
{
lean_object* v_ks_753_; lean_object* v_vs_754_; lean_object* v___x_755_; 
v_ks_753_ = lean_ctor_get(v_x_742_, 0);
v_vs_754_ = lean_ctor_get(v_x_742_, 1);
v___x_755_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__29___redArg(v_f_741_, v_ks_753_, v_vs_754_, v___x_755_, v_x_743_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23___redArg___boxed(lean_object* v_f_758_, lean_object* v_x_759_, lean_object* v_x_760_){
_start:
{
lean_object* v_res_761_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23___redArg(v_f_758_, v_x_759_, v_x_760_);
v_res_761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_761_, 0, _res.v0);
}
lean_dec_ref(v_x_759_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__28___redArg___boxed(lean_object* v_f_762_, lean_object* v_as_763_, lean_object* v_i_764_, lean_object* v_stop_765_, lean_object* v_b_766_){
_start:
{
size_t v_i_boxed_767_; size_t v_stop_boxed_768_; lean_object* v_res_769_; 
v_i_boxed_767_ = lean_unbox_usize(v_i_764_);
lean_dec(v_i_764_);
v_stop_boxed_768_ = lean_unbox_usize(v_stop_765_);
lean_dec(v_stop_765_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__28___redArg(v_f_762_, v_as_763_, v_i_boxed_767_, v_stop_boxed_768_, v_b_766_);
v_res_769_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_769_, 0, _res.v0);
}
lean_dec_ref(v_as_763_);
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg(lean_object* v_map_770_, lean_object* v_init_771_, lean_object* v_f_772_){
_start:
{
lean_object* v___f_773_; lean_object* v___y_774_; uint8_t v___y_775_; 
v___f_773_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_773_, 0, v_f_772_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23___redArg(v___f_773_, v_map_770_, v_init_771_);
v___y_774_ = _res.v0;
v___y_775_ = _res.v1;
}
return v___y_774_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg___boxed(lean_object* v_map_776_, lean_object* v_init_777_, lean_object* v_f_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg(v_map_776_, v_init_777_, v_f_778_);
lean_dec_ref(v_map_776_);
return v_res_779_;
}
}
static lean_object* _init_l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___closed__0(void){
_start:
{
lean_object* v___x_780_; lean_object* v_result_781_; 
v___x_780_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0);
v_result_781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_result_781_, 0, v___x_780_);
return v_result_781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3(lean_object* v_newCounters_782_, lean_object* v_oldCounters_783_){
_start:
{
lean_object* v___f_784_; lean_object* v_result_785_; lean_object* v___x_786_; 
v___f_784_ = lean_alloc_closure((void*)(l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___lam__0___boxed), 3, 1);
lean_closure_set(v___f_784_, 0, v_oldCounters_783_);
v_result_785_ = lean_obj_once(&l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___closed__0, &l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___closed__0_once, _init_l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___closed__0);
v___x_786_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg(v_newCounters_782_, v_result_785_, v___f_784_);
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3___boxed(lean_object* v_newCounters_787_, lean_object* v_oldCounters_788_){
_start:
{
lean_object* v_res_789_; 
v_res_789_ = l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3(v_newCounters_787_, v_oldCounters_788_);
lean_dec_ref(v_newCounters_787_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__5(lean_object* v___x_790_, lean_object* v_a_791_, lean_object* v_a_792_){
_start:
{
if (!lean_is_scalar(v_a_791_))
{
lean_object* v_head_794_; lean_object* v_tail_795_; lean_object* v_fst_796_; lean_object* v_snd_797_; lean_object* v___x_798_; uint8_t v___x_799_; 
v_head_794_ = lean_ctor_get(v_a_791_, 0);
lean_inc(v_head_794_);
v_tail_795_ = lean_ctor_get(v_a_791_, 1);
lean_inc(v_tail_795_);
lean_dec_ref_known(v_a_791_, 2);
v_fst_796_ = lean_ctor_get(v_head_794_, 0);
lean_inc(v_fst_796_);
v_snd_797_ = lean_ctor_get(v_head_794_, 1);
lean_inc(v_snd_797_);
lean_dec(v_head_794_);
v___x_798_ = lean_unsigned_to_nat(0u);
v___x_799_ = lean_nat_dec_lt(v___x_798_, v_snd_797_);
lean_dec(v_snd_797_);
if (v___x_799_ == 0)
{
lean_dec(v_fst_796_);
v_a_791_ = v_tail_795_;
goto _start;
}
else
{
uint8_t v___x_801_; 
lean_inc(v_fst_796_);
v___x_801_ = l_Lean_getReducibilityStatusCore(v___x_790_, v_fst_796_);
if (v___x_801_ == 1)
{
uint8_t v___x_802_; 
v___x_802_ = l_Lean_Meta_isInstanceCore(v___x_790_, v_fst_796_);
if (v___x_802_ == 0)
{
lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_803_ = l_Lean_MessageData_ofConstName(v_fst_796_, v___x_802_);
v___x_804_ = lean_array_push(v_a_792_, v___x_803_);
v_a_791_ = v_tail_795_;
v_a_792_ = v___x_804_;
goto _start;
}
else
{
lean_dec(v_fst_796_);
v_a_791_ = v_tail_795_;
goto _start;
}
}
else
{
lean_dec(v_fst_796_);
v_a_791_ = v_tail_795_;
goto _start;
}
}
}
else
{
lean_object* v___x_793_; 
v___x_793_ = lean_array_to_list(v_a_792_);
return v___x_793_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__5___boxed(lean_object* v___x_808_, lean_object* v_a_809_, lean_object* v_a_810_){
_start:
{
lean_object* v_res_811_; 
v_res_811_ = l_List_filterMapTR_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__5(v___x_808_, v_a_809_, v_a_810_);
lean_dec_ref(v___x_808_);
return v_res_811_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8___redArg___lam__0(lean_object* v_f_812_, lean_object* v_x1_813_, lean_object* v_x2_814_, lean_object* v_x3_815_){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = lean_apply_3(v_f_812_, v_x1_813_, v_x2_814_, v_x3_815_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__33___redArg(lean_object* v_f_817_, lean_object* v_keys_818_, lean_object* v_vals_819_, lean_object* v_i_820_, lean_object* v_acc_821_){
_start:
{
lean_object* v___x_822_; uint8_t v___x_823_; 
v___x_822_ = lean_array_get_size(v_keys_818_);
v___x_823_ = lean_nat_dec_lt(v_i_820_, v___x_822_);
if (v___x_823_ == 0)
{
lean_dec(v_i_820_);
lean_dec(v_f_817_);
return v_acc_821_;
}
else
{
lean_object* v_k_824_; lean_object* v_v_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; 
v_k_824_ = lean_array_fget_borrowed(v_keys_818_, v_i_820_);
v_v_825_ = lean_array_fget_borrowed(v_vals_819_, v_i_820_);
lean_inc(v_f_817_);
lean_inc(v_v_825_);
lean_inc(v_k_824_);
v___x_826_ = lean_apply_3(v_f_817_, v_acc_821_, v_k_824_, v_v_825_);
v___x_827_ = lean_unsigned_to_nat(1u);
v___x_828_ = lean_nat_add(v_i_820_, v___x_827_);
lean_dec(v_i_820_);
v_i_820_ = v___x_828_;
v_acc_821_ = v___x_826_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__33___redArg___boxed(lean_object* v_f_830_, lean_object* v_keys_831_, lean_object* v_vals_832_, lean_object* v_i_833_, lean_object* v_acc_834_){
_start:
{
lean_object* v_res_835_; 
v_res_835_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__33___redArg(v_f_830_, v_keys_831_, v_vals_832_, v_i_833_, v_acc_834_);
lean_dec_ref(v_vals_832_);
lean_dec_ref(v_keys_831_);
return v_res_835_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__32___redArg(lean_object* v_f_836_, lean_object* v_as_837_, size_t v_i_838_, size_t v_stop_839_, lean_object* v_b_840_){
_start:
{
lean_object* v___y_842_; uint8_t v___x_846_; 
v___x_846_ = lean_usize_dec_eq(v_i_838_, v_stop_839_);
if (v___x_846_ == 0)
{
lean_object* v___x_847_; 
v___x_847_ = lean_array_uget_borrowed(v_as_837_, v_i_838_);
switch(lean_obj_tag(v___x_847_))
{
case 0:
{
lean_object* v_key_848_; lean_object* v_val_849_; lean_object* v___x_850_; 
v_key_848_ = lean_ctor_get(v___x_847_, 0);
v_val_849_ = lean_ctor_get(v___x_847_, 1);
lean_inc(v_f_836_);
lean_inc(v_val_849_);
lean_inc(v_key_848_);
v___x_850_ = lean_apply_3(v_f_836_, v_b_840_, v_key_848_, v_val_849_);
v___y_842_ = v___x_850_;
goto v___jp_841_;
}
case 1:
{
lean_object* v_node_851_; lean_object* v___x_852_; 
v_node_851_ = lean_ctor_get(v___x_847_, 0);
lean_inc(v_f_836_);
v___x_852_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26___redArg(v_f_836_, v_node_851_, v_b_840_);
v___y_842_ = v___x_852_;
goto v___jp_841_;
}
case 2:
{
v___y_842_ = v_b_840_;
goto v___jp_841_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_f_836_);
return v_b_840_;
}
v___jp_841_:
{
size_t v___x_843_; size_t v___x_844_; 
v___x_843_ = ((size_t)1ULL);
v___x_844_ = lean_usize_add(v_i_838_, v___x_843_);
v_i_838_ = v___x_844_;
v_b_840_ = v___y_842_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26___redArg(lean_object* v_f_853_, lean_object* v_x_854_, lean_object* v_x_855_){
_start:
{
if (lean_ptr_tag(v_x_854_) == 0)
{
lean_object* v_es_856_; lean_object* v___x_857_; lean_object* v___x_858_; uint8_t v___x_859_; 
v_es_856_ = lean_ctor_get(v_x_854_, 0);
v___x_857_ = lean_unsigned_to_nat(0u);
v___x_858_ = lean_array_get_size(v_es_856_);
v___x_859_ = lean_nat_dec_lt(v___x_857_, v___x_858_);
if (v___x_859_ == 0)
{
lean_dec(v_f_853_);
return v_x_855_;
}
else
{
size_t v___x_860_; size_t v___x_861_; lean_object* v___x_862_; 
v___x_860_ = ((size_t)0ULL);
v___x_861_ = lean_usize_of_nat(v___x_858_);
v___x_862_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__32___redArg(v_f_853_, v_es_856_, v___x_860_, v___x_861_, v_x_855_);
return v___x_862_;
}
}
else
{
lean_object* v_ks_863_; lean_object* v_vs_864_; lean_object* v___x_865_; lean_object* v___x_866_; 
v_ks_863_ = lean_ctor_get(v_x_854_, 0);
v_vs_864_ = lean_ctor_get(v_x_854_, 1);
v___x_865_ = lean_unsigned_to_nat(0u);
v___x_866_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__33___redArg(v_f_853_, v_ks_863_, v_vs_864_, v___x_865_, v_x_855_);
return v___x_866_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26___redArg___boxed(lean_object* v_f_867_, lean_object* v_x_868_, lean_object* v_x_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26___redArg(v_f_867_, v_x_868_, v_x_869_);
lean_dec_ref(v_x_868_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__32___redArg___boxed(lean_object* v_f_871_, lean_object* v_as_872_, lean_object* v_i_873_, lean_object* v_stop_874_, lean_object* v_b_875_){
_start:
{
size_t v_i_boxed_876_; size_t v_stop_boxed_877_; lean_object* v_res_878_; 
v_i_boxed_876_ = lean_unbox_usize(v_i_873_);
lean_dec(v_i_873_);
v_stop_boxed_877_ = lean_unbox_usize(v_stop_874_);
lean_dec(v_stop_874_);
v_res_878_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__32___redArg(v_f_871_, v_as_872_, v_i_boxed_876_, v_stop_boxed_877_, v_b_875_);
lean_dec_ref(v_as_872_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8___redArg(lean_object* v_map_879_, lean_object* v_f_880_, lean_object* v_init_881_){
_start:
{
lean_object* v___f_882_; lean_object* v___x_883_; 
v___f_882_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8___redArg___lam__0), 4, 1);
lean_closure_set(v___f_882_, 0, v_f_880_);
v___x_883_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26___redArg(v___f_882_, v_map_879_, v_init_881_);
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8___redArg___boxed(lean_object* v_map_884_, lean_object* v_f_885_, lean_object* v_init_886_){
_start:
{
lean_object* v_res_887_; 
v_res_887_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8___redArg(v_map_884_, v_f_885_, v_init_886_);
lean_dec_ref(v_map_884_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg___lam__0(lean_object* v_ps_888_, lean_object* v_k_889_, lean_object* v_v_890_){
_start:
{
lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_891_, 0, v_k_889_);
lean_ctor_set(v___x_891_, 1, v_v_890_);
v___x_892_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_892_, 0, v___x_891_);
lean_ctor_set(v___x_892_, 1, v_ps_888_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg(lean_object* v_m_894_){
_start:
{
lean_object* v___f_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v___f_895_ = ((lean_object*)(l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg___closed__0));
v___x_896_ = lean_box(0);
v___x_897_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8___redArg(v_m_894_, v___f_895_, v___x_896_);
return v___x_897_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg___boxed(lean_object* v_m_898_){
_start:
{
lean_object* v_res_899_; 
v_res_899_ = l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg(v_m_898_);
lean_dec_ref(v_m_898_);
return v_res_899_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_901_; lean_object* v___x_902_; 
v___x_901_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__0));
v___x_902_ = l_Lean_stringToMessageData(v___x_901_);
return v___x_902_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_904_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__2));
v___x_905_ = l_Lean_stringToMessageData(v___x_904_);
return v___x_905_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__6(void){
_start:
{
lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_909_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__5));
v___x_910_ = l_Lean_stringToMessageData(v___x_909_);
return v___x_910_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__14(void){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; 
v___x_922_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0);
v___x_923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_923_, 0, v___x_922_);
return v___x_923_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__15(void){
_start:
{
lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_924_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__14, &l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__14_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__14);
v___x_925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_925_, 0, v___x_924_);
lean_ctor_set(v___x_925_, 1, v___x_924_);
return v___x_925_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0(lean_object* v_kind_926_, lean_object* v_a_927_, uint8_t v___x_928_, lean_object* v_diag_929_, lean_object* v___x_930_, uint8_t v_a_931_, uint8_t v_val_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___y_960_; uint16_t v___y_961_; lean_object* v_fileName_962_; lean_object* v_fileMap_963_; lean_object* v_currNamespace_964_; lean_object* v_openDecls_965_; lean_object* v_initHeartbeats_966_; lean_object* v_maxHeartbeats_967_; lean_object* v_quotContext_968_; lean_object* v_currMacroScope_969_; lean_object* v_cancelTk_x3f_970_; lean_object* v_inheritedTraceOptions_971_; lean_object* v_currRecDepth_972_; lean_object* v_ref_973_; uint8_t v_suppressElabErrors_974_; uint8_t v_checkDeprecated_975_; uint8_t v_isRecordingDeps_976_; lean_object* v___y_977_; lean_object* v_toCold_1032_; lean_object* v_currRecDepth_1033_; lean_object* v_ref_1034_; uint8_t v_suppressElabErrors_1035_; uint8_t v_checkDeprecated_1036_; uint8_t v_isRecordingDeps_1037_; lean_object* v_fileName_1038_; lean_object* v_fileMap_1039_; lean_object* v_options_1040_; lean_object* v_currNamespace_1041_; lean_object* v_openDecls_1042_; lean_object* v_initHeartbeats_1043_; lean_object* v_maxHeartbeats_1044_; lean_object* v_quotContext_1045_; lean_object* v_currMacroScope_1046_; lean_object* v_cancelTk_x3f_1047_; lean_object* v_inheritedTraceOptions_1048_; lean_object* v___y_1050_; uint16_t v___y_1051_; uint8_t v___y_1052_; lean_object* v___y_1075_; uint16_t v___y_1076_; uint8_t v___y_1077_; uint8_t v___y_1078_; lean_object* v___y_1080_; uint8_t v___y_1081_; uint16_t v___y_1082_; uint8_t v___y_1083_; lean_object* v___y_1085_; 
v_toCold_1032_ = lean_ctor_get(v___y_935_, 0);
v_currRecDepth_1033_ = lean_ctor_get(v___y_935_, 1);
v_ref_1034_ = lean_ctor_get(v___y_935_, 2);
v_suppressElabErrors_1035_ = lean_ctor_get_uint8(v___y_935_, sizeof(void*)*3 + 2);
v_checkDeprecated_1036_ = lean_ctor_get_uint8(v___y_935_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1037_ = lean_ctor_get_uint8(v___y_935_, sizeof(void*)*3 + 4);
v_fileName_1038_ = lean_ctor_get(v_toCold_1032_, 0);
v_fileMap_1039_ = lean_ctor_get(v_toCold_1032_, 1);
v_options_1040_ = lean_ctor_get(v_toCold_1032_, 2);
v_currNamespace_1041_ = lean_ctor_get(v_toCold_1032_, 4);
v_openDecls_1042_ = lean_ctor_get(v_toCold_1032_, 5);
v_initHeartbeats_1043_ = lean_ctor_get(v_toCold_1032_, 6);
v_maxHeartbeats_1044_ = lean_ctor_get(v_toCold_1032_, 7);
v_quotContext_1045_ = lean_ctor_get(v_toCold_1032_, 8);
v_currMacroScope_1046_ = lean_ctor_get(v_toCold_1032_, 9);
v_cancelTk_x3f_1047_ = lean_ctor_get(v_toCold_1032_, 10);
v_inheritedTraceOptions_1048_ = lean_ctor_get(v_toCold_1032_, 11);
if (v_isRecordingDeps_1037_ == 0)
{
lean_object* v___x_1094_; lean_object* v___x_1095_; 
v___x_1094_ = l_Lean_diagnostics;
lean_inc_ref(v_options_1040_);
v___x_1095_ = l_Lean_Option_set___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__6(v_options_1040_, v___x_1094_, v_a_931_);
v___y_1085_ = v___x_1095_;
goto v___jp_1084_;
}
else
{
lean_object* v___x_1096_; 
lean_inc_ref(v_options_1040_);
v___x_1096_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_1040_);
v___y_1085_ = v___x_1096_;
goto v___jp_1084_;
}
v___jp_938_:
{
lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; uint8_t v_tag_958_; 
v___x_942_ = l_Lean_stringToMessageData(v_kind_926_);
v___x_943_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__1, &l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__1_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__1);
v___x_944_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_944_, 0, v___x_942_);
lean_ctor_set(v___x_944_, 1, v___x_943_);
lean_inc_ref(v___y_941_);
v___x_945_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_945_, 0, v___x_944_);
lean_ctor_set(v___x_945_, 1, v___y_941_);
v___x_946_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__3, &l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__3_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__3);
v___x_947_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_947_, 0, v___x_945_);
lean_ctor_set(v___x_947_, 1, v___x_946_);
v___x_948_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__4));
v___x_949_ = l_Lean_MessageData_joinSep(v___y_939_, v___x_948_);
v___x_950_ = l_Lean_indentD(v___x_949_);
v___x_951_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_951_, 0, v___x_947_);
lean_ctor_set(v___x_951_, 1, v___x_950_);
v___x_952_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__6);
v___x_953_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_953_, 0, v___x_951_);
lean_ctor_set(v___x_953_, 1, v___x_952_);
v___x_954_ = l_Lean_Exception_toMessageData(v___y_940_);
lean_dec_ref(v___y_940_);
v___x_955_ = l_Lean_indentD(v___x_954_);
v___x_956_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_956_, 0, v___x_953_);
lean_ctor_set(v___x_956_, 1, v___x_955_);
v___x_957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_957_, 0, v___x_956_);
v_tag_958_ = 0;
struct lean_results_1 _res = {v___x_957_, v_tag_958_};
return _res;
}
v___jp_959_:
{
lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___y_982_; uint8_t v___y_983_; 
v___x_978_ = l_Lean_maxRecDepth;
v___x_979_ = l_Lean_Option_get___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__2(v___y_960_, v___x_978_);
v___x_980_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_980_, 0, v_fileName_962_);
lean_ctor_set(v___x_980_, 1, v_fileMap_963_);
lean_ctor_set(v___x_980_, 2, v___y_960_);
lean_ctor_set(v___x_980_, 3, v___x_979_);
lean_ctor_set(v___x_980_, 4, v_currNamespace_964_);
lean_ctor_set(v___x_980_, 5, v_openDecls_965_);
lean_ctor_set(v___x_980_, 6, v_initHeartbeats_966_);
lean_ctor_set(v___x_980_, 7, v_maxHeartbeats_967_);
lean_ctor_set(v___x_980_, 8, v_quotContext_968_);
lean_ctor_set(v___x_980_, 9, v_currMacroScope_969_);
lean_ctor_set(v___x_980_, 10, v_cancelTk_x3f_970_);
lean_ctor_set(v___x_980_, 11, v_inheritedTraceOptions_971_);
lean_inc(v_ref_973_);
lean_inc(v_currRecDepth_972_);
v___x_981_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_981_, 0, v___x_980_);
lean_ctor_set(v___x_981_, 1, v_currRecDepth_972_);
lean_ctor_set(v___x_981_, 2, v_ref_973_);
lean_ctor_set_uint16(v___x_981_, sizeof(void*)*3, v___y_961_);
lean_ctor_set_uint8(v___x_981_, sizeof(void*)*3 + 2, v_suppressElabErrors_974_);
lean_ctor_set_uint8(v___x_981_, sizeof(void*)*3 + 3, v_checkDeprecated_975_);
lean_ctor_set_uint8(v___x_981_, sizeof(void*)*3 + 4, v_isRecordingDeps_976_);
lean_inc_ref(v_a_927_);
{
struct lean_results_1 _res = l_Lean_Meta_check(v_a_927_, v___x_928_, v___y_933_, v___y_934_, v___x_981_, v___y_977_);
v___y_982_ = _res.v0;
v___y_983_ = _res.v1;
}
if (v___y_983_ == 0)
{
lean_object* v___x_984_; lean_object* v_diag_985_; lean_object* v_unfoldCounter_986_; lean_object* v___x_987_; lean_object* v_mctx_988_; lean_object* v_cache_989_; lean_object* v_zetaDeltaFVarIds_990_; lean_object* v_postponed_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_1024_; 
lean_dec(v___y_982_);
v___x_984_ = lean_st_ref_get(v___y_934_);
v_diag_985_ = lean_ctor_get(v___x_984_, 4);
lean_inc_ref(v_diag_985_);
lean_dec(v___x_984_);
v_unfoldCounter_986_ = lean_ctor_get(v_diag_985_, 0);
lean_inc_ref(v_unfoldCounter_986_);
lean_dec_ref(v_diag_985_);
v___x_987_ = lean_st_ref_take(v___y_934_);
v_mctx_988_ = lean_ctor_get(v___x_987_, 0);
v_cache_989_ = lean_ctor_get(v___x_987_, 1);
v_zetaDeltaFVarIds_990_ = lean_ctor_get(v___x_987_, 2);
v_postponed_991_ = lean_ctor_get(v___x_987_, 3);
v_isSharedCheck_1024_ = !lean_is_exclusive(v___x_987_);
if (v_isSharedCheck_1024_ == 0)
{
lean_object* v_unused_1025_; 
v_unused_1025_ = lean_ctor_get(v___x_987_, 4);
lean_dec(v_unused_1025_);
v___x_993_ = v___x_987_;
v_isShared_994_ = v_isSharedCheck_1024_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_postponed_991_);
lean_inc(v_zetaDeltaFVarIds_990_);
lean_inc(v_cache_989_);
lean_inc(v_mctx_988_);
lean_dec(v___x_987_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_1024_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___x_996_; 
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 4, v_diag_929_);
v___x_996_ = v___x_993_;
goto v_reusejp_995_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v_mctx_988_);
lean_ctor_set(v_reuseFailAlloc_1023_, 1, v_cache_989_);
lean_ctor_set(v_reuseFailAlloc_1023_, 2, v_zetaDeltaFVarIds_990_);
lean_ctor_set(v_reuseFailAlloc_1023_, 3, v_postponed_991_);
lean_ctor_set(v_reuseFailAlloc_1023_, 4, v_diag_929_);
v___x_996_ = v_reuseFailAlloc_1023_;
goto v_reusejp_995_;
}
v_reusejp_995_:
{
lean_object* v___x_997_; uint8_t v___x_998_; lean_object* v___y_999_; uint8_t v___y_1000_; 
v___x_997_ = lean_st_ref_put(v___y_934_, v___x_996_);
v___x_998_ = 5;
{
struct lean_results_1 _res = l_Lean_Meta_check(v_a_927_, v___x_998_, v___y_933_, v___y_934_, v___x_981_, v___y_977_);
v___y_999_ = _res.v0;
v___y_1000_ = _res.v1;
}
lean_dec_ref_known(v___x_981_, 3);
if (v___y_1000_ == 0)
{
lean_object* v___x_1001_; uint8_t v_tag_1002_; 
lean_dec(v___y_999_);
lean_dec_ref(v_unfoldCounter_986_);
lean_dec_ref(v_kind_926_);
v___x_1001_ = lean_box(0);
v_tag_1002_ = 0;
struct lean_results_1 _res = {v___x_1001_, v_tag_1002_};
return _res;
}
else
{
uint8_t v___x_1003_; 
v___x_1003_ = l_Lean_Exception_isInterrupt(v___y_999_);
if (v___x_1003_ == 0)
{
uint8_t v___x_1004_; 
lean_inc(v___y_999_);
v___x_1004_ = l_Lean_Exception_isRuntime(v___y_999_);
if (v___x_1004_ == 0)
{
lean_object* v___x_1005_; lean_object* v_diag_1006_; lean_object* v_unfoldCounter_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v_env_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; uint8_t v___x_1014_; 
v___x_1005_ = lean_st_ref_get(v___y_934_);
v_diag_1006_ = lean_ctor_get(v___x_1005_, 4);
lean_inc_ref(v_diag_1006_);
lean_dec(v___x_1005_);
v_unfoldCounter_1007_ = lean_ctor_get(v_diag_1006_, 0);
lean_inc_ref(v_unfoldCounter_1007_);
lean_dec_ref(v_diag_1006_);
v___x_1008_ = l_Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3(v_unfoldCounter_986_, v_unfoldCounter_1007_);
lean_dec_ref(v_unfoldCounter_986_);
v___x_1009_ = lean_st_ref_get(v___y_977_);
v_env_1010_ = lean_ctor_get(v___x_1009_, 0);
lean_inc_ref(v_env_1010_);
lean_dec(v___x_1009_);
v___x_1011_ = l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg(v___x_1008_);
lean_dec_ref(v___x_1008_);
v___x_1012_ = lean_mk_empty_array_with_capacity(v___x_930_);
v___x_1013_ = l_List_filterMapTR_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__5(v_env_1010_, v___x_1011_, v___x_1012_);
lean_dec_ref(v_env_1010_);
v___x_1014_ = l_List_isEmpty___redArg(v___x_1013_);
if (v___x_1014_ == 0)
{
lean_object* v___x_1015_; uint8_t v___x_1016_; 
v___x_1015_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__7));
v___x_1016_ = lean_string_dec_eq(v_kind_926_, v___x_1015_);
if (v___x_1016_ == 0)
{
lean_object* v___x_1017_; 
v___x_1017_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__10));
v___y_939_ = v___x_1013_;
v___y_940_ = v___y_999_;
v___y_941_ = v___x_1017_;
goto v___jp_938_;
}
else
{
lean_object* v___x_1018_; 
v___x_1018_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__13));
v___y_939_ = v___x_1013_;
v___y_940_ = v___y_999_;
v___y_941_ = v___x_1018_;
goto v___jp_938_;
}
}
else
{
lean_object* v___x_1019_; uint8_t v_tag_1020_; 
lean_dec(v___x_1013_);
lean_dec(v___y_999_);
lean_dec_ref(v_kind_926_);
v___x_1019_ = lean_box(0);
v_tag_1020_ = 0;
struct lean_results_1 _res = {v___x_1019_, v_tag_1020_};
return _res;
}
}
else
{
uint8_t v_tag_1021_; 
lean_dec_ref(v_unfoldCounter_986_);
lean_dec_ref(v_kind_926_);
v_tag_1021_ = 1;
struct lean_results_1 _res = {v___y_999_, v_tag_1021_};
return _res;
}
}
else
{
uint8_t v_tag_1022_; 
lean_dec_ref(v_unfoldCounter_986_);
lean_dec_ref(v_kind_926_);
v_tag_1022_ = 1;
struct lean_results_1 _res = {v___y_999_, v_tag_1022_};
return _res;
}
}
}
}
}
else
{
uint8_t v___x_1026_; 
lean_dec_ref_known(v___x_981_, 3);
lean_dec_ref(v_diag_929_);
lean_dec_ref(v_a_927_);
lean_dec_ref(v_kind_926_);
v___x_1026_ = l_Lean_Exception_isInterrupt(v___y_982_);
if (v___x_1026_ == 0)
{
uint8_t v___x_1027_; 
lean_inc(v___y_982_);
v___x_1027_ = l_Lean_Exception_isRuntime(v___y_982_);
if (v___x_1027_ == 0)
{
lean_object* v___x_1028_; uint8_t v_tag_1029_; 
lean_dec(v___y_982_);
v___x_1028_ = lean_box(0);
v_tag_1029_ = 0;
struct lean_results_1 _res = {v___x_1028_, v_tag_1029_};
return _res;
}
else
{
uint8_t v_tag_1030_; 
v_tag_1030_ = 1;
struct lean_results_1 _res = {v___y_982_, v_tag_1030_};
return _res;
}
}
else
{
uint8_t v_tag_1031_; 
v_tag_1031_ = 1;
struct lean_results_1 _res = {v___y_982_, v_tag_1031_};
return _res;
}
}
}
v___jp_1049_:
{
lean_object* v___x_1053_; lean_object* v_env_1054_; lean_object* v_nextMacroScope_1055_; lean_object* v_ngen_1056_; lean_object* v_auxDeclNGen_1057_; lean_object* v_traceState_1058_; lean_object* v_recordedDeps_1059_; lean_object* v_messages_1060_; lean_object* v_infoState_1061_; lean_object* v_snapshotTasks_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1072_; 
v___x_1053_ = lean_st_ref_take(v___y_936_);
v_env_1054_ = lean_ctor_get(v___x_1053_, 0);
v_nextMacroScope_1055_ = lean_ctor_get(v___x_1053_, 1);
v_ngen_1056_ = lean_ctor_get(v___x_1053_, 2);
v_auxDeclNGen_1057_ = lean_ctor_get(v___x_1053_, 3);
v_traceState_1058_ = lean_ctor_get(v___x_1053_, 4);
v_recordedDeps_1059_ = lean_ctor_get(v___x_1053_, 6);
v_messages_1060_ = lean_ctor_get(v___x_1053_, 7);
v_infoState_1061_ = lean_ctor_get(v___x_1053_, 8);
v_snapshotTasks_1062_ = lean_ctor_get(v___x_1053_, 9);
v_isSharedCheck_1072_ = !lean_is_exclusive(v___x_1053_);
if (v_isSharedCheck_1072_ == 0)
{
lean_object* v_unused_1073_; 
v_unused_1073_ = lean_ctor_get(v___x_1053_, 5);
lean_dec(v_unused_1073_);
v___x_1064_ = v___x_1053_;
v_isShared_1065_ = v_isSharedCheck_1072_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_snapshotTasks_1062_);
lean_inc(v_infoState_1061_);
lean_inc(v_messages_1060_);
lean_inc(v_recordedDeps_1059_);
lean_inc(v_traceState_1058_);
lean_inc(v_auxDeclNGen_1057_);
lean_inc(v_ngen_1056_);
lean_inc(v_nextMacroScope_1055_);
lean_inc(v_env_1054_);
lean_dec(v___x_1053_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1072_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1069_; 
v___x_1066_ = l_Lean_Kernel_enableDiag(v_env_1054_, v___y_1052_);
v___x_1067_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__15, &l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__15_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__15);
if (v_isShared_1065_ == 0)
{
lean_ctor_set(v___x_1064_, 5, v___x_1067_);
lean_ctor_set(v___x_1064_, 0, v___x_1066_);
v___x_1069_ = v___x_1064_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v___x_1066_);
lean_ctor_set(v_reuseFailAlloc_1071_, 1, v_nextMacroScope_1055_);
lean_ctor_set(v_reuseFailAlloc_1071_, 2, v_ngen_1056_);
lean_ctor_set(v_reuseFailAlloc_1071_, 3, v_auxDeclNGen_1057_);
lean_ctor_set(v_reuseFailAlloc_1071_, 4, v_traceState_1058_);
lean_ctor_set(v_reuseFailAlloc_1071_, 5, v___x_1067_);
lean_ctor_set(v_reuseFailAlloc_1071_, 6, v_recordedDeps_1059_);
lean_ctor_set(v_reuseFailAlloc_1071_, 7, v_messages_1060_);
lean_ctor_set(v_reuseFailAlloc_1071_, 8, v_infoState_1061_);
lean_ctor_set(v_reuseFailAlloc_1071_, 9, v_snapshotTasks_1062_);
v___x_1069_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1068_;
}
v_reusejp_1068_:
{
lean_object* v___x_1070_; 
v___x_1070_ = lean_st_ref_put(v___y_936_, v___x_1069_);
lean_inc_ref(v_inheritedTraceOptions_1048_);
lean_inc(v_cancelTk_x3f_1047_);
lean_inc(v_currMacroScope_1046_);
lean_inc(v_quotContext_1045_);
lean_inc(v_maxHeartbeats_1044_);
lean_inc(v_initHeartbeats_1043_);
lean_inc(v_openDecls_1042_);
lean_inc(v_currNamespace_1041_);
lean_inc_ref(v_fileMap_1039_);
lean_inc_ref(v_fileName_1038_);
v___y_960_ = v___y_1050_;
v___y_961_ = v___y_1051_;
v_fileName_962_ = v_fileName_1038_;
v_fileMap_963_ = v_fileMap_1039_;
v_currNamespace_964_ = v_currNamespace_1041_;
v_openDecls_965_ = v_openDecls_1042_;
v_initHeartbeats_966_ = v_initHeartbeats_1043_;
v_maxHeartbeats_967_ = v_maxHeartbeats_1044_;
v_quotContext_968_ = v_quotContext_1045_;
v_currMacroScope_969_ = v_currMacroScope_1046_;
v_cancelTk_x3f_970_ = v_cancelTk_x3f_1047_;
v_inheritedTraceOptions_971_ = v_inheritedTraceOptions_1048_;
v_currRecDepth_972_ = v_currRecDepth_1033_;
v_ref_973_ = v_ref_1034_;
v_suppressElabErrors_974_ = v_suppressElabErrors_1035_;
v_checkDeprecated_975_ = v_checkDeprecated_1036_;
v_isRecordingDeps_976_ = v_isRecordingDeps_1037_;
v___y_977_ = v___y_936_;
goto v___jp_959_;
}
}
}
v___jp_1074_:
{
if (v___y_1078_ == 0)
{
v___y_1050_ = v___y_1075_;
v___y_1051_ = v___y_1076_;
v___y_1052_ = v___y_1077_;
goto v___jp_1049_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_1048_);
lean_inc(v_cancelTk_x3f_1047_);
lean_inc(v_currMacroScope_1046_);
lean_inc(v_quotContext_1045_);
lean_inc(v_maxHeartbeats_1044_);
lean_inc(v_initHeartbeats_1043_);
lean_inc(v_openDecls_1042_);
lean_inc(v_currNamespace_1041_);
lean_inc_ref(v_fileMap_1039_);
lean_inc_ref(v_fileName_1038_);
v___y_960_ = v___y_1075_;
v___y_961_ = v___y_1076_;
v_fileName_962_ = v_fileName_1038_;
v_fileMap_963_ = v_fileMap_1039_;
v_currNamespace_964_ = v_currNamespace_1041_;
v_openDecls_965_ = v_openDecls_1042_;
v_initHeartbeats_966_ = v_initHeartbeats_1043_;
v_maxHeartbeats_967_ = v_maxHeartbeats_1044_;
v_quotContext_968_ = v_quotContext_1045_;
v_currMacroScope_969_ = v_currMacroScope_1046_;
v_cancelTk_x3f_970_ = v_cancelTk_x3f_1047_;
v_inheritedTraceOptions_971_ = v_inheritedTraceOptions_1048_;
v_currRecDepth_972_ = v_currRecDepth_1033_;
v_ref_973_ = v_ref_1034_;
v_suppressElabErrors_974_ = v_suppressElabErrors_1035_;
v_checkDeprecated_975_ = v_checkDeprecated_1036_;
v_isRecordingDeps_976_ = v_isRecordingDeps_1037_;
v___y_977_ = v___y_936_;
goto v___jp_959_;
}
}
v___jp_1079_:
{
if (v___y_1083_ == 0)
{
if (v___y_1081_ == 0)
{
v___y_1075_ = v___y_1080_;
v___y_1076_ = v___y_1082_;
v___y_1077_ = v___y_1083_;
v___y_1078_ = v_a_931_;
goto v___jp_1074_;
}
else
{
v___y_1050_ = v___y_1080_;
v___y_1051_ = v___y_1082_;
v___y_1052_ = v___y_1083_;
goto v___jp_1049_;
}
}
else
{
v___y_1075_ = v___y_1080_;
v___y_1076_ = v___y_1082_;
v___y_1077_ = v___y_1083_;
v___y_1078_ = v___y_1081_;
goto v___jp_1074_;
}
}
v___jp_1084_:
{
uint16_t v___x_1086_; lean_object* v___x_1087_; lean_object* v_env_1088_; uint8_t v___x_1089_; uint16_t v___x_1090_; uint16_t v___x_1091_; uint16_t v___x_1092_; uint8_t v___x_1093_; 
v___x_1086_ = l_Lean_OptionFlags_ofOptions(v___y_1085_);
v___x_1087_ = lean_st_ref_get(v___y_936_);
v_env_1088_ = lean_ctor_get(v___x_1087_, 0);
lean_inc_ref(v_env_1088_);
lean_dec(v___x_1087_);
v___x_1089_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_1088_);
lean_dec_ref(v_env_1088_);
v___x_1090_ = 512;
v___x_1091_ = lean_uint16_land(v___x_1086_, v___x_1090_);
v___x_1092_ = 0;
v___x_1093_ = lean_uint16_dec_eq(v___x_1091_, v___x_1092_);
if (v___x_1093_ == 0)
{
v___y_1080_ = v___y_1085_;
v___y_1081_ = v___x_1089_;
v___y_1082_ = v___x_1086_;
v___y_1083_ = v_a_931_;
goto v___jp_1079_;
}
else
{
v___y_1080_ = v___y_1085_;
v___y_1081_ = v___x_1089_;
v___y_1082_ = v___x_1086_;
v___y_1083_ = v_val_932_;
goto v___jp_1079_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___boxed(lean_object* v_kind_1097_, lean_object* v_a_1098_, lean_object* v___x_1099_, lean_object* v_diag_1100_, lean_object* v___x_1101_, lean_object* v_a_1102_, lean_object* v_val_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
uint8_t v___x_24181__boxed_1109_; uint8_t v_a_24183__boxed_1110_; uint8_t v_val_24184__boxed_1111_; lean_object* v_res_1112_; 
v___x_24181__boxed_1109_ = lean_unbox(v___x_1099_);
v_a_24183__boxed_1110_ = lean_unbox(v_a_1102_);
v_val_24184__boxed_1111_ = lean_unbox(v_val_1103_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0(v_kind_1097_, v_a_1098_, v___x_24181__boxed_1109_, v_diag_1100_, v___x_1101_, v_a_24183__boxed_1110_, v_val_24184__boxed_1111_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
v_res_1112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1112_, 0, _res.v0);
}
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
lean_dec(v___y_1105_);
lean_dec_ref(v___y_1104_);
lean_dec(v___x_1101_);
return v_res_1112_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg(lean_object* v_kind_1118_, uint8_t v_a_1119_, uint8_t v_val_1120_, lean_object* v_as_x27_1121_, lean_object* v_b_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
if (!lean_is_scalar(v_as_x27_1121_))
{
lean_object* v_head_1129_; lean_object* v_tail_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v_mctx_1134_; lean_object* v___x_1135_; 
lean_dec_ref(v_b_1122_);
v_head_1129_ = lean_ctor_get(v_as_x27_1121_, 0);
v_tail_1130_ = lean_ctor_get(v_as_x27_1121_, 1);
v___x_1131_ = lean_box(0);
v___x_1132_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___closed__0));
v___x_1133_ = lean_st_ref_get(v___y_1124_);
v_mctx_1134_ = lean_ctor_get(v___x_1133_, 0);
lean_inc_ref(v_mctx_1134_);
lean_dec(v___x_1133_);
v___x_1135_ = l_Lean_MetavarContext_findDecl_x3f(v_mctx_1134_, v_head_1129_);
lean_dec_ref(v_mctx_1134_);
if (lean_obj_tag(v___x_1135_) == 1)
{
lean_object* v_val_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1177_; 
v_val_1136_ = lean_ctor_get(v___x_1135_, 0);
v_isSharedCheck_1177_ = !lean_is_exclusive(v___x_1135_);
if (v_isSharedCheck_1177_ == 0)
{
v___x_1138_ = v___x_1135_;
v_isShared_1139_ = v_isSharedCheck_1177_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_val_1136_);
lean_dec(v___x_1135_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1177_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v_lctx_1140_; lean_object* v_type_1141_; lean_object* v___y_1142_; uint8_t v___y_1143_; lean_object* v___x_1144_; lean_object* v_diag_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; uint8_t v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___f_1152_; lean_object* v___y_1153_; uint8_t v___y_1154_; 
v_lctx_1140_ = lean_ctor_get(v_val_1136_, 1);
lean_inc_ref(v_lctx_1140_);
v_type_1141_ = lean_ctor_get(v_val_1136_, 2);
lean_inc_ref(v_type_1141_);
lean_dec(v_val_1136_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__1___redArg(v_type_1141_, v___y_1124_);
v___y_1142_ = _res.v0;
v___y_1143_ = _res.v1;
}
v___x_1144_ = lean_st_ref_get(v___y_1124_);
v_diag_1145_ = lean_ctor_get(v___x_1144_, 4);
lean_inc_ref_n(v_diag_1145_, 2);
lean_dec(v___x_1144_);
v___x_1146_ = lean_unsigned_to_nat(0u);
v___x_1147_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___closed__1));
v___x_1148_ = 1;
v___x_1149_ = lean_box(v___x_1148_);
v___x_1150_ = lean_box(v_a_1119_);
v___x_1151_ = lean_box(v_val_1120_);
lean_inc_ref(v_kind_1118_);
v___f_1152_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___boxed), 12, 7);
lean_closure_set(v___f_1152_, 0, v_kind_1118_);
lean_closure_set(v___f_1152_, 1, v___y_1142_);
lean_closure_set(v___f_1152_, 2, v___x_1149_);
lean_closure_set(v___f_1152_, 3, v_diag_1145_);
lean_closure_set(v___f_1152_, 4, v___x_1146_);
lean_closure_set(v___f_1152_, 5, v___x_1150_);
lean_closure_set(v___f_1152_, 6, v___x_1151_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__7___redArg(v_lctx_1140_, v___x_1147_, v___f_1152_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_);
v___y_1153_ = _res.v0;
v___y_1154_ = _res.v1;
}
if (v___y_1154_ == 0)
{
lean_object* v___x_1155_; lean_object* v_mctx_1156_; lean_object* v_cache_1157_; lean_object* v_zetaDeltaFVarIds_1158_; lean_object* v_postponed_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1174_; 
v___x_1155_ = lean_st_ref_take(v___y_1124_);
v_mctx_1156_ = lean_ctor_get(v___x_1155_, 0);
v_cache_1157_ = lean_ctor_get(v___x_1155_, 1);
v_zetaDeltaFVarIds_1158_ = lean_ctor_get(v___x_1155_, 2);
v_postponed_1159_ = lean_ctor_get(v___x_1155_, 3);
v_isSharedCheck_1174_ = !lean_is_exclusive(v___x_1155_);
if (v_isSharedCheck_1174_ == 0)
{
lean_object* v_unused_1175_; 
v_unused_1175_ = lean_ctor_get(v___x_1155_, 4);
lean_dec(v_unused_1175_);
v___x_1161_ = v___x_1155_;
v_isShared_1162_ = v_isSharedCheck_1174_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_postponed_1159_);
lean_inc(v_zetaDeltaFVarIds_1158_);
lean_inc(v_cache_1157_);
lean_inc(v_mctx_1156_);
lean_dec(v___x_1155_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1174_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v___x_1164_; 
if (v_isShared_1162_ == 0)
{
lean_ctor_set(v___x_1161_, 4, v_diag_1145_);
v___x_1164_ = v___x_1161_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1173_; 
v_reuseFailAlloc_1173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1173_, 0, v_mctx_1156_);
lean_ctor_set(v_reuseFailAlloc_1173_, 1, v_cache_1157_);
lean_ctor_set(v_reuseFailAlloc_1173_, 2, v_zetaDeltaFVarIds_1158_);
lean_ctor_set(v_reuseFailAlloc_1173_, 3, v_postponed_1159_);
lean_ctor_set(v_reuseFailAlloc_1173_, 4, v_diag_1145_);
v___x_1164_ = v_reuseFailAlloc_1173_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
lean_object* v___x_1165_; 
v___x_1165_ = lean_st_ref_put(v___y_1124_, v___x_1164_);
if (lean_obj_tag(v___y_1153_) == 1)
{
lean_object* v___x_1167_; 
lean_dec_ref(v_kind_1118_);
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 0, v___y_1153_);
v___x_1167_ = v___x_1138_;
goto v_reusejp_1166_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v___y_1153_);
v___x_1167_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1166_;
}
v_reusejp_1166_:
{
lean_object* v___x_1168_; uint8_t v_tag_1169_; 
v___x_1168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1167_);
lean_ctor_set(v___x_1168_, 1, v___x_1131_);
v_tag_1169_ = 0;
struct lean_results_1 _res = {v___x_1168_, v_tag_1169_};
return _res;
}
}
else
{
lean_dec(v___y_1153_);
lean_del_object(v___x_1138_);
v_as_x27_1121_ = v_tail_1130_;
v_b_1122_ = v___x_1132_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_1176_; 
lean_dec_ref(v_diag_1145_);
lean_del_object(v___x_1138_);
lean_dec_ref(v_kind_1118_);
v_tag_1176_ = 1;
struct lean_results_1 _res = {v___y_1153_, v_tag_1176_};
return _res;
}
}
}
else
{
lean_dec(v___x_1135_);
v_as_x27_1121_ = v_tail_1130_;
v_b_1122_ = v___x_1132_;
goto _start;
}
}
else
{
uint8_t v_tag_1128_; 
lean_dec_ref(v_kind_1118_);
v_tag_1128_ = 0;
struct lean_results_1 _res = {v_b_1122_, v_tag_1128_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___boxed(lean_object* v_kind_1180_, lean_object* v_a_1181_, lean_object* v_val_1182_, lean_object* v_as_x27_1183_, lean_object* v_b_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_){
_start:
{
uint8_t v_a_24473__boxed_1190_; uint8_t v_val_24474__boxed_1191_; lean_object* v_res_1192_; 
v_a_24473__boxed_1190_ = lean_unbox(v_a_1181_);
v_val_24474__boxed_1191_ = lean_unbox(v_val_1182_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg(v_kind_1180_, v_a_24473__boxed_1190_, v_val_24474__boxed_1191_, v_as_x27_1183_, v_b_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_);
v_res_1192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1192_, 0, _res.v0);
}
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
lean_dec(v___y_1186_);
lean_dec_ref(v___y_1185_);
lean_dec(v_as_x27_1183_);
return v_res_1192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__1(uint8_t v_a_1193_, uint8_t v_val_1194_, lean_object* v_kind_1195_, lean_object* v_goals_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_){
_start:
{
lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___y_1204_; uint8_t v___y_1205_; 
v___x_1202_ = lean_box(0);
v___x_1203_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg(v_kind_1195_, v_a_1193_, v_val_1194_, v_goals_1196_, v___x_1203_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_);
v___y_1204_ = _res.v0;
v___y_1205_ = _res.v1;
}
if (v___y_1205_ == 0)
{
lean_object* v_fst_1206_; 
v_fst_1206_ = lean_ctor_get(v___y_1204_, 0);
lean_inc(v_fst_1206_);
lean_dec(v___y_1204_);
if (!lean_is_scalar(v_fst_1206_))
{
lean_object* v_val_1208_; uint8_t v_tag_1209_; 
v_val_1208_ = lean_ctor_get(v_fst_1206_, 0);
lean_inc(v_val_1208_);
lean_dec_ref_known(v_fst_1206_, 1);
v_tag_1209_ = 0;
struct lean_results_1 _res = {v_val_1208_, v_tag_1209_};
return _res;
}
else
{
uint8_t v_tag_1207_; 
v_tag_1207_ = 0;
struct lean_results_1 _res = {v___x_1202_, v_tag_1207_};
return _res;
}
}
else
{
uint8_t v_tag_1210_; 
v_tag_1210_ = 1;
struct lean_results_1 _res = {v___y_1204_, v_tag_1210_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__1___boxed(lean_object* v_a_1211_, lean_object* v_val_1212_, lean_object* v_kind_1213_, lean_object* v_goals_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_){
_start:
{
uint8_t v_a_24596__boxed_1220_; uint8_t v_val_24597__boxed_1221_; lean_object* v_res_1222_; 
v_a_24596__boxed_1220_ = lean_unbox(v_a_1211_);
v_val_24597__boxed_1221_ = lean_unbox(v_val_1212_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__1(v_a_24596__boxed_1220_, v_val_24597__boxed_1221_, v_kind_1213_, v_goals_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_);
v_res_1222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1222_, 0, _res.v0);
}
lean_dec(v___y_1218_);
lean_dec_ref(v___y_1217_);
lean_dec(v___y_1216_);
lean_dec_ref(v___y_1215_);
lean_dec(v_goals_1214_);
return v_res_1222_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__0(void){
_start:
{
lean_object* v___x_1223_; lean_object* v___x_1224_; 
v___x_1223_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__0);
v___x_1224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1224_, 0, v___x_1223_);
return v___x_1224_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__1(void){
_start:
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; 
v___x_1225_ = lean_box(1);
v___x_1226_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg___closed__4);
v___x_1227_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__0);
v___x_1228_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1228_, 0, v___x_1227_);
lean_ctor_set(v___x_1228_, 1, v___x_1226_);
lean_ctor_set(v___x_1228_, 2, v___x_1225_);
return v___x_1228_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2(lean_object* v_val_1230_, uint8_t v_a_1231_, lean_object* v___x_1232_, lean_object* v_ci_1233_, lean_object* v_info_1234_, lean_object* v_x_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_){
_start:
{
lean_object* v_a_1240_; lean_object* v___x_1247_; uint8_t v___x_1248_; 
v___x_1247_ = lean_st_ref_get(v_val_1230_);
v___x_1248_ = lean_unbox(v___x_1247_);
if (v___x_1248_ == 0)
{
if (lean_ptr_tag(v_info_1234_) == 0)
{
lean_object* v_toCommandContextInfo_1249_; lean_object* v_i_1250_; lean_object* v_parentDecl_x3f_1251_; lean_object* v_autoImplicits_1252_; lean_object* v___x_1254_; uint8_t v_isShared_1255_; uint8_t v_isSharedCheck_1303_; 
v_toCommandContextInfo_1249_ = lean_ctor_get(v_ci_1233_, 0);
lean_inc_ref(v_toCommandContextInfo_1249_);
v_i_1250_ = lean_ctor_get(v_info_1234_, 0);
lean_inc_ref(v_i_1250_);
lean_dec_ref_known(v_info_1234_, 1);
v_parentDecl_x3f_1251_ = lean_ctor_get(v_ci_1233_, 1);
v_autoImplicits_1252_ = lean_ctor_get(v_ci_1233_, 2);
v_isSharedCheck_1303_ = !lean_is_exclusive(v_ci_1233_);
if (v_isSharedCheck_1303_ == 0)
{
lean_object* v_unused_1304_; 
v_unused_1304_ = lean_ctor_get(v_ci_1233_, 0);
lean_dec(v_unused_1304_);
v___x_1254_ = v_ci_1233_;
v_isShared_1255_ = v_isSharedCheck_1303_;
goto v_resetjp_1253_;
}
else
{
lean_inc(v_autoImplicits_1252_);
lean_inc(v_parentDecl_x3f_1251_);
lean_dec(v_ci_1233_);
v___x_1254_ = lean_box(0);
v_isShared_1255_ = v_isSharedCheck_1303_;
goto v_resetjp_1253_;
}
v_resetjp_1253_:
{
lean_object* v_env_1256_; lean_object* v_cmdEnv_x3f_1257_; lean_object* v_fileMap_1258_; lean_object* v_options_1259_; lean_object* v_currNamespace_1260_; lean_object* v_openDecls_1261_; lean_object* v_ngen_1262_; lean_object* v___x_1264_; uint8_t v_isShared_1265_; uint8_t v_isSharedCheck_1301_; 
v_env_1256_ = lean_ctor_get(v_toCommandContextInfo_1249_, 0);
v_cmdEnv_x3f_1257_ = lean_ctor_get(v_toCommandContextInfo_1249_, 1);
v_fileMap_1258_ = lean_ctor_get(v_toCommandContextInfo_1249_, 2);
v_options_1259_ = lean_ctor_get(v_toCommandContextInfo_1249_, 4);
v_currNamespace_1260_ = lean_ctor_get(v_toCommandContextInfo_1249_, 5);
v_openDecls_1261_ = lean_ctor_get(v_toCommandContextInfo_1249_, 6);
v_ngen_1262_ = lean_ctor_get(v_toCommandContextInfo_1249_, 7);
v_isSharedCheck_1301_ = !lean_is_exclusive(v_toCommandContextInfo_1249_);
if (v_isSharedCheck_1301_ == 0)
{
lean_object* v_unused_1302_; 
v_unused_1302_ = lean_ctor_get(v_toCommandContextInfo_1249_, 3);
lean_dec(v_unused_1302_);
v___x_1264_ = v_toCommandContextInfo_1249_;
v_isShared_1265_ = v_isSharedCheck_1301_;
goto v_resetjp_1263_;
}
else
{
lean_inc(v_ngen_1262_);
lean_inc(v_openDecls_1261_);
lean_inc(v_currNamespace_1260_);
lean_inc(v_options_1259_);
lean_inc(v_fileMap_1258_);
lean_inc(v_cmdEnv_x3f_1257_);
lean_inc(v_env_1256_);
lean_dec(v_toCommandContextInfo_1249_);
v___x_1264_ = lean_box(0);
v_isShared_1265_ = v_isSharedCheck_1301_;
goto v_resetjp_1263_;
}
v_resetjp_1263_:
{
lean_object* v_toElabInfo_1266_; lean_object* v_mctxBefore_1267_; lean_object* v_goalsBefore_1268_; lean_object* v_mctxAfter_1269_; lean_object* v_goalsAfter_1270_; lean_object* v_val_1272_; lean_object* v___x_1279_; 
v_toElabInfo_1266_ = lean_ctor_get(v_i_1250_, 0);
lean_inc_ref(v_toElabInfo_1266_);
v_mctxBefore_1267_ = lean_ctor_get(v_i_1250_, 1);
lean_inc_ref(v_mctxBefore_1267_);
v_goalsBefore_1268_ = lean_ctor_get(v_i_1250_, 2);
lean_inc(v_goalsBefore_1268_);
v_mctxAfter_1269_ = lean_ctor_get(v_i_1250_, 3);
lean_inc_ref(v_mctxAfter_1269_);
v_goalsAfter_1270_ = lean_ctor_get(v_i_1250_, 4);
lean_inc(v_goalsAfter_1270_);
lean_dec_ref(v_i_1250_);
lean_inc_ref(v_ngen_1262_);
lean_inc(v_openDecls_1261_);
lean_inc(v_currNamespace_1260_);
lean_inc_ref(v_options_1259_);
lean_inc_ref(v_fileMap_1258_);
lean_inc(v_cmdEnv_x3f_1257_);
lean_inc_ref(v_env_1256_);
if (v_isShared_1265_ == 0)
{
lean_ctor_set(v___x_1264_, 3, v_mctxBefore_1267_);
v___x_1279_ = v___x_1264_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1300_; 
v_reuseFailAlloc_1300_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1300_, 0, v_env_1256_);
lean_ctor_set(v_reuseFailAlloc_1300_, 1, v_cmdEnv_x3f_1257_);
lean_ctor_set(v_reuseFailAlloc_1300_, 2, v_fileMap_1258_);
lean_ctor_set(v_reuseFailAlloc_1300_, 3, v_mctxBefore_1267_);
lean_ctor_set(v_reuseFailAlloc_1300_, 4, v_options_1259_);
lean_ctor_set(v_reuseFailAlloc_1300_, 5, v_currNamespace_1260_);
lean_ctor_set(v_reuseFailAlloc_1300_, 6, v_openDecls_1261_);
lean_ctor_set(v_reuseFailAlloc_1300_, 7, v_ngen_1262_);
v___x_1279_ = v_reuseFailAlloc_1300_;
goto v_reusejp_1278_;
}
v___jp_1271_:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v_stx_1275_; 
v___x_1273_ = lean_box(v_a_1231_);
v___x_1274_ = lean_st_ref_swap(v_val_1230_, v___x_1273_);
lean_dec(v___x_1274_);
v_stx_1275_ = lean_ctor_get(v_toElabInfo_1266_, 1);
lean_inc(v_stx_1275_);
lean_dec_ref(v_toElabInfo_1266_);
return l_Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9(v___x_1232_, v_stx_1275_, v_val_1272_, v___y_1236_, v___y_1237_);
}
v_reusejp_1278_:
{
lean_object* v___x_1281_; 
lean_inc_ref(v_autoImplicits_1252_);
lean_inc(v_parentDecl_x3f_1251_);
if (v_isShared_1255_ == 0)
{
lean_ctor_set(v___x_1254_, 0, v___x_1279_);
v___x_1281_ = v___x_1254_;
goto v_reusejp_1280_;
}
else
{
lean_object* v_reuseFailAlloc_1299_; 
v_reuseFailAlloc_1299_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1299_, 0, v___x_1279_);
lean_ctor_set(v_reuseFailAlloc_1299_, 1, v_parentDecl_x3f_1251_);
lean_ctor_set(v_reuseFailAlloc_1299_, 2, v_autoImplicits_1252_);
v___x_1281_ = v_reuseFailAlloc_1299_;
goto v_reusejp_1280_;
}
v_reusejp_1280_:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___y_1288_; uint8_t v___y_1289_; 
v___x_1282_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1282_, 0, v_env_1256_);
lean_ctor_set(v___x_1282_, 1, v_cmdEnv_x3f_1257_);
lean_ctor_set(v___x_1282_, 2, v_fileMap_1258_);
lean_ctor_set(v___x_1282_, 3, v_mctxAfter_1269_);
lean_ctor_set(v___x_1282_, 4, v_options_1259_);
lean_ctor_set(v___x_1282_, 5, v_currNamespace_1260_);
lean_ctor_set(v___x_1282_, 6, v_openDecls_1261_);
lean_ctor_set(v___x_1282_, 7, v_ngen_1262_);
v___x_1283_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1282_);
lean_ctor_set(v___x_1283_, 1, v_parentDecl_x3f_1251_);
lean_ctor_set(v___x_1283_, 2, v_autoImplicits_1252_);
v___x_1284_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__1);
v___x_1285_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg___lam__0___closed__7));
v___x_1286_ = lean_box(v_a_1231_);
lean_inc(v___x_1247_);
v___x_1287_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__1___boxed), 9, 4);
lean_closure_set(v___x_1287_, 0, v___x_1286_);
lean_closure_set(v___x_1287_, 1, v___x_1247_);
lean_closure_set(v___x_1287_, 2, v___x_1285_);
lean_closure_set(v___x_1287_, 3, v_goalsBefore_1268_);
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runMetaM___redArg(v___x_1281_, v___x_1284_, v___x_1287_);
v___y_1288_ = _res.v0;
v___y_1289_ = _res.v1;
}
if (v___y_1289_ == 0)
{
if (!lean_is_scalar(v___y_1288_))
{
lean_object* v_val_1298_; 
lean_dec_ref_known(v___x_1283_, 3);
lean_dec(v_goalsAfter_1270_);
lean_dec(v___x_1247_);
v_val_1298_ = lean_ctor_get(v___y_1288_, 0);
lean_inc(v_val_1298_);
lean_dec_ref_known(v___y_1288_, 1);
v_val_1272_ = v_val_1298_;
goto v___jp_1271_;
}
else
{
lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___y_1293_; uint8_t v___y_1294_; 
v___x_1290_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___closed__2));
v___x_1291_ = lean_box(v_a_1231_);
v___x_1292_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__1___boxed), 9, 4);
lean_closure_set(v___x_1292_, 0, v___x_1291_);
lean_closure_set(v___x_1292_, 1, v___x_1247_);
lean_closure_set(v___x_1292_, 2, v___x_1290_);
lean_closure_set(v___x_1292_, 3, v_goalsAfter_1270_);
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runMetaM___redArg(v___x_1283_, v___x_1284_, v___x_1292_);
v___y_1293_ = _res.v0;
v___y_1294_ = _res.v1;
}
if (v___y_1294_ == 0)
{
if (lean_obj_tag(v___y_1293_) == 1)
{
lean_object* v_val_1295_; 
v_val_1295_ = lean_ctor_get(v___y_1293_, 0);
lean_inc(v_val_1295_);
lean_dec_ref_known(v___y_1293_, 1);
v_val_1272_ = v_val_1295_;
goto v___jp_1271_;
}
else
{
lean_object* v___x_1296_; uint8_t v_tag_1297_; 
lean_dec(v___y_1293_);
lean_dec_ref(v_toElabInfo_1266_);
lean_dec_ref(v___x_1232_);
v___x_1296_ = lean_box(0);
v_tag_1297_ = 0;
struct lean_results_1 _res = {v___x_1296_, v_tag_1297_};
return _res;
}
}
else
{
lean_dec_ref(v_toElabInfo_1266_);
lean_dec_ref(v___x_1232_);
v_a_1240_ = v___y_1293_;
goto v___jp_1239_;
}
}
}
else
{
lean_dec_ref_known(v___x_1283_, 3);
lean_dec(v_goalsAfter_1270_);
lean_dec_ref(v_toElabInfo_1266_);
lean_dec(v___x_1247_);
lean_dec_ref(v___x_1232_);
v_a_1240_ = v___y_1288_;
goto v___jp_1239_;
}
}
}
}
}
}
else
{
lean_object* v___x_1305_; uint8_t v_tag_1306_; 
lean_dec(v___x_1247_);
lean_dec_ref(v_info_1234_);
lean_dec_ref(v_ci_1233_);
lean_dec_ref(v___x_1232_);
v___x_1305_ = lean_box(0);
v_tag_1306_ = 0;
struct lean_results_1 _res = {v___x_1305_, v_tag_1306_};
return _res;
}
}
else
{
lean_object* v___x_1307_; uint8_t v_tag_1308_; 
lean_dec(v___x_1247_);
lean_dec_ref(v_info_1234_);
lean_dec_ref(v_ci_1233_);
lean_dec_ref(v___x_1232_);
v___x_1307_ = lean_box(0);
v_tag_1308_ = 0;
struct lean_results_1 _res = {v___x_1307_, v_tag_1308_};
return _res;
}
v___jp_1239_:
{
lean_object* v_ref_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; uint8_t v_tag_1246_; 
v_ref_1241_ = lean_ctor_get(v___y_1236_, 7);
v___x_1242_ = lean_io_error_to_string(v_a_1240_);
v___x_1243_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1243_, 0, v___x_1242_);
v___x_1244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1244_, 0, v___x_1243_);
lean_inc(v_ref_1241_);
v___x_1245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1245_, 0, v_ref_1241_);
lean_ctor_set(v___x_1245_, 1, v___x_1244_);
v_tag_1246_ = 1;
struct lean_results_1 _res = {v___x_1245_, v_tag_1246_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___boxed(lean_object* v_val_1309_, lean_object* v_a_1310_, lean_object* v___x_1311_, lean_object* v_ci_1312_, lean_object* v_info_1313_, lean_object* v_x_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_){
_start:
{
uint8_t v_a_24671__boxed_1318_; lean_object* v_res_1319_; 
v_a_24671__boxed_1318_ = lean_unbox(v_a_1310_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2(v_val_1309_, v_a_24671__boxed_1318_, v___x_1311_, v_ci_1312_, v_info_1313_, v_x_1314_, v___y_1315_, v___y_1316_);
v_res_1319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1319_, 0, _res.v0);
}
lean_dec(v___y_1316_);
lean_dec_ref(v___y_1315_);
lean_dec_ref(v_x_1314_);
lean_dec(v_val_1309_);
return v_res_1319_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__0(void){
_start:
{
lean_object* v___x_1320_; 
v___x_1320_ = l_instMonadEIO___redArg();
return v___x_1320_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17(lean_object* v_msg_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v_toApplicative_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1360_; 
v___x_1327_ = lean_obj_once(&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__0, &l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__0_once, _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__0);
v___x_1328_ = l_StateRefT_x27_instMonad___redArg(v___x_1327_);
v_toApplicative_1329_ = lean_ctor_get(v___x_1328_, 0);
v_isSharedCheck_1360_ = !lean_is_exclusive(v___x_1328_);
if (v_isSharedCheck_1360_ == 0)
{
lean_object* v_unused_1361_; 
v_unused_1361_ = lean_ctor_get(v___x_1328_, 1);
lean_dec(v_unused_1361_);
v___x_1331_ = v___x_1328_;
v_isShared_1332_ = v_isSharedCheck_1360_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_toApplicative_1329_);
lean_dec(v___x_1328_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1360_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v_toFunctor_1333_; lean_object* v_toSeq_1334_; lean_object* v_toSeqLeft_1335_; lean_object* v_toSeqRight_1336_; lean_object* v___x_1338_; uint8_t v_isShared_1339_; uint8_t v_isSharedCheck_1358_; 
v_toFunctor_1333_ = lean_ctor_get(v_toApplicative_1329_, 0);
v_toSeq_1334_ = lean_ctor_get(v_toApplicative_1329_, 2);
v_toSeqLeft_1335_ = lean_ctor_get(v_toApplicative_1329_, 3);
v_toSeqRight_1336_ = lean_ctor_get(v_toApplicative_1329_, 4);
v_isSharedCheck_1358_ = !lean_is_exclusive(v_toApplicative_1329_);
if (v_isSharedCheck_1358_ == 0)
{
lean_object* v_unused_1359_; 
v_unused_1359_ = lean_ctor_get(v_toApplicative_1329_, 1);
lean_dec(v_unused_1359_);
v___x_1338_ = v_toApplicative_1329_;
v_isShared_1339_ = v_isSharedCheck_1358_;
goto v_resetjp_1337_;
}
else
{
lean_inc(v_toSeqRight_1336_);
lean_inc(v_toSeqLeft_1335_);
lean_inc(v_toSeq_1334_);
lean_inc(v_toFunctor_1333_);
lean_dec(v_toApplicative_1329_);
v___x_1338_ = lean_box(0);
v_isShared_1339_ = v_isSharedCheck_1358_;
goto v_resetjp_1337_;
}
v_resetjp_1337_:
{
lean_object* v___f_1340_; lean_object* v___f_1341_; lean_object* v___f_1342_; lean_object* v___f_1343_; lean_object* v___x_1344_; lean_object* v___f_1345_; lean_object* v___f_1346_; lean_object* v___f_1347_; lean_object* v___x_1349_; 
v___f_1340_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__1));
v___f_1341_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___closed__2));
lean_inc_ref(v_toFunctor_1333_);
v___f_1342_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1342_, 0, v_toFunctor_1333_);
v___f_1343_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1343_, 0, v_toFunctor_1333_);
v___x_1344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1344_, 0, v___f_1342_);
lean_ctor_set(v___x_1344_, 1, v___f_1343_);
v___f_1345_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1345_, 0, v_toSeqRight_1336_);
v___f_1346_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1346_, 0, v_toSeqLeft_1335_);
v___f_1347_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1347_, 0, v_toSeq_1334_);
if (v_isShared_1339_ == 0)
{
lean_ctor_set(v___x_1338_, 4, v___f_1345_);
lean_ctor_set(v___x_1338_, 3, v___f_1346_);
lean_ctor_set(v___x_1338_, 2, v___f_1347_);
lean_ctor_set(v___x_1338_, 1, v___f_1340_);
lean_ctor_set(v___x_1338_, 0, v___x_1344_);
v___x_1349_ = v___x_1338_;
goto v_reusejp_1348_;
}
else
{
lean_object* v_reuseFailAlloc_1357_; 
v_reuseFailAlloc_1357_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1357_, 0, v___x_1344_);
lean_ctor_set(v_reuseFailAlloc_1357_, 1, v___f_1340_);
lean_ctor_set(v_reuseFailAlloc_1357_, 2, v___f_1347_);
lean_ctor_set(v_reuseFailAlloc_1357_, 3, v___f_1346_);
lean_ctor_set(v_reuseFailAlloc_1357_, 4, v___f_1345_);
v___x_1349_ = v_reuseFailAlloc_1357_;
goto v_reusejp_1348_;
}
v_reusejp_1348_:
{
lean_object* v___x_1351_; 
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 1, v___f_1341_);
lean_ctor_set(v___x_1331_, 0, v___x_1349_);
v___x_1351_ = v___x_1331_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v___x_1349_);
lean_ctor_set(v_reuseFailAlloc_1356_, 1, v___f_1341_);
v___x_1351_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_18562__overap_1354_; lean_object* v___x_1355_; 
v___x_1352_ = lean_box(0);
v___x_1353_ = l_instInhabitedOfMonad___redArg(v___x_1351_, v___x_1352_);
v___x_18562__overap_1354_ = lean_panic_fn_borrowed(v___x_1353_, v_msg_1323_);
lean_dec(v___x_1353_);
lean_inc(v___y_1325_);
lean_inc_ref(v___y_1324_);
v___x_1355_ = lean_apply_3(v___x_18562__overap_1354_, v___y_1324_, v___y_1325_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1355_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1355_);
lean_dec_ref(v___x_1355_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17___boxed(lean_object* v_msg_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_){
_start:
{
lean_object* v_res_1366_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17(v_msg_1362_, v___y_1363_, v___y_1364_);
v_res_1366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1366_, 0, _res.v0);
}
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
return v_res_1366_;
}
}
static lean_object* _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__3(void){
_start:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; 
v___x_1370_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__2));
v___x_1371_ = lean_unsigned_to_nat(23u);
v___x_1372_ = lean_unsigned_to_nat(81u);
v___x_1373_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__1));
v___x_1374_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__0));
v___x_1375_ = l_mkPanicMessageWithDecl(v___x_1374_, v___x_1373_, v___x_1372_, v___x_1371_, v___x_1370_);
return v___x_1375_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24___closed__0(void){
_start:
{
lean_object* v___x_1376_; 
v___x_1376_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__32(lean_object* v_preNode_1377_, lean_object* v_postNode_1378_, lean_object* v___x_1379_, lean_object* v_x_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_){
_start:
{
if (lean_ptr_tag(v_x_1380_) == 0)
{
lean_object* v_cs_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; uint8_t v___x_1388_; 
v_cs_1384_ = lean_ctor_get(v_x_1380_, 0);
v___x_1385_ = lean_unsigned_to_nat(0u);
v___x_1386_ = lean_array_get_size(v_cs_1384_);
v___x_1387_ = lean_box(0);
v___x_1388_ = lean_nat_dec_lt(v___x_1385_, v___x_1386_);
if (v___x_1388_ == 0)
{
uint8_t v_tag_1389_; 
lean_dec(v___x_1379_);
lean_dec_ref(v_postNode_1378_);
lean_dec_ref(v_preNode_1377_);
v_tag_1389_ = 0;
struct lean_results_1 _res = {v___x_1387_, v_tag_1389_};
return _res;
}
else
{
size_t v___x_1390_; size_t v___x_1391_; 
v___x_1390_ = ((size_t)0ULL);
v___x_1391_ = lean_usize_of_nat(v___x_1386_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__33(v_preNode_1377_, v_postNode_1378_, v___x_1379_, v_cs_1384_, v___x_1390_, v___x_1391_, v___x_1387_, v___y_1381_, v___y_1382_);
}
}
else
{
lean_object* v_vs_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; uint8_t v___x_1398_; 
v_vs_1394_ = lean_ctor_get(v_x_1380_, 0);
v___x_1395_ = lean_unsigned_to_nat(0u);
v___x_1396_ = lean_array_get_size(v_vs_1394_);
v___x_1397_ = lean_box(0);
v___x_1398_ = lean_nat_dec_lt(v___x_1395_, v___x_1396_);
if (v___x_1398_ == 0)
{
uint8_t v_tag_1399_; 
lean_dec(v___x_1379_);
lean_dec_ref(v_postNode_1378_);
lean_dec_ref(v_preNode_1377_);
v_tag_1399_ = 0;
struct lean_results_1 _res = {v___x_1397_, v_tag_1399_};
return _res;
}
else
{
size_t v___x_1400_; size_t v___x_1401_; 
v___x_1400_ = ((size_t)0ULL);
v___x_1401_ = lean_usize_of_nat(v___x_1396_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__25(v_preNode_1377_, v_postNode_1378_, v___x_1379_, v_vs_1394_, v___x_1400_, v___x_1401_, v___x_1397_, v___y_1381_, v___y_1382_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__33(lean_object* v_preNode_1404_, lean_object* v_postNode_1405_, lean_object* v___x_1406_, lean_object* v_as_1407_, size_t v_i_1408_, size_t v_stop_1409_, lean_object* v_b_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_){
_start:
{
uint8_t v___x_1414_; 
v___x_1414_ = lean_usize_dec_eq(v_i_1408_, v_stop_1409_);
if (v___x_1414_ == 0)
{
lean_object* v___x_1415_; lean_object* v___y_1416_; uint8_t v___y_1417_; 
v___x_1415_ = lean_array_uget_borrowed(v_as_1407_, v_i_1408_);
lean_inc(v___x_1406_);
lean_inc_ref(v_postNode_1405_);
lean_inc_ref(v_preNode_1404_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__32(v_preNode_1404_, v_postNode_1405_, v___x_1406_, v___x_1415_, v___y_1411_, v___y_1412_);
v___y_1416_ = _res.v0;
v___y_1417_ = _res.v1;
}
if (v___y_1417_ == 0)
{
size_t v___x_1418_; size_t v___x_1419_; 
v___x_1418_ = ((size_t)1ULL);
v___x_1419_ = lean_usize_add(v_i_1408_, v___x_1418_);
v_i_1408_ = v___x_1419_;
v_b_1410_ = v___y_1416_;
goto _start;
}
else
{
lean_dec(v___x_1406_);
lean_dec_ref(v_postNode_1405_);
lean_dec_ref(v_preNode_1404_);
struct lean_results_1 _res = {v___y_1416_, v___y_1417_};
return _res;
}
}
else
{
uint8_t v_tag_1422_; 
lean_dec(v___x_1406_);
lean_dec_ref(v_postNode_1405_);
lean_dec_ref(v_preNode_1404_);
v_tag_1422_ = 0;
struct lean_results_1 _res = {v_b_1410_, v_tag_1422_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24(lean_object* v_preNode_1423_, lean_object* v_postNode_1424_, lean_object* v___x_1425_, lean_object* v_x_1426_, size_t v_x_1427_, size_t v_x_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_){
_start:
{
if (lean_ptr_tag(v_x_1426_) == 0)
{
lean_object* v_cs_1432_; lean_object* v___x_1433_; size_t v___x_1434_; lean_object* v_j_1435_; lean_object* v___x_1436_; size_t v___x_1437_; size_t v___x_1438_; size_t v___x_1439_; size_t v___x_1440_; size_t v___x_1441_; size_t v___x_1442_; lean_object* v___y_1443_; uint8_t v___y_1444_; 
v_cs_1432_ = lean_ctor_get(v_x_1426_, 0);
v___x_1433_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24___closed__0);
v___x_1434_ = lean_usize_shift_right(v_x_1427_, v_x_1428_);
v_j_1435_ = lean_usize_to_nat(v___x_1434_);
v___x_1436_ = lean_array_get_borrowed(v___x_1433_, v_cs_1432_, v_j_1435_);
v___x_1437_ = ((size_t)1ULL);
v___x_1438_ = lean_usize_shift_left(v___x_1437_, v_x_1428_);
v___x_1439_ = lean_usize_sub(v___x_1438_, v___x_1437_);
v___x_1440_ = lean_usize_land(v_x_1427_, v___x_1439_);
v___x_1441_ = ((size_t)5ULL);
v___x_1442_ = lean_usize_sub(v_x_1428_, v___x_1441_);
lean_inc(v___x_1425_);
lean_inc_ref(v_postNode_1424_);
lean_inc_ref(v_preNode_1423_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24(v_preNode_1423_, v_postNode_1424_, v___x_1425_, v___x_1436_, v___x_1440_, v___x_1442_, v___y_1429_, v___y_1430_);
v___y_1443_ = _res.v0;
v___y_1444_ = _res.v1;
}
if (v___y_1444_ == 0)
{
lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v___x_1449_; 
lean_dec(v___y_1443_);
v___x_1445_ = lean_unsigned_to_nat(1u);
v___x_1446_ = lean_nat_add(v_j_1435_, v___x_1445_);
lean_dec(v_j_1435_);
v___x_1447_ = lean_array_get_size(v_cs_1432_);
v___x_1448_ = lean_box(0);
v___x_1449_ = lean_nat_dec_lt(v___x_1446_, v___x_1447_);
if (v___x_1449_ == 0)
{
uint8_t v_tag_1450_; 
lean_dec(v___x_1446_);
lean_dec(v___x_1425_);
lean_dec_ref(v_postNode_1424_);
lean_dec_ref(v_preNode_1423_);
v_tag_1450_ = 0;
struct lean_results_1 _res = {v___x_1448_, v_tag_1450_};
return _res;
}
else
{
size_t v___x_1451_; size_t v___x_1452_; 
v___x_1451_ = lean_usize_of_nat(v___x_1446_);
lean_dec(v___x_1446_);
v___x_1452_ = lean_usize_of_nat(v___x_1447_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__33(v_preNode_1423_, v_postNode_1424_, v___x_1425_, v_cs_1432_, v___x_1451_, v___x_1452_, v___x_1448_, v___y_1429_, v___y_1430_);
}
}
else
{
lean_dec(v_j_1435_);
lean_dec(v___x_1425_);
lean_dec_ref(v_postNode_1424_);
lean_dec_ref(v_preNode_1423_);
struct lean_results_1 _res = {v___y_1443_, v___y_1444_};
return _res;
}
}
else
{
lean_object* v_vs_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; uint8_t v___x_1459_; 
v_vs_1455_ = lean_ctor_get(v_x_1426_, 0);
v___x_1456_ = lean_usize_to_nat(v_x_1427_);
v___x_1457_ = lean_array_get_size(v_vs_1455_);
v___x_1458_ = lean_box(0);
v___x_1459_ = lean_nat_dec_lt(v___x_1456_, v___x_1457_);
if (v___x_1459_ == 0)
{
uint8_t v_tag_1460_; 
lean_dec(v___x_1456_);
lean_dec(v___x_1425_);
lean_dec_ref(v_postNode_1424_);
lean_dec_ref(v_preNode_1423_);
v_tag_1460_ = 0;
struct lean_results_1 _res = {v___x_1458_, v_tag_1460_};
return _res;
}
else
{
size_t v___x_1461_; size_t v___x_1462_; 
v___x_1461_ = lean_usize_of_nat(v___x_1456_);
lean_dec(v___x_1456_);
v___x_1462_ = lean_usize_of_nat(v___x_1457_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__25(v_preNode_1423_, v_postNode_1424_, v___x_1425_, v_vs_1455_, v___x_1461_, v___x_1462_, v___x_1458_, v___y_1429_, v___y_1430_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__26(lean_object* v_preNode_1465_, lean_object* v_postNode_1466_, lean_object* v___x_1467_, lean_object* v_t_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
lean_object* v_root_1472_; lean_object* v_tail_1473_; lean_object* v___y_1474_; uint8_t v___y_1475_; 
v_root_1472_ = lean_ctor_get(v_t_1468_, 0);
v_tail_1473_ = lean_ctor_get(v_t_1468_, 1);
lean_inc(v___x_1467_);
lean_inc_ref(v_postNode_1466_);
lean_inc_ref(v_preNode_1465_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__32(v_preNode_1465_, v_postNode_1466_, v___x_1467_, v_root_1472_, v___y_1469_, v___y_1470_);
v___y_1474_ = _res.v0;
v___y_1475_ = _res.v1;
}
if (v___y_1475_ == 0)
{
lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; uint8_t v___x_1479_; 
lean_dec(v___y_1474_);
v___x_1476_ = lean_unsigned_to_nat(0u);
v___x_1477_ = lean_array_get_size(v_tail_1473_);
v___x_1478_ = lean_box(0);
v___x_1479_ = lean_nat_dec_lt(v___x_1476_, v___x_1477_);
if (v___x_1479_ == 0)
{
uint8_t v_tag_1480_; 
lean_dec(v___x_1467_);
lean_dec_ref(v_postNode_1466_);
lean_dec_ref(v_preNode_1465_);
v_tag_1480_ = 0;
struct lean_results_1 _res = {v___x_1478_, v_tag_1480_};
return _res;
}
else
{
size_t v___x_1481_; size_t v___x_1482_; 
v___x_1481_ = ((size_t)0ULL);
v___x_1482_ = lean_usize_of_nat(v___x_1477_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__25(v_preNode_1465_, v_postNode_1466_, v___x_1467_, v_tail_1473_, v___x_1481_, v___x_1482_, v___x_1478_, v___y_1469_, v___y_1470_);
}
}
else
{
lean_dec(v___x_1467_);
lean_dec_ref(v_postNode_1466_);
lean_dec_ref(v_preNode_1465_);
struct lean_results_1 _res = {v___y_1474_, v___y_1475_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18(lean_object* v_preNode_1485_, lean_object* v_postNode_1486_, lean_object* v___x_1487_, lean_object* v_t_1488_, lean_object* v_start_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_){
_start:
{
lean_object* v___x_1493_; uint8_t v___x_1494_; 
v___x_1493_ = lean_unsigned_to_nat(0u);
v___x_1494_ = lean_nat_dec_eq(v_start_1489_, v___x_1493_);
if (v___x_1494_ == 0)
{
lean_object* v_root_1495_; lean_object* v_tail_1496_; size_t v_shift_1497_; lean_object* v_tailOff_1498_; uint8_t v___x_1499_; 
v_root_1495_ = lean_ctor_get(v_t_1488_, 0);
v_tail_1496_ = lean_ctor_get(v_t_1488_, 1);
v_shift_1497_ = lean_ctor_get_usize(v_t_1488_, 4);
v_tailOff_1498_ = lean_ctor_get(v_t_1488_, 3);
v___x_1499_ = lean_nat_dec_le(v_tailOff_1498_, v_start_1489_);
if (v___x_1499_ == 0)
{
size_t v___x_1500_; lean_object* v___y_1501_; uint8_t v___y_1502_; 
v___x_1500_ = lean_usize_of_nat(v_start_1489_);
lean_inc(v___x_1487_);
lean_inc_ref(v_postNode_1486_);
lean_inc_ref(v_preNode_1485_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24(v_preNode_1485_, v_postNode_1486_, v___x_1487_, v_root_1495_, v___x_1500_, v_shift_1497_, v___y_1490_, v___y_1491_);
v___y_1501_ = _res.v0;
v___y_1502_ = _res.v1;
}
if (v___y_1502_ == 0)
{
lean_object* v___x_1503_; lean_object* v___x_1504_; uint8_t v___x_1505_; 
lean_dec(v___y_1501_);
v___x_1503_ = lean_array_get_size(v_tail_1496_);
v___x_1504_ = lean_box(0);
v___x_1505_ = lean_nat_dec_lt(v___x_1493_, v___x_1503_);
if (v___x_1505_ == 0)
{
uint8_t v_tag_1506_; 
lean_dec(v___x_1487_);
lean_dec_ref(v_postNode_1486_);
lean_dec_ref(v_preNode_1485_);
v_tag_1506_ = 0;
struct lean_results_1 _res = {v___x_1504_, v_tag_1506_};
return _res;
}
else
{
size_t v___x_1507_; size_t v___x_1508_; 
v___x_1507_ = ((size_t)0ULL);
v___x_1508_ = lean_usize_of_nat(v___x_1503_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__25(v_preNode_1485_, v_postNode_1486_, v___x_1487_, v_tail_1496_, v___x_1507_, v___x_1508_, v___x_1504_, v___y_1490_, v___y_1491_);
}
}
else
{
lean_dec(v___x_1487_);
lean_dec_ref(v_postNode_1486_);
lean_dec_ref(v_preNode_1485_);
struct lean_results_1 _res = {v___y_1501_, v___y_1502_};
return _res;
}
}
else
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; uint8_t v___x_1514_; 
v___x_1511_ = lean_nat_sub(v_start_1489_, v_tailOff_1498_);
v___x_1512_ = lean_array_get_size(v_tail_1496_);
v___x_1513_ = lean_box(0);
v___x_1514_ = lean_nat_dec_lt(v___x_1511_, v___x_1512_);
if (v___x_1514_ == 0)
{
uint8_t v_tag_1515_; 
lean_dec(v___x_1511_);
lean_dec(v___x_1487_);
lean_dec_ref(v_postNode_1486_);
lean_dec_ref(v_preNode_1485_);
v_tag_1515_ = 0;
struct lean_results_1 _res = {v___x_1513_, v_tag_1515_};
return _res;
}
else
{
size_t v___x_1516_; size_t v___x_1517_; 
v___x_1516_ = lean_usize_of_nat(v___x_1511_);
lean_dec(v___x_1511_);
v___x_1517_ = lean_usize_of_nat(v___x_1512_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__25(v_preNode_1485_, v_postNode_1486_, v___x_1487_, v_tail_1496_, v___x_1516_, v___x_1517_, v___x_1513_, v___y_1490_, v___y_1491_);
}
}
}
else
{
return l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__26(v_preNode_1485_, v_postNode_1486_, v___x_1487_, v_t_1488_, v___y_1490_, v___y_1491_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10(lean_object* v_preNode_1522_, lean_object* v_postNode_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_){
_start:
{
switch(lean_ptr_tag(v_a_1525_))
{
case 0:
{
lean_object* v_i_1529_; lean_object* v_t_1530_; lean_object* v___x_1531_; 
v_i_1529_ = lean_ctor_get(v_a_1525_, 0);
lean_inc_ref(v_i_1529_);
v_t_1530_ = lean_ctor_get(v_a_1525_, 1);
lean_inc_ref(v_t_1530_);
lean_dec_ref_known(v_a_1525_, 2);
v___x_1531_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_1529_, v_a_1524_);
v_a_1524_ = v___x_1531_;
v_a_1525_ = v_t_1530_;
goto _start;
}
case 1:
{
if (!lean_is_scalar(v_a_1524_))
{
lean_object* v_i_1537_; lean_object* v_children_1538_; lean_object* v_val_1539_; lean_object* v___x_1540_; 
v_i_1537_ = lean_ctor_get(v_a_1525_, 0);
lean_inc_ref_n(v_i_1537_, 2);
v_children_1538_ = lean_ctor_get(v_a_1525_, 1);
lean_inc_ref_n(v_children_1538_, 2);
lean_dec_ref_known(v_a_1525_, 2);
v_val_1539_ = lean_ctor_get(v_a_1524_, 0);
lean_inc_n(v_val_1539_, 2);
lean_inc_ref(v_preNode_1522_);
lean_inc(v___y_1527_);
lean_inc_ref(v___y_1526_);
v___x_1540_ = lean_apply_6(v_preNode_1522_, v_val_1539_, v_i_1537_, v_children_1538_, v___y_1526_, v___y_1527_, lean_box(0));
if (lean_ptr_tag(v___x_1540_) == 0)
{
lean_object* v_a_1541_; uint8_t v___x_1542_; 
v_a_1541_ = lean_ctor_get(v___x_1540_, 0);
lean_inc(v_a_1541_);
lean_dec_ref_known(v___x_1540_, 1);
v___x_1542_ = lean_unbox(v_a_1541_);
lean_dec(v_a_1541_);
if (v___x_1542_ == 0)
{
lean_object* v___x_1543_; 
lean_dec_ref_known(v_a_1524_, 1);
lean_dec_ref(v_preNode_1522_);
lean_inc(v___y_1527_);
lean_inc_ref(v___y_1526_);
v___x_1543_ = lean_apply_6(v_postNode_1523_, v_val_1539_, v_i_1537_, v_children_1538_, v___y_1526_, v___y_1527_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1543_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1543_);
lean_dec_ref(v___x_1543_);
return _res;
}
else
{
lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___y_1546_; uint8_t v___y_1547_; 
v___x_1544_ = l_Lean_Elab_Info_updateContext_x3f(v_a_1524_, v_i_1537_);
v___x_1545_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_postNode_1523_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18(v_preNode_1522_, v_postNode_1523_, v___x_1544_, v_children_1538_, v___x_1545_, v___y_1526_, v___y_1527_);
v___y_1546_ = _res.v0;
v___y_1547_ = _res.v1;
}
if (v___y_1547_ == 0)
{
lean_object* v___x_1548_; 
lean_dec(v___y_1546_);
lean_inc(v___y_1527_);
lean_inc_ref(v___y_1526_);
v___x_1548_ = lean_apply_6(v_postNode_1523_, v_val_1539_, v_i_1537_, v_children_1538_, v___y_1526_, v___y_1527_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1548_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1548_);
lean_dec_ref(v___x_1548_);
return _res;
}
else
{
lean_dec(v_val_1539_);
lean_dec_ref(v_children_1538_);
lean_dec_ref(v_i_1537_);
lean_dec_ref(v_postNode_1523_);
struct lean_results_1 _res = {v___y_1546_, v___y_1547_};
return _res;
}
}
}
else
{
lean_object* v_a_1549_; uint8_t v_tag_1550_; 
lean_dec(v_val_1539_);
lean_dec_ref(v_children_1538_);
lean_dec_ref(v_i_1537_);
lean_dec_ref_known(v_a_1524_, 1);
lean_dec_ref(v_postNode_1523_);
lean_dec_ref(v_preNode_1522_);
v_a_1549_ = lean_ctor_get(v___x_1540_, 0);
lean_inc(v_a_1549_);
lean_dec_ref_known(v___x_1540_, 1);
v_tag_1550_ = 1;
struct lean_results_1 _res = {v_a_1549_, v_tag_1550_};
return _res;
}
}
else
{
lean_object* v___x_1534_; 
lean_dec_ref_known(v_a_1525_, 2);
lean_dec_ref(v_postNode_1523_);
lean_dec_ref(v_preNode_1522_);
v___x_1534_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___closed__3);
return l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__17(v___x_1534_, v___y_1526_, v___y_1527_);
}
}
case 2:
{
lean_object* v___x_1551_; uint8_t v_tag_1552_; 
lean_dec_ref_known(v_a_1525_, 1);
lean_dec(v_a_1524_);
lean_dec_ref(v_postNode_1523_);
lean_dec_ref(v_preNode_1522_);
v___x_1551_ = lean_box(0);
v_tag_1552_ = 0;
struct lean_results_1 _res = {v___x_1551_, v_tag_1552_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__25(lean_object* v_preNode_1553_, lean_object* v_postNode_1554_, lean_object* v___x_1555_, lean_object* v_as_1556_, size_t v_i_1557_, size_t v_stop_1558_, lean_object* v_b_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_){
_start:
{
uint8_t v___x_1563_; 
v___x_1563_ = lean_usize_dec_eq(v_i_1557_, v_stop_1558_);
if (v___x_1563_ == 0)
{
lean_object* v___x_1564_; lean_object* v___y_1565_; uint8_t v___y_1566_; 
v___x_1564_ = lean_array_uget_borrowed(v_as_1556_, v_i_1557_);
lean_inc(v___x_1564_);
lean_inc(v___x_1555_);
lean_inc_ref(v_postNode_1554_);
lean_inc_ref(v_preNode_1553_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10(v_preNode_1553_, v_postNode_1554_, v___x_1555_, v___x_1564_, v___y_1560_, v___y_1561_);
v___y_1565_ = _res.v0;
v___y_1566_ = _res.v1;
}
if (v___y_1566_ == 0)
{
size_t v___x_1567_; size_t v___x_1568_; 
v___x_1567_ = ((size_t)1ULL);
v___x_1568_ = lean_usize_add(v_i_1557_, v___x_1567_);
v_i_1557_ = v___x_1568_;
v_b_1559_ = v___y_1565_;
goto _start;
}
else
{
lean_dec(v___x_1555_);
lean_dec_ref(v_postNode_1554_);
lean_dec_ref(v_preNode_1553_);
struct lean_results_1 _res = {v___y_1565_, v___y_1566_};
return _res;
}
}
else
{
uint8_t v_tag_1571_; 
lean_dec(v___x_1555_);
lean_dec_ref(v_postNode_1554_);
lean_dec_ref(v_preNode_1553_);
v_tag_1571_ = 0;
struct lean_results_1 _res = {v_b_1559_, v_tag_1571_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__25___boxed(lean_object* v_preNode_1572_, lean_object* v_postNode_1573_, lean_object* v___x_1574_, lean_object* v_as_1575_, lean_object* v_i_1576_, lean_object* v_stop_1577_, lean_object* v_b_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_){
_start:
{
size_t v_i_boxed_1582_; size_t v_stop_boxed_1583_; lean_object* v_res_1584_; 
v_i_boxed_1582_ = lean_unbox_usize(v_i_1576_);
lean_dec(v_i_1576_);
v_stop_boxed_1583_ = lean_unbox_usize(v_stop_1577_);
lean_dec(v_stop_1577_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__25(v_preNode_1572_, v_postNode_1573_, v___x_1574_, v_as_1575_, v_i_boxed_1582_, v_stop_boxed_1583_, v_b_1578_, v___y_1579_, v___y_1580_);
v_res_1584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1584_, 0, _res.v0);
}
lean_dec(v___y_1580_);
lean_dec_ref(v___y_1579_);
lean_dec_ref(v_as_1575_);
return v_res_1584_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__33___boxed(lean_object* v_preNode_1585_, lean_object* v_postNode_1586_, lean_object* v___x_1587_, lean_object* v_as_1588_, lean_object* v_i_1589_, lean_object* v_stop_1590_, lean_object* v_b_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_){
_start:
{
size_t v_i_boxed_1595_; size_t v_stop_boxed_1596_; lean_object* v_res_1597_; 
v_i_boxed_1595_ = lean_unbox_usize(v_i_1589_);
lean_dec(v_i_1589_);
v_stop_boxed_1596_ = lean_unbox_usize(v_stop_1590_);
lean_dec(v_stop_1590_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__33(v_preNode_1585_, v_postNode_1586_, v___x_1587_, v_as_1588_, v_i_boxed_1595_, v_stop_boxed_1596_, v_b_1591_, v___y_1592_, v___y_1593_);
v_res_1597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1597_, 0, _res.v0);
}
lean_dec(v___y_1593_);
lean_dec_ref(v___y_1592_);
lean_dec_ref(v_as_1588_);
return v_res_1597_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__26___boxed(lean_object* v_preNode_1598_, lean_object* v_postNode_1599_, lean_object* v___x_1600_, lean_object* v_t_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_){
_start:
{
lean_object* v_res_1605_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__26(v_preNode_1598_, v_postNode_1599_, v___x_1600_, v_t_1601_, v___y_1602_, v___y_1603_);
v_res_1605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1605_, 0, _res.v0);
}
lean_dec(v___y_1603_);
lean_dec_ref(v___y_1602_);
lean_dec_ref(v_t_1601_);
return v_res_1605_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__32___boxed(lean_object* v_preNode_1606_, lean_object* v_postNode_1607_, lean_object* v___x_1608_, lean_object* v_x_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_){
_start:
{
lean_object* v_res_1613_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24_spec__32(v_preNode_1606_, v_postNode_1607_, v___x_1608_, v_x_1609_, v___y_1610_, v___y_1611_);
v_res_1613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1613_, 0, _res.v0);
}
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec_ref(v_x_1609_);
return v_res_1613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10___boxed(lean_object* v_preNode_1614_, lean_object* v_postNode_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_){
_start:
{
lean_object* v_res_1621_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10(v_preNode_1614_, v_postNode_1615_, v_a_1616_, v_a_1617_, v___y_1618_, v___y_1619_);
v_res_1621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1621_, 0, _res.v0);
}
lean_dec(v___y_1619_);
lean_dec_ref(v___y_1618_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18___boxed(lean_object* v_preNode_1622_, lean_object* v_postNode_1623_, lean_object* v___x_1624_, lean_object* v_t_1625_, lean_object* v_start_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_){
_start:
{
lean_object* v_res_1630_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18(v_preNode_1622_, v_postNode_1623_, v___x_1624_, v_t_1625_, v_start_1626_, v___y_1627_, v___y_1628_);
v_res_1630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1630_, 0, _res.v0);
}
lean_dec(v___y_1628_);
lean_dec_ref(v___y_1627_);
lean_dec(v_start_1626_);
lean_dec_ref(v_t_1625_);
return v_res_1630_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24___boxed(lean_object* v_preNode_1631_, lean_object* v_postNode_1632_, lean_object* v___x_1633_, lean_object* v_x_1634_, lean_object* v_x_1635_, lean_object* v_x_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_){
_start:
{
size_t v_x_25073__boxed_1640_; size_t v_x_25074__boxed_1641_; lean_object* v_res_1642_; 
v_x_25073__boxed_1640_ = lean_unbox_usize(v_x_1635_);
lean_dec(v_x_1635_);
v_x_25074__boxed_1641_ = lean_unbox_usize(v_x_1636_);
lean_dec(v_x_1636_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10_spec__18_spec__24(v_preNode_1631_, v_postNode_1632_, v___x_1633_, v_x_1634_, v_x_25073__boxed_1640_, v_x_25074__boxed_1641_, v___y_1637_, v___y_1638_);
v_res_1642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1642_, 0, _res.v0);
}
lean_dec(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_dec_ref(v_x_1634_);
return v_res_1642_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__0(uint8_t v_a_1643_, lean_object* v_x_1644_, lean_object* v_x_1645_, lean_object* v_x_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_){
_start:
{
uint8_t v_tag_1650_; lean_object* v___x_1651_; 
v_tag_1650_ = 0;
v___x_1651_ = lean_box(v_a_1643_);
struct lean_results_1 _res = {v___x_1651_, v_tag_1650_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__0___boxed(lean_object* v_a_1652_, lean_object* v_x_1653_, lean_object* v_x_1654_, lean_object* v_x_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_){
_start:
{
uint8_t v_a_25318__boxed_1659_; lean_object* v_res_1660_; 
v_a_25318__boxed_1659_ = lean_unbox(v_a_1652_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__0(v_a_25318__boxed_1659_, v_x_1653_, v_x_1654_, v_x_1655_, v___y_1656_, v___y_1657_);
v_res_1660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1660_, 0, _res.v0);
}
lean_dec(v___y_1657_);
lean_dec_ref(v___y_1656_);
lean_dec_ref(v_x_1655_);
lean_dec_ref(v_x_1654_);
lean_dec_ref(v_x_1653_);
return v_res_1660_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11(uint8_t v_a_1661_, lean_object* v_val_1662_, lean_object* v_as_1663_, size_t v_sz_1664_, size_t v_i_1665_, lean_object* v_b_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_){
_start:
{
uint8_t v___x_1670_; 
v___x_1670_ = lean_usize_dec_lt(v_i_1665_, v_sz_1664_);
if (v___x_1670_ == 0)
{
uint8_t v_tag_1671_; 
lean_dec(v_val_1662_);
v_tag_1671_ = 0;
struct lean_results_1 _res = {v_b_1666_, v_tag_1671_};
return _res;
}
else
{
lean_object* v___x_1672_; lean_object* v___f_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___f_1676_; lean_object* v___x_1677_; lean_object* v_a_1678_; lean_object* v___x_1679_; lean_object* v___y_1680_; uint8_t v___y_1681_; 
v___x_1672_ = lean_box(v_a_1661_);
v___f_1673_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1673_, 0, v___x_1672_);
v___x_1674_ = l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_linter_tacticCheckInstances;
v___x_1675_ = lean_box(v_a_1661_);
lean_inc(v_val_1662_);
v___f_1676_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___lam__2___boxed), 9, 3);
lean_closure_set(v___f_1676_, 0, v_val_1662_);
lean_closure_set(v___f_1676_, 1, v___x_1675_);
lean_closure_set(v___f_1676_, 2, v___x_1674_);
v___x_1677_ = lean_box(0);
v_a_1678_ = lean_array_uget_borrowed(v_as_1663_, v_i_1665_);
v___x_1679_ = lean_box(0);
lean_inc(v_a_1678_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__10(v___f_1673_, v___f_1676_, v___x_1679_, v_a_1678_, v___y_1667_, v___y_1668_);
v___y_1680_ = _res.v0;
v___y_1681_ = _res.v1;
}
if (v___y_1681_ == 0)
{
size_t v___x_1682_; size_t v___x_1683_; 
lean_dec(v___y_1680_);
v___x_1682_ = ((size_t)1ULL);
v___x_1683_ = lean_usize_add(v_i_1665_, v___x_1682_);
v_i_1665_ = v___x_1683_;
v_b_1666_ = v___x_1677_;
goto _start;
}
else
{
lean_dec(v_val_1662_);
struct lean_results_1 _res = {v___y_1680_, v___y_1681_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11___boxed(lean_object* v_a_1686_, lean_object* v_val_1687_, lean_object* v_as_1688_, lean_object* v_sz_1689_, lean_object* v_i_1690_, lean_object* v_b_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
uint8_t v_a_25348__boxed_1695_; size_t v_sz_boxed_1696_; size_t v_i_boxed_1697_; lean_object* v_res_1698_; 
v_a_25348__boxed_1695_ = lean_unbox(v_a_1686_);
v_sz_boxed_1696_ = lean_unbox_usize(v_sz_1689_);
lean_dec(v_sz_1689_);
v_i_boxed_1697_ = lean_unbox_usize(v_i_1690_);
lean_dec(v_i_1690_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11(v_a_25348__boxed_1695_, v_val_1687_, v_as_1688_, v_sz_boxed_1696_, v_i_boxed_1697_, v_b_1691_, v___y_1692_, v___y_1693_);
v_res_1698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1698_, 0, _res.v0);
}
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
lean_dec_ref(v_as_1688_);
return v_res_1698_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0___redArg(lean_object* v_opt_1699_, lean_object* v___y_1700_){
_start:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v_scopes_1704_; lean_object* v___x_1705_; lean_object* v_opts_1706_; uint8_t v___x_1707_; uint8_t v_tag_1708_; lean_object* v___x_1709_; 
v___x_1702_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1703_ = lean_st_ref_get(v___y_1700_);
v_scopes_1704_ = lean_ctor_get(v___x_1703_, 2);
lean_inc(v_scopes_1704_);
lean_dec(v___x_1703_);
v___x_1705_ = l_List_head_x21___redArg(v___x_1702_, v_scopes_1704_);
lean_dec(v_scopes_1704_);
v_opts_1706_ = lean_ctor_get(v___x_1705_, 1);
lean_inc_ref(v_opts_1706_);
lean_dec(v___x_1705_);
v___x_1707_ = l_Lean_Option_get___at___00Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0_spec__0(v_opts_1706_, v_opt_1699_);
lean_dec_ref(v_opts_1706_);
v_tag_1708_ = 0;
v___x_1709_ = lean_box(v___x_1707_);
struct lean_results_1 _res = {v___x_1709_, v_tag_1708_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0___redArg___boxed(lean_object* v_opt_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_){
_start:
{
lean_object* v_res_1713_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0___redArg(v_opt_1710_, v___y_1711_);
v_res_1713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1713_, 0, _res.v0);
}
lean_dec(v___y_1711_);
lean_dec_ref(v_opt_1710_);
return v_res_1713_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___lam__0(lean_object* v___cmdStx_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_){
_start:
{
lean_object* v___x_1718_; lean_object* v___y_1719_; uint8_t v___y_1720_; uint8_t v___x_1721_; 
v___x_1718_ = l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_linter_tacticCheckInstances;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0___redArg(v___x_1718_, v___y_1716_);
v___y_1719_ = _res.v0;
v___y_1720_ = _res.v1;
}
v___x_1721_ = lean_unbox(v___y_1719_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; uint8_t v_tag_1723_; 
lean_dec(v___y_1719_);
v___x_1722_ = lean_box(0);
v_tag_1723_ = 0;
struct lean_results_1 _res = {v___x_1722_, v_tag_1723_};
return _res;
}
else
{
lean_object* v___x_1724_; lean_object* v_infoState_1725_; lean_object* v_trees_1726_; lean_object* v___x_1727_; uint8_t v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; size_t v_sz_1732_; size_t v___x_1733_; uint8_t v___x_1734_; lean_object* v___y_1735_; uint8_t v___y_1736_; 
v___x_1724_ = lean_st_ref_get(v___y_1716_);
v_infoState_1725_ = lean_ctor_get(v___x_1724_, 8);
lean_inc_ref(v_infoState_1725_);
lean_dec(v___x_1724_);
v_trees_1726_ = lean_ctor_get(v_infoState_1725_, 2);
lean_inc_ref(v_trees_1726_);
lean_dec_ref(v_infoState_1725_);
v___x_1727_ = l_Lean_PersistentArray_toArray___redArg(v_trees_1726_);
lean_dec_ref(v_trees_1726_);
v___x_1728_ = 0;
v___x_1729_ = lean_box(v___x_1728_);
v___x_1730_ = lean_st_mk_ref(v___x_1729_);
v___x_1731_ = lean_box(0);
v_sz_1732_ = lean_array_size(v___x_1727_);
v___x_1733_ = ((size_t)0ULL);
v___x_1734_ = lean_unbox(v___y_1719_);
lean_dec(v___y_1719_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__11(v___x_1734_, v___x_1730_, v___x_1727_, v_sz_1732_, v___x_1733_, v___x_1731_, v___y_1715_, v___y_1716_);
v___y_1735_ = _res.v0;
v___y_1736_ = _res.v1;
}
lean_dec_ref(v___x_1727_);
if (v___y_1736_ == 0)
{
uint8_t v_tag_1737_; 
lean_dec(v___y_1735_);
v_tag_1737_ = 0;
struct lean_results_1 _res = {v___x_1731_, v_tag_1737_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1735_, v___y_1736_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___lam__0___boxed(lean_object* v___cmdStx_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_){
_start:
{
lean_object* v_res_1742_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances___lam__0(v___cmdStx_1738_, v___y_1739_, v___y_1740_);
v_res_1742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1742_, 0, _res.v0);
}
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1739_);
lean_dec(v___cmdStx_1738_);
return v_res_1742_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0(lean_object* v_opt_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_){
_start:
{
return l_Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0___redArg(v_opt_1751_, v___y_1753_);
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0___boxed(lean_object* v_opt_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_){
_start:
{
lean_object* v_res_1761_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__0(v_opt_1757_, v___y_1758_, v___y_1759_);
v_res_1761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1761_, 0, _res.v0);
}
lean_dec(v___y_1759_);
lean_dec_ref(v___y_1758_);
lean_dec_ref(v_opt_1757_);
return v_res_1761_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4(lean_object* v_00_u03b2_1762_, lean_object* v_m_1763_){
_start:
{
lean_object* v___x_1764_; 
v___x_1764_ = l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___redArg(v_m_1763_);
return v___x_1764_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4___boxed(lean_object* v_00_u03b2_1765_, lean_object* v_m_1766_){
_start:
{
lean_object* v_res_1767_; 
v_res_1767_ = l_Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4(v_00_u03b2_1765_, v_m_1766_);
lean_dec_ref(v_m_1766_);
return v_res_1767_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8(lean_object* v_kind_1768_, uint8_t v_a_1769_, uint8_t v_val_1770_, lean_object* v_as_1771_, lean_object* v_as_x27_1772_, lean_object* v_b_1773_, lean_object* v_a_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___redArg(v_kind_1768_, v_a_1769_, v_val_1770_, v_as_x27_1772_, v_b_1773_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8___boxed(lean_object* v_kind_1782_, lean_object* v_a_1783_, lean_object* v_val_1784_, lean_object* v_as_1785_, lean_object* v_as_x27_1786_, lean_object* v_b_1787_, lean_object* v_a_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_){
_start:
{
uint8_t v_a_25529__boxed_1794_; uint8_t v_val_25530__boxed_1795_; lean_object* v_res_1796_; 
v_a_25529__boxed_1794_ = lean_unbox(v_a_1783_);
v_val_25530__boxed_1795_ = lean_unbox(v_val_1784_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__8(v_kind_1782_, v_a_25529__boxed_1794_, v_val_25530__boxed_1795_, v_as_1785_, v_as_x27_1786_, v_b_1787_, v_a_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_);
v_res_1796_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1796_, 0, _res.v0);
}
lean_dec(v___y_1792_);
lean_dec_ref(v___y_1791_);
lean_dec(v___y_1790_);
lean_dec_ref(v___y_1789_);
lean_dec(v_as_x27_1786_);
lean_dec(v_as_1785_);
return v_res_1796_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4(lean_object* v_00_u03b2_1797_, lean_object* v_x_1798_, lean_object* v_x_1799_){
_start:
{
lean_object* v___x_1800_; 
v___x_1800_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4___redArg(v_x_1798_, v_x_1799_);
return v___x_1800_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4___boxed(lean_object* v_00_u03b2_1801_, lean_object* v_x_1802_, lean_object* v_x_1803_){
_start:
{
lean_object* v_res_1804_; 
v_res_1804_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4(v_00_u03b2_1801_, v_x_1802_, v_x_1803_);
lean_dec(v_x_1803_);
lean_dec_ref(v_x_1802_);
return v_res_1804_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5(lean_object* v_00_u03b2_1805_, lean_object* v_x_1806_, lean_object* v_x_1807_, lean_object* v_x_1808_){
_start:
{
lean_object* v___x_1809_; 
v___x_1809_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5___redArg(v_x_1806_, v_x_1807_, v_x_1808_);
return v___x_1809_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6(lean_object* v_00_u03c3_1810_, lean_object* v_00_u03b2_1811_, lean_object* v_map_1812_, lean_object* v_init_1813_, lean_object* v_f_1814_){
_start:
{
lean_object* v___x_1815_; 
v___x_1815_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___redArg(v_map_1812_, v_init_1813_, v_f_1814_);
return v___x_1815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6___boxed(lean_object* v_00_u03c3_1816_, lean_object* v_00_u03b2_1817_, lean_object* v_map_1818_, lean_object* v_init_1819_, lean_object* v_f_1820_){
_start:
{
lean_object* v_res_1821_; 
v_res_1821_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6(v_00_u03c3_1816_, v_00_u03b2_1817_, v_map_1818_, v_init_1819_, v_f_1820_);
lean_dec_ref(v_map_1818_);
return v_res_1821_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8(lean_object* v_00_u03c3_1822_, lean_object* v_00_u03b2_1823_, lean_object* v_map_1824_, lean_object* v_f_1825_, lean_object* v_init_1826_){
_start:
{
lean_object* v___x_1827_; 
v___x_1827_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8___redArg(v_map_1824_, v_f_1825_, v_init_1826_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8___boxed(lean_object* v_00_u03c3_1828_, lean_object* v_00_u03b2_1829_, lean_object* v_map_1830_, lean_object* v_f_1831_, lean_object* v_init_1832_){
_start:
{
lean_object* v_res_1833_; 
v_res_1833_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8(v_00_u03c3_1828_, v_00_u03b2_1829_, v_map_1830_, v_f_1831_, v_init_1832_);
lean_dec_ref(v_map_1830_);
return v_res_1833_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_1834_, lean_object* v_x_1835_, size_t v_x_1836_, lean_object* v_x_1837_){
_start:
{
lean_object* v___x_1838_; 
v___x_1838_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6___redArg(v_x_1835_, v_x_1836_, v_x_1837_);
return v___x_1838_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6___boxed(lean_object* v_00_u03b2_1839_, lean_object* v_x_1840_, lean_object* v_x_1841_, lean_object* v_x_1842_){
_start:
{
size_t v_x_25578__boxed_1843_; lean_object* v_res_1844_; 
v_x_25578__boxed_1843_ = lean_unbox_usize(v_x_1841_);
lean_dec(v_x_1841_);
v_res_1844_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6(v_00_u03b2_1839_, v_x_1840_, v_x_25578__boxed_1843_, v_x_1842_);
lean_dec(v_x_1842_);
lean_dec_ref(v_x_1840_);
return v_res_1844_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8(lean_object* v_00_u03b2_1845_, lean_object* v_x_1846_, size_t v_x_1847_, size_t v_x_1848_, lean_object* v_x_1849_, lean_object* v_x_1850_){
_start:
{
lean_object* v___x_1851_; 
v___x_1851_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___redArg(v_x_1846_, v_x_1847_, v_x_1848_, v_x_1849_, v_x_1850_);
return v___x_1851_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8___boxed(lean_object* v_00_u03b2_1852_, lean_object* v_x_1853_, lean_object* v_x_1854_, lean_object* v_x_1855_, lean_object* v_x_1856_, lean_object* v_x_1857_){
_start:
{
size_t v_x_25589__boxed_1858_; size_t v_x_25590__boxed_1859_; lean_object* v_res_1860_; 
v_x_25589__boxed_1858_ = lean_unbox_usize(v_x_1854_);
lean_dec(v_x_1854_);
v_x_25590__boxed_1859_ = lean_unbox_usize(v_x_1855_);
lean_dec(v_x_1855_);
v_res_1860_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8(v_00_u03b2_1852_, v_x_1853_, v_x_25589__boxed_1858_, v_x_25590__boxed_1859_, v_x_1856_, v_x_1857_);
return v_res_1860_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10___redArg(lean_object* v_map_1861_, lean_object* v_f_1862_, lean_object* v_init_1863_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23___redArg(v_f_1862_, v_map_1861_, v_init_1863_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10___redArg___boxed(lean_object* v_map_1866_, lean_object* v_f_1867_, lean_object* v_init_1868_){
_start:
{
lean_object* v_res_1869_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10___redArg(v_map_1866_, v_f_1867_, v_init_1868_);
v_res_1869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1869_, 0, _res.v0);
}
lean_dec_ref(v_map_1866_);
return v_res_1869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10(lean_object* v_00_u03c3_1870_, lean_object* v_00_u03c3_1871_, lean_object* v_00_u03b2_1872_, lean_object* v_map_1873_, lean_object* v_f_1874_, lean_object* v_init_1875_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23___redArg(v_f_1874_, v_map_1873_, v_init_1875_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10___boxed(lean_object* v_00_u03c3_1878_, lean_object* v_00_u03c3_1879_, lean_object* v_00_u03b2_1880_, lean_object* v_map_1881_, lean_object* v_f_1882_, lean_object* v_init_1883_){
_start:
{
lean_object* v_res_1884_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10(v_00_u03c3_1878_, v_00_u03c3_1879_, v_00_u03b2_1880_, v_map_1881_, v_f_1882_, v_init_1883_);
v_res_1884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1884_, 0, _res.v0);
}
lean_dec_ref(v_map_1881_);
return v_res_1884_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13___redArg(lean_object* v_map_1885_, lean_object* v_f_1886_, lean_object* v_init_1887_){
_start:
{
lean_object* v___x_1888_; 
v___x_1888_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26___redArg(v_f_1886_, v_map_1885_, v_init_1887_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13___redArg___boxed(lean_object* v_map_1889_, lean_object* v_f_1890_, lean_object* v_init_1891_){
_start:
{
lean_object* v_res_1892_; 
v_res_1892_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13___redArg(v_map_1889_, v_f_1890_, v_init_1891_);
lean_dec_ref(v_map_1889_);
return v_res_1892_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13(lean_object* v_00_u03c3_1893_, lean_object* v_00_u03b2_1894_, lean_object* v_map_1895_, lean_object* v_f_1896_, lean_object* v_init_1897_){
_start:
{
lean_object* v___x_1898_; 
v___x_1898_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26___redArg(v_f_1896_, v_map_1895_, v_init_1897_);
return v___x_1898_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13___boxed(lean_object* v_00_u03c3_1899_, lean_object* v_00_u03b2_1900_, lean_object* v_map_1901_, lean_object* v_f_1902_, lean_object* v_init_1903_){
_start:
{
lean_object* v_res_1904_; 
v_res_1904_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13(v_00_u03c3_1899_, v_00_u03b2_1900_, v_map_1901_, v_f_1902_, v_init_1903_);
lean_dec_ref(v_map_1901_);
return v_res_1904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29(lean_object* v_msgData_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___redArg(v_msgData_1905_, v___y_1907_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29___boxed(lean_object* v_msgData_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_){
_start:
{
lean_object* v_res_1915_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__9_spec__15_spec__20_spec__29(v_msgData_1911_, v___y_1912_, v___y_1913_);
v_res_1915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1915_, 0, _res.v0);
}
lean_dec(v___y_1913_);
lean_dec_ref(v___y_1912_);
return v_res_1915_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6_spec__16(lean_object* v_00_u03b2_1916_, lean_object* v_keys_1917_, lean_object* v_vals_1918_, lean_object* v_heq_1919_, lean_object* v_k_1920_, lean_object* v_miss_1921_, size_t v_i_1922_){
_start:
{
lean_object* v___x_1923_; 
v___x_1923_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6_spec__16___redArg(v_keys_1917_, v_vals_1918_, v_k_1920_, v_miss_1921_, v_i_1922_);
return v___x_1923_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6_spec__16___boxed(lean_object* v_00_u03b2_1924_, lean_object* v_keys_1925_, lean_object* v_vals_1926_, lean_object* v_heq_1927_, lean_object* v_k_1928_, lean_object* v_miss_1929_, lean_object* v_i_1930_){
_start:
{
size_t v_i_boxed_1931_; lean_object* v_res_1932_; 
v_i_boxed_1931_ = lean_unbox_usize(v_i_1930_);
lean_dec(v_i_1930_);
v_res_1932_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__4_spec__6_spec__16(v_00_u03b2_1924_, v_keys_1925_, v_vals_1926_, v_heq_1927_, v_k_1928_, v_miss_1929_, v_i_boxed_1931_);
lean_dec(v_miss_1929_);
lean_dec(v_k_1928_);
lean_dec_ref(v_vals_1926_);
lean_dec_ref(v_keys_1925_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__19(lean_object* v_00_u03b2_1933_, lean_object* v_n_1934_, lean_object* v_k_1935_, lean_object* v_v_1936_){
_start:
{
lean_object* v___x_1937_; 
v___x_1937_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__19___redArg(v_n_1934_, v_k_1935_, v_v_1936_);
return v___x_1937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__20(lean_object* v_00_u03b2_1938_, size_t v_depth_1939_, lean_object* v_keys_1940_, lean_object* v_vals_1941_, lean_object* v_heq_1942_, lean_object* v_i_1943_, lean_object* v_entries_1944_){
_start:
{
lean_object* v___x_1945_; 
v___x_1945_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__20___redArg(v_depth_1939_, v_keys_1940_, v_vals_1941_, v_i_1943_, v_entries_1944_);
return v___x_1945_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__20___boxed(lean_object* v_00_u03b2_1946_, lean_object* v_depth_1947_, lean_object* v_keys_1948_, lean_object* v_vals_1949_, lean_object* v_heq_1950_, lean_object* v_i_1951_, lean_object* v_entries_1952_){
_start:
{
size_t v_depth_boxed_1953_; lean_object* v_res_1954_; 
v_depth_boxed_1953_ = lean_unbox_usize(v_depth_1947_);
lean_dec(v_depth_1947_);
v_res_1954_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__20(v_00_u03b2_1946_, v_depth_boxed_1953_, v_keys_1948_, v_vals_1949_, v_heq_1950_, v_i_1951_, v_entries_1952_);
lean_dec_ref(v_vals_1949_);
lean_dec_ref(v_keys_1948_);
return v_res_1954_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23(lean_object* v_00_u03c3_1955_, lean_object* v_00_u03c3_1956_, lean_object* v_00_u03b1_1957_, lean_object* v_00_u03b2_1958_, lean_object* v_f_1959_, lean_object* v_x_1960_, lean_object* v_x_1961_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23___redArg(v_f_1959_, v_x_1960_, v_x_1961_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23___boxed(lean_object* v_00_u03c3_1964_, lean_object* v_00_u03c3_1965_, lean_object* v_00_u03b1_1966_, lean_object* v_00_u03b2_1967_, lean_object* v_f_1968_, lean_object* v_x_1969_, lean_object* v_x_1970_){
_start:
{
lean_object* v_res_1971_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23(v_00_u03c3_1964_, v_00_u03c3_1965_, v_00_u03b1_1966_, v_00_u03b2_1967_, v_f_1968_, v_x_1969_, v_x_1970_);
v_res_1971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1971_, 0, _res.v0);
}
lean_dec_ref(v_x_1969_);
return v_res_1971_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26(lean_object* v_00_u03c3_1972_, lean_object* v_00_u03b1_1973_, lean_object* v_00_u03b2_1974_, lean_object* v_f_1975_, lean_object* v_x_1976_, lean_object* v_x_1977_){
_start:
{
lean_object* v___x_1978_; 
v___x_1978_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26___redArg(v_f_1975_, v_x_1976_, v_x_1977_);
return v___x_1978_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26___boxed(lean_object* v_00_u03c3_1979_, lean_object* v_00_u03b1_1980_, lean_object* v_00_u03b2_1981_, lean_object* v_f_1982_, lean_object* v_x_1983_, lean_object* v_x_1984_){
_start:
{
lean_object* v_res_1985_; 
v_res_1985_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26(v_00_u03c3_1979_, v_00_u03b1_1980_, v_00_u03b2_1981_, v_f_1982_, v_x_1983_, v_x_1984_);
lean_dec_ref(v_x_1983_);
return v_res_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__19_spec__24(lean_object* v_00_u03b2_1986_, lean_object* v_x_1987_, lean_object* v_x_1988_, lean_object* v_x_1989_, lean_object* v_x_1990_){
_start:
{
lean_object* v___x_1991_; 
v___x_1991_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__5_spec__8_spec__19_spec__24___redArg(v_x_1987_, v_x_1988_, v_x_1989_, v_x_1990_);
return v___x_1991_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__28(lean_object* v_00_u03b1_1992_, lean_object* v_00_u03b2_1993_, lean_object* v_00_u03c3_1994_, lean_object* v_00_u03c3_1995_, lean_object* v_f_1996_, lean_object* v_as_1997_, size_t v_i_1998_, size_t v_stop_1999_, lean_object* v_b_2000_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__28___redArg(v_f_1996_, v_as_1997_, v_i_1998_, v_stop_1999_, v_b_2000_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__28___boxed(lean_object* v_00_u03b1_2003_, lean_object* v_00_u03b2_2004_, lean_object* v_00_u03c3_2005_, lean_object* v_00_u03c3_2006_, lean_object* v_f_2007_, lean_object* v_as_2008_, lean_object* v_i_2009_, lean_object* v_stop_2010_, lean_object* v_b_2011_){
_start:
{
size_t v_i_boxed_2012_; size_t v_stop_boxed_2013_; lean_object* v_res_2014_; 
v_i_boxed_2012_ = lean_unbox_usize(v_i_2009_);
lean_dec(v_i_2009_);
v_stop_boxed_2013_ = lean_unbox_usize(v_stop_2010_);
lean_dec(v_stop_2010_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__28(v_00_u03b1_2003_, v_00_u03b2_2004_, v_00_u03c3_2005_, v_00_u03c3_2006_, v_f_2007_, v_as_2008_, v_i_boxed_2012_, v_stop_boxed_2013_, v_b_2011_);
v_res_2014_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2014_, 0, _res.v0);
}
lean_dec_ref(v_as_2008_);
return v_res_2014_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__29(lean_object* v_00_u03c3_2015_, lean_object* v_00_u03c3_2016_, lean_object* v_00_u03b1_2017_, lean_object* v_00_u03b2_2018_, lean_object* v_f_2019_, lean_object* v_keys_2020_, lean_object* v_vals_2021_, lean_object* v_heq_2022_, lean_object* v_i_2023_, lean_object* v_acc_2024_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__29___redArg(v_f_2019_, v_keys_2020_, v_vals_2021_, v_i_2023_, v_acc_2024_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__29___boxed(lean_object* v_00_u03c3_2027_, lean_object* v_00_u03c3_2028_, lean_object* v_00_u03b1_2029_, lean_object* v_00_u03b2_2030_, lean_object* v_f_2031_, lean_object* v_keys_2032_, lean_object* v_vals_2033_, lean_object* v_heq_2034_, lean_object* v_i_2035_, lean_object* v_acc_2036_){
_start:
{
lean_object* v_res_2037_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_subCounters___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__3_spec__6_spec__10_spec__23_spec__29(v_00_u03c3_2027_, v_00_u03c3_2028_, v_00_u03b1_2029_, v_00_u03b2_2030_, v_f_2031_, v_keys_2032_, v_vals_2033_, v_heq_2034_, v_i_2035_, v_acc_2036_);
v_res_2037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2037_, 0, _res.v0);
}
lean_dec_ref(v_vals_2033_);
lean_dec_ref(v_keys_2032_);
return v_res_2037_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__32(lean_object* v_00_u03b1_2038_, lean_object* v_00_u03b2_2039_, lean_object* v_00_u03c3_2040_, lean_object* v_f_2041_, lean_object* v_as_2042_, size_t v_i_2043_, size_t v_stop_2044_, lean_object* v_b_2045_){
_start:
{
lean_object* v___x_2046_; 
v___x_2046_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__32___redArg(v_f_2041_, v_as_2042_, v_i_2043_, v_stop_2044_, v_b_2045_);
return v___x_2046_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__32___boxed(lean_object* v_00_u03b1_2047_, lean_object* v_00_u03b2_2048_, lean_object* v_00_u03c3_2049_, lean_object* v_f_2050_, lean_object* v_as_2051_, lean_object* v_i_2052_, lean_object* v_stop_2053_, lean_object* v_b_2054_){
_start:
{
size_t v_i_boxed_2055_; size_t v_stop_boxed_2056_; lean_object* v_res_2057_; 
v_i_boxed_2055_ = lean_unbox_usize(v_i_2052_);
lean_dec(v_i_2052_);
v_stop_boxed_2056_ = lean_unbox_usize(v_stop_2053_);
lean_dec(v_stop_2053_);
v_res_2057_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__32(v_00_u03b1_2047_, v_00_u03b2_2048_, v_00_u03c3_2049_, v_f_2050_, v_as_2051_, v_i_boxed_2055_, v_stop_boxed_2056_, v_b_2054_);
lean_dec_ref(v_as_2051_);
return v_res_2057_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__33(lean_object* v_00_u03c3_2058_, lean_object* v_00_u03b1_2059_, lean_object* v_00_u03b2_2060_, lean_object* v_f_2061_, lean_object* v_keys_2062_, lean_object* v_vals_2063_, lean_object* v_heq_2064_, lean_object* v_i_2065_, lean_object* v_acc_2066_){
_start:
{
lean_object* v___x_2067_; 
v___x_2067_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__33___redArg(v_f_2061_, v_keys_2062_, v_vals_2063_, v_i_2065_, v_acc_2066_);
return v___x_2067_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__33___boxed(lean_object* v_00_u03c3_2068_, lean_object* v_00_u03b1_2069_, lean_object* v_00_u03b2_2070_, lean_object* v_f_2071_, lean_object* v_keys_2072_, lean_object* v_vals_2073_, lean_object* v_heq_2074_, lean_object* v_i_2075_, lean_object* v_acc_2076_){
_start:
{
lean_object* v_res_2077_; 
v_res_2077_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00__private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances_spec__4_spec__8_spec__13_spec__26_spec__33(v_00_u03c3_2068_, v_00_u03b1_2069_, v_00_u03b2_2070_, v_f_2071_, v_keys_2072_, v_vals_2073_, v_heq_2074_, v_i_2075_, v_acc_2076_);
lean_dec_ref(v_vals_2073_);
lean_dec_ref(v_keys_2072_);
return v_res_2077_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_490307252____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2079_; 
v___x_2079_ = ((lean_object*)(l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_tacticCheckInstances));
return l_Lean_Elab_Command_addLinter(v___x_2079_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_490307252____hygCtx___hyg_2____boxed(lean_object* v_a_2082_){
_start:
{
lean_object* v_res_2083_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_490307252____hygCtx___hyg_2_();
v_res_2083_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2083_, 0, _res.v0);
}
return v_res_2083_;
}
}
lean_object* runtime_initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Diagnostics(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Linter_TacticTypeCheck(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Diagnostics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_2385551297____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_linter_tacticCheckInstances = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_linter_tacticCheckInstances);
lean_dec_ref(res);
res = l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_initFn_00___x40_Lean_Linter_TacticTypeCheck_490307252____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Linter_TacticTypeCheck(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* initialize_Lean_Linter_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* initialize_Lean_Meta_Diagnostics(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Linter_TacticTypeCheck(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Diagnostics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_TacticTypeCheck(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Linter_TacticTypeCheck(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Linter_TacticTypeCheck(builtin);
}
#ifdef __cplusplus
}
#endif
