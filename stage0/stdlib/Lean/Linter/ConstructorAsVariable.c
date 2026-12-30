// Lean compiler output
// Module: Lean.Linter.ConstructorAsVariable
// Imports: public import Lean.Elab.Command public import Lean.Linter.Util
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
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
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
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
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Syntax_instBEqRange_beq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Elab_Info_range_x3f(lean_object*);
uint64_t l_Lean_Syntax_instHashableRange_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
lean_object* l_Lean_Elab_Info_stx(lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* lean_local_ctx_find(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_Range_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
struct lean_results_1 l_Lean_Meta_whnfR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_TermInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn_x27(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_Meta_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
extern lean_object* l_Lean_Linter_linterMessageTag;
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_addLinter(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "constructorNameAsVariable"};
static const lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(145, 93, 54, 211, 83, 91, 108, 28)}};
static const lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 85, .m_capacity = 85, .m_length = 84, .m_data = "enable the linter that warns when bound variable names are nullary constructor names"};
static const lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linter"};
static const lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(53, 243, 121, 207, 53, 172, 203, 87)}};
static const lean_ctor_object l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(170, 65, 101, 89, 237, 205, 227, 46)}};
static const lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_linter_constructorNameAsVariable;
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Linter_constructorNameAsVariable___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_constructorNameAsVariable___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_constructorNameAsVariable_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_constructorNameAsVariable_spec__12___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_constructorNameAsVariable_spec__13(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_constructorNameAsVariable_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_instMonadCommandElabM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_instMonadCommandElabM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "unexpected context-free info tree node"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__2 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__2_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM'.go"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__1 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__1_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Elab.InfoTree.Util"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__0 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__3;
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Local variable '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "' resembles constructor '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "' - "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "write '."};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "' (with a dot) or '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__8_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "' to use the constructor."};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__10_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0;
static lean_once_cell_t l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_constructorNameAsVariable___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_constructorNameAsVariable___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Linter_constructorNameAsVariable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_constructorNameAsVariable___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Linter_constructorNameAsVariable___closed__0 = (const lean_object*)&l_Lean_Linter_constructorNameAsVariable___closed__0_value;
static const lean_closure_object l_Lean_Linter_constructorNameAsVariable___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_constructorNameAsVariable___lam__1___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Linter_constructorNameAsVariable___closed__0_value)} };
static const lean_object* l_Lean_Linter_constructorNameAsVariable___closed__1 = (const lean_object*)&l_Lean_Linter_constructorNameAsVariable___closed__1_value;
static const lean_ctor_object l_Lean_Linter_constructorNameAsVariable___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Linter_constructorNameAsVariable___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_constructorNameAsVariable___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l_Lean_Linter_constructorNameAsVariable___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_constructorNameAsVariable___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(235, 75, 81, 128, 80, 183, 232, 251)}};
static const lean_object* l_Lean_Linter_constructorNameAsVariable___closed__2 = (const lean_object*)&l_Lean_Linter_constructorNameAsVariable___closed__2_value;
static const lean_ctor_object l_Lean_Linter_constructorNameAsVariable___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Linter_constructorNameAsVariable___closed__1_value),((lean_object*)&l_Lean_Linter_constructorNameAsVariable___closed__2_value)}};
static const lean_object* l_Lean_Linter_constructorNameAsVariable___closed__3 = (const lean_object*)&l_Lean_Linter_constructorNameAsVariable___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_constructorNameAsVariable = (const lean_object*)&l_Lean_Linter_constructorNameAsVariable___closed__3_value;
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_40_ = ((lean_object*)(l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_));
v___x_41_ = ((lean_object*)(l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_));
v___x_42_ = ((lean_object*)(l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__spec__0(v___x_40_, v___x_41_, v___x_42_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4____boxed(lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_();
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
return v_res_46_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_47_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_48_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_47_);
return v___x_48_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(lean_object* v_o_49_, lean_object* v___y_50_){
_start:
{
lean_object* v___x_52_; lean_object* v_env_53_; lean_object* v___x_54_; lean_object* v_toEnvExtension_55_; lean_object* v_asyncMode_56_; lean_object* v___x_57_; uint8_t v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v_state_61_; lean_object* v_merged_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_70_; 
v___x_52_ = lean_st_ref_get(v___y_50_);
v_env_53_ = lean_ctor_get(v___x_52_, 0);
lean_inc_ref(v_env_53_);
lean_dec(v___x_52_);
v___x_54_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_55_ = lean_ctor_get(v___x_54_, 0);
v_asyncMode_56_ = lean_ctor_get(v_toEnvExtension_55_, 2);
v___x_57_ = lean_box(0);
v___x_58_ = 0;
v___x_59_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___closed__0);
v___x_60_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_59_, v_toEnvExtension_55_, v_env_53_, v_asyncMode_56_, v___x_57_, v___x_58_);
lean_dec_ref(v_env_53_);
v_state_61_ = lean_ctor_get(v___x_60_, 1);
lean_inc(v_state_61_);
lean_dec(v___x_60_);
v_merged_62_ = lean_ctor_get(v_state_61_, 0);
v_isSharedCheck_70_ = !lean_is_exclusive(v_state_61_);
if (v_isSharedCheck_70_ == 0)
{
lean_object* v_unused_71_; 
v_unused_71_ = lean_ctor_get(v_state_61_, 1);
lean_dec(v_unused_71_);
v___x_64_ = v_state_61_;
v_isShared_65_ = v_isSharedCheck_70_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_merged_62_);
lean_dec(v_state_61_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_70_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
lean_object* v___x_67_; 
if (v_isShared_65_ == 0)
{
lean_ctor_set(v___x_64_, 1, v_merged_62_);
lean_ctor_set(v___x_64_, 0, v_o_49_);
v___x_67_ = v___x_64_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_69_; 
v_reuseFailAlloc_69_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_69_, 0, v_o_49_);
lean_ctor_set(v_reuseFailAlloc_69_, 1, v_merged_62_);
v___x_67_ = v_reuseFailAlloc_69_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
uint8_t v_tag_68_; 
v_tag_68_ = 0;
struct lean_results_1 _res = {v___x_67_, v_tag_68_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___boxed(lean_object* v_o_72_, lean_object* v___y_73_, lean_object* v___y_74_){
_start:
{
lean_object* v_res_75_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(v_o_72_, v___y_73_);
v_res_75_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_75_, 0, _res.v0);
}
lean_dec(v___y_73_);
return v_res_75_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2(lean_object* v_o_76_, lean_object* v___y_77_, lean_object* v___y_78_){
_start:
{
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(v_o_76_, v___y_78_);
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___boxed(lean_object* v_o_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_){
_start:
{
lean_object* v_res_86_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2(v_o_82_, v___y_83_, v___y_84_);
v_res_86_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_86_, 0, _res.v0);
}
lean_dec(v___y_84_);
lean_dec_ref(v___y_83_);
return v_res_86_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg(lean_object* v_e_87_, lean_object* v___y_88_){
_start:
{
uint8_t v___x_90_; 
v___x_90_ = l_Lean_Expr_hasMVar(v_e_87_);
if (v___x_90_ == 0)
{
uint8_t v_tag_91_; 
v_tag_91_ = 0;
struct lean_results_1 _res = {v_e_87_, v_tag_91_};
return _res;
}
else
{
lean_object* v___x_92_; lean_object* v_mctx_93_; lean_object* v___x_94_; lean_object* v_fst_95_; lean_object* v_snd_96_; lean_object* v___x_97_; lean_object* v_cache_98_; lean_object* v_zetaDeltaFVarIds_99_; lean_object* v_postponed_100_; lean_object* v_diag_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_110_; 
v___x_92_ = lean_st_ref_get(v___y_88_);
v_mctx_93_ = lean_ctor_get(v___x_92_, 0);
lean_inc_ref(v_mctx_93_);
lean_dec(v___x_92_);
v___x_94_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_87_, v_mctx_93_);
v_fst_95_ = lean_ctor_get(v___x_94_, 0);
lean_inc(v_fst_95_);
v_snd_96_ = lean_ctor_get(v___x_94_, 1);
lean_inc(v_snd_96_);
lean_dec_ref(v___x_94_);
v___x_97_ = lean_st_ref_take(v___y_88_);
v_cache_98_ = lean_ctor_get(v___x_97_, 1);
v_zetaDeltaFVarIds_99_ = lean_ctor_get(v___x_97_, 2);
v_postponed_100_ = lean_ctor_get(v___x_97_, 3);
v_diag_101_ = lean_ctor_get(v___x_97_, 4);
v_isSharedCheck_110_ = !lean_is_exclusive(v___x_97_);
if (v_isSharedCheck_110_ == 0)
{
lean_object* v_unused_111_; 
v_unused_111_ = lean_ctor_get(v___x_97_, 0);
lean_dec(v_unused_111_);
v___x_103_ = v___x_97_;
v_isShared_104_ = v_isSharedCheck_110_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_diag_101_);
lean_inc(v_postponed_100_);
lean_inc(v_zetaDeltaFVarIds_99_);
lean_inc(v_cache_98_);
lean_dec(v___x_97_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_110_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v___x_106_; 
if (v_isShared_104_ == 0)
{
lean_ctor_set(v___x_103_, 0, v_snd_96_);
v___x_106_ = v___x_103_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_109_; 
v_reuseFailAlloc_109_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_109_, 0, v_snd_96_);
lean_ctor_set(v_reuseFailAlloc_109_, 1, v_cache_98_);
lean_ctor_set(v_reuseFailAlloc_109_, 2, v_zetaDeltaFVarIds_99_);
lean_ctor_set(v_reuseFailAlloc_109_, 3, v_postponed_100_);
lean_ctor_set(v_reuseFailAlloc_109_, 4, v_diag_101_);
v___x_106_ = v_reuseFailAlloc_109_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
lean_object* v___x_107_; uint8_t v_tag_108_; 
v___x_107_ = lean_st_ref_put(v___y_88_, v___x_106_);
v_tag_108_ = 0;
struct lean_results_1 _res = {v_fst_95_, v_tag_108_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg___boxed(lean_object* v_e_112_, lean_object* v___y_113_, lean_object* v___y_114_){
_start:
{
lean_object* v_res_115_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg(v_e_112_, v___y_113_);
v_res_115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_115_, 0, _res.v0);
}
lean_dec(v___y_113_);
return v_res_115_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4(lean_object* v_e_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg(v_e_116_, v___y_118_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___boxed(lean_object* v_e_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4(v_e_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
lean_dec(v___y_128_);
lean_dec_ref(v___y_127_);
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
return v_res_130_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_constructorNameAsVariable___lam__0(lean_object* v_x1_131_, lean_object* v_x2_132_){
_start:
{
lean_object* v_fst_133_; lean_object* v_fst_134_; lean_object* v_start_135_; lean_object* v_start_136_; uint8_t v___x_137_; 
v_fst_133_ = lean_ctor_get(v_x1_131_, 0);
v_fst_134_ = lean_ctor_get(v_x2_132_, 0);
v_start_135_ = lean_ctor_get(v_fst_133_, 0);
v_start_136_ = lean_ctor_get(v_fst_134_, 0);
v___x_137_ = lean_nat_dec_lt(v_start_135_, v_start_136_);
return v___x_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_constructorNameAsVariable___lam__0___boxed(lean_object* v_x1_138_, lean_object* v_x2_139_){
_start:
{
uint8_t v_res_140_; lean_object* v_r_141_; 
v_res_140_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v_x1_138_, v_x2_139_);
lean_dec_ref(v_x2_139_);
lean_dec_ref(v_x1_138_);
v_r_141_ = lean_box(v_res_140_);
return v_r_141_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_constructorNameAsVariable_spec__12(lean_object* v_x_142_, lean_object* v_x_143_){
_start:
{
if (!lean_is_scalar(v_x_143_))
{
lean_object* v_key_144_; lean_object* v_value_145_; lean_object* v_tail_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v_key_144_ = lean_ctor_get(v_x_143_, 0);
v_value_145_ = lean_ctor_get(v_x_143_, 1);
v_tail_146_ = lean_ctor_get(v_x_143_, 2);
lean_inc(v_value_145_);
lean_inc(v_key_144_);
v___x_147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_147_, 0, v_key_144_);
lean_ctor_set(v___x_147_, 1, v_value_145_);
v___x_148_ = lean_array_push(v_x_142_, v___x_147_);
v_x_142_ = v___x_148_;
v_x_143_ = v_tail_146_;
goto _start;
}
else
{
return v_x_142_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_constructorNameAsVariable_spec__12___boxed(lean_object* v_x_150_, lean_object* v_x_151_){
_start:
{
lean_object* v_res_152_; 
v_res_152_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_constructorNameAsVariable_spec__12(v_x_150_, v_x_151_);
lean_dec(v_x_151_);
return v_res_152_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_constructorNameAsVariable_spec__13(lean_object* v_as_153_, size_t v_i_154_, size_t v_stop_155_, lean_object* v_b_156_){
_start:
{
uint8_t v___x_157_; 
v___x_157_ = lean_usize_dec_eq(v_i_154_, v_stop_155_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; lean_object* v___x_159_; size_t v___x_160_; size_t v___x_161_; 
v___x_158_ = lean_array_uget_borrowed(v_as_153_, v_i_154_);
v___x_159_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_constructorNameAsVariable_spec__12(v_b_156_, v___x_158_);
v___x_160_ = ((size_t)1ULL);
v___x_161_ = lean_usize_add(v_i_154_, v___x_160_);
v_i_154_ = v___x_161_;
v_b_156_ = v___x_159_;
goto _start;
}
else
{
return v_b_156_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_constructorNameAsVariable_spec__13___boxed(lean_object* v_as_163_, lean_object* v_i_164_, lean_object* v_stop_165_, lean_object* v_b_166_){
_start:
{
size_t v_i_boxed_167_; size_t v_stop_boxed_168_; lean_object* v_res_169_; 
v_i_boxed_167_ = lean_unbox_usize(v_i_164_);
lean_dec(v_i_164_);
v_stop_boxed_168_ = lean_unbox_usize(v_stop_165_);
lean_dec(v_stop_165_);
v_res_169_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_constructorNameAsVariable_spec__13(v_as_163_, v_i_boxed_167_, v_stop_boxed_168_, v_b_166_);
lean_dec_ref(v_as_163_);
return v_res_169_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__0(void){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = l_instMonadEIO___redArg();
return v___x_170_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10(lean_object* v_msg_173_, lean_object* v___y_174_, lean_object* v___y_175_){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v_toApplicative_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_210_; 
v___x_177_ = lean_obj_once(&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__0, &l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__0_once, _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__0);
v___x_178_ = l_StateRefT_x27_instMonad___redArg(v___x_177_);
v_toApplicative_179_ = lean_ctor_get(v___x_178_, 0);
v_isSharedCheck_210_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_210_ == 0)
{
lean_object* v_unused_211_; 
v_unused_211_ = lean_ctor_get(v___x_178_, 1);
lean_dec(v_unused_211_);
v___x_181_ = v___x_178_;
v_isShared_182_ = v_isSharedCheck_210_;
goto v_resetjp_180_;
}
else
{
lean_inc(v_toApplicative_179_);
lean_dec(v___x_178_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_210_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
lean_object* v_toFunctor_183_; lean_object* v_toSeq_184_; lean_object* v_toSeqLeft_185_; lean_object* v_toSeqRight_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_208_; 
v_toFunctor_183_ = lean_ctor_get(v_toApplicative_179_, 0);
v_toSeq_184_ = lean_ctor_get(v_toApplicative_179_, 2);
v_toSeqLeft_185_ = lean_ctor_get(v_toApplicative_179_, 3);
v_toSeqRight_186_ = lean_ctor_get(v_toApplicative_179_, 4);
v_isSharedCheck_208_ = !lean_is_exclusive(v_toApplicative_179_);
if (v_isSharedCheck_208_ == 0)
{
lean_object* v_unused_209_; 
v_unused_209_ = lean_ctor_get(v_toApplicative_179_, 1);
lean_dec(v_unused_209_);
v___x_188_ = v_toApplicative_179_;
v_isShared_189_ = v_isSharedCheck_208_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_toSeqRight_186_);
lean_inc(v_toSeqLeft_185_);
lean_inc(v_toSeq_184_);
lean_inc(v_toFunctor_183_);
lean_dec(v_toApplicative_179_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_208_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v___f_190_; lean_object* v___f_191_; lean_object* v___f_192_; lean_object* v___f_193_; lean_object* v___x_194_; lean_object* v___f_195_; lean_object* v___f_196_; lean_object* v___f_197_; lean_object* v___x_199_; 
v___f_190_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__1));
v___f_191_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__2));
lean_inc_ref(v_toFunctor_183_);
v___f_192_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_192_, 0, v_toFunctor_183_);
v___f_193_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_193_, 0, v_toFunctor_183_);
v___x_194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_194_, 0, v___f_192_);
lean_ctor_set(v___x_194_, 1, v___f_193_);
v___f_195_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_195_, 0, v_toSeqRight_186_);
v___f_196_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_196_, 0, v_toSeqLeft_185_);
v___f_197_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_197_, 0, v_toSeq_184_);
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 4, v___f_195_);
lean_ctor_set(v___x_188_, 3, v___f_196_);
lean_ctor_set(v___x_188_, 2, v___f_197_);
lean_ctor_set(v___x_188_, 1, v___f_190_);
lean_ctor_set(v___x_188_, 0, v___x_194_);
v___x_199_ = v___x_188_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_207_, 1, v___f_190_);
lean_ctor_set(v_reuseFailAlloc_207_, 2, v___f_197_);
lean_ctor_set(v_reuseFailAlloc_207_, 3, v___f_196_);
lean_ctor_set(v_reuseFailAlloc_207_, 4, v___f_195_);
v___x_199_ = v_reuseFailAlloc_207_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_201_; 
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 1, v___f_191_);
lean_ctor_set(v___x_181_, 0, v___x_199_);
v___x_201_ = v___x_181_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_199_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v___f_191_);
v___x_201_ = v_reuseFailAlloc_206_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_15436__overap_204_; lean_object* v___x_205_; 
v___x_202_ = lean_box(0);
v___x_203_ = l_instInhabitedOfMonad___redArg(v___x_201_, v___x_202_);
v___x_15436__overap_204_ = lean_panic_fn_borrowed(v___x_203_, v_msg_173_);
lean_dec(v___x_203_);
lean_inc(v___y_175_);
lean_inc_ref(v___y_174_);
v___x_205_ = lean_apply_3(v___x_15436__overap_204_, v___y_174_, v___y_175_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_205_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_205_);
lean_dec_ref(v___x_205_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___boxed(lean_object* v_msg_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_){
_start:
{
lean_object* v_res_216_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10(v_msg_212_, v___y_213_, v___y_214_);
v_res_216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_216_, 0, _res.v0);
}
lean_dec(v___y_214_);
lean_dec_ref(v___y_213_);
return v_res_216_;
}
}
static lean_object* _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__3(void){
_start:
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_220_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__2));
v___x_221_ = lean_unsigned_to_nat(23u);
v___x_222_ = lean_unsigned_to_nat(81u);
v___x_223_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__1));
v___x_224_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__0));
v___x_225_ = l_mkPanicMessageWithDecl(v___x_224_, v___x_223_, v___x_222_, v___x_221_, v___x_220_);
return v___x_225_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___closed__0(void){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21(lean_object* v_preNode_227_, lean_object* v_postNode_228_, lean_object* v___x_229_, lean_object* v_x_230_, lean_object* v___y_231_, lean_object* v___y_232_){
_start:
{
if (lean_ptr_tag(v_x_230_) == 0)
{
lean_object* v_cs_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v___x_238_; 
v_cs_234_ = lean_ctor_get(v_x_230_, 0);
v___x_235_ = lean_unsigned_to_nat(0u);
v___x_236_ = lean_array_get_size(v_cs_234_);
v___x_237_ = lean_box(0);
v___x_238_ = lean_nat_dec_lt(v___x_235_, v___x_236_);
if (v___x_238_ == 0)
{
uint8_t v_tag_239_; 
lean_dec(v___x_229_);
lean_dec_ref(v_postNode_228_);
lean_dec_ref(v_preNode_227_);
v_tag_239_ = 0;
struct lean_results_1 _res = {v___x_237_, v_tag_239_};
return _res;
}
else
{
size_t v___x_240_; size_t v___x_241_; 
v___x_240_ = ((size_t)0ULL);
v___x_241_ = lean_usize_of_nat(v___x_236_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22(v_preNode_227_, v_postNode_228_, v___x_229_, v_cs_234_, v___x_240_, v___x_241_, v___x_237_, v___y_231_, v___y_232_);
}
}
else
{
lean_object* v_vs_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v_vs_244_ = lean_ctor_get(v_x_230_, 0);
v___x_245_ = lean_unsigned_to_nat(0u);
v___x_246_ = lean_array_get_size(v_vs_244_);
v___x_247_ = lean_box(0);
v___x_248_ = lean_nat_dec_lt(v___x_245_, v___x_246_);
if (v___x_248_ == 0)
{
uint8_t v_tag_249_; 
lean_dec(v___x_229_);
lean_dec_ref(v_postNode_228_);
lean_dec_ref(v_preNode_227_);
v_tag_249_ = 0;
struct lean_results_1 _res = {v___x_247_, v_tag_249_};
return _res;
}
else
{
size_t v___x_250_; size_t v___x_251_; 
v___x_250_ = ((size_t)0ULL);
v___x_251_ = lean_usize_of_nat(v___x_246_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(v_preNode_227_, v_postNode_228_, v___x_229_, v_vs_244_, v___x_250_, v___x_251_, v___x_247_, v___y_231_, v___y_232_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22(lean_object* v_preNode_254_, lean_object* v_postNode_255_, lean_object* v___x_256_, lean_object* v_as_257_, size_t v_i_258_, size_t v_stop_259_, lean_object* v_b_260_, lean_object* v___y_261_, lean_object* v___y_262_){
_start:
{
uint8_t v___x_264_; 
v___x_264_ = lean_usize_dec_eq(v_i_258_, v_stop_259_);
if (v___x_264_ == 0)
{
lean_object* v___x_265_; lean_object* v___y_266_; uint8_t v___y_267_; 
v___x_265_ = lean_array_uget_borrowed(v_as_257_, v_i_258_);
lean_inc(v___x_256_);
lean_inc_ref(v_postNode_255_);
lean_inc_ref(v_preNode_254_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21(v_preNode_254_, v_postNode_255_, v___x_256_, v___x_265_, v___y_261_, v___y_262_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
size_t v___x_268_; size_t v___x_269_; 
v___x_268_ = ((size_t)1ULL);
v___x_269_ = lean_usize_add(v_i_258_, v___x_268_);
v_i_258_ = v___x_269_;
v_b_260_ = v___y_266_;
goto _start;
}
else
{
lean_dec(v___x_256_);
lean_dec_ref(v_postNode_255_);
lean_dec_ref(v_preNode_254_);
struct lean_results_1 _res = {v___y_266_, v___y_267_};
return _res;
}
}
else
{
uint8_t v_tag_272_; 
lean_dec(v___x_256_);
lean_dec_ref(v_postNode_255_);
lean_dec_ref(v_preNode_254_);
v_tag_272_ = 0;
struct lean_results_1 _res = {v_b_260_, v_tag_272_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13(lean_object* v_preNode_273_, lean_object* v_postNode_274_, lean_object* v___x_275_, lean_object* v_x_276_, size_t v_x_277_, size_t v_x_278_, lean_object* v___y_279_, lean_object* v___y_280_){
_start:
{
if (lean_ptr_tag(v_x_276_) == 0)
{
lean_object* v_cs_282_; lean_object* v___x_283_; size_t v___x_284_; lean_object* v_j_285_; lean_object* v___x_286_; size_t v___x_287_; size_t v___x_288_; size_t v___x_289_; size_t v___x_290_; size_t v___x_291_; size_t v___x_292_; lean_object* v___y_293_; uint8_t v___y_294_; 
v_cs_282_ = lean_ctor_get(v_x_276_, 0);
v___x_283_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___closed__0);
v___x_284_ = lean_usize_shift_right(v_x_277_, v_x_278_);
v_j_285_ = lean_usize_to_nat(v___x_284_);
v___x_286_ = lean_array_get_borrowed(v___x_283_, v_cs_282_, v_j_285_);
v___x_287_ = ((size_t)1ULL);
v___x_288_ = lean_usize_shift_left(v___x_287_, v_x_278_);
v___x_289_ = lean_usize_sub(v___x_288_, v___x_287_);
v___x_290_ = lean_usize_land(v_x_277_, v___x_289_);
v___x_291_ = ((size_t)5ULL);
v___x_292_ = lean_usize_sub(v_x_278_, v___x_291_);
lean_inc(v___x_275_);
lean_inc_ref(v_postNode_274_);
lean_inc_ref(v_preNode_273_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13(v_preNode_273_, v_postNode_274_, v___x_275_, v___x_286_, v___x_290_, v___x_292_, v___y_279_, v___y_280_);
v___y_293_ = _res.v0;
v___y_294_ = _res.v1;
}
if (v___y_294_ == 0)
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; uint8_t v___x_299_; 
lean_dec(v___y_293_);
v___x_295_ = lean_unsigned_to_nat(1u);
v___x_296_ = lean_nat_add(v_j_285_, v___x_295_);
lean_dec(v_j_285_);
v___x_297_ = lean_array_get_size(v_cs_282_);
v___x_298_ = lean_box(0);
v___x_299_ = lean_nat_dec_lt(v___x_296_, v___x_297_);
if (v___x_299_ == 0)
{
uint8_t v_tag_300_; 
lean_dec(v___x_296_);
lean_dec(v___x_275_);
lean_dec_ref(v_postNode_274_);
lean_dec_ref(v_preNode_273_);
v_tag_300_ = 0;
struct lean_results_1 _res = {v___x_298_, v_tag_300_};
return _res;
}
else
{
size_t v___x_301_; size_t v___x_302_; 
v___x_301_ = lean_usize_of_nat(v___x_296_);
lean_dec(v___x_296_);
v___x_302_ = lean_usize_of_nat(v___x_297_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22(v_preNode_273_, v_postNode_274_, v___x_275_, v_cs_282_, v___x_301_, v___x_302_, v___x_298_, v___y_279_, v___y_280_);
}
}
else
{
lean_dec(v_j_285_);
lean_dec(v___x_275_);
lean_dec_ref(v_postNode_274_);
lean_dec_ref(v_preNode_273_);
struct lean_results_1 _res = {v___y_293_, v___y_294_};
return _res;
}
}
else
{
lean_object* v_vs_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; uint8_t v___x_309_; 
v_vs_305_ = lean_ctor_get(v_x_276_, 0);
v___x_306_ = lean_usize_to_nat(v_x_277_);
v___x_307_ = lean_array_get_size(v_vs_305_);
v___x_308_ = lean_box(0);
v___x_309_ = lean_nat_dec_lt(v___x_306_, v___x_307_);
if (v___x_309_ == 0)
{
uint8_t v_tag_310_; 
lean_dec(v___x_306_);
lean_dec(v___x_275_);
lean_dec_ref(v_postNode_274_);
lean_dec_ref(v_preNode_273_);
v_tag_310_ = 0;
struct lean_results_1 _res = {v___x_308_, v_tag_310_};
return _res;
}
else
{
size_t v___x_311_; size_t v___x_312_; 
v___x_311_ = lean_usize_of_nat(v___x_306_);
lean_dec(v___x_306_);
v___x_312_ = lean_usize_of_nat(v___x_307_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(v_preNode_273_, v_postNode_274_, v___x_275_, v_vs_305_, v___x_311_, v___x_312_, v___x_308_, v___y_279_, v___y_280_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__15(lean_object* v_preNode_315_, lean_object* v_postNode_316_, lean_object* v___x_317_, lean_object* v_t_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
lean_object* v_root_322_; lean_object* v_tail_323_; lean_object* v___y_324_; uint8_t v___y_325_; 
v_root_322_ = lean_ctor_get(v_t_318_, 0);
v_tail_323_ = lean_ctor_get(v_t_318_, 1);
lean_inc(v___x_317_);
lean_inc_ref(v_postNode_316_);
lean_inc_ref(v_preNode_315_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21(v_preNode_315_, v_postNode_316_, v___x_317_, v_root_322_, v___y_319_, v___y_320_);
v___y_324_ = _res.v0;
v___y_325_ = _res.v1;
}
if (v___y_325_ == 0)
{
lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; uint8_t v___x_329_; 
lean_dec(v___y_324_);
v___x_326_ = lean_unsigned_to_nat(0u);
v___x_327_ = lean_array_get_size(v_tail_323_);
v___x_328_ = lean_box(0);
v___x_329_ = lean_nat_dec_lt(v___x_326_, v___x_327_);
if (v___x_329_ == 0)
{
uint8_t v_tag_330_; 
lean_dec(v___x_317_);
lean_dec_ref(v_postNode_316_);
lean_dec_ref(v_preNode_315_);
v_tag_330_ = 0;
struct lean_results_1 _res = {v___x_328_, v_tag_330_};
return _res;
}
else
{
size_t v___x_331_; size_t v___x_332_; 
v___x_331_ = ((size_t)0ULL);
v___x_332_ = lean_usize_of_nat(v___x_327_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(v_preNode_315_, v_postNode_316_, v___x_317_, v_tail_323_, v___x_331_, v___x_332_, v___x_328_, v___y_319_, v___y_320_);
}
}
else
{
lean_dec(v___x_317_);
lean_dec_ref(v_postNode_316_);
lean_dec_ref(v_preNode_315_);
struct lean_results_1 _res = {v___y_324_, v___y_325_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11(lean_object* v_preNode_335_, lean_object* v_postNode_336_, lean_object* v___x_337_, lean_object* v_t_338_, lean_object* v_start_339_, lean_object* v___y_340_, lean_object* v___y_341_){
_start:
{
lean_object* v___x_343_; uint8_t v___x_344_; 
v___x_343_ = lean_unsigned_to_nat(0u);
v___x_344_ = lean_nat_dec_eq(v_start_339_, v___x_343_);
if (v___x_344_ == 0)
{
lean_object* v_root_345_; lean_object* v_tail_346_; size_t v_shift_347_; lean_object* v_tailOff_348_; uint8_t v___x_349_; 
v_root_345_ = lean_ctor_get(v_t_338_, 0);
v_tail_346_ = lean_ctor_get(v_t_338_, 1);
v_shift_347_ = lean_ctor_get_usize(v_t_338_, 4);
v_tailOff_348_ = lean_ctor_get(v_t_338_, 3);
v___x_349_ = lean_nat_dec_le(v_tailOff_348_, v_start_339_);
if (v___x_349_ == 0)
{
size_t v___x_350_; lean_object* v___y_351_; uint8_t v___y_352_; 
v___x_350_ = lean_usize_of_nat(v_start_339_);
lean_inc(v___x_337_);
lean_inc_ref(v_postNode_336_);
lean_inc_ref(v_preNode_335_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13(v_preNode_335_, v_postNode_336_, v___x_337_, v_root_345_, v___x_350_, v_shift_347_, v___y_340_, v___y_341_);
v___y_351_ = _res.v0;
v___y_352_ = _res.v1;
}
if (v___y_352_ == 0)
{
lean_object* v___x_353_; lean_object* v___x_354_; uint8_t v___x_355_; 
lean_dec(v___y_351_);
v___x_353_ = lean_array_get_size(v_tail_346_);
v___x_354_ = lean_box(0);
v___x_355_ = lean_nat_dec_lt(v___x_343_, v___x_353_);
if (v___x_355_ == 0)
{
uint8_t v_tag_356_; 
lean_dec(v___x_337_);
lean_dec_ref(v_postNode_336_);
lean_dec_ref(v_preNode_335_);
v_tag_356_ = 0;
struct lean_results_1 _res = {v___x_354_, v_tag_356_};
return _res;
}
else
{
size_t v___x_357_; size_t v___x_358_; 
v___x_357_ = ((size_t)0ULL);
v___x_358_ = lean_usize_of_nat(v___x_353_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(v_preNode_335_, v_postNode_336_, v___x_337_, v_tail_346_, v___x_357_, v___x_358_, v___x_354_, v___y_340_, v___y_341_);
}
}
else
{
lean_dec(v___x_337_);
lean_dec_ref(v_postNode_336_);
lean_dec_ref(v_preNode_335_);
struct lean_results_1 _res = {v___y_351_, v___y_352_};
return _res;
}
}
else
{
lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; uint8_t v___x_364_; 
v___x_361_ = lean_nat_sub(v_start_339_, v_tailOff_348_);
v___x_362_ = lean_array_get_size(v_tail_346_);
v___x_363_ = lean_box(0);
v___x_364_ = lean_nat_dec_lt(v___x_361_, v___x_362_);
if (v___x_364_ == 0)
{
uint8_t v_tag_365_; 
lean_dec(v___x_361_);
lean_dec(v___x_337_);
lean_dec_ref(v_postNode_336_);
lean_dec_ref(v_preNode_335_);
v_tag_365_ = 0;
struct lean_results_1 _res = {v___x_363_, v_tag_365_};
return _res;
}
else
{
size_t v___x_366_; size_t v___x_367_; 
v___x_366_ = lean_usize_of_nat(v___x_361_);
lean_dec(v___x_361_);
v___x_367_ = lean_usize_of_nat(v___x_362_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(v_preNode_335_, v_postNode_336_, v___x_337_, v_tail_346_, v___x_366_, v___x_367_, v___x_363_, v___y_340_, v___y_341_);
}
}
}
else
{
return l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__15(v_preNode_335_, v_postNode_336_, v___x_337_, v_t_338_, v___y_340_, v___y_341_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7(lean_object* v_preNode_372_, lean_object* v_postNode_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v___y_376_, lean_object* v___y_377_){
_start:
{
switch(lean_ptr_tag(v_a_375_))
{
case 0:
{
lean_object* v_i_379_; lean_object* v_t_380_; lean_object* v___x_381_; 
v_i_379_ = lean_ctor_get(v_a_375_, 0);
lean_inc_ref(v_i_379_);
v_t_380_ = lean_ctor_get(v_a_375_, 1);
lean_inc_ref(v_t_380_);
lean_dec_ref_known(v_a_375_, 2);
v___x_381_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_379_, v_a_374_);
v_a_374_ = v___x_381_;
v_a_375_ = v_t_380_;
goto _start;
}
case 1:
{
if (!lean_is_scalar(v_a_374_))
{
lean_object* v_i_387_; lean_object* v_children_388_; lean_object* v_val_389_; lean_object* v___x_390_; 
v_i_387_ = lean_ctor_get(v_a_375_, 0);
lean_inc_ref_n(v_i_387_, 2);
v_children_388_ = lean_ctor_get(v_a_375_, 1);
lean_inc_ref_n(v_children_388_, 2);
lean_dec_ref_known(v_a_375_, 2);
v_val_389_ = lean_ctor_get(v_a_374_, 0);
lean_inc_n(v_val_389_, 2);
lean_inc_ref(v_preNode_372_);
lean_inc(v___y_377_);
lean_inc_ref(v___y_376_);
v___x_390_ = lean_apply_6(v_preNode_372_, v_val_389_, v_i_387_, v_children_388_, v___y_376_, v___y_377_, lean_box(0));
if (lean_ptr_tag(v___x_390_) == 0)
{
lean_object* v_a_391_; uint8_t v___x_392_; 
v_a_391_ = lean_ctor_get(v___x_390_, 0);
lean_inc(v_a_391_);
lean_dec_ref_known(v___x_390_, 1);
v___x_392_ = lean_unbox(v_a_391_);
lean_dec(v_a_391_);
if (v___x_392_ == 0)
{
lean_object* v___x_393_; 
lean_dec_ref_known(v_a_374_, 1);
lean_dec_ref(v_preNode_372_);
lean_inc(v___y_377_);
lean_inc_ref(v___y_376_);
v___x_393_ = lean_apply_6(v_postNode_373_, v_val_389_, v_i_387_, v_children_388_, v___y_376_, v___y_377_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_393_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_393_);
lean_dec_ref(v___x_393_);
return _res;
}
else
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___y_396_; uint8_t v___y_397_; 
v___x_394_ = l_Lean_Elab_Info_updateContext_x3f(v_a_374_, v_i_387_);
v___x_395_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_postNode_373_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11(v_preNode_372_, v_postNode_373_, v___x_394_, v_children_388_, v___x_395_, v___y_376_, v___y_377_);
v___y_396_ = _res.v0;
v___y_397_ = _res.v1;
}
if (v___y_397_ == 0)
{
lean_object* v___x_398_; 
lean_dec(v___y_396_);
lean_inc(v___y_377_);
lean_inc_ref(v___y_376_);
v___x_398_ = lean_apply_6(v_postNode_373_, v_val_389_, v_i_387_, v_children_388_, v___y_376_, v___y_377_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_398_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_398_);
lean_dec_ref(v___x_398_);
return _res;
}
else
{
lean_dec(v_val_389_);
lean_dec_ref(v_children_388_);
lean_dec_ref(v_i_387_);
lean_dec_ref(v_postNode_373_);
struct lean_results_1 _res = {v___y_396_, v___y_397_};
return _res;
}
}
}
else
{
lean_object* v_a_399_; uint8_t v_tag_400_; 
lean_dec(v_val_389_);
lean_dec_ref(v_children_388_);
lean_dec_ref_known(v_a_374_, 1);
lean_dec_ref(v_i_387_);
lean_dec_ref(v_postNode_373_);
lean_dec_ref(v_preNode_372_);
v_a_399_ = lean_ctor_get(v___x_390_, 0);
lean_inc(v_a_399_);
lean_dec_ref_known(v___x_390_, 1);
v_tag_400_ = 1;
struct lean_results_1 _res = {v_a_399_, v_tag_400_};
return _res;
}
}
else
{
lean_object* v___x_384_; 
lean_dec_ref_known(v_a_375_, 2);
lean_dec_ref(v_postNode_373_);
lean_dec_ref(v_preNode_372_);
v___x_384_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__3);
return l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10(v___x_384_, v___y_376_, v___y_377_);
}
}
case 2:
{
lean_object* v___x_401_; uint8_t v_tag_402_; 
lean_dec_ref_known(v_a_375_, 1);
lean_dec(v_a_374_);
lean_dec_ref(v_postNode_373_);
lean_dec_ref(v_preNode_372_);
v___x_401_ = lean_box(0);
v_tag_402_ = 0;
struct lean_results_1 _res = {v___x_401_, v_tag_402_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(lean_object* v_preNode_403_, lean_object* v_postNode_404_, lean_object* v___x_405_, lean_object* v_as_406_, size_t v_i_407_, size_t v_stop_408_, lean_object* v_b_409_, lean_object* v___y_410_, lean_object* v___y_411_){
_start:
{
uint8_t v___x_413_; 
v___x_413_ = lean_usize_dec_eq(v_i_407_, v_stop_408_);
if (v___x_413_ == 0)
{
lean_object* v___x_414_; lean_object* v___y_415_; uint8_t v___y_416_; 
v___x_414_ = lean_array_uget_borrowed(v_as_406_, v_i_407_);
lean_inc(v___x_414_);
lean_inc(v___x_405_);
lean_inc_ref(v_postNode_404_);
lean_inc_ref(v_preNode_403_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7(v_preNode_403_, v_postNode_404_, v___x_405_, v___x_414_, v___y_410_, v___y_411_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
if (v___y_416_ == 0)
{
size_t v___x_417_; size_t v___x_418_; 
v___x_417_ = ((size_t)1ULL);
v___x_418_ = lean_usize_add(v_i_407_, v___x_417_);
v_i_407_ = v___x_418_;
v_b_409_ = v___y_415_;
goto _start;
}
else
{
lean_dec(v___x_405_);
lean_dec_ref(v_postNode_404_);
lean_dec_ref(v_preNode_403_);
struct lean_results_1 _res = {v___y_415_, v___y_416_};
return _res;
}
}
else
{
uint8_t v_tag_421_; 
lean_dec(v___x_405_);
lean_dec_ref(v_postNode_404_);
lean_dec_ref(v_preNode_403_);
v_tag_421_ = 0;
struct lean_results_1 _res = {v_b_409_, v_tag_421_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14___boxed(lean_object* v_preNode_422_, lean_object* v_postNode_423_, lean_object* v___x_424_, lean_object* v_as_425_, lean_object* v_i_426_, lean_object* v_stop_427_, lean_object* v_b_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
size_t v_i_boxed_432_; size_t v_stop_boxed_433_; lean_object* v_res_434_; 
v_i_boxed_432_ = lean_unbox_usize(v_i_426_);
lean_dec(v_i_426_);
v_stop_boxed_433_ = lean_unbox_usize(v_stop_427_);
lean_dec(v_stop_427_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(v_preNode_422_, v_postNode_423_, v___x_424_, v_as_425_, v_i_boxed_432_, v_stop_boxed_433_, v_b_428_, v___y_429_, v___y_430_);
v_res_434_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_434_, 0, _res.v0);
}
lean_dec(v___y_430_);
lean_dec_ref(v___y_429_);
lean_dec_ref(v_as_425_);
return v_res_434_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22___boxed(lean_object* v_preNode_435_, lean_object* v_postNode_436_, lean_object* v___x_437_, lean_object* v_as_438_, lean_object* v_i_439_, lean_object* v_stop_440_, lean_object* v_b_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_){
_start:
{
size_t v_i_boxed_445_; size_t v_stop_boxed_446_; lean_object* v_res_447_; 
v_i_boxed_445_ = lean_unbox_usize(v_i_439_);
lean_dec(v_i_439_);
v_stop_boxed_446_ = lean_unbox_usize(v_stop_440_);
lean_dec(v_stop_440_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22(v_preNode_435_, v_postNode_436_, v___x_437_, v_as_438_, v_i_boxed_445_, v_stop_boxed_446_, v_b_441_, v___y_442_, v___y_443_);
v_res_447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_447_, 0, _res.v0);
}
lean_dec(v___y_443_);
lean_dec_ref(v___y_442_);
lean_dec_ref(v_as_438_);
return v_res_447_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__15___boxed(lean_object* v_preNode_448_, lean_object* v_postNode_449_, lean_object* v___x_450_, lean_object* v_t_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_){
_start:
{
lean_object* v_res_455_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__15(v_preNode_448_, v_postNode_449_, v___x_450_, v_t_451_, v___y_452_, v___y_453_);
v_res_455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_455_, 0, _res.v0);
}
lean_dec(v___y_453_);
lean_dec_ref(v___y_452_);
lean_dec_ref(v_t_451_);
return v_res_455_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21___boxed(lean_object* v_preNode_456_, lean_object* v_postNode_457_, lean_object* v___x_458_, lean_object* v_x_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_){
_start:
{
lean_object* v_res_463_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21(v_preNode_456_, v_postNode_457_, v___x_458_, v_x_459_, v___y_460_, v___y_461_);
v_res_463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_463_, 0, _res.v0);
}
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec_ref(v_x_459_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___boxed(lean_object* v_preNode_464_, lean_object* v_postNode_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_){
_start:
{
lean_object* v_res_471_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7(v_preNode_464_, v_postNode_465_, v_a_466_, v_a_467_, v___y_468_, v___y_469_);
v_res_471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_471_, 0, _res.v0);
}
lean_dec(v___y_469_);
lean_dec_ref(v___y_468_);
return v_res_471_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11___boxed(lean_object* v_preNode_472_, lean_object* v_postNode_473_, lean_object* v___x_474_, lean_object* v_t_475_, lean_object* v_start_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_){
_start:
{
lean_object* v_res_480_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11(v_preNode_472_, v_postNode_473_, v___x_474_, v_t_475_, v_start_476_, v___y_477_, v___y_478_);
v_res_480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_480_, 0, _res.v0);
}
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
lean_dec(v_start_476_);
lean_dec_ref(v_t_475_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___boxed(lean_object* v_preNode_481_, lean_object* v_postNode_482_, lean_object* v___x_483_, lean_object* v_x_484_, lean_object* v_x_485_, lean_object* v_x_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_){
_start:
{
size_t v_x_19436__boxed_490_; size_t v_x_19437__boxed_491_; lean_object* v_res_492_; 
v_x_19436__boxed_490_ = lean_unbox_usize(v_x_485_);
lean_dec(v_x_485_);
v_x_19437__boxed_491_ = lean_unbox_usize(v_x_486_);
lean_dec(v_x_486_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13(v_preNode_481_, v_postNode_482_, v___x_483_, v_x_484_, v_x_19436__boxed_490_, v_x_19437__boxed_491_, v___y_487_, v___y_488_);
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec_ref(v_x_484_);
return v_res_492_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__0(uint8_t v___x_493_, lean_object* v_x_494_, lean_object* v_x_495_, lean_object* v_x_496_, lean_object* v___y_497_, lean_object* v___y_498_){
_start:
{
uint8_t v_tag_500_; lean_object* v___x_501_; 
v_tag_500_ = 0;
v___x_501_ = lean_box(v___x_493_);
struct lean_results_1 _res = {v___x_501_, v_tag_500_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__0___boxed(lean_object* v___x_502_, lean_object* v_x_503_, lean_object* v_x_504_, lean_object* v_x_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
uint8_t v___x_19681__boxed_509_; lean_object* v_res_510_; 
v___x_19681__boxed_509_ = lean_unbox(v___x_502_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__0(v___x_19681__boxed_509_, v_x_503_, v_x_504_, v_x_505_, v___y_506_, v___y_507_);
v_res_510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_510_, 0, _res.v0);
}
lean_dec(v___y_507_);
lean_dec_ref(v___y_506_);
lean_dec_ref(v_x_505_);
lean_dec_ref(v_x_504_);
lean_dec_ref(v_x_503_);
return v_res_510_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(lean_object* v_a_511_, lean_object* v_x_512_){
_start:
{
if (!lean_is_scalar(v_x_512_))
{
lean_object* v_key_514_; lean_object* v_tail_515_; uint8_t v___x_516_; 
v_key_514_ = lean_ctor_get(v_x_512_, 0);
v_tail_515_ = lean_ctor_get(v_x_512_, 2);
v___x_516_ = l_Lean_Syntax_instBEqRange_beq(v_key_514_, v_a_511_);
if (v___x_516_ == 0)
{
v_x_512_ = v_tail_515_;
goto _start;
}
else
{
return v___x_516_;
}
}
else
{
uint8_t v___x_513_; 
v___x_513_ = 0;
return v___x_513_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg___boxed(lean_object* v_a_518_, lean_object* v_x_519_){
_start:
{
uint8_t v_res_520_; lean_object* v_r_521_; 
v_res_520_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(v_a_518_, v_x_519_);
lean_dec(v_x_519_);
lean_dec_ref(v_a_518_);
v_r_521_ = lean_box(v_res_520_);
return v_r_521_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17___redArg(lean_object* v_x_522_, lean_object* v_x_523_){
_start:
{
if (!lean_is_scalar(v_x_523_))
{
lean_object* v_key_524_; lean_object* v_value_525_; lean_object* v_tail_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_549_; 
v_key_524_ = lean_ctor_get(v_x_523_, 0);
v_value_525_ = lean_ctor_get(v_x_523_, 1);
v_tail_526_ = lean_ctor_get(v_x_523_, 2);
v_isSharedCheck_549_ = !lean_is_exclusive(v_x_523_);
if (v_isSharedCheck_549_ == 0)
{
v___x_528_ = v_x_523_;
v_isShared_529_ = v_isSharedCheck_549_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_tail_526_);
lean_inc(v_value_525_);
lean_inc(v_key_524_);
lean_dec(v_x_523_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_549_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v___x_530_; uint64_t v___x_531_; uint64_t v___x_532_; uint64_t v___x_533_; uint64_t v_fold_534_; uint64_t v___x_535_; uint64_t v___x_536_; uint64_t v___x_537_; size_t v___x_538_; size_t v___x_539_; size_t v___x_540_; size_t v___x_541_; size_t v___x_542_; lean_object* v___x_543_; lean_object* v___x_545_; 
v___x_530_ = lean_array_get_size(v_x_522_);
v___x_531_ = l_Lean_Syntax_instHashableRange_hash(v_key_524_);
v___x_532_ = 32ULL;
v___x_533_ = lean_uint64_shift_right(v___x_531_, v___x_532_);
v_fold_534_ = lean_uint64_xor(v___x_531_, v___x_533_);
v___x_535_ = 16ULL;
v___x_536_ = lean_uint64_shift_right(v_fold_534_, v___x_535_);
v___x_537_ = lean_uint64_xor(v_fold_534_, v___x_536_);
v___x_538_ = lean_uint64_to_usize(v___x_537_);
v___x_539_ = lean_usize_of_nat(v___x_530_);
v___x_540_ = ((size_t)1ULL);
v___x_541_ = lean_usize_sub(v___x_539_, v___x_540_);
v___x_542_ = lean_usize_land(v___x_538_, v___x_541_);
v___x_543_ = lean_array_uget_borrowed(v_x_522_, v___x_542_);
lean_inc(v___x_543_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 2, v___x_543_);
v___x_545_ = v___x_528_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v_key_524_);
lean_ctor_set(v_reuseFailAlloc_548_, 1, v_value_525_);
lean_ctor_set(v_reuseFailAlloc_548_, 2, v___x_543_);
v___x_545_ = v_reuseFailAlloc_548_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
lean_object* v___x_546_; 
v___x_546_ = lean_array_uset(v_x_522_, v___x_542_, v___x_545_);
v_x_522_ = v___x_546_;
v_x_523_ = v_tail_526_;
goto _start;
}
}
}
else
{
return v_x_522_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6___redArg(lean_object* v_i_550_, lean_object* v_source_551_, lean_object* v_target_552_){
_start:
{
lean_object* v___x_553_; uint8_t v___x_554_; 
v___x_553_ = lean_array_get_size(v_source_551_);
v___x_554_ = lean_nat_dec_lt(v_i_550_, v___x_553_);
if (v___x_554_ == 0)
{
lean_dec_ref(v_source_551_);
lean_dec(v_i_550_);
return v_target_552_;
}
else
{
lean_object* v_xs_555_; lean_object* v_es_556_; lean_object* v___x_557_; lean_object* v_source_558_; lean_object* v_target_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v_xs_555_ = lean_ensure_exclusive_array(v_source_551_);
v_es_556_ = lean_array_fget_borrowed(v_xs_555_, v_i_550_);
v___x_557_ = lean_box(0);
v_source_558_ = lean_array_fset_exclusive_no_dec(v_xs_555_, v_i_550_, v___x_557_);
v_target_559_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17___redArg(v_target_552_, v_es_556_);
v___x_560_ = lean_unsigned_to_nat(1u);
v___x_561_ = lean_nat_add(v_i_550_, v___x_560_);
lean_dec(v_i_550_);
v_i_550_ = v___x_561_;
v_source_551_ = v_source_558_;
v_target_552_ = v_target_559_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4___redArg(lean_object* v_data_563_){
_start:
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v_nbuckets_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_564_ = lean_array_get_size(v_data_563_);
v___x_565_ = lean_unsigned_to_nat(2u);
v_nbuckets_566_ = lean_nat_mul(v___x_564_, v___x_565_);
v___x_567_ = lean_unsigned_to_nat(0u);
v___x_568_ = lean_box(0);
v___x_569_ = lean_mk_array(v_nbuckets_566_, v___x_568_);
v___x_570_ = lean_array_propagate_mark(v_data_563_, v___x_569_);
v___x_571_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6___redArg(v___x_567_, v_data_563_, v___x_570_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6___redArg(lean_object* v_m_572_, lean_object* v_a_573_, lean_object* v_b_574_){
_start:
{
lean_object* v_size_575_; lean_object* v_buckets_576_; lean_object* v___x_577_; uint64_t v___x_578_; uint64_t v___x_579_; uint64_t v___x_580_; uint64_t v_fold_581_; uint64_t v___x_582_; uint64_t v___x_583_; uint64_t v___x_584_; size_t v___x_585_; size_t v___x_586_; size_t v___x_587_; size_t v___x_588_; size_t v___x_589_; lean_object* v_bkt_590_; uint8_t v___x_591_; 
v_size_575_ = lean_ctor_get(v_m_572_, 0);
v_buckets_576_ = lean_ctor_get(v_m_572_, 1);
v___x_577_ = lean_array_get_size(v_buckets_576_);
v___x_578_ = l_Lean_Syntax_instHashableRange_hash(v_a_573_);
v___x_579_ = 32ULL;
v___x_580_ = lean_uint64_shift_right(v___x_578_, v___x_579_);
v_fold_581_ = lean_uint64_xor(v___x_578_, v___x_580_);
v___x_582_ = 16ULL;
v___x_583_ = lean_uint64_shift_right(v_fold_581_, v___x_582_);
v___x_584_ = lean_uint64_xor(v_fold_581_, v___x_583_);
v___x_585_ = lean_uint64_to_usize(v___x_584_);
v___x_586_ = lean_usize_of_nat(v___x_577_);
v___x_587_ = ((size_t)1ULL);
v___x_588_ = lean_usize_sub(v___x_586_, v___x_587_);
v___x_589_ = lean_usize_land(v___x_585_, v___x_588_);
v_bkt_590_ = lean_array_uget_borrowed(v_buckets_576_, v___x_589_);
v___x_591_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(v_a_573_, v_bkt_590_);
if (v___x_591_ == 0)
{
lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_612_; 
lean_inc_ref(v_buckets_576_);
lean_inc(v_size_575_);
v_isSharedCheck_612_ = !lean_is_exclusive(v_m_572_);
if (v_isSharedCheck_612_ == 0)
{
lean_object* v_unused_613_; lean_object* v_unused_614_; 
v_unused_613_ = lean_ctor_get(v_m_572_, 1);
lean_dec(v_unused_613_);
v_unused_614_ = lean_ctor_get(v_m_572_, 0);
lean_dec(v_unused_614_);
v___x_593_ = v_m_572_;
v_isShared_594_ = v_isSharedCheck_612_;
goto v_resetjp_592_;
}
else
{
lean_dec(v_m_572_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_612_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
lean_object* v___x_595_; lean_object* v_size_x27_596_; lean_object* v___x_597_; lean_object* v_buckets_x27_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_595_ = lean_unsigned_to_nat(1u);
v_size_x27_596_ = lean_nat_add(v_size_575_, v___x_595_);
lean_dec(v_size_575_);
lean_inc(v_bkt_590_);
v___x_597_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_597_, 0, v_a_573_);
lean_ctor_set(v___x_597_, 1, v_b_574_);
lean_ctor_set(v___x_597_, 2, v_bkt_590_);
v_buckets_x27_598_ = lean_array_uset(v_buckets_576_, v___x_589_, v___x_597_);
v___x_599_ = lean_unsigned_to_nat(4u);
v___x_600_ = lean_nat_mul(v_size_x27_596_, v___x_599_);
v___x_601_ = lean_unsigned_to_nat(3u);
v___x_602_ = lean_nat_div(v___x_600_, v___x_601_);
lean_dec(v___x_600_);
v___x_603_ = lean_array_get_size(v_buckets_x27_598_);
v___x_604_ = lean_nat_dec_le(v___x_602_, v___x_603_);
lean_dec(v___x_602_);
if (v___x_604_ == 0)
{
lean_object* v_val_605_; lean_object* v___x_607_; 
v_val_605_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4___redArg(v_buckets_x27_598_);
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 1, v_val_605_);
lean_ctor_set(v___x_593_, 0, v_size_x27_596_);
v___x_607_ = v___x_593_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v_size_x27_596_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v_val_605_);
v___x_607_ = v_reuseFailAlloc_608_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
return v___x_607_;
}
}
else
{
lean_object* v___x_610_; 
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 1, v_buckets_x27_598_);
lean_ctor_set(v___x_593_, 0, v_size_x27_596_);
v___x_610_ = v___x_593_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v_size_x27_596_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_buckets_x27_598_);
v___x_610_ = v_reuseFailAlloc_611_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
return v___x_610_;
}
}
}
}
else
{
lean_dec(v_b_574_);
lean_dec_ref(v_a_573_);
return v_m_572_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(lean_object* v_m_615_, lean_object* v_a_616_){
_start:
{
lean_object* v_buckets_617_; lean_object* v___x_618_; uint64_t v___x_619_; uint64_t v___x_620_; uint64_t v___x_621_; uint64_t v_fold_622_; uint64_t v___x_623_; uint64_t v___x_624_; uint64_t v___x_625_; size_t v___x_626_; size_t v___x_627_; size_t v___x_628_; size_t v___x_629_; size_t v___x_630_; lean_object* v___x_631_; uint8_t v___x_632_; 
v_buckets_617_ = lean_ctor_get(v_m_615_, 1);
v___x_618_ = lean_array_get_size(v_buckets_617_);
v___x_619_ = l_Lean_Syntax_instHashableRange_hash(v_a_616_);
v___x_620_ = 32ULL;
v___x_621_ = lean_uint64_shift_right(v___x_619_, v___x_620_);
v_fold_622_ = lean_uint64_xor(v___x_619_, v___x_621_);
v___x_623_ = 16ULL;
v___x_624_ = lean_uint64_shift_right(v_fold_622_, v___x_623_);
v___x_625_ = lean_uint64_xor(v_fold_622_, v___x_624_);
v___x_626_ = lean_uint64_to_usize(v___x_625_);
v___x_627_ = lean_usize_of_nat(v___x_618_);
v___x_628_ = ((size_t)1ULL);
v___x_629_ = lean_usize_sub(v___x_627_, v___x_628_);
v___x_630_ = lean_usize_land(v___x_626_, v___x_629_);
v___x_631_ = lean_array_uget_borrowed(v_buckets_617_, v___x_630_);
v___x_632_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(v_a_616_, v___x_631_);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg___boxed(lean_object* v_m_633_, lean_object* v_a_634_){
_start:
{
uint8_t v_res_635_; lean_object* v_r_636_; 
v_res_635_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(v_m_633_, v_a_634_);
lean_dec_ref(v_a_634_);
lean_dec_ref(v_m_633_);
v_r_636_ = lean_box(v_res_635_);
return v_r_636_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5___redArg(lean_object* v_a_637_, lean_object* v_b_638_, lean_object* v_x_639_){
_start:
{
if (!lean_is_scalar(v_x_639_))
{
lean_object* v_key_640_; lean_object* v_value_641_; lean_object* v_tail_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_654_; 
v_key_640_ = lean_ctor_get(v_x_639_, 0);
v_value_641_ = lean_ctor_get(v_x_639_, 1);
v_tail_642_ = lean_ctor_get(v_x_639_, 2);
v_isSharedCheck_654_ = !lean_is_exclusive(v_x_639_);
if (v_isSharedCheck_654_ == 0)
{
v___x_644_ = v_x_639_;
v_isShared_645_ = v_isSharedCheck_654_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_tail_642_);
lean_inc(v_value_641_);
lean_inc(v_key_640_);
lean_dec(v_x_639_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_654_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
uint8_t v___x_646_; 
v___x_646_ = l_Lean_Syntax_instBEqRange_beq(v_key_640_, v_a_637_);
if (v___x_646_ == 0)
{
lean_object* v___x_647_; lean_object* v___x_649_; 
v___x_647_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5___redArg(v_a_637_, v_b_638_, v_tail_642_);
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 2, v___x_647_);
v___x_649_ = v___x_644_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v_key_640_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v_value_641_);
lean_ctor_set(v_reuseFailAlloc_650_, 2, v___x_647_);
v___x_649_ = v_reuseFailAlloc_650_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
return v___x_649_;
}
}
else
{
lean_object* v___x_652_; 
lean_dec(v_value_641_);
lean_dec(v_key_640_);
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 1, v_b_638_);
lean_ctor_set(v___x_644_, 0, v_a_637_);
v___x_652_ = v___x_644_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v_a_637_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v_b_638_);
lean_ctor_set(v_reuseFailAlloc_653_, 2, v_tail_642_);
v___x_652_ = v_reuseFailAlloc_653_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
return v___x_652_;
}
}
}
}
else
{
lean_dec(v_b_638_);
lean_dec_ref(v_a_637_);
return v_x_639_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3___redArg(lean_object* v_m_655_, lean_object* v_a_656_, lean_object* v_b_657_){
_start:
{
lean_object* v_size_658_; lean_object* v_buckets_659_; lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_702_; 
v_size_658_ = lean_ctor_get(v_m_655_, 0);
v_buckets_659_ = lean_ctor_get(v_m_655_, 1);
v_isSharedCheck_702_ = !lean_is_exclusive(v_m_655_);
if (v_isSharedCheck_702_ == 0)
{
v___x_661_ = v_m_655_;
v_isShared_662_ = v_isSharedCheck_702_;
goto v_resetjp_660_;
}
else
{
lean_inc(v_buckets_659_);
lean_inc(v_size_658_);
lean_dec(v_m_655_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_702_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
lean_object* v___x_663_; uint64_t v___x_664_; uint64_t v___x_665_; uint64_t v___x_666_; uint64_t v_fold_667_; uint64_t v___x_668_; uint64_t v___x_669_; uint64_t v___x_670_; size_t v___x_671_; size_t v___x_672_; size_t v___x_673_; size_t v___x_674_; size_t v___x_675_; lean_object* v_bkt_676_; uint8_t v___x_677_; 
v___x_663_ = lean_array_get_size(v_buckets_659_);
v___x_664_ = l_Lean_Syntax_instHashableRange_hash(v_a_656_);
v___x_665_ = 32ULL;
v___x_666_ = lean_uint64_shift_right(v___x_664_, v___x_665_);
v_fold_667_ = lean_uint64_xor(v___x_664_, v___x_666_);
v___x_668_ = 16ULL;
v___x_669_ = lean_uint64_shift_right(v_fold_667_, v___x_668_);
v___x_670_ = lean_uint64_xor(v_fold_667_, v___x_669_);
v___x_671_ = lean_uint64_to_usize(v___x_670_);
v___x_672_ = lean_usize_of_nat(v___x_663_);
v___x_673_ = ((size_t)1ULL);
v___x_674_ = lean_usize_sub(v___x_672_, v___x_673_);
v___x_675_ = lean_usize_land(v___x_671_, v___x_674_);
v_bkt_676_ = lean_array_uget_borrowed(v_buckets_659_, v___x_675_);
v___x_677_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(v_a_656_, v_bkt_676_);
if (v___x_677_ == 0)
{
lean_object* v___x_678_; lean_object* v_size_x27_679_; lean_object* v___x_680_; lean_object* v_buckets_x27_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; uint8_t v___x_687_; 
v___x_678_ = lean_unsigned_to_nat(1u);
v_size_x27_679_ = lean_nat_add(v_size_658_, v___x_678_);
lean_dec(v_size_658_);
lean_inc(v_bkt_676_);
v___x_680_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_680_, 0, v_a_656_);
lean_ctor_set(v___x_680_, 1, v_b_657_);
lean_ctor_set(v___x_680_, 2, v_bkt_676_);
v_buckets_x27_681_ = lean_array_uset(v_buckets_659_, v___x_675_, v___x_680_);
v___x_682_ = lean_unsigned_to_nat(4u);
v___x_683_ = lean_nat_mul(v_size_x27_679_, v___x_682_);
v___x_684_ = lean_unsigned_to_nat(3u);
v___x_685_ = lean_nat_div(v___x_683_, v___x_684_);
lean_dec(v___x_683_);
v___x_686_ = lean_array_get_size(v_buckets_x27_681_);
v___x_687_ = lean_nat_dec_le(v___x_685_, v___x_686_);
lean_dec(v___x_685_);
if (v___x_687_ == 0)
{
lean_object* v_val_688_; lean_object* v___x_690_; 
v_val_688_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4___redArg(v_buckets_x27_681_);
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 1, v_val_688_);
lean_ctor_set(v___x_661_, 0, v_size_x27_679_);
v___x_690_ = v___x_661_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v_size_x27_679_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v_val_688_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
else
{
lean_object* v___x_693_; 
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 1, v_buckets_x27_681_);
lean_ctor_set(v___x_661_, 0, v_size_x27_679_);
v___x_693_ = v___x_661_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v_size_x27_679_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v_buckets_x27_681_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
return v___x_693_;
}
}
}
else
{
lean_object* v___x_695_; lean_object* v_buckets_x27_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_700_; 
lean_inc(v_bkt_676_);
v___x_695_ = lean_box(0);
v_buckets_x27_696_ = lean_array_uset(v_buckets_659_, v___x_675_, v___x_695_);
v___x_697_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5___redArg(v_a_656_, v_b_657_, v_bkt_676_);
v___x_698_ = lean_array_uset(v_buckets_x27_696_, v___x_675_, v___x_697_);
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 1, v___x_698_);
v___x_700_ = v___x_661_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_size_658_);
lean_ctor_set(v_reuseFailAlloc_701_, 1, v___x_698_);
v___x_700_ = v_reuseFailAlloc_701_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
return v___x_700_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg(lean_object* v_str_703_, lean_object* v_val_704_, lean_object* v_info_705_, lean_object* v___x_706_, lean_object* v_val_707_, uint8_t v___x_708_, lean_object* v_as_x27_709_, lean_object* v_b_710_, lean_object* v___y_711_){
_start:
{
if (!lean_is_scalar(v_as_x27_709_))
{
lean_object* v_head_714_; lean_object* v_tail_715_; lean_object* v___x_716_; lean_object* v___x_732_; lean_object* v_env_733_; lean_object* v___x_734_; 
v_head_714_ = lean_ctor_get(v_as_x27_709_, 0);
v_tail_715_ = lean_ctor_get(v_as_x27_709_, 1);
v___x_716_ = lean_box(0);
v___x_732_ = lean_st_ref_get(v___y_711_);
v_env_733_ = lean_ctor_get(v___x_732_, 0);
lean_inc_ref(v_env_733_);
lean_dec(v___x_732_);
v___x_734_ = l_Lean_Environment_find_x3f(v_env_733_, v_head_714_, v___x_708_);
lean_dec_ref(v_env_733_);
if (lean_obj_tag(v___x_734_) == 1)
{
lean_object* v_val_735_; 
v_val_735_ = lean_ctor_get(v___x_734_, 0);
lean_inc(v_val_735_);
lean_dec_ref_known(v___x_734_, 1);
if (lean_obj_tag(v_val_735_) == 6)
{
lean_object* v_val_736_; lean_object* v_numFields_737_; lean_object* v___x_738_; uint8_t v___x_739_; 
v_val_736_ = lean_ctor_get(v_val_735_, 0);
lean_inc_ref(v_val_736_);
lean_dec_ref_known(v_val_735_, 1);
v_numFields_737_ = lean_ctor_get(v_val_736_, 4);
lean_inc(v_numFields_737_);
lean_dec_ref(v_val_736_);
v___x_738_ = lean_unsigned_to_nat(0u);
v___x_739_ = lean_nat_dec_lt(v___x_738_, v_numFields_737_);
lean_dec(v_numFields_737_);
if (v___x_739_ == 0)
{
goto v___jp_717_;
}
else
{
v_as_x27_709_ = v_tail_715_;
v_b_710_ = v___x_716_;
goto _start;
}
}
else
{
lean_dec(v_val_735_);
goto v___jp_717_;
}
}
else
{
lean_dec(v___x_734_);
goto v___jp_717_;
}
v___jp_717_:
{
if (lean_obj_tag(v_head_714_) == 1)
{
lean_object* v_str_718_; uint8_t v___x_719_; 
v_str_718_ = lean_ctor_get(v_head_714_, 1);
v___x_719_ = lean_string_dec_eq(v_str_718_, v_str_703_);
if (v___x_719_ == 0)
{
v_as_x27_709_ = v_tail_715_;
v_b_710_ = v___x_716_;
goto _start;
}
else
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; 
v___x_722_ = lean_st_ref_take(v_val_704_);
v___x_723_ = l_Lean_Elab_Info_stx(v_info_705_);
lean_inc_ref(v_head_714_);
lean_inc(v___x_706_);
v___x_724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_724_, 0, v___x_706_);
lean_ctor_set(v___x_724_, 1, v_head_714_);
v___x_725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_725_, 0, v___x_723_);
lean_ctor_set(v___x_725_, 1, v___x_724_);
lean_inc_ref(v_val_707_);
v___x_726_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3___redArg(v___x_722_, v_val_707_, v___x_725_);
v___x_727_ = lean_st_ref_put(v_val_704_, v___x_726_);
v_as_x27_709_ = v_tail_715_;
v_b_710_ = v___x_716_;
goto _start;
}
}
else
{
v_as_x27_709_ = v_tail_715_;
v_b_710_ = v___x_716_;
goto _start;
}
}
}
else
{
uint8_t v_tag_713_; 
lean_dec_ref(v_val_707_);
lean_dec(v___x_706_);
v_tag_713_ = 0;
struct lean_results_1 _res = {v_b_710_, v_tag_713_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg___boxed(lean_object* v_str_742_, lean_object* v_val_743_, lean_object* v_info_744_, lean_object* v___x_745_, lean_object* v_val_746_, lean_object* v___x_747_, lean_object* v_as_x27_748_, lean_object* v_b_749_, lean_object* v___y_750_, lean_object* v___y_751_){
_start:
{
uint8_t v___x_20030__boxed_752_; lean_object* v_res_753_; 
v___x_20030__boxed_752_ = lean_unbox(v___x_747_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg(v_str_742_, v_val_743_, v_info_744_, v___x_745_, v_val_746_, v___x_20030__boxed_752_, v_as_x27_748_, v_b_749_, v___y_750_);
v_res_753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_753_, 0, _res.v0);
}
lean_dec(v___y_750_);
lean_dec(v_as_x27_748_);
lean_dec_ref(v_info_744_);
lean_dec(v_val_743_);
lean_dec_ref(v_str_742_);
return v_res_753_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1(lean_object* v_ty_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_){
_start:
{
lean_object* v___y_760_; uint8_t v___y_761_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg(v_ty_754_, v___y_756_);
v___y_760_ = _res.v0;
v___y_761_ = _res.v1;
}
if (v___y_761_ == 0)
{
return l_Lean_Meta_whnfR(v___y_760_, v___y_755_, v___y_756_, v___y_757_, v___y_758_);
}
else
{
struct lean_results_1 _res = {v___y_760_, v___y_761_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1___boxed(lean_object* v_ty_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_){
_start:
{
lean_object* v_res_770_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1(v_ty_764_, v___y_765_, v___y_766_, v___y_767_, v___y_768_);
v_res_770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_770_, 0, _res.v0);
}
lean_dec(v___y_768_);
lean_dec_ref(v___y_767_);
lean_dec(v___y_766_);
lean_dec_ref(v___y_765_);
return v_res_770_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2(lean_object* v_val_771_, lean_object* v___x_772_, lean_object* v_val_773_, lean_object* v___x_774_, lean_object* v_val_775_, lean_object* v_ci_776_, lean_object* v_info_777_, lean_object* v_x_778_, lean_object* v___y_779_, lean_object* v___y_780_){
_start:
{
if (lean_ptr_tag(v_info_777_) == 1)
{
lean_object* v_i_782_; lean_object* v_expr_783_; 
v_i_782_ = lean_ctor_get(v_info_777_, 0);
v_expr_783_ = lean_ctor_get(v_i_782_, 3);
switch(lean_ptr_tag(v_expr_783_))
{
case 1:
{
lean_object* v_lctx_784_; lean_object* v_expectedType_x3f_785_; uint8_t v_isBinder_786_; lean_object* v_fvarId_787_; lean_object* v___x_788_; 
v_lctx_784_ = lean_ctor_get(v_i_782_, 1);
v_expectedType_x3f_785_ = lean_ctor_get(v_i_782_, 2);
v_isBinder_786_ = lean_ctor_get_uint8(v_i_782_, sizeof(void*)*4);
v_fvarId_787_ = lean_ctor_get(v_expr_783_, 0);
v___x_788_ = l_Lean_Elab_Info_range_x3f(v_info_777_);
if (lean_obj_tag(v___x_788_) == 1)
{
lean_object* v_val_789_; lean_object* v___x_791_; uint8_t v_isShared_792_; uint8_t v_isSharedCheck_889_; 
v_val_789_ = lean_ctor_get(v___x_788_, 0);
v_isSharedCheck_889_ = !lean_is_exclusive(v___x_788_);
if (v_isSharedCheck_889_ == 0)
{
v___x_791_ = v___x_788_;
v_isShared_792_ = v_isSharedCheck_889_;
goto v_resetjp_790_;
}
else
{
lean_inc(v_val_789_);
lean_dec(v___x_788_);
v___x_791_ = lean_box(0);
v_isShared_792_ = v_isSharedCheck_889_;
goto v_resetjp_790_;
}
v_resetjp_790_:
{
lean_object* v___x_793_; uint8_t v___x_794_; 
v___x_793_ = lean_st_ref_get(v_val_771_);
v___x_794_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(v___x_793_, v_val_789_);
lean_dec(v___x_793_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_795_ = l_Lean_Elab_Info_stx(v_info_777_);
v___x_796_ = l_Lean_Syntax_getHeadInfo(v___x_795_);
if (lean_obj_tag(v___x_796_) == 0)
{
lean_dec_ref_known(v___x_796_, 4);
if (v_isBinder_786_ == 0)
{
uint8_t v_tag_797_; 
lean_dec(v___x_795_);
lean_del_object(v___x_791_);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_ci_776_);
v_tag_797_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_797_};
return _res;
}
else
{
lean_object* v___x_798_; 
v___x_798_ = lean_local_ctx_find(v_lctx_784_, v_fvarId_787_);
if (lean_obj_tag(v___x_798_) == 1)
{
lean_object* v_val_799_; lean_object* v___x_801_; uint8_t v_isShared_802_; uint8_t v_isSharedCheck_885_; 
v_val_799_ = lean_ctor_get(v___x_798_, 0);
v_isSharedCheck_885_ = !lean_is_exclusive(v___x_798_);
if (v_isSharedCheck_885_ == 0)
{
v___x_801_ = v___x_798_;
v_isShared_802_ = v_isSharedCheck_885_;
goto v_resetjp_800_;
}
else
{
lean_inc(v_val_799_);
lean_dec(v___x_798_);
v___x_801_ = lean_box(0);
v_isShared_802_ = v_isSharedCheck_885_;
goto v_resetjp_800_;
}
v_resetjp_800_:
{
lean_object* v_start_803_; uint8_t v___x_804_; 
v_start_803_ = lean_ctor_get(v_val_789_, 0);
v___x_804_ = l_Lean_Syntax_Range_contains(v_val_773_, v_start_803_, v___x_794_);
if (v___x_804_ == 0)
{
uint8_t v_tag_805_; 
lean_del_object(v___x_801_);
lean_dec(v_val_799_);
lean_dec(v___x_795_);
lean_del_object(v___x_791_);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_ci_776_);
v_tag_805_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_805_};
return _res;
}
else
{
lean_object* v___x_806_; uint8_t v___x_807_; 
v___x_806_ = l_Lean_LocalDecl_userName(v_val_799_);
lean_dec(v_val_799_);
v___x_807_ = l_Lean_Name_hasMacroScopes(v___x_806_);
lean_dec(v___x_806_);
if (v___x_807_ == 0)
{
lean_object* v_toCommandContextInfo_808_; lean_object* v_options_809_; lean_object* v___y_810_; uint8_t v___y_811_; 
v_toCommandContextInfo_808_ = lean_ctor_get(v_ci_776_, 0);
v_options_809_ = lean_ctor_get(v_toCommandContextInfo_808_, 4);
lean_inc_ref(v_options_809_);
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(v_options_809_, v___y_780_);
v___y_810_ = _res.v0;
v___y_811_ = _res.v1;
}
if (v___y_811_ == 0)
{
uint8_t v___x_812_; 
v___x_812_ = l_Lean_Linter_getLinterValue(v___x_774_, v___y_810_);
lean_dec(v___y_810_);
if (v___x_812_ == 0)
{
uint8_t v_tag_813_; 
lean_del_object(v___x_801_);
lean_dec(v___x_795_);
lean_del_object(v___x_791_);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_ci_776_);
v_tag_813_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_813_};
return _res;
}
else
{
lean_object* v___x_814_; 
v___x_814_ = l_Lean_Syntax_getId(v___x_795_);
lean_dec(v___x_795_);
if (lean_obj_tag(v___x_814_) == 1)
{
lean_object* v_pre_815_; lean_object* v_str_816_; lean_object* v_ty_818_; lean_object* v___y_819_; lean_object* v___y_820_; 
v_pre_815_ = lean_ctor_get(v___x_814_, 0);
v_str_816_ = lean_ctor_get(v___x_814_, 1);
lean_inc_ref(v_str_816_);
if (lean_obj_tag(v_pre_815_) == 0)
{
if (lean_obj_tag(v_expectedType_x3f_785_) == 1)
{
lean_object* v_val_856_; 
v_val_856_ = lean_ctor_get(v_expectedType_x3f_785_, 0);
lean_inc(v_val_856_);
v_ty_818_ = v_val_856_;
v___y_819_ = v___y_779_;
v___y_820_ = v___y_780_;
goto v___jp_817_;
}
else
{
lean_object* v___x_857_; lean_object* v___y_858_; uint8_t v___y_859_; 
lean_inc_ref(v_expr_783_);
v___x_857_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_857_, 0, v_expr_783_);
lean_inc_ref(v_ci_776_);
lean_inc_ref(v_i_782_);
{
struct lean_results_1 _res = l_Lean_Elab_TermInfo_runMetaM___redArg(v_i_782_, v_ci_776_, v___x_857_);
v___y_858_ = _res.v0;
v___y_859_ = _res.v1;
}
if (v___y_859_ == 0)
{
v_ty_818_ = v___y_858_;
v___y_819_ = v___y_779_;
v___y_820_ = v___y_780_;
goto v___jp_817_;
}
else
{
lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_879_; 
lean_dec_ref(v_str_816_);
lean_dec_ref_known(v___x_814_, 2);
lean_del_object(v___x_801_);
lean_del_object(v___x_791_);
lean_dec_ref(v_ci_776_);
v_isSharedCheck_879_ = !lean_is_exclusive(v_info_777_);
if (v_isSharedCheck_879_ == 0)
{
lean_object* v_unused_880_; 
v_unused_880_ = lean_ctor_get(v_info_777_, 0);
lean_dec(v_unused_880_);
v___x_861_ = v_info_777_;
v_isShared_862_ = v_isSharedCheck_879_;
goto v_resetjp_860_;
}
else
{
lean_dec(v_info_777_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_879_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_876_; 
v_isSharedCheck_876_ = !lean_is_exclusive(v_val_789_);
if (v_isSharedCheck_876_ == 0)
{
lean_object* v_unused_877_; lean_object* v_unused_878_; 
v_unused_877_ = lean_ctor_get(v_val_789_, 1);
lean_dec(v_unused_877_);
v_unused_878_ = lean_ctor_get(v_val_789_, 0);
lean_dec(v_unused_878_);
v___x_864_ = v_val_789_;
v_isShared_865_ = v_isSharedCheck_876_;
goto v_resetjp_863_;
}
else
{
lean_dec(v_val_789_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_876_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
lean_object* v_ref_866_; lean_object* v___x_867_; lean_object* v___x_869_; 
v_ref_866_ = lean_ctor_get(v___y_779_, 7);
v___x_867_ = lean_io_error_to_string(v___y_858_);
if (v_isShared_862_ == 0)
{
lean_ctor_set_tag(v___x_861_, 3);
lean_ctor_set(v___x_861_, 0, v___x_867_);
v___x_869_ = v___x_861_;
goto v_reusejp_868_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v___x_867_);
v___x_869_ = v_reuseFailAlloc_875_;
goto v_reusejp_868_;
}
v_reusejp_868_:
{
lean_object* v___x_870_; lean_object* v___x_872_; 
v___x_870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_870_, 0, v___x_869_);
lean_inc(v_ref_866_);
if (v_isShared_865_ == 0)
{
lean_ctor_set(v___x_864_, 1, v___x_870_);
lean_ctor_set(v___x_864_, 0, v_ref_866_);
v___x_872_ = v___x_864_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v_ref_866_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v___x_870_);
v___x_872_ = v_reuseFailAlloc_874_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
uint8_t v_tag_873_; 
v_tag_873_ = 1;
struct lean_results_1 _res = {v___x_872_, v_tag_873_};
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
uint8_t v_tag_881_; 
lean_dec_ref(v_str_816_);
lean_dec_ref_known(v___x_814_, 2);
lean_del_object(v___x_801_);
lean_del_object(v___x_791_);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_ci_776_);
v_tag_881_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_881_};
return _res;
}
v___jp_817_:
{
lean_object* v___f_821_; lean_object* v___y_822_; uint8_t v___y_823_; 
v___f_821_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1___boxed), 6, 1);
lean_closure_set(v___f_821_, 0, v_ty_818_);
lean_inc_ref(v_i_782_);
{
struct lean_results_1 _res = l_Lean_Elab_TermInfo_runMetaM___redArg(v_i_782_, v_ci_776_, v___f_821_);
v___y_822_ = _res.v0;
v___y_823_ = _res.v1;
}
if (v___y_823_ == 0)
{
lean_object* v___x_824_; 
lean_del_object(v___x_801_);
lean_del_object(v___x_791_);
v___x_824_ = l_Lean_Expr_getAppFn_x27(v___y_822_);
lean_dec(v___y_822_);
if (lean_ptr_tag(v___x_824_) == 4)
{
lean_object* v_declName_825_; lean_object* v___x_826_; lean_object* v_env_827_; lean_object* v___x_828_; 
v_declName_825_ = lean_ctor_get(v___x_824_, 0);
lean_inc(v_declName_825_);
lean_dec_ref_known(v___x_824_, 2);
v___x_826_ = lean_st_ref_get(v___y_820_);
v_env_827_ = lean_ctor_get(v___x_826_, 0);
lean_inc_ref(v_env_827_);
lean_dec(v___x_826_);
v___x_828_ = l_Lean_Environment_find_x3f(v_env_827_, v_declName_825_, v___x_794_);
lean_dec(v_declName_825_);
lean_dec_ref(v_env_827_);
if (lean_obj_tag(v___x_828_) == 1)
{
lean_object* v_val_829_; 
v_val_829_ = lean_ctor_get(v___x_828_, 0);
lean_inc(v_val_829_);
lean_dec_ref_known(v___x_828_, 1);
if (lean_obj_tag(v_val_829_) == 5)
{
lean_object* v_val_830_; lean_object* v_ctors_831_; lean_object* v___y_832_; uint8_t v___y_833_; 
v_val_830_ = lean_ctor_get(v_val_829_, 0);
lean_inc_ref(v_val_830_);
lean_dec_ref_known(v_val_829_, 1);
v_ctors_831_ = lean_ctor_get(v_val_830_, 4);
lean_inc(v_ctors_831_);
lean_dec_ref(v_val_830_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg(v_str_816_, v_val_771_, v_info_777_, v___x_814_, v_val_789_, v___x_794_, v_ctors_831_, v___x_772_, v___y_820_);
v___y_832_ = _res.v0;
v___y_833_ = _res.v1;
}
lean_dec(v_ctors_831_);
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_str_816_);
if (v___y_833_ == 0)
{
uint8_t v_tag_834_; 
lean_dec(v___y_832_);
v_tag_834_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_834_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_832_, v___y_833_};
return _res;
}
}
else
{
uint8_t v_tag_835_; 
lean_dec(v_val_829_);
lean_dec_ref(v_str_816_);
lean_dec_ref_known(v___x_814_, 2);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
v_tag_835_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_835_};
return _res;
}
}
else
{
uint8_t v_tag_836_; 
lean_dec(v___x_828_);
lean_dec_ref(v_str_816_);
lean_dec_ref_known(v___x_814_, 2);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
v_tag_836_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_836_};
return _res;
}
}
else
{
uint8_t v_tag_837_; 
lean_dec_ref(v___x_824_);
lean_dec_ref(v_str_816_);
lean_dec_ref_known(v___x_814_, 2);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
v_tag_837_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_837_};
return _res;
}
}
else
{
lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_853_; 
lean_dec_ref(v_str_816_);
lean_dec_ref_known(v___x_814_, 2);
lean_dec_ref_known(v_info_777_, 1);
v_isSharedCheck_853_ = !lean_is_exclusive(v_val_789_);
if (v_isSharedCheck_853_ == 0)
{
lean_object* v_unused_854_; lean_object* v_unused_855_; 
v_unused_854_ = lean_ctor_get(v_val_789_, 1);
lean_dec(v_unused_854_);
v_unused_855_ = lean_ctor_get(v_val_789_, 0);
lean_dec(v_unused_855_);
v___x_839_ = v_val_789_;
v_isShared_840_ = v_isSharedCheck_853_;
goto v_resetjp_838_;
}
else
{
lean_dec(v_val_789_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_853_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
lean_object* v_ref_841_; lean_object* v___x_842_; lean_object* v___x_844_; 
v_ref_841_ = lean_ctor_get(v___y_819_, 7);
v___x_842_ = lean_io_error_to_string(v___y_822_);
if (v_isShared_802_ == 0)
{
lean_ctor_set_tag(v___x_801_, 3);
lean_ctor_set(v___x_801_, 0, v___x_842_);
v___x_844_ = v___x_801_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v___x_842_);
v___x_844_ = v_reuseFailAlloc_852_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
lean_object* v___x_846_; 
if (v_isShared_792_ == 0)
{
lean_ctor_set_tag(v___x_791_, 0);
lean_ctor_set(v___x_791_, 0, v___x_844_);
v___x_846_ = v___x_791_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v___x_844_);
v___x_846_ = v_reuseFailAlloc_851_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
lean_object* v___x_848_; 
lean_inc(v_ref_841_);
if (v_isShared_840_ == 0)
{
lean_ctor_set(v___x_839_, 1, v___x_846_);
lean_ctor_set(v___x_839_, 0, v_ref_841_);
v___x_848_ = v___x_839_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v_ref_841_);
lean_ctor_set(v_reuseFailAlloc_850_, 1, v___x_846_);
v___x_848_ = v_reuseFailAlloc_850_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
uint8_t v_tag_849_; 
v_tag_849_ = 1;
struct lean_results_1 _res = {v___x_848_, v_tag_849_};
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
uint8_t v_tag_882_; 
lean_dec(v___x_814_);
lean_del_object(v___x_801_);
lean_del_object(v___x_791_);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_ci_776_);
v_tag_882_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_882_};
return _res;
}
}
}
else
{
uint8_t v_tag_883_; 
lean_del_object(v___x_801_);
lean_dec(v___x_795_);
lean_del_object(v___x_791_);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_ci_776_);
v_tag_883_ = 1;
struct lean_results_1 _res = {v___y_810_, v_tag_883_};
return _res;
}
}
else
{
uint8_t v_tag_884_; 
lean_del_object(v___x_801_);
lean_dec(v___x_795_);
lean_del_object(v___x_791_);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_ci_776_);
v_tag_884_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_884_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_886_; 
lean_dec(v___x_798_);
lean_dec(v___x_795_);
lean_del_object(v___x_791_);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_ci_776_);
v_tag_886_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_886_};
return _res;
}
}
}
else
{
uint8_t v_tag_887_; 
lean_dec(v___x_796_);
lean_dec(v___x_795_);
lean_del_object(v___x_791_);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_ci_776_);
v_tag_887_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_887_};
return _res;
}
}
else
{
uint8_t v_tag_888_; 
lean_del_object(v___x_791_);
lean_dec(v_val_789_);
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_ci_776_);
v_tag_888_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_888_};
return _res;
}
}
}
else
{
uint8_t v_tag_890_; 
lean_dec(v___x_788_);
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_ci_776_);
v_tag_890_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_890_};
return _res;
}
}
case 4:
{
uint8_t v_isBinder_891_; lean_object* v___x_892_; 
lean_dec_ref(v_ci_776_);
v_isBinder_891_ = lean_ctor_get_uint8(v_i_782_, sizeof(void*)*4);
v___x_892_ = l_Lean_Elab_Info_range_x3f(v_info_777_);
if (lean_obj_tag(v___x_892_) == 1)
{
lean_object* v_val_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
v_val_893_ = lean_ctor_get(v___x_892_, 0);
lean_inc(v_val_893_);
lean_dec_ref_known(v___x_892_, 1);
v___x_894_ = l_Lean_Elab_Info_stx(v_info_777_);
lean_dec_ref_known(v_info_777_, 1);
v___x_895_ = l_Lean_Syntax_getHeadInfo(v___x_894_);
lean_dec(v___x_894_);
if (lean_obj_tag(v___x_895_) == 0)
{
lean_dec_ref_known(v___x_895_, 4);
if (v_isBinder_891_ == 0)
{
uint8_t v_tag_896_; 
lean_dec(v_val_893_);
v_tag_896_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_896_};
return _res;
}
else
{
lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; uint8_t v_tag_900_; 
v___x_897_ = lean_st_ref_take(v_val_775_);
v___x_898_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6___redArg(v___x_897_, v_val_893_, v___x_772_);
v___x_899_ = lean_st_ref_put(v_val_775_, v___x_898_);
v_tag_900_ = 0;
struct lean_results_1 _res = {v___x_899_, v_tag_900_};
return _res;
}
}
else
{
uint8_t v_tag_901_; 
lean_dec(v___x_895_);
lean_dec(v_val_893_);
v_tag_901_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_901_};
return _res;
}
}
else
{
uint8_t v_tag_902_; 
lean_dec(v___x_892_);
lean_dec_ref_known(v_info_777_, 1);
v_tag_902_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_902_};
return _res;
}
}
default: 
{
uint8_t v_tag_903_; 
lean_dec_ref_known(v_info_777_, 1);
lean_dec_ref(v_ci_776_);
v_tag_903_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_903_};
return _res;
}
}
}
else
{
uint8_t v_tag_904_; 
lean_dec_ref(v_info_777_);
lean_dec_ref(v_ci_776_);
v_tag_904_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_904_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2___boxed(lean_object* v_val_905_, lean_object* v___x_906_, lean_object* v_val_907_, lean_object* v___x_908_, lean_object* v_val_909_, lean_object* v_ci_910_, lean_object* v_info_911_, lean_object* v_x_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_){
_start:
{
lean_object* v_res_916_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2(v_val_905_, v___x_906_, v_val_907_, v___x_908_, v_val_909_, v_ci_910_, v_info_911_, v_x_912_, v___y_913_, v___y_914_);
v_res_916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_916_, 0, _res.v0);
}
lean_dec(v___y_914_);
lean_dec_ref(v___y_913_);
lean_dec_ref(v_x_912_);
lean_dec(v_val_909_);
lean_dec_ref(v___x_908_);
lean_dec_ref(v_val_907_);
lean_dec(v_val_905_);
return v_res_916_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9(uint8_t v___x_917_, lean_object* v_val_918_, lean_object* v_val_919_, lean_object* v_val_920_, lean_object* v_as_921_, size_t v_sz_922_, size_t v_i_923_, lean_object* v_b_924_, lean_object* v___y_925_, lean_object* v___y_926_){
_start:
{
uint8_t v___x_928_; 
v___x_928_ = lean_usize_dec_lt(v_i_923_, v_sz_922_);
if (v___x_928_ == 0)
{
uint8_t v_tag_929_; 
lean_dec(v_val_920_);
lean_dec_ref(v_val_919_);
lean_dec(v_val_918_);
v_tag_929_ = 0;
struct lean_results_1 _res = {v_b_924_, v_tag_929_};
return _res;
}
else
{
lean_object* v___x_930_; lean_object* v___f_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___f_934_; lean_object* v_a_935_; lean_object* v___x_936_; lean_object* v___y_937_; uint8_t v___y_938_; 
v___x_930_ = lean_box(v___x_917_);
v___f_931_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__0___boxed), 7, 1);
lean_closure_set(v___f_931_, 0, v___x_930_);
v___x_932_ = l_Lean_Linter_linter_constructorNameAsVariable;
v___x_933_ = lean_box(0);
lean_inc(v_val_920_);
lean_inc_ref(v_val_919_);
lean_inc(v_val_918_);
v___f_934_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2___boxed), 11, 5);
lean_closure_set(v___f_934_, 0, v_val_918_);
lean_closure_set(v___f_934_, 1, v___x_933_);
lean_closure_set(v___f_934_, 2, v_val_919_);
lean_closure_set(v___f_934_, 3, v___x_932_);
lean_closure_set(v___f_934_, 4, v_val_920_);
v_a_935_ = lean_array_uget_borrowed(v_as_921_, v_i_923_);
v___x_936_ = lean_box(0);
lean_inc(v_a_935_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7(v___f_931_, v___f_934_, v___x_936_, v_a_935_, v___y_925_, v___y_926_);
v___y_937_ = _res.v0;
v___y_938_ = _res.v1;
}
if (v___y_938_ == 0)
{
size_t v___x_939_; size_t v___x_940_; 
lean_dec(v___y_937_);
v___x_939_ = ((size_t)1ULL);
v___x_940_ = lean_usize_add(v_i_923_, v___x_939_);
v_i_923_ = v___x_940_;
v_b_924_ = v___x_933_;
goto _start;
}
else
{
lean_dec(v_val_920_);
lean_dec_ref(v_val_919_);
lean_dec(v_val_918_);
struct lean_results_1 _res = {v___y_937_, v___y_938_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___boxed(lean_object* v___x_943_, lean_object* v_val_944_, lean_object* v_val_945_, lean_object* v_val_946_, lean_object* v_as_947_, lean_object* v_sz_948_, lean_object* v_i_949_, lean_object* v_b_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
uint8_t v___x_20415__boxed_954_; size_t v_sz_boxed_955_; size_t v_i_boxed_956_; lean_object* v_res_957_; 
v___x_20415__boxed_954_ = lean_unbox(v___x_943_);
v_sz_boxed_955_ = lean_unbox_usize(v_sz_948_);
lean_dec(v_sz_948_);
v_i_boxed_956_ = lean_unbox_usize(v_i_949_);
lean_dec(v_i_949_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9(v___x_20415__boxed_954_, v_val_944_, v_val_945_, v_val_946_, v_as_947_, v_sz_boxed_955_, v_i_boxed_956_, v_b_950_, v___y_951_, v___y_952_);
v_res_957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_957_, 0, _res.v0);
}
lean_dec(v___y_952_);
lean_dec_ref(v___y_951_);
lean_dec_ref(v_as_947_);
return v_res_957_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(lean_object* v_as_958_, size_t v_lo_959_, size_t v_hi_960_, size_t v_i_961_, size_t v_k_962_){
_start:
{
uint8_t v___x_963_; 
v___x_963_ = lean_usize_dec_lt(v_k_962_, v_hi_960_);
if (v___x_963_ == 0)
{
uint8_t v___x_964_; 
v___x_964_ = lean_usize_dec_eq(v_lo_959_, v_hi_960_);
if (v___x_964_ == 0)
{
lean_object* v_as_965_; uint8_t v___x_966_; 
v_as_965_ = lean_array_uswap(v_as_958_, v_i_961_, v_hi_960_);
v___x_966_ = lean_usize_dec_le(v_hi_960_, v_i_961_);
if (v___x_966_ == 0)
{
lean_object* v___x_967_; size_t v___x_968_; size_t v___x_969_; 
v___x_967_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(v_as_965_, v_lo_959_, v_i_961_, v_lo_959_, v_lo_959_);
v___x_968_ = ((size_t)1ULL);
v___x_969_ = lean_usize_add(v_i_961_, v___x_968_);
v_as_958_ = v___x_967_;
v_lo_959_ = v___x_969_;
v_i_961_ = v___x_969_;
v_k_962_ = v___x_969_;
goto _start;
}
else
{
return v_as_965_;
}
}
else
{
return v_as_958_;
}
}
else
{
lean_object* v___y_972_; uint8_t v___x_984_; 
v___x_984_ = lean_usize_dec_eq(v_k_962_, v_lo_959_);
if (v___x_984_ == 0)
{
v___y_972_ = v_as_958_;
goto v___jp_971_;
}
else
{
size_t v___x_985_; size_t v___x_986_; size_t v___x_987_; size_t v_mid_988_; lean_object* v___y_990_; lean_object* v___y_996_; lean_object* v___x_1001_; lean_object* v___x_1002_; uint8_t v___x_1003_; 
v___x_985_ = lean_usize_sub(v_hi_960_, v_lo_959_);
v___x_986_ = ((size_t)1ULL);
v___x_987_ = lean_usize_shift_right(v___x_985_, v___x_986_);
v_mid_988_ = lean_usize_add(v_lo_959_, v___x_987_);
v___x_1001_ = lean_array_uget_borrowed(v_as_958_, v_mid_988_);
v___x_1002_ = lean_array_uget_borrowed(v_as_958_, v_lo_959_);
v___x_1003_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v___x_1001_, v___x_1002_);
if (v___x_1003_ == 0)
{
v___y_996_ = v_as_958_;
goto v___jp_995_;
}
else
{
lean_object* v___x_1004_; 
v___x_1004_ = lean_array_uswap(v_as_958_, v_lo_959_, v_mid_988_);
v___y_996_ = v___x_1004_;
goto v___jp_995_;
}
v___jp_989_:
{
lean_object* v___x_991_; lean_object* v___x_992_; uint8_t v___x_993_; 
v___x_991_ = lean_array_uget_borrowed(v___y_990_, v_mid_988_);
v___x_992_ = lean_array_uget_borrowed(v___y_990_, v_hi_960_);
v___x_993_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v___x_991_, v___x_992_);
if (v___x_993_ == 0)
{
v___y_972_ = v___y_990_;
goto v___jp_971_;
}
else
{
lean_object* v___x_994_; 
v___x_994_ = lean_array_uswap(v___y_990_, v_mid_988_, v_hi_960_);
v___y_972_ = v___x_994_;
goto v___jp_971_;
}
}
v___jp_995_:
{
lean_object* v___x_997_; lean_object* v___x_998_; uint8_t v___x_999_; 
v___x_997_ = lean_array_uget_borrowed(v___y_996_, v_hi_960_);
v___x_998_ = lean_array_uget_borrowed(v___y_996_, v_lo_959_);
v___x_999_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v___x_997_, v___x_998_);
if (v___x_999_ == 0)
{
v___y_990_ = v___y_996_;
goto v___jp_989_;
}
else
{
lean_object* v___x_1000_; 
v___x_1000_ = lean_array_uswap(v___y_996_, v_lo_959_, v_hi_960_);
v___y_990_ = v___x_1000_;
goto v___jp_989_;
}
}
}
v___jp_971_:
{
lean_object* v___x_973_; lean_object* v___x_974_; uint8_t v___x_975_; 
v___x_973_ = lean_array_uget_borrowed(v___y_972_, v_k_962_);
v___x_974_ = lean_array_uget_borrowed(v___y_972_, v_hi_960_);
v___x_975_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v___x_973_, v___x_974_);
if (v___x_975_ == 0)
{
size_t v___x_976_; size_t v___x_977_; 
v___x_976_ = ((size_t)1ULL);
v___x_977_ = lean_usize_add(v_k_962_, v___x_976_);
v_as_958_ = v___y_972_;
v_k_962_ = v___x_977_;
goto _start;
}
else
{
lean_object* v___x_979_; size_t v___x_980_; size_t v___x_981_; size_t v___x_982_; 
v___x_979_ = lean_array_uswap(v___y_972_, v_i_961_, v_k_962_);
v___x_980_ = ((size_t)1ULL);
v___x_981_ = lean_usize_add(v_i_961_, v___x_980_);
v___x_982_ = lean_usize_add(v_k_962_, v___x_980_);
v_as_958_ = v___x_979_;
v_i_961_ = v___x_981_;
v_k_962_ = v___x_982_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg___boxed(lean_object* v_as_1005_, lean_object* v_lo_1006_, lean_object* v_hi_1007_, lean_object* v_i_1008_, lean_object* v_k_1009_){
_start:
{
size_t v_lo_boxed_1010_; size_t v_hi_boxed_1011_; size_t v_i_boxed_1012_; size_t v_k_boxed_1013_; lean_object* v_res_1014_; 
v_lo_boxed_1010_ = lean_unbox_usize(v_lo_1006_);
lean_dec(v_lo_1006_);
v_hi_boxed_1011_ = lean_unbox_usize(v_hi_1007_);
lean_dec(v_hi_1007_);
v_i_boxed_1012_ = lean_unbox_usize(v_i_1008_);
lean_dec(v_i_1008_);
v_k_boxed_1013_ = lean_unbox_usize(v_k_1009_);
lean_dec(v_k_1009_);
v_res_1014_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(v_as_1005_, v_lo_boxed_1010_, v_hi_boxed_1011_, v_i_boxed_1012_, v_k_boxed_1013_);
return v_res_1014_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28(lean_object* v_opts_1015_, lean_object* v_opt_1016_){
_start:
{
lean_object* v_name_1017_; lean_object* v_defValue_1018_; lean_object* v_map_1019_; lean_object* v___x_1020_; 
v_name_1017_ = lean_ctor_get(v_opt_1016_, 0);
v_defValue_1018_ = lean_ctor_get(v_opt_1016_, 1);
v_map_1019_ = lean_ctor_get(v_opts_1015_, 0);
v___x_1020_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1019_, v_name_1017_);
if (!lean_is_scalar(v___x_1020_))
{
lean_object* v_val_1022_; 
v_val_1022_ = lean_ctor_get(v___x_1020_, 0);
lean_inc(v_val_1022_);
lean_dec_ref_known(v___x_1020_, 1);
if (lean_obj_tag(v_val_1022_) == 1)
{
uint8_t v_v_1023_; 
v_v_1023_ = lean_ctor_get_uint8(v_val_1022_, 0);
lean_dec_ref_known(v_val_1022_, 0);
return v_v_1023_;
}
else
{
uint8_t v___x_1024_; 
lean_dec(v_val_1022_);
v___x_1024_ = lean_unbox(v_defValue_1018_);
return v___x_1024_;
}
}
else
{
uint8_t v___x_1021_; 
v___x_1021_ = lean_unbox(v_defValue_1018_);
return v___x_1021_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28___boxed(lean_object* v_opts_1025_, lean_object* v_opt_1026_){
_start:
{
uint8_t v_res_1027_; lean_object* v_r_1028_; 
v_res_1027_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28(v_opts_1025_, v_opt_1026_);
lean_dec_ref(v_opt_1026_);
lean_dec_ref(v_opts_1025_);
v_r_1028_ = lean_box(v_res_1027_);
return v_r_1028_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0(uint8_t v_suppressElabErrors_1030_, lean_object* v_x_1031_){
_start:
{
if (lean_obj_tag(v_x_1031_) == 1)
{
lean_object* v_pre_1032_; 
v_pre_1032_ = lean_ctor_get(v_x_1031_, 0);
if (lean_obj_tag(v_pre_1032_) == 0)
{
lean_object* v_str_1033_; lean_object* v___x_1034_; uint8_t v___x_1035_; 
v_str_1033_ = lean_ctor_get(v_x_1031_, 1);
v___x_1034_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___closed__0));
v___x_1035_ = lean_string_dec_eq(v_str_1033_, v___x_1034_);
if (v___x_1035_ == 0)
{
return v___x_1035_;
}
else
{
return v_suppressElabErrors_1030_;
}
}
else
{
uint8_t v___x_1036_; 
v___x_1036_ = 0;
return v___x_1036_;
}
}
else
{
uint8_t v___x_1037_; 
v___x_1037_ = 0;
return v___x_1037_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___boxed(lean_object* v_suppressElabErrors_1038_, lean_object* v_x_1039_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1040_; uint8_t v_res_1041_; lean_object* v_r_1042_; 
v_suppressElabErrors_boxed_1040_ = lean_unbox(v_suppressElabErrors_1038_);
v_res_1041_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0(v_suppressElabErrors_boxed_1040_, v_x_1039_);
lean_dec(v_x_1039_);
v_r_1042_ = lean_box(v_res_1041_);
return v_r_1042_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0(void){
_start:
{
lean_object* v___x_1043_; 
v___x_1043_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1043_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1(void){
_start:
{
lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1044_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0);
v___x_1045_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1044_);
return v___x_1045_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2(void){
_start:
{
lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; 
v___x_1046_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1);
v___x_1047_ = lean_unsigned_to_nat(0u);
v___x_1048_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1048_, 0, v___x_1047_);
lean_ctor_set(v___x_1048_, 1, v___x_1047_);
lean_ctor_set(v___x_1048_, 2, v___x_1047_);
lean_ctor_set(v___x_1048_, 3, v___x_1047_);
lean_ctor_set(v___x_1048_, 4, v___x_1046_);
lean_ctor_set(v___x_1048_, 5, v___x_1046_);
lean_ctor_set(v___x_1048_, 6, v___x_1046_);
lean_ctor_set(v___x_1048_, 7, v___x_1046_);
lean_ctor_set(v___x_1048_, 8, v___x_1046_);
lean_ctor_set(v___x_1048_, 9, v___x_1046_);
lean_ctor_set(v___x_1048_, 10, v___x_1046_);
return v___x_1048_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3(void){
_start:
{
lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; 
v___x_1049_ = lean_unsigned_to_nat(32u);
v___x_1050_ = lean_mk_empty_array_with_capacity(v___x_1049_);
v___x_1051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1051_, 0, v___x_1050_);
return v___x_1051_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4(void){
_start:
{
size_t v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; 
v___x_1052_ = ((size_t)5ULL);
v___x_1053_ = lean_unsigned_to_nat(0u);
v___x_1054_ = lean_unsigned_to_nat(32u);
v___x_1055_ = lean_mk_empty_array_with_capacity(v___x_1054_);
v___x_1056_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3);
v___x_1057_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1057_, 0, v___x_1056_);
lean_ctor_set(v___x_1057_, 1, v___x_1055_);
lean_ctor_set(v___x_1057_, 2, v___x_1053_);
lean_ctor_set(v___x_1057_, 3, v___x_1053_);
lean_ctor_set_usize(v___x_1057_, 4, v___x_1052_);
return v___x_1057_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5(void){
_start:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1058_ = lean_box(1);
v___x_1059_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4);
v___x_1060_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1);
v___x_1061_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1060_);
lean_ctor_set(v___x_1061_, 1, v___x_1059_);
lean_ctor_set(v___x_1061_, 2, v___x_1058_);
return v___x_1061_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(lean_object* v_msgData_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v___x_1065_; lean_object* v_env_1066_; uint8_t v___x_1067_; lean_object* v_env_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v_scopes_1071_; lean_object* v___x_1072_; lean_object* v_opts_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; uint8_t v_tag_1078_; 
v___x_1065_ = lean_st_ref_get(v___y_1063_);
v_env_1066_ = lean_ctor_get(v___x_1065_, 0);
lean_inc_ref(v_env_1066_);
lean_dec(v___x_1065_);
v___x_1067_ = 0;
v_env_1068_ = l_Lean_Environment_setRecordingDeps(v_env_1066_, v___x_1067_);
v___x_1069_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1070_ = lean_st_ref_get(v___y_1063_);
v_scopes_1071_ = lean_ctor_get(v___x_1070_, 2);
lean_inc(v_scopes_1071_);
lean_dec(v___x_1070_);
v___x_1072_ = l_List_head_x21___redArg(v___x_1069_, v_scopes_1071_);
lean_dec(v_scopes_1071_);
v_opts_1073_ = lean_ctor_get(v___x_1072_, 1);
lean_inc_ref(v_opts_1073_);
lean_dec(v___x_1072_);
v___x_1074_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2);
v___x_1075_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5);
v___x_1076_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1076_, 0, v_env_1068_);
lean_ctor_set(v___x_1076_, 1, v___x_1074_);
lean_ctor_set(v___x_1076_, 2, v___x_1075_);
lean_ctor_set(v___x_1076_, 3, v_opts_1073_);
v___x_1077_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
lean_ctor_set(v___x_1077_, 1, v_msgData_1062_);
v_tag_1078_ = 0;
struct lean_results_1 _res = {v___x_1077_, v_tag_1078_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___boxed(lean_object* v_msgData_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
lean_object* v_res_1082_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(v_msgData_1079_, v___y_1080_);
v_res_1082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1082_, 0, _res.v0);
}
lean_dec(v___y_1080_);
return v_res_1082_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18(lean_object* v_ref_1084_, lean_object* v_msgData_1085_, uint8_t v_severity_1086_, uint8_t v_isSilent_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
lean_object* v___y_1092_; lean_object* v___y_1093_; uint8_t v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v___y_1097_; uint8_t v___y_1098_; lean_object* v___y_1099_; uint8_t v___y_1137_; uint8_t v___y_1138_; lean_object* v___y_1139_; lean_object* v___y_1140_; uint8_t v___y_1157_; lean_object* v___y_1158_; uint8_t v___y_1159_; lean_object* v___y_1160_; uint8_t v___y_1164_; uint8_t v___y_1165_; uint8_t v___x_1173_; uint8_t v___y_1175_; uint8_t v___x_1185_; 
v___x_1173_ = 2;
v___x_1185_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1086_, v___x_1173_);
if (v___x_1185_ == 0)
{
v___y_1175_ = v___x_1185_;
goto v___jp_1174_;
}
else
{
uint8_t v___x_1186_; 
lean_inc_ref(v_msgData_1085_);
v___x_1186_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1085_);
if (v___x_1186_ == 0)
{
v___y_1175_ = v___x_1186_;
goto v___jp_1174_;
}
else
{
lean_object* v___x_1187_; uint8_t v_tag_1188_; 
lean_dec_ref(v_msgData_1085_);
v___x_1187_ = lean_box(0);
v_tag_1188_ = 0;
struct lean_results_1 _res = {v___x_1187_, v_tag_1188_};
return _res;
}
}
v___jp_1091_:
{
lean_object* v___y_1100_; uint8_t v___y_1101_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_1099_);
v___y_1100_ = _res.v0;
v___y_1101_ = _res.v1;
}
if (v___y_1101_ == 0)
{
lean_object* v_currNamespace_1102_; lean_object* v___y_1103_; uint8_t v___y_1104_; 
v_currNamespace_1102_ = lean_ctor_get(v___y_1100_, 2);
lean_inc(v_currNamespace_1102_);
lean_dec(v___y_1100_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_1099_);
v___y_1103_ = _res.v0;
v___y_1104_ = _res.v1;
}
if (v___y_1104_ == 0)
{
lean_object* v_openDecls_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v_env_1110_; lean_object* v_messages_1111_; lean_object* v_scopes_1112_; lean_object* v_usedQuotCtxts_1113_; lean_object* v_nextMacroScope_1114_; lean_object* v_maxRecDepth_1115_; lean_object* v_ngen_1116_; lean_object* v_auxDeclNGen_1117_; lean_object* v_infoState_1118_; lean_object* v_traceState_1119_; lean_object* v_snapshotTasks_1120_; lean_object* v_prevLinterStates_1121_; lean_object* v_codeQualityEntryTasks_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1133_; 
v_openDecls_1105_ = lean_ctor_get(v___y_1103_, 3);
lean_inc(v_openDecls_1105_);
lean_dec(v___y_1103_);
v___x_1106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1106_, 0, v_currNamespace_1102_);
lean_ctor_set(v___x_1106_, 1, v_openDecls_1105_);
v___x_1107_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1107_, 0, v___x_1106_);
lean_ctor_set(v___x_1107_, 1, v___y_1093_);
lean_inc_ref(v___y_1095_);
lean_inc_ref(v___y_1096_);
v___x_1108_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1108_, 0, v___y_1096_);
lean_ctor_set(v___x_1108_, 1, v___y_1097_);
lean_ctor_set(v___x_1108_, 2, v___y_1092_);
lean_ctor_set(v___x_1108_, 3, v___y_1095_);
lean_ctor_set(v___x_1108_, 4, v___x_1107_);
lean_ctor_set_uint8(v___x_1108_, sizeof(void*)*5, v___y_1098_);
lean_ctor_set_uint8(v___x_1108_, sizeof(void*)*5 + 1, v___y_1094_);
lean_ctor_set_uint8(v___x_1108_, sizeof(void*)*5 + 2, v_isSilent_1087_);
v___x_1109_ = lean_st_ref_take(v___y_1099_);
v_env_1110_ = lean_ctor_get(v___x_1109_, 0);
v_messages_1111_ = lean_ctor_get(v___x_1109_, 1);
v_scopes_1112_ = lean_ctor_get(v___x_1109_, 2);
v_usedQuotCtxts_1113_ = lean_ctor_get(v___x_1109_, 3);
v_nextMacroScope_1114_ = lean_ctor_get(v___x_1109_, 4);
v_maxRecDepth_1115_ = lean_ctor_get(v___x_1109_, 5);
v_ngen_1116_ = lean_ctor_get(v___x_1109_, 6);
v_auxDeclNGen_1117_ = lean_ctor_get(v___x_1109_, 7);
v_infoState_1118_ = lean_ctor_get(v___x_1109_, 8);
v_traceState_1119_ = lean_ctor_get(v___x_1109_, 9);
v_snapshotTasks_1120_ = lean_ctor_get(v___x_1109_, 10);
v_prevLinterStates_1121_ = lean_ctor_get(v___x_1109_, 11);
v_codeQualityEntryTasks_1122_ = lean_ctor_get(v___x_1109_, 12);
v_isSharedCheck_1133_ = !lean_is_exclusive(v___x_1109_);
if (v_isSharedCheck_1133_ == 0)
{
v___x_1124_ = v___x_1109_;
v_isShared_1125_ = v_isSharedCheck_1133_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_codeQualityEntryTasks_1122_);
lean_inc(v_prevLinterStates_1121_);
lean_inc(v_snapshotTasks_1120_);
lean_inc(v_traceState_1119_);
lean_inc(v_infoState_1118_);
lean_inc(v_auxDeclNGen_1117_);
lean_inc(v_ngen_1116_);
lean_inc(v_maxRecDepth_1115_);
lean_inc(v_nextMacroScope_1114_);
lean_inc(v_usedQuotCtxts_1113_);
lean_inc(v_scopes_1112_);
lean_inc(v_messages_1111_);
lean_inc(v_env_1110_);
lean_dec(v___x_1109_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1133_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1129_; 
v___x_1126_ = lean_box(0);
v___x_1127_ = l_Lean_MessageLog_add(v___x_1108_, v_messages_1111_);
if (v_isShared_1125_ == 0)
{
lean_ctor_set(v___x_1124_, 1, v___x_1127_);
v___x_1129_ = v___x_1124_;
goto v_reusejp_1128_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v_env_1110_);
lean_ctor_set(v_reuseFailAlloc_1132_, 1, v___x_1127_);
lean_ctor_set(v_reuseFailAlloc_1132_, 2, v_scopes_1112_);
lean_ctor_set(v_reuseFailAlloc_1132_, 3, v_usedQuotCtxts_1113_);
lean_ctor_set(v_reuseFailAlloc_1132_, 4, v_nextMacroScope_1114_);
lean_ctor_set(v_reuseFailAlloc_1132_, 5, v_maxRecDepth_1115_);
lean_ctor_set(v_reuseFailAlloc_1132_, 6, v_ngen_1116_);
lean_ctor_set(v_reuseFailAlloc_1132_, 7, v_auxDeclNGen_1117_);
lean_ctor_set(v_reuseFailAlloc_1132_, 8, v_infoState_1118_);
lean_ctor_set(v_reuseFailAlloc_1132_, 9, v_traceState_1119_);
lean_ctor_set(v_reuseFailAlloc_1132_, 10, v_snapshotTasks_1120_);
lean_ctor_set(v_reuseFailAlloc_1132_, 11, v_prevLinterStates_1121_);
lean_ctor_set(v_reuseFailAlloc_1132_, 12, v_codeQualityEntryTasks_1122_);
v___x_1129_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1128_;
}
v_reusejp_1128_:
{
lean_object* v___x_1130_; uint8_t v_tag_1131_; 
v___x_1130_ = lean_st_ref_put(v___y_1099_, v___x_1129_);
v_tag_1131_ = 0;
struct lean_results_1 _res = {v___x_1126_, v_tag_1131_};
return _res;
}
}
}
else
{
uint8_t v_tag_1134_; 
lean_dec(v_currNamespace_1102_);
lean_dec_ref(v___y_1097_);
lean_dec_ref(v___y_1093_);
lean_dec(v___y_1092_);
v_tag_1134_ = 1;
struct lean_results_1 _res = {v___y_1103_, v_tag_1134_};
return _res;
}
}
else
{
uint8_t v_tag_1135_; 
lean_dec_ref(v___y_1097_);
lean_dec_ref(v___y_1093_);
lean_dec(v___y_1092_);
v_tag_1135_ = 1;
struct lean_results_1 _res = {v___y_1100_, v_tag_1135_};
return _res;
}
}
v___jp_1136_:
{
lean_object* v_fileName_1141_; lean_object* v_fileMap_1142_; uint8_t v_suppressElabErrors_1143_; lean_object* v___x_1144_; lean_object* v___f_1145_; lean_object* v___x_1146_; lean_object* v___y_1147_; uint8_t v___y_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; 
v_fileName_1141_ = lean_ctor_get(v___y_1088_, 0);
v_fileMap_1142_ = lean_ctor_get(v___y_1088_, 1);
v_suppressElabErrors_1143_ = lean_ctor_get_uint8(v___y_1088_, sizeof(void*)*10);
v___x_1144_ = lean_box(v_suppressElabErrors_1143_);
v___f_1145_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1145_, 0, v___x_1144_);
v___x_1146_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1085_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(v___x_1146_, v___y_1089_);
v___y_1147_ = _res.v0;
v___y_1148_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_1142_, 2);
v___x_1149_ = l_Lean_FileMap_toPosition(v_fileMap_1142_, v___y_1139_);
lean_dec(v___y_1139_);
v___x_1150_ = l_Lean_FileMap_toPosition(v_fileMap_1142_, v___y_1140_);
lean_dec(v___y_1140_);
v___x_1151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1150_);
v___x_1152_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___closed__0));
if (v_suppressElabErrors_1143_ == 0)
{
lean_dec_ref(v___f_1145_);
v___y_1092_ = v___x_1151_;
v___y_1093_ = v___y_1147_;
v___y_1094_ = v___y_1137_;
v___y_1095_ = v___x_1152_;
v___y_1096_ = v_fileName_1141_;
v___y_1097_ = v___x_1149_;
v___y_1098_ = v___y_1138_;
v___y_1099_ = v___y_1089_;
goto v___jp_1091_;
}
else
{
uint8_t v___x_1153_; 
lean_inc(v___y_1147_);
v___x_1153_ = l_Lean_MessageData_hasTag(v___f_1145_, v___y_1147_);
if (v___x_1153_ == 0)
{
lean_object* v___x_1154_; uint8_t v_tag_1155_; 
lean_dec_ref_known(v___x_1151_, 1);
lean_dec_ref(v___x_1149_);
lean_dec(v___y_1147_);
v___x_1154_ = lean_box(0);
v_tag_1155_ = 0;
struct lean_results_1 _res = {v___x_1154_, v_tag_1155_};
return _res;
}
else
{
v___y_1092_ = v___x_1151_;
v___y_1093_ = v___y_1147_;
v___y_1094_ = v___y_1137_;
v___y_1095_ = v___x_1152_;
v___y_1096_ = v_fileName_1141_;
v___y_1097_ = v___x_1149_;
v___y_1098_ = v___y_1138_;
v___y_1099_ = v___y_1089_;
goto v___jp_1091_;
}
}
}
v___jp_1156_:
{
lean_object* v___x_1161_; 
v___x_1161_ = l_Lean_Syntax_getTailPos_x3f(v___y_1158_, v___y_1159_);
lean_dec(v___y_1158_);
if (!lean_is_scalar(v___x_1161_))
{
lean_object* v_val_1162_; 
v_val_1162_ = lean_ctor_get(v___x_1161_, 0);
lean_inc(v_val_1162_);
lean_dec_ref_known(v___x_1161_, 1);
v___y_1137_ = v___y_1157_;
v___y_1138_ = v___y_1159_;
v___y_1139_ = v___y_1160_;
v___y_1140_ = v_val_1162_;
goto v___jp_1136_;
}
else
{
lean_inc(v___y_1160_);
v___y_1137_ = v___y_1157_;
v___y_1138_ = v___y_1159_;
v___y_1139_ = v___y_1160_;
v___y_1140_ = v___y_1160_;
goto v___jp_1136_;
}
}
v___jp_1163_:
{
lean_object* v___y_1166_; uint8_t v___y_1167_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_1088_);
v___y_1166_ = _res.v0;
v___y_1167_ = _res.v1;
}
if (v___y_1167_ == 0)
{
lean_object* v_ref_1168_; lean_object* v___x_1169_; 
v_ref_1168_ = l_Lean_replaceRef(v_ref_1084_, v___y_1166_);
lean_dec(v___y_1166_);
v___x_1169_ = l_Lean_Syntax_getPos_x3f(v_ref_1168_, v___y_1164_);
if (!lean_is_scalar(v___x_1169_))
{
lean_object* v_val_1171_; 
v_val_1171_ = lean_ctor_get(v___x_1169_, 0);
lean_inc(v_val_1171_);
lean_dec_ref_known(v___x_1169_, 1);
v___y_1157_ = v___y_1165_;
v___y_1158_ = v_ref_1168_;
v___y_1159_ = v___y_1164_;
v___y_1160_ = v_val_1171_;
goto v___jp_1156_;
}
else
{
lean_object* v___x_1170_; 
v___x_1170_ = lean_unsigned_to_nat(0u);
v___y_1157_ = v___y_1165_;
v___y_1158_ = v_ref_1168_;
v___y_1159_ = v___y_1164_;
v___y_1160_ = v___x_1170_;
goto v___jp_1156_;
}
}
else
{
uint8_t v_tag_1172_; 
lean_dec_ref(v_msgData_1085_);
v_tag_1172_ = 1;
struct lean_results_1 _res = {v___y_1166_, v_tag_1172_};
return _res;
}
}
v___jp_1174_:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v_scopes_1178_; lean_object* v___x_1179_; lean_object* v_opts_1180_; uint8_t v___x_1181_; uint8_t v___x_1182_; 
v___x_1176_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1177_ = lean_st_ref_get(v___y_1089_);
v_scopes_1178_ = lean_ctor_get(v___x_1177_, 2);
lean_inc(v_scopes_1178_);
lean_dec(v___x_1177_);
v___x_1179_ = l_List_head_x21___redArg(v___x_1176_, v_scopes_1178_);
lean_dec(v_scopes_1178_);
v_opts_1180_ = lean_ctor_get(v___x_1179_, 1);
lean_inc_ref(v_opts_1180_);
lean_dec(v___x_1179_);
v___x_1181_ = 1;
v___x_1182_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1086_, v___x_1181_);
if (v___x_1182_ == 0)
{
lean_dec_ref(v_opts_1180_);
v___y_1164_ = v___y_1175_;
v___y_1165_ = v_severity_1086_;
goto v___jp_1163_;
}
else
{
lean_object* v___x_1183_; uint8_t v___x_1184_; 
v___x_1183_ = l_Lean_warningAsError;
v___x_1184_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28(v_opts_1180_, v___x_1183_);
lean_dec_ref(v_opts_1180_);
if (v___x_1184_ == 0)
{
v___y_1164_ = v___y_1175_;
v___y_1165_ = v_severity_1086_;
goto v___jp_1163_;
}
else
{
v___y_1164_ = v___y_1175_;
v___y_1165_ = v___x_1173_;
goto v___jp_1163_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___boxed(lean_object* v_ref_1189_, lean_object* v_msgData_1190_, lean_object* v_severity_1191_, lean_object* v_isSilent_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_){
_start:
{
uint8_t v_severity_boxed_1196_; uint8_t v_isSilent_boxed_1197_; lean_object* v_res_1198_; 
v_severity_boxed_1196_ = lean_unbox(v_severity_1191_);
v_isSilent_boxed_1197_ = lean_unbox(v_isSilent_1192_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18(v_ref_1189_, v_msgData_1190_, v_severity_boxed_1196_, v_isSilent_boxed_1197_, v___y_1193_, v___y_1194_);
v_res_1198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1198_, 0, _res.v0);
}
lean_dec(v___y_1194_);
lean_dec_ref(v___y_1193_);
lean_dec(v_ref_1189_);
return v_res_1198_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13(lean_object* v_ref_1199_, lean_object* v_msgData_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_){
_start:
{
uint8_t v___x_1204_; uint8_t v___x_1205_; 
v___x_1204_ = 1;
v___x_1205_ = 0;
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18(v_ref_1199_, v_msgData_1200_, v___x_1204_, v___x_1205_, v___y_1201_, v___y_1202_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13___boxed(lean_object* v_ref_1208_, lean_object* v_msgData_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_){
_start:
{
lean_object* v_res_1213_; 
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13(v_ref_1208_, v_msgData_1209_, v___y_1210_, v___y_1211_);
v_res_1213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1213_, 0, _res.v0);
}
lean_dec(v___y_1211_);
lean_dec_ref(v___y_1210_);
lean_dec(v_ref_1208_);
return v_res_1213_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1(void){
_start:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; 
v___x_1215_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__0));
v___x_1216_ = l_Lean_stringToMessageData(v___x_1215_);
return v___x_1216_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3(void){
_start:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1218_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__2));
v___x_1219_ = l_Lean_stringToMessageData(v___x_1218_);
return v___x_1219_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8(lean_object* v_linterOption_1220_, lean_object* v_stx_1221_, lean_object* v_msg_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_){
_start:
{
lean_object* v_name_1226_; lean_object* v___x_1228_; uint8_t v_isShared_1229_; uint8_t v_isSharedCheck_1245_; 
v_name_1226_ = lean_ctor_get(v_linterOption_1220_, 0);
v_isSharedCheck_1245_ = !lean_is_exclusive(v_linterOption_1220_);
if (v_isSharedCheck_1245_ == 0)
{
lean_object* v_unused_1246_; 
v_unused_1246_ = lean_ctor_get(v_linterOption_1220_, 1);
lean_dec(v_unused_1246_);
v___x_1228_ = v_linterOption_1220_;
v_isShared_1229_ = v_isSharedCheck_1245_;
goto v_resetjp_1227_;
}
else
{
lean_inc(v_name_1226_);
lean_dec(v_linterOption_1220_);
v___x_1228_ = lean_box(0);
v_isShared_1229_ = v_isSharedCheck_1245_;
goto v_resetjp_1227_;
}
v_resetjp_1227_:
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1233_; 
v___x_1230_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1, &l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1);
lean_inc(v_name_1226_);
v___x_1231_ = l_Lean_MessageData_ofName(v_name_1226_);
if (v_isShared_1229_ == 0)
{
lean_ctor_set_tag(v___x_1228_, 8);
lean_ctor_set(v___x_1228_, 1, v___x_1231_);
lean_ctor_set(v___x_1228_, 0, v___x_1230_);
v___x_1233_ = v___x_1228_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1244_, 0, v___x_1230_);
lean_ctor_set(v_reuseFailAlloc_1244_, 1, v___x_1231_);
v___x_1233_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v_disable_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___y_1242_; uint8_t v___y_1243_; 
v___x_1234_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3, &l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3);
v___x_1235_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1235_, 0, v___x_1233_);
lean_ctor_set(v___x_1235_, 1, v___x_1234_);
v_disable_1236_ = l_Lean_MessageData_note(v___x_1235_);
v___x_1237_ = l_Lean_Linter_linterMessageTag;
v___x_1238_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1238_, 0, v_msg_1222_);
lean_ctor_set(v___x_1238_, 1, v_disable_1236_);
v___x_1239_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1239_, 0, v___x_1237_);
lean_ctor_set(v___x_1239_, 1, v___x_1238_);
v___x_1240_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1240_, 0, v_name_1226_);
lean_ctor_set(v___x_1240_, 1, v___x_1239_);
lean_inc(v_stx_1221_);
v___x_1241_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_1241_, 0, v_stx_1221_);
lean_ctor_set(v___x_1241_, 1, v___x_1240_);
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13(v_stx_1221_, v___x_1241_, v___y_1223_, v___y_1224_);
v___y_1242_ = _res.v0;
v___y_1243_ = _res.v1;
}
lean_dec(v_stx_1221_);
struct lean_results_1 _res = {v___y_1242_, v___y_1243_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___boxed(lean_object* v_linterOption_1247_, lean_object* v_stx_1248_, lean_object* v_msg_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_){
_start:
{
lean_object* v_res_1253_; 
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8(v_linterOption_1247_, v_stx_1248_, v_msg_1249_, v___y_1250_, v___y_1251_);
v_res_1253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1253_, 0, _res.v0);
}
lean_dec(v___y_1251_);
lean_dec_ref(v___y_1250_);
return v_res_1253_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1(void){
_start:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___x_1255_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__0));
v___x_1256_ = l_Lean_stringToMessageData(v___x_1255_);
return v___x_1256_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3(void){
_start:
{
lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1258_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__2));
v___x_1259_ = l_Lean_stringToMessageData(v___x_1258_);
return v___x_1259_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5(void){
_start:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1261_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__4));
v___x_1262_ = l_Lean_stringToMessageData(v___x_1261_);
return v___x_1262_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7(void){
_start:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1264_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__6));
v___x_1265_ = l_Lean_stringToMessageData(v___x_1264_);
return v___x_1265_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9(void){
_start:
{
lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1267_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__8));
v___x_1268_ = l_Lean_stringToMessageData(v___x_1267_);
return v___x_1268_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11(void){
_start:
{
lean_object* v___x_1270_; lean_object* v___x_1271_; 
v___x_1270_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__10));
v___x_1271_ = l_Lean_stringToMessageData(v___x_1270_);
return v___x_1271_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10(lean_object* v_val_1272_, lean_object* v_as_1273_, size_t v_sz_1274_, size_t v_i_1275_, lean_object* v_b_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_){
_start:
{
lean_object* v_a_1281_; uint8_t v___x_1286_; 
v___x_1286_ = lean_usize_dec_lt(v_i_1275_, v_sz_1274_);
if (v___x_1286_ == 0)
{
uint8_t v_tag_1287_; 
v_tag_1287_ = 0;
struct lean_results_1 _res = {v_b_1276_, v_tag_1287_};
return _res;
}
else
{
lean_object* v_a_1288_; lean_object* v_snd_1289_; lean_object* v_snd_1290_; lean_object* v_fst_1291_; lean_object* v___x_1293_; uint8_t v_isShared_1294_; uint8_t v_isSharedCheck_1336_; 
v_a_1288_ = lean_array_uget(v_as_1273_, v_i_1275_);
v_snd_1289_ = lean_ctor_get(v_a_1288_, 1);
lean_inc(v_snd_1289_);
v_snd_1290_ = lean_ctor_get(v_snd_1289_, 1);
lean_inc(v_snd_1290_);
v_fst_1291_ = lean_ctor_get(v_a_1288_, 0);
v_isSharedCheck_1336_ = !lean_is_exclusive(v_a_1288_);
if (v_isSharedCheck_1336_ == 0)
{
lean_object* v_unused_1337_; 
v_unused_1337_ = lean_ctor_get(v_a_1288_, 1);
lean_dec(v_unused_1337_);
v___x_1293_ = v_a_1288_;
v_isShared_1294_ = v_isSharedCheck_1336_;
goto v_resetjp_1292_;
}
else
{
lean_inc(v_fst_1291_);
lean_dec(v_a_1288_);
v___x_1293_ = lean_box(0);
v_isShared_1294_ = v_isSharedCheck_1336_;
goto v_resetjp_1292_;
}
v_resetjp_1292_:
{
lean_object* v_fst_1295_; lean_object* v___x_1297_; uint8_t v_isShared_1298_; uint8_t v_isSharedCheck_1334_; 
v_fst_1295_ = lean_ctor_get(v_snd_1289_, 0);
v_isSharedCheck_1334_ = !lean_is_exclusive(v_snd_1289_);
if (v_isSharedCheck_1334_ == 0)
{
lean_object* v_unused_1335_; 
v_unused_1335_ = lean_ctor_get(v_snd_1289_, 1);
lean_dec(v_unused_1335_);
v___x_1297_ = v_snd_1289_;
v_isShared_1298_ = v_isSharedCheck_1334_;
goto v_resetjp_1296_;
}
else
{
lean_inc(v_fst_1295_);
lean_dec(v_snd_1289_);
v___x_1297_ = lean_box(0);
v_isShared_1298_ = v_isSharedCheck_1334_;
goto v_resetjp_1296_;
}
v_resetjp_1296_:
{
lean_object* v_fst_1299_; lean_object* v_snd_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1333_; 
v_fst_1299_ = lean_ctor_get(v_snd_1290_, 0);
v_snd_1300_ = lean_ctor_get(v_snd_1290_, 1);
v_isSharedCheck_1333_ = !lean_is_exclusive(v_snd_1290_);
if (v_isSharedCheck_1333_ == 0)
{
v___x_1302_ = v_snd_1290_;
v_isShared_1303_ = v_isSharedCheck_1333_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_snd_1300_);
lean_inc(v_fst_1299_);
lean_dec(v_snd_1290_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1333_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; uint8_t v___x_1307_; 
v___x_1304_ = l_Lean_Linter_linter_constructorNameAsVariable;
v___x_1305_ = lean_box(0);
v___x_1306_ = lean_st_ref_get(v_val_1272_);
v___x_1307_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(v___x_1306_, v_fst_1291_);
lean_dec(v_fst_1291_);
lean_dec(v___x_1306_);
if (v___x_1307_ == 0)
{
lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1311_; 
v___x_1308_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1);
v___x_1309_ = l_Lean_MessageData_ofName(v_fst_1299_);
lean_inc_ref(v___x_1309_);
if (v_isShared_1303_ == 0)
{
lean_ctor_set_tag(v___x_1302_, 8);
lean_ctor_set(v___x_1302_, 1, v___x_1309_);
lean_ctor_set(v___x_1302_, 0, v___x_1308_);
v___x_1311_ = v___x_1302_;
goto v_reusejp_1310_;
}
else
{
lean_object* v_reuseFailAlloc_1332_; 
v_reuseFailAlloc_1332_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1332_, 0, v___x_1308_);
lean_ctor_set(v_reuseFailAlloc_1332_, 1, v___x_1309_);
v___x_1311_ = v_reuseFailAlloc_1332_;
goto v_reusejp_1310_;
}
v_reusejp_1310_:
{
lean_object* v___x_1312_; lean_object* v___x_1314_; 
v___x_1312_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3);
if (v_isShared_1298_ == 0)
{
lean_ctor_set_tag(v___x_1297_, 8);
lean_ctor_set(v___x_1297_, 1, v___x_1312_);
lean_ctor_set(v___x_1297_, 0, v___x_1311_);
v___x_1314_ = v___x_1297_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1331_; 
v_reuseFailAlloc_1331_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1331_, 0, v___x_1311_);
lean_ctor_set(v_reuseFailAlloc_1331_, 1, v___x_1312_);
v___x_1314_ = v_reuseFailAlloc_1331_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
lean_object* v___x_1315_; lean_object* v___x_1317_; 
v___x_1315_ = l_Lean_MessageData_ofName(v_snd_1300_);
lean_inc_ref(v___x_1315_);
if (v_isShared_1294_ == 0)
{
lean_ctor_set_tag(v___x_1293_, 8);
lean_ctor_set(v___x_1293_, 1, v___x_1315_);
lean_ctor_set(v___x_1293_, 0, v___x_1314_);
v___x_1317_ = v___x_1293_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v___x_1314_);
lean_ctor_set(v_reuseFailAlloc_1330_, 1, v___x_1315_);
v___x_1317_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___y_1328_; uint8_t v___y_1329_; 
v___x_1318_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5);
v___x_1319_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1319_, 0, v___x_1317_);
lean_ctor_set(v___x_1319_, 1, v___x_1318_);
v___x_1320_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7);
v___x_1321_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1320_);
lean_ctor_set(v___x_1321_, 1, v___x_1309_);
v___x_1322_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9);
v___x_1323_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1323_, 0, v___x_1321_);
lean_ctor_set(v___x_1323_, 1, v___x_1322_);
v___x_1324_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1324_, 0, v___x_1323_);
lean_ctor_set(v___x_1324_, 1, v___x_1315_);
v___x_1325_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11);
v___x_1326_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1326_, 0, v___x_1324_);
lean_ctor_set(v___x_1326_, 1, v___x_1325_);
v___x_1327_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1319_);
lean_ctor_set(v___x_1327_, 1, v___x_1326_);
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8(v___x_1304_, v_fst_1295_, v___x_1327_, v___y_1277_, v___y_1278_);
v___y_1328_ = _res.v0;
v___y_1329_ = _res.v1;
}
if (v___y_1329_ == 0)
{
lean_dec(v___y_1328_);
v_a_1281_ = v___x_1305_;
goto v___jp_1280_;
}
else
{
struct lean_results_1 _res = {v___y_1328_, v___y_1329_};
return _res;
}
}
}
}
}
else
{
lean_del_object(v___x_1302_);
lean_dec(v_snd_1300_);
lean_dec(v_fst_1299_);
lean_del_object(v___x_1297_);
lean_dec(v_fst_1295_);
lean_del_object(v___x_1293_);
v_a_1281_ = v___x_1305_;
goto v___jp_1280_;
}
}
}
}
}
v___jp_1280_:
{
size_t v___x_1282_; size_t v___x_1283_; 
v___x_1282_ = ((size_t)1ULL);
v___x_1283_ = lean_usize_add(v_i_1275_, v___x_1282_);
v_i_1275_ = v___x_1283_;
v_b_1276_ = v_a_1281_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___boxed(lean_object* v_val_1338_, lean_object* v_as_1339_, lean_object* v_sz_1340_, lean_object* v_i_1341_, lean_object* v_b_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_){
_start:
{
size_t v_sz_boxed_1346_; size_t v_i_boxed_1347_; lean_object* v_res_1348_; 
v_sz_boxed_1346_ = lean_unbox_usize(v_sz_1340_);
lean_dec(v_sz_1340_);
v_i_boxed_1347_ = lean_unbox_usize(v_i_1341_);
lean_dec(v_i_1341_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10(v_val_1338_, v_as_1339_, v_sz_boxed_1346_, v_i_boxed_1347_, v_b_1342_, v___y_1343_, v___y_1344_);
v_res_1348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1348_, 0, _res.v0);
}
lean_dec(v___y_1344_);
lean_dec_ref(v___y_1343_);
lean_dec_ref(v_as_1339_);
lean_dec(v_val_1338_);
return v_res_1348_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0(lean_object* v___y_1349_, lean_object* v___y_1350_){
_start:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v_scopes_1354_; lean_object* v___x_1355_; lean_object* v_opts_1356_; 
v___x_1352_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1353_ = lean_st_ref_get(v___y_1350_);
v_scopes_1354_ = lean_ctor_get(v___x_1353_, 2);
lean_inc(v_scopes_1354_);
lean_dec(v___x_1353_);
v___x_1355_ = l_List_head_x21___redArg(v___x_1352_, v_scopes_1354_);
lean_dec(v_scopes_1354_);
v_opts_1356_ = lean_ctor_get(v___x_1355_, 1);
lean_inc_ref(v_opts_1356_);
lean_dec(v___x_1355_);
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(v_opts_1356_, v___y_1350_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0___boxed(lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
lean_object* v_res_1362_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0(v___y_1359_, v___y_1360_);
v_res_1362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1362_, 0, _res.v0);
}
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
return v_res_1362_;
}
}
static lean_object* _init_l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1363_ = lean_box(0);
v___x_1364_ = lean_unsigned_to_nat(16u);
v___x_1365_ = lean_mk_array(v___x_1364_, v___x_1363_);
return v___x_1365_;
}
}
static lean_object* _init_l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1366_ = lean_obj_once(&l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0, &l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0_once, _init_l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0);
v___x_1367_ = lean_unsigned_to_nat(0u);
v___x_1368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1368_, 0, v___x_1367_);
lean_ctor_set(v___x_1368_, 1, v___x_1366_);
return v___x_1368_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_constructorNameAsVariable___lam__1(lean_object* v___f_1369_, lean_object* v_cmdStx_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_){
_start:
{
lean_object* v___y_1374_; uint8_t v___y_1375_; lean_object* v___x_1376_; uint8_t v___x_1377_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0(v___y_1371_, v___y_1372_);
v___y_1374_ = _res.v0;
v___y_1375_ = _res.v1;
}
v___x_1376_ = l_Lean_Linter_linter_constructorNameAsVariable;
v___x_1377_ = l_Lean_Linter_getLinterValue(v___x_1376_, v___y_1374_);
lean_dec(v___y_1374_);
if (v___x_1377_ == 0)
{
lean_object* v___x_1378_; uint8_t v_tag_1379_; 
lean_dec_ref(v___f_1369_);
v___x_1378_ = lean_box(0);
v_tag_1379_ = 0;
struct lean_results_1 _res = {v___x_1378_, v_tag_1379_};
return _res;
}
else
{
uint8_t v___x_1380_; lean_object* v___x_1381_; 
v___x_1380_ = 0;
v___x_1381_ = l_Lean_Syntax_getRange_x3f(v_cmdStx_1370_, v___x_1380_);
if (lean_obj_tag(v___x_1381_) == 1)
{
lean_object* v_val_1382_; lean_object* v___x_1383_; lean_object* v_infoState_1384_; lean_object* v_trees_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; size_t v_sz_1392_; size_t v___x_1393_; lean_object* v___y_1394_; uint8_t v___y_1395_; 
v_val_1382_ = lean_ctor_get(v___x_1381_, 0);
lean_inc(v_val_1382_);
lean_dec_ref_known(v___x_1381_, 1);
v___x_1383_ = lean_st_ref_get(v___y_1372_);
v_infoState_1384_ = lean_ctor_get(v___x_1383_, 8);
lean_inc_ref(v_infoState_1384_);
lean_dec(v___x_1383_);
v_trees_1385_ = lean_ctor_get(v_infoState_1384_, 2);
lean_inc_ref(v_trees_1385_);
lean_dec_ref(v_infoState_1384_);
v___x_1386_ = l_Lean_PersistentArray_toArray___redArg(v_trees_1385_);
lean_dec_ref(v_trees_1385_);
v___x_1387_ = lean_unsigned_to_nat(0u);
v___x_1388_ = lean_obj_once(&l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1, &l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1_once, _init_l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1);
v___x_1389_ = lean_st_mk_ref(v___x_1388_);
v___x_1390_ = lean_st_mk_ref(v___x_1388_);
v___x_1391_ = lean_box(0);
v_sz_1392_ = lean_array_size(v___x_1386_);
v___x_1393_ = ((size_t)0ULL);
lean_inc(v___x_1390_);
lean_inc(v___x_1389_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9(v___x_1377_, v___x_1389_, v_val_1382_, v___x_1390_, v___x_1386_, v_sz_1392_, v___x_1393_, v___x_1391_, v___y_1371_, v___y_1372_);
v___y_1394_ = _res.v0;
v___y_1395_ = _res.v1;
}
lean_dec_ref(v___x_1386_);
if (v___y_1395_ == 0)
{
lean_object* v___x_1396_; lean_object* v___y_1398_; lean_object* v___y_1404_; lean_object* v___y_1405_; lean_object* v___y_1406_; lean_object* v___y_1407_; lean_object* v___y_1416_; lean_object* v___y_1417_; lean_object* v___y_1418_; lean_object* v___y_1419_; lean_object* v___y_1422_; lean_object* v_size_1428_; lean_object* v_buckets_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; uint8_t v___x_1432_; 
lean_dec(v___y_1394_);
v___x_1396_ = lean_st_ref_get(v___x_1389_);
lean_dec(v___x_1389_);
v_size_1428_ = lean_ctor_get(v___x_1396_, 0);
lean_inc(v_size_1428_);
v_buckets_1429_ = lean_ctor_get(v___x_1396_, 1);
lean_inc_ref(v_buckets_1429_);
lean_dec(v___x_1396_);
v___x_1430_ = lean_mk_empty_array_with_capacity(v_size_1428_);
lean_dec(v_size_1428_);
v___x_1431_ = lean_array_get_size(v_buckets_1429_);
v___x_1432_ = lean_nat_dec_lt(v___x_1387_, v___x_1431_);
if (v___x_1432_ == 0)
{
lean_dec_ref(v_buckets_1429_);
v___y_1422_ = v___x_1430_;
goto v___jp_1421_;
}
else
{
size_t v___x_1433_; lean_object* v___x_1434_; 
v___x_1433_ = lean_usize_of_nat(v___x_1431_);
v___x_1434_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_constructorNameAsVariable_spec__13(v_buckets_1429_, v___x_1393_, v___x_1433_, v___x_1430_);
lean_dec_ref(v_buckets_1429_);
v___y_1422_ = v___x_1434_;
goto v___jp_1421_;
}
v___jp_1397_:
{
size_t v_sz_1399_; lean_object* v___y_1400_; uint8_t v___y_1401_; 
v_sz_1399_ = lean_array_size(v___y_1398_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10(v___x_1390_, v___y_1398_, v_sz_1399_, v___x_1393_, v___x_1391_, v___y_1371_, v___y_1372_);
v___y_1400_ = _res.v0;
v___y_1401_ = _res.v1;
}
lean_dec_ref(v___y_1398_);
lean_dec(v___x_1390_);
if (v___y_1401_ == 0)
{
uint8_t v_tag_1402_; 
lean_dec(v___y_1400_);
v_tag_1402_ = 0;
struct lean_results_1 _res = {v___x_1391_, v_tag_1402_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1400_, v___y_1401_};
return _res;
}
}
v___jp_1403_:
{
size_t v___x_1408_; lean_object* v___x_1409_; uint8_t v___x_1410_; 
v___x_1408_ = lean_usize_of_nat(v___y_1406_);
v___x_1409_ = lean_usize_to_nat(v___x_1408_);
v___x_1410_ = lean_nat_dec_eq(v___x_1409_, v___y_1406_);
lean_dec(v___x_1409_);
if (v___x_1410_ == 0)
{
lean_object* v___x_1411_; 
v___x_1411_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1369_, v___y_1406_, v___y_1404_, v___y_1405_, v___y_1407_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1407_);
lean_dec(v___y_1406_);
v___y_1398_ = v___x_1411_;
goto v___jp_1397_;
}
else
{
size_t v_lo_1412_; size_t v_hi_1413_; lean_object* v___x_1414_; 
lean_dec(v___y_1406_);
lean_dec_ref(v___f_1369_);
v_lo_1412_ = lean_usize_of_nat(v___y_1405_);
lean_dec(v___y_1405_);
v_hi_1413_ = lean_usize_of_nat(v___y_1407_);
lean_dec(v___y_1407_);
v___x_1414_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(v___y_1404_, v_lo_1412_, v_hi_1413_, v_lo_1412_, v_lo_1412_);
v___y_1398_ = v___x_1414_;
goto v___jp_1397_;
}
}
v___jp_1415_:
{
uint8_t v___x_1420_; 
v___x_1420_ = lean_nat_dec_le(v___y_1419_, v___y_1417_);
if (v___x_1420_ == 0)
{
lean_dec(v___y_1417_);
lean_inc(v___y_1419_);
v___y_1404_ = v___y_1416_;
v___y_1405_ = v___y_1419_;
v___y_1406_ = v___y_1418_;
v___y_1407_ = v___y_1419_;
goto v___jp_1403_;
}
else
{
v___y_1404_ = v___y_1416_;
v___y_1405_ = v___y_1419_;
v___y_1406_ = v___y_1418_;
v___y_1407_ = v___y_1417_;
goto v___jp_1403_;
}
}
v___jp_1421_:
{
lean_object* v___x_1423_; uint8_t v___x_1424_; 
v___x_1423_ = lean_array_get_size(v___y_1422_);
v___x_1424_ = lean_nat_dec_eq(v___x_1423_, v___x_1387_);
if (v___x_1424_ == 0)
{
lean_object* v___x_1425_; lean_object* v___x_1426_; uint8_t v___x_1427_; 
v___x_1425_ = lean_unsigned_to_nat(1u);
v___x_1426_ = lean_nat_sub(v___x_1423_, v___x_1425_);
v___x_1427_ = lean_nat_dec_le(v___x_1387_, v___x_1426_);
if (v___x_1427_ == 0)
{
lean_inc(v___x_1426_);
v___y_1416_ = v___y_1422_;
v___y_1417_ = v___x_1426_;
v___y_1418_ = v___x_1423_;
v___y_1419_ = v___x_1426_;
goto v___jp_1415_;
}
else
{
v___y_1416_ = v___y_1422_;
v___y_1417_ = v___x_1426_;
v___y_1418_ = v___x_1423_;
v___y_1419_ = v___x_1387_;
goto v___jp_1415_;
}
}
else
{
lean_dec_ref(v___f_1369_);
v___y_1398_ = v___y_1422_;
goto v___jp_1397_;
}
}
}
else
{
lean_dec(v___x_1390_);
lean_dec(v___x_1389_);
lean_dec_ref(v___f_1369_);
struct lean_results_1 _res = {v___y_1394_, v___y_1395_};
return _res;
}
}
else
{
lean_object* v___x_1435_; uint8_t v_tag_1436_; 
lean_dec(v___x_1381_);
lean_dec_ref(v___f_1369_);
v___x_1435_ = lean_box(0);
v_tag_1436_ = 0;
struct lean_results_1 _res = {v___x_1435_, v_tag_1436_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_constructorNameAsVariable___lam__1___boxed(lean_object* v___f_1437_, lean_object* v_cmdStx_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_){
_start:
{
lean_object* v_res_1442_; 
{
struct lean_results_1 _res = l_Lean_Linter_constructorNameAsVariable___lam__1(v___f_1437_, v_cmdStx_1438_, v___y_1439_, v___y_1440_);
v_res_1442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1442_, 0, _res.v0);
}
lean_dec(v___y_1440_);
lean_dec_ref(v___y_1439_);
lean_dec(v_cmdStx_1438_);
return v_res_1442_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1(lean_object* v_00_u03b2_1454_, lean_object* v_m_1455_, lean_object* v_a_1456_){
_start:
{
uint8_t v___x_1457_; 
v___x_1457_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(v_m_1455_, v_a_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___boxed(lean_object* v_00_u03b2_1458_, lean_object* v_m_1459_, lean_object* v_a_1460_){
_start:
{
uint8_t v_res_1461_; lean_object* v_r_1462_; 
v_res_1461_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1(v_00_u03b2_1458_, v_m_1459_, v_a_1460_);
lean_dec_ref(v_a_1460_);
lean_dec_ref(v_m_1459_);
v_r_1462_ = lean_box(v_res_1461_);
return v_r_1462_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3(lean_object* v_00_u03b2_1463_, lean_object* v_m_1464_, lean_object* v_a_1465_, lean_object* v_b_1466_){
_start:
{
lean_object* v___x_1467_; 
v___x_1467_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3___redArg(v_m_1464_, v_a_1465_, v_b_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5(lean_object* v_str_1468_, lean_object* v_val_1469_, lean_object* v_info_1470_, lean_object* v___x_1471_, lean_object* v_val_1472_, uint8_t v___x_1473_, lean_object* v_as_1474_, lean_object* v_as_x27_1475_, lean_object* v_b_1476_, lean_object* v_a_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg(v_str_1468_, v_val_1469_, v_info_1470_, v___x_1471_, v_val_1472_, v___x_1473_, v_as_x27_1475_, v_b_1476_, v___y_1479_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___boxed(lean_object* v_str_1483_, lean_object* v_val_1484_, lean_object* v_info_1485_, lean_object* v___x_1486_, lean_object* v_val_1487_, lean_object* v___x_1488_, lean_object* v_as_1489_, lean_object* v_as_x27_1490_, lean_object* v_b_1491_, lean_object* v_a_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_){
_start:
{
uint8_t v___x_21342__boxed_1496_; lean_object* v_res_1497_; 
v___x_21342__boxed_1496_ = lean_unbox(v___x_1488_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5(v_str_1483_, v_val_1484_, v_info_1485_, v___x_1486_, v_val_1487_, v___x_21342__boxed_1496_, v_as_1489_, v_as_x27_1490_, v_b_1491_, v_a_1492_, v___y_1493_, v___y_1494_);
v_res_1497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1497_, 0, _res.v0);
}
lean_dec(v___y_1494_);
lean_dec_ref(v___y_1493_);
lean_dec(v_as_x27_1490_);
lean_dec(v_as_1489_);
lean_dec_ref(v_info_1485_);
lean_dec(v_val_1484_);
lean_dec_ref(v_str_1483_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6(lean_object* v_00_u03b2_1498_, lean_object* v_m_1499_, lean_object* v_a_1500_, lean_object* v_b_1501_){
_start:
{
lean_object* v___x_1502_; 
v___x_1502_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6___redArg(v_m_1499_, v_a_1500_, v_b_1501_);
return v___x_1502_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11(lean_object* v_n_1503_, lean_object* v_as_1504_, size_t v_lo_1505_, size_t v_hi_1506_, size_t v_i_1507_, size_t v_k_1508_, lean_object* v_hli_1509_, lean_object* v_hik_1510_, lean_object* v_hkh_1511_, lean_object* v_hhn_1512_){
_start:
{
lean_object* v___x_1513_; 
v___x_1513_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(v_as_1504_, v_lo_1505_, v_hi_1506_, v_i_1507_, v_k_1508_);
return v___x_1513_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___boxed(lean_object* v_n_1514_, lean_object* v_as_1515_, lean_object* v_lo_1516_, lean_object* v_hi_1517_, lean_object* v_i_1518_, lean_object* v_k_1519_, lean_object* v_hli_1520_, lean_object* v_hik_1521_, lean_object* v_hkh_1522_, lean_object* v_hhn_1523_){
_start:
{
size_t v_lo_boxed_1524_; size_t v_hi_boxed_1525_; size_t v_i_boxed_1526_; size_t v_k_boxed_1527_; lean_object* v_res_1528_; 
v_lo_boxed_1524_ = lean_unbox_usize(v_lo_1516_);
lean_dec(v_lo_1516_);
v_hi_boxed_1525_ = lean_unbox_usize(v_hi_1517_);
lean_dec(v_hi_1517_);
v_i_boxed_1526_ = lean_unbox_usize(v_i_1518_);
lean_dec(v_i_1518_);
v_k_boxed_1527_ = lean_unbox_usize(v_k_1519_);
lean_dec(v_k_1519_);
v_res_1528_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11(v_n_1514_, v_as_1515_, v_lo_boxed_1524_, v_hi_boxed_1525_, v_i_boxed_1526_, v_k_boxed_1527_, v_hli_1520_, v_hik_1521_, v_hkh_1522_, v_hhn_1523_);
lean_dec(v_n_1514_);
return v_res_1528_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1(lean_object* v_00_u03b2_1529_, lean_object* v_a_1530_, lean_object* v_x_1531_){
_start:
{
uint8_t v___x_1532_; 
v___x_1532_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(v_a_1530_, v_x_1531_);
return v___x_1532_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1533_, lean_object* v_a_1534_, lean_object* v_x_1535_){
_start:
{
uint8_t v_res_1536_; lean_object* v_r_1537_; 
v_res_1536_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1(v_00_u03b2_1533_, v_a_1534_, v_x_1535_);
lean_dec(v_x_1535_);
lean_dec_ref(v_a_1534_);
v_r_1537_ = lean_box(v_res_1536_);
return v_r_1537_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4(lean_object* v_00_u03b2_1538_, lean_object* v_data_1539_){
_start:
{
lean_object* v___x_1540_; 
v___x_1540_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4___redArg(v_data_1539_);
return v___x_1540_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5(lean_object* v_00_u03b2_1541_, lean_object* v_a_1542_, lean_object* v_b_1543_, lean_object* v_x_1544_){
_start:
{
lean_object* v___x_1545_; 
v___x_1545_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5___redArg(v_a_1542_, v_b_1543_, v_x_1544_);
return v___x_1545_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_1546_, lean_object* v_i_1547_, lean_object* v_source_1548_, lean_object* v_target_1549_){
_start:
{
lean_object* v___x_1550_; 
v___x_1550_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6___redArg(v_i_1547_, v_source_1548_, v_target_1549_);
return v___x_1550_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27(lean_object* v_msgData_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(v_msgData_1551_, v___y_1553_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___boxed(lean_object* v_msgData_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
lean_object* v_res_1561_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27(v_msgData_1557_, v___y_1558_, v___y_1559_);
v_res_1561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1561_, 0, _res.v0);
}
lean_dec(v___y_1559_);
lean_dec_ref(v___y_1558_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17(lean_object* v_00_u03b2_1562_, lean_object* v_x_1563_, lean_object* v_x_1564_){
_start:
{
lean_object* v___x_1565_; 
v___x_1565_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17___redArg(v_x_1563_, v_x_1564_);
return v___x_1565_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1567_; 
v___x_1567_ = ((lean_object*)(l_Lean_Linter_constructorNameAsVariable));
return l_Lean_Elab_Command_addLinter(v___x_1567_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2____boxed(lean_object* v_a_1570_){
_start:
{
lean_object* v_res_1571_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2_();
v_res_1571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1571_, 0, _res.v0);
}
return v_res_1571_;
}
}
lean_object* runtime_initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Linter_ConstructorAsVariable(uint8_t builtin) {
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
res = l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_linter_constructorNameAsVariable = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_linter_constructorNameAsVariable);
lean_dec_ref(res);
res = l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Linter_ConstructorAsVariable(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* initialize_Lean_Linter_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Linter_ConstructorAsVariable(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_ConstructorAsVariable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Linter_ConstructorAsVariable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Linter_ConstructorAsVariable(builtin);
}
#ifdef __cplusplus
}
#endif
