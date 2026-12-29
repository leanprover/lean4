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
lean_object* l_Lean_Elab_Command_getScope___redArg(lean_object*);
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
lean_object* l_Lean_Elab_Command_getRef___redArg(lean_object*);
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
lean_object* l_Lean_Meta_whnfR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_TermInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
lean_object* l_Lean_Elab_Command_addLinter(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_linter_constructorNameAsVariable;
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3;
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0;
static lean_once_cell_t l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1;
LEAN_EXPORT lean_object* l_Lean_Linter_constructorNameAsVariable___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_19_; 
v_isSharedCheck_19_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_19_ == 0)
{
lean_object* v_unused_20_; 
v_unused_20_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_20_);
v___x_13_ = v___x_11_;
v_isShared_14_ = v_isSharedCheck_19_;
goto v_resetjp_12_;
}
else
{
lean_dec(v___x_11_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_19_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
lean_object* v___x_15_; lean_object* v___x_17_; 
lean_inc(v_defValue_5_);
v___x_15_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_15_, 0, v_name_1_);
lean_ctor_set(v___x_15_, 1, v_defValue_5_);
if (v_isShared_14_ == 0)
{
lean_ctor_set(v___x_13_, 0, v___x_15_);
v___x_17_ = v___x_13_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_18_; 
v_reuseFailAlloc_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_18_, 0, v___x_15_);
v___x_17_ = v_reuseFailAlloc_18_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
return v___x_17_;
}
}
}
else
{
lean_object* v_a_21_; lean_object* v___x_23_; uint8_t v_isShared_24_; uint8_t v_isSharedCheck_28_; 
lean_dec(v_name_1_);
v_a_21_ = lean_ctor_get(v___x_11_, 0);
v_isSharedCheck_28_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_28_ == 0)
{
v___x_23_ = v___x_11_;
v_isShared_24_ = v_isSharedCheck_28_;
goto v_resetjp_22_;
}
else
{
lean_inc(v_a_21_);
lean_dec(v___x_11_);
v___x_23_ = lean_box(0);
v_isShared_24_ = v_isSharedCheck_28_;
goto v_resetjp_22_;
}
v_resetjp_22_:
{
lean_object* v___x_26_; 
if (v_isShared_24_ == 0)
{
v___x_26_ = v___x_23_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_27_; 
v_reuseFailAlloc_27_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_27_, 0, v_a_21_);
v___x_26_ = v_reuseFailAlloc_27_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
return v___x_26_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_29_, lean_object* v_decl_30_, lean_object* v_ref_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l_Lean_Option_register___at___00__private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__spec__0(v_name_29_, v_decl_30_, v_ref_31_);
lean_dec_ref(v_decl_30_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_53_ = ((lean_object*)(l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_));
v___x_54_ = ((lean_object*)(l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_));
v___x_55_ = ((lean_object*)(l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_));
v___x_56_ = l_Lean_Option_register___at___00__private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4__spec__0(v___x_53_, v___x_54_, v___x_55_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4____boxed(lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_();
return v_res_58_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_60_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(lean_object* v_o_61_, lean_object* v___y_62_){
_start:
{
lean_object* v___x_64_; lean_object* v_env_65_; lean_object* v___x_66_; lean_object* v_toEnvExtension_67_; lean_object* v_asyncMode_68_; lean_object* v___x_69_; uint8_t v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v_state_73_; lean_object* v_merged_74_; lean_object* v___x_76_; uint8_t v_isShared_77_; uint8_t v_isSharedCheck_82_; 
v___x_64_ = lean_st_ref_get(v___y_62_);
v_env_65_ = lean_ctor_get(v___x_64_, 0);
lean_inc_ref(v_env_65_);
lean_dec(v___x_64_);
v___x_66_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_67_ = lean_ctor_get(v___x_66_, 0);
v_asyncMode_68_ = lean_ctor_get(v_toEnvExtension_67_, 2);
v___x_69_ = lean_box(0);
v___x_70_ = 0;
v___x_71_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___closed__0);
v___x_72_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_71_, v_toEnvExtension_67_, v_env_65_, v_asyncMode_68_, v___x_69_, v___x_70_);
lean_dec_ref(v_env_65_);
v_state_73_ = lean_ctor_get(v___x_72_, 1);
lean_inc(v_state_73_);
lean_dec(v___x_72_);
v_merged_74_ = lean_ctor_get(v_state_73_, 0);
v_isSharedCheck_82_ = !lean_is_exclusive(v_state_73_);
if (v_isSharedCheck_82_ == 0)
{
lean_object* v_unused_83_; 
v_unused_83_ = lean_ctor_get(v_state_73_, 1);
lean_dec(v_unused_83_);
v___x_76_ = v_state_73_;
v_isShared_77_ = v_isSharedCheck_82_;
goto v_resetjp_75_;
}
else
{
lean_inc(v_merged_74_);
lean_dec(v_state_73_);
v___x_76_ = lean_box(0);
v_isShared_77_ = v_isSharedCheck_82_;
goto v_resetjp_75_;
}
v_resetjp_75_:
{
lean_object* v___x_79_; 
if (v_isShared_77_ == 0)
{
lean_ctor_set(v___x_76_, 1, v_merged_74_);
lean_ctor_set(v___x_76_, 0, v_o_61_);
v___x_79_ = v___x_76_;
goto v_reusejp_78_;
}
else
{
lean_object* v_reuseFailAlloc_81_; 
v_reuseFailAlloc_81_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_81_, 0, v_o_61_);
lean_ctor_set(v_reuseFailAlloc_81_, 1, v_merged_74_);
v___x_79_ = v_reuseFailAlloc_81_;
goto v_reusejp_78_;
}
v_reusejp_78_:
{
lean_object* v___x_80_; 
v___x_80_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_80_, 0, v___x_79_);
return v___x_80_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg___boxed(lean_object* v_o_84_, lean_object* v___y_85_, lean_object* v___y_86_){
_start:
{
lean_object* v_res_87_; 
v_res_87_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(v_o_84_, v___y_85_);
lean_dec(v___y_85_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2(lean_object* v_o_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(v_o_88_, v___y_90_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___boxed(lean_object* v_o_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
lean_object* v_res_97_; 
v_res_97_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2(v_o_93_, v___y_94_, v___y_95_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg(lean_object* v_e_98_, lean_object* v___y_99_){
_start:
{
uint8_t v___x_101_; 
v___x_101_ = l_Lean_Expr_hasMVar(v_e_98_);
if (v___x_101_ == 0)
{
lean_object* v___x_102_; 
v___x_102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_102_, 0, v_e_98_);
return v___x_102_;
}
else
{
lean_object* v___x_103_; lean_object* v_mctx_104_; lean_object* v___x_105_; lean_object* v_fst_106_; lean_object* v_snd_107_; lean_object* v___x_108_; lean_object* v_cache_109_; lean_object* v_zetaDeltaFVarIds_110_; lean_object* v_postponed_111_; lean_object* v_diag_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_121_; 
v___x_103_ = lean_st_ref_get(v___y_99_);
v_mctx_104_ = lean_ctor_get(v___x_103_, 0);
lean_inc_ref(v_mctx_104_);
lean_dec(v___x_103_);
v___x_105_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_98_, v_mctx_104_);
v_fst_106_ = lean_ctor_get(v___x_105_, 0);
lean_inc(v_fst_106_);
v_snd_107_ = lean_ctor_get(v___x_105_, 1);
lean_inc(v_snd_107_);
lean_dec_ref(v___x_105_);
v___x_108_ = lean_st_ref_take(v___y_99_);
v_cache_109_ = lean_ctor_get(v___x_108_, 1);
v_zetaDeltaFVarIds_110_ = lean_ctor_get(v___x_108_, 2);
v_postponed_111_ = lean_ctor_get(v___x_108_, 3);
v_diag_112_ = lean_ctor_get(v___x_108_, 4);
v_isSharedCheck_121_ = !lean_is_exclusive(v___x_108_);
if (v_isSharedCheck_121_ == 0)
{
lean_object* v_unused_122_; 
v_unused_122_ = lean_ctor_get(v___x_108_, 0);
lean_dec(v_unused_122_);
v___x_114_ = v___x_108_;
v_isShared_115_ = v_isSharedCheck_121_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_diag_112_);
lean_inc(v_postponed_111_);
lean_inc(v_zetaDeltaFVarIds_110_);
lean_inc(v_cache_109_);
lean_dec(v___x_108_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_121_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
lean_object* v___x_117_; 
if (v_isShared_115_ == 0)
{
lean_ctor_set(v___x_114_, 0, v_snd_107_);
v___x_117_ = v___x_114_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v_snd_107_);
lean_ctor_set(v_reuseFailAlloc_120_, 1, v_cache_109_);
lean_ctor_set(v_reuseFailAlloc_120_, 2, v_zetaDeltaFVarIds_110_);
lean_ctor_set(v_reuseFailAlloc_120_, 3, v_postponed_111_);
lean_ctor_set(v_reuseFailAlloc_120_, 4, v_diag_112_);
v___x_117_ = v_reuseFailAlloc_120_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = lean_st_ref_put(v___y_99_, v___x_117_);
v___x_119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_119_, 0, v_fst_106_);
return v___x_119_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg___boxed(lean_object* v_e_123_, lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg(v_e_123_, v___y_124_);
lean_dec(v___y_124_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4(lean_object* v_e_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_){
_start:
{
lean_object* v___x_133_; 
v___x_133_ = l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg(v_e_127_, v___y_129_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___boxed(lean_object* v_e_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_){
_start:
{
lean_object* v_res_140_; 
v_res_140_ = l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4(v_e_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
lean_dec(v___y_138_);
lean_dec_ref(v___y_137_);
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
return v_res_140_;
}
}
LEAN_EXPORT uint8_t l_Lean_Linter_constructorNameAsVariable___lam__0(lean_object* v_x1_141_, lean_object* v_x2_142_){
_start:
{
lean_object* v_fst_143_; lean_object* v_fst_144_; lean_object* v_start_145_; lean_object* v_start_146_; uint8_t v___x_147_; 
v_fst_143_ = lean_ctor_get(v_x1_141_, 0);
v_fst_144_ = lean_ctor_get(v_x2_142_, 0);
v_start_145_ = lean_ctor_get(v_fst_143_, 0);
v_start_146_ = lean_ctor_get(v_fst_144_, 0);
v___x_147_ = lean_nat_dec_lt(v_start_145_, v_start_146_);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_constructorNameAsVariable___lam__0___boxed(lean_object* v_x1_148_, lean_object* v_x2_149_){
_start:
{
uint8_t v_res_150_; lean_object* v_r_151_; 
v_res_150_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v_x1_148_, v_x2_149_);
lean_dec_ref(v_x2_149_);
lean_dec_ref(v_x1_148_);
v_r_151_ = lean_box(v_res_150_);
return v_r_151_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_constructorNameAsVariable_spec__12(lean_object* v_x_152_, lean_object* v_x_153_){
_start:
{
if (!lean_is_scalar(v_x_153_))
{
lean_object* v_key_154_; lean_object* v_value_155_; lean_object* v_tail_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v_key_154_ = lean_ctor_get(v_x_153_, 0);
v_value_155_ = lean_ctor_get(v_x_153_, 1);
v_tail_156_ = lean_ctor_get(v_x_153_, 2);
lean_inc(v_value_155_);
lean_inc(v_key_154_);
v___x_157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_157_, 0, v_key_154_);
lean_ctor_set(v___x_157_, 1, v_value_155_);
v___x_158_ = lean_array_push(v_x_152_, v___x_157_);
v_x_152_ = v___x_158_;
v_x_153_ = v_tail_156_;
goto _start;
}
else
{
return v_x_152_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_constructorNameAsVariable_spec__12___boxed(lean_object* v_x_160_, lean_object* v_x_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_constructorNameAsVariable_spec__12(v_x_160_, v_x_161_);
lean_dec(v_x_161_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_constructorNameAsVariable_spec__13(lean_object* v_as_163_, size_t v_i_164_, size_t v_stop_165_, lean_object* v_b_166_){
_start:
{
uint8_t v___x_167_; 
v___x_167_ = lean_usize_dec_eq(v_i_164_, v_stop_165_);
if (v___x_167_ == 0)
{
lean_object* v___x_168_; lean_object* v___x_169_; size_t v___x_170_; size_t v___x_171_; 
v___x_168_ = lean_array_uget_borrowed(v_as_163_, v_i_164_);
v___x_169_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Linter_constructorNameAsVariable_spec__12(v_b_166_, v___x_168_);
v___x_170_ = ((size_t)1ULL);
v___x_171_ = lean_usize_add(v_i_164_, v___x_170_);
v_i_164_ = v___x_171_;
v_b_166_ = v___x_169_;
goto _start;
}
else
{
return v_b_166_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_constructorNameAsVariable_spec__13___boxed(lean_object* v_as_173_, lean_object* v_i_174_, lean_object* v_stop_175_, lean_object* v_b_176_){
_start:
{
size_t v_i_boxed_177_; size_t v_stop_boxed_178_; lean_object* v_res_179_; 
v_i_boxed_177_ = lean_unbox_usize(v_i_174_);
lean_dec(v_i_174_);
v_stop_boxed_178_ = lean_unbox_usize(v_stop_175_);
lean_dec(v_stop_175_);
v_res_179_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_constructorNameAsVariable_spec__13(v_as_173_, v_i_boxed_177_, v_stop_boxed_178_, v_b_176_);
lean_dec_ref(v_as_173_);
return v_res_179_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__0(void){
_start:
{
lean_object* v___x_180_; 
v___x_180_ = l_instMonadEIO___redArg();
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10(lean_object* v_msg_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v_toApplicative_189_; lean_object* v___x_191_; uint8_t v_isShared_192_; uint8_t v_isSharedCheck_220_; 
v___x_187_ = lean_obj_once(&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__0, &l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__0_once, _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__0);
v___x_188_ = l_StateRefT_x27_instMonad___redArg(v___x_187_);
v_toApplicative_189_ = lean_ctor_get(v___x_188_, 0);
v_isSharedCheck_220_ = !lean_is_exclusive(v___x_188_);
if (v_isSharedCheck_220_ == 0)
{
lean_object* v_unused_221_; 
v_unused_221_ = lean_ctor_get(v___x_188_, 1);
lean_dec(v_unused_221_);
v___x_191_ = v___x_188_;
v_isShared_192_ = v_isSharedCheck_220_;
goto v_resetjp_190_;
}
else
{
lean_inc(v_toApplicative_189_);
lean_dec(v___x_188_);
v___x_191_ = lean_box(0);
v_isShared_192_ = v_isSharedCheck_220_;
goto v_resetjp_190_;
}
v_resetjp_190_:
{
lean_object* v_toFunctor_193_; lean_object* v_toSeq_194_; lean_object* v_toSeqLeft_195_; lean_object* v_toSeqRight_196_; lean_object* v___x_198_; uint8_t v_isShared_199_; uint8_t v_isSharedCheck_218_; 
v_toFunctor_193_ = lean_ctor_get(v_toApplicative_189_, 0);
v_toSeq_194_ = lean_ctor_get(v_toApplicative_189_, 2);
v_toSeqLeft_195_ = lean_ctor_get(v_toApplicative_189_, 3);
v_toSeqRight_196_ = lean_ctor_get(v_toApplicative_189_, 4);
v_isSharedCheck_218_ = !lean_is_exclusive(v_toApplicative_189_);
if (v_isSharedCheck_218_ == 0)
{
lean_object* v_unused_219_; 
v_unused_219_ = lean_ctor_get(v_toApplicative_189_, 1);
lean_dec(v_unused_219_);
v___x_198_ = v_toApplicative_189_;
v_isShared_199_ = v_isSharedCheck_218_;
goto v_resetjp_197_;
}
else
{
lean_inc(v_toSeqRight_196_);
lean_inc(v_toSeqLeft_195_);
lean_inc(v_toSeq_194_);
lean_inc(v_toFunctor_193_);
lean_dec(v_toApplicative_189_);
v___x_198_ = lean_box(0);
v_isShared_199_ = v_isSharedCheck_218_;
goto v_resetjp_197_;
}
v_resetjp_197_:
{
lean_object* v___f_200_; lean_object* v___f_201_; lean_object* v___f_202_; lean_object* v___f_203_; lean_object* v___x_204_; lean_object* v___f_205_; lean_object* v___f_206_; lean_object* v___f_207_; lean_object* v___x_209_; 
v___f_200_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__1));
v___f_201_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___closed__2));
lean_inc_ref(v_toFunctor_193_);
v___f_202_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_202_, 0, v_toFunctor_193_);
v___f_203_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_203_, 0, v_toFunctor_193_);
v___x_204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_204_, 0, v___f_202_);
lean_ctor_set(v___x_204_, 1, v___f_203_);
v___f_205_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_205_, 0, v_toSeqRight_196_);
v___f_206_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_206_, 0, v_toSeqLeft_195_);
v___f_207_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_207_, 0, v_toSeq_194_);
if (v_isShared_199_ == 0)
{
lean_ctor_set(v___x_198_, 4, v___f_205_);
lean_ctor_set(v___x_198_, 3, v___f_206_);
lean_ctor_set(v___x_198_, 2, v___f_207_);
lean_ctor_set(v___x_198_, 1, v___f_200_);
lean_ctor_set(v___x_198_, 0, v___x_204_);
v___x_209_ = v___x_198_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v___x_204_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v___f_200_);
lean_ctor_set(v_reuseFailAlloc_217_, 2, v___f_207_);
lean_ctor_set(v_reuseFailAlloc_217_, 3, v___f_206_);
lean_ctor_set(v_reuseFailAlloc_217_, 4, v___f_205_);
v___x_209_ = v_reuseFailAlloc_217_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
lean_object* v___x_211_; 
if (v_isShared_192_ == 0)
{
lean_ctor_set(v___x_191_, 1, v___f_201_);
lean_ctor_set(v___x_191_, 0, v___x_209_);
v___x_211_ = v___x_191_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_209_);
lean_ctor_set(v_reuseFailAlloc_216_, 1, v___f_201_);
v___x_211_ = v_reuseFailAlloc_216_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_15436__overap_214_; lean_object* v___x_215_; 
v___x_212_ = lean_box(0);
v___x_213_ = l_instInhabitedOfMonad___redArg(v___x_211_, v___x_212_);
v___x_15436__overap_214_ = lean_panic_fn_borrowed(v___x_213_, v_msg_183_);
lean_dec(v___x_213_);
lean_inc(v___y_185_);
lean_inc_ref(v___y_184_);
v___x_215_ = lean_apply_3(v___x_15436__overap_214_, v___y_184_, v___y_185_, lean_box(0));
return v___x_215_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10___boxed(lean_object* v_msg_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10(v_msg_222_, v___y_223_, v___y_224_);
lean_dec(v___y_224_);
lean_dec_ref(v___y_223_);
return v_res_226_;
}
}
static lean_object* _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__3(void){
_start:
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_230_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__2));
v___x_231_ = lean_unsigned_to_nat(23u);
v___x_232_ = lean_unsigned_to_nat(81u);
v___x_233_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__1));
v___x_234_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__0));
v___x_235_ = l_mkPanicMessageWithDecl(v___x_234_, v___x_233_, v___x_232_, v___x_231_, v___x_230_);
return v___x_235_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___closed__0(void){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21(lean_object* v_preNode_237_, lean_object* v_postNode_238_, lean_object* v___x_239_, lean_object* v_x_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
if (lean_ptr_tag(v_x_240_) == 0)
{
lean_object* v_cs_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_258_; 
v_cs_244_ = lean_ctor_get(v_x_240_, 0);
v_isSharedCheck_258_ = !lean_is_exclusive(v_x_240_);
if (v_isSharedCheck_258_ == 0)
{
v___x_246_ = v_x_240_;
v_isShared_247_ = v_isSharedCheck_258_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_cs_244_);
lean_dec(v_x_240_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_258_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; uint8_t v___x_251_; 
v___x_248_ = lean_unsigned_to_nat(0u);
v___x_249_ = lean_array_get_size(v_cs_244_);
v___x_250_ = lean_box(0);
v___x_251_ = lean_nat_dec_lt(v___x_248_, v___x_249_);
if (v___x_251_ == 0)
{
lean_object* v___x_253_; 
lean_dec_ref(v_cs_244_);
lean_dec(v___x_239_);
lean_dec_ref(v_postNode_238_);
lean_dec_ref(v_preNode_237_);
if (v_isShared_247_ == 0)
{
lean_ctor_set(v___x_246_, 0, v___x_250_);
v___x_253_ = v___x_246_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v___x_250_);
v___x_253_ = v_reuseFailAlloc_254_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
return v___x_253_;
}
}
else
{
size_t v___x_255_; size_t v___x_256_; lean_object* v___x_257_; 
lean_del_object(v___x_246_);
v___x_255_ = ((size_t)0ULL);
v___x_256_ = lean_usize_of_nat(v___x_249_);
v___x_257_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22(v_preNode_237_, v_postNode_238_, v___x_239_, v_cs_244_, v___x_255_, v___x_256_, v___x_250_, v___y_241_, v___y_242_);
lean_dec_ref(v_cs_244_);
return v___x_257_;
}
}
}
else
{
lean_object* v_vs_259_; lean_object* v___x_261_; uint8_t v_isShared_262_; uint8_t v_isSharedCheck_273_; 
v_vs_259_ = lean_ctor_get(v_x_240_, 0);
v_isSharedCheck_273_ = !lean_is_exclusive(v_x_240_);
if (v_isSharedCheck_273_ == 0)
{
v___x_261_ = v_x_240_;
v_isShared_262_ = v_isSharedCheck_273_;
goto v_resetjp_260_;
}
else
{
lean_inc(v_vs_259_);
lean_dec(v_x_240_);
v___x_261_ = lean_box(0);
v_isShared_262_ = v_isSharedCheck_273_;
goto v_resetjp_260_;
}
v_resetjp_260_:
{
lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; 
v___x_263_ = lean_unsigned_to_nat(0u);
v___x_264_ = lean_array_get_size(v_vs_259_);
v___x_265_ = lean_box(0);
v___x_266_ = lean_nat_dec_lt(v___x_263_, v___x_264_);
if (v___x_266_ == 0)
{
lean_object* v___x_268_; 
lean_dec_ref(v_vs_259_);
lean_dec(v___x_239_);
lean_dec_ref(v_postNode_238_);
lean_dec_ref(v_preNode_237_);
if (v_isShared_262_ == 0)
{
lean_ctor_set_tag(v___x_261_, 0);
lean_ctor_set(v___x_261_, 0, v___x_265_);
v___x_268_ = v___x_261_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v___x_265_);
v___x_268_ = v_reuseFailAlloc_269_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
return v___x_268_;
}
}
else
{
size_t v___x_270_; size_t v___x_271_; lean_object* v___x_272_; 
lean_del_object(v___x_261_);
v___x_270_ = ((size_t)0ULL);
v___x_271_ = lean_usize_of_nat(v___x_264_);
v___x_272_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(v_preNode_237_, v_postNode_238_, v___x_239_, v_vs_259_, v___x_270_, v___x_271_, v___x_265_, v___y_241_, v___y_242_);
lean_dec_ref(v_vs_259_);
return v___x_272_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22(lean_object* v_preNode_274_, lean_object* v_postNode_275_, lean_object* v___x_276_, lean_object* v_as_277_, size_t v_i_278_, size_t v_stop_279_, lean_object* v_b_280_, lean_object* v___y_281_, lean_object* v___y_282_){
_start:
{
uint8_t v___x_284_; 
v___x_284_ = lean_usize_dec_eq(v_i_278_, v_stop_279_);
if (v___x_284_ == 0)
{
lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_285_ = lean_array_uget_borrowed(v_as_277_, v_i_278_);
lean_inc(v___x_285_);
lean_inc(v___x_276_);
lean_inc_ref(v_postNode_275_);
lean_inc_ref(v_preNode_274_);
v___x_286_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21(v_preNode_274_, v_postNode_275_, v___x_276_, v___x_285_, v___y_281_, v___y_282_);
if (lean_ptr_tag(v___x_286_) == 0)
{
lean_object* v_a_287_; size_t v___x_288_; size_t v___x_289_; 
v_a_287_ = lean_ctor_get(v___x_286_, 0);
lean_inc(v_a_287_);
lean_dec_ref_known(v___x_286_, 1);
v___x_288_ = ((size_t)1ULL);
v___x_289_ = lean_usize_add(v_i_278_, v___x_288_);
v_i_278_ = v___x_289_;
v_b_280_ = v_a_287_;
goto _start;
}
else
{
lean_dec(v___x_276_);
lean_dec_ref(v_postNode_275_);
lean_dec_ref(v_preNode_274_);
return v___x_286_;
}
}
else
{
lean_object* v___x_291_; 
lean_dec(v___x_276_);
lean_dec_ref(v_postNode_275_);
lean_dec_ref(v_preNode_274_);
v___x_291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_291_, 0, v_b_280_);
return v___x_291_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13(lean_object* v_preNode_292_, lean_object* v_postNode_293_, lean_object* v___x_294_, lean_object* v_x_295_, size_t v_x_296_, size_t v_x_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
if (lean_ptr_tag(v_x_295_) == 0)
{
lean_object* v_cs_301_; lean_object* v___x_302_; size_t v___x_303_; lean_object* v_j_304_; lean_object* v___x_305_; size_t v___x_306_; size_t v___x_307_; size_t v___x_308_; size_t v___x_309_; size_t v___x_310_; size_t v___x_311_; lean_object* v___x_312_; 
v_cs_301_ = lean_ctor_get(v_x_295_, 0);
lean_inc_ref(v_cs_301_);
lean_dec_ref_known(v_x_295_, 1);
v___x_302_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___closed__0);
v___x_303_ = lean_usize_shift_right(v_x_296_, v_x_297_);
v_j_304_ = lean_usize_to_nat(v___x_303_);
v___x_305_ = lean_array_get_borrowed(v___x_302_, v_cs_301_, v_j_304_);
v___x_306_ = ((size_t)1ULL);
v___x_307_ = lean_usize_shift_left(v___x_306_, v_x_297_);
v___x_308_ = lean_usize_sub(v___x_307_, v___x_306_);
v___x_309_ = lean_usize_land(v_x_296_, v___x_308_);
v___x_310_ = ((size_t)5ULL);
v___x_311_ = lean_usize_sub(v_x_297_, v___x_310_);
lean_inc(v___x_305_);
lean_inc(v___x_294_);
lean_inc_ref(v_postNode_293_);
lean_inc_ref(v_preNode_292_);
v___x_312_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13(v_preNode_292_, v_postNode_293_, v___x_294_, v___x_305_, v___x_309_, v___x_311_, v___y_298_, v___y_299_);
if (lean_ptr_tag(v___x_312_) == 0)
{
lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_327_; 
v_isSharedCheck_327_ = !lean_is_exclusive(v___x_312_);
if (v_isSharedCheck_327_ == 0)
{
lean_object* v_unused_328_; 
v_unused_328_ = lean_ctor_get(v___x_312_, 0);
lean_dec(v_unused_328_);
v___x_314_ = v___x_312_;
v_isShared_315_ = v_isSharedCheck_327_;
goto v_resetjp_313_;
}
else
{
lean_dec(v___x_312_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_327_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; uint8_t v___x_320_; 
v___x_316_ = lean_unsigned_to_nat(1u);
v___x_317_ = lean_nat_add(v_j_304_, v___x_316_);
lean_dec(v_j_304_);
v___x_318_ = lean_array_get_size(v_cs_301_);
v___x_319_ = lean_box(0);
v___x_320_ = lean_nat_dec_lt(v___x_317_, v___x_318_);
if (v___x_320_ == 0)
{
lean_object* v___x_322_; 
lean_dec(v___x_317_);
lean_dec_ref(v_cs_301_);
lean_dec(v___x_294_);
lean_dec_ref(v_postNode_293_);
lean_dec_ref(v_preNode_292_);
if (v_isShared_315_ == 0)
{
lean_ctor_set(v___x_314_, 0, v___x_319_);
v___x_322_ = v___x_314_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v___x_319_);
v___x_322_ = v_reuseFailAlloc_323_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
return v___x_322_;
}
}
else
{
size_t v___x_324_; size_t v___x_325_; lean_object* v___x_326_; 
lean_del_object(v___x_314_);
v___x_324_ = lean_usize_of_nat(v___x_317_);
lean_dec(v___x_317_);
v___x_325_ = lean_usize_of_nat(v___x_318_);
v___x_326_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22(v_preNode_292_, v_postNode_293_, v___x_294_, v_cs_301_, v___x_324_, v___x_325_, v___x_319_, v___y_298_, v___y_299_);
lean_dec_ref(v_cs_301_);
return v___x_326_;
}
}
}
else
{
lean_dec(v_j_304_);
lean_dec_ref(v_cs_301_);
lean_dec(v___x_294_);
lean_dec_ref(v_postNode_293_);
lean_dec_ref(v_preNode_292_);
return v___x_312_;
}
}
else
{
lean_object* v_vs_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_343_; 
v_vs_329_ = lean_ctor_get(v_x_295_, 0);
v_isSharedCheck_343_ = !lean_is_exclusive(v_x_295_);
if (v_isSharedCheck_343_ == 0)
{
v___x_331_ = v_x_295_;
v_isShared_332_ = v_isSharedCheck_343_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_vs_329_);
lean_dec(v_x_295_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_343_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_333_ = lean_usize_to_nat(v_x_296_);
v___x_334_ = lean_array_get_size(v_vs_329_);
v___x_335_ = lean_box(0);
v___x_336_ = lean_nat_dec_lt(v___x_333_, v___x_334_);
if (v___x_336_ == 0)
{
lean_object* v___x_338_; 
lean_dec(v___x_333_);
lean_dec_ref(v_vs_329_);
lean_dec(v___x_294_);
lean_dec_ref(v_postNode_293_);
lean_dec_ref(v_preNode_292_);
if (v_isShared_332_ == 0)
{
lean_ctor_set_tag(v___x_331_, 0);
lean_ctor_set(v___x_331_, 0, v___x_335_);
v___x_338_ = v___x_331_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v___x_335_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
return v___x_338_;
}
}
else
{
size_t v___x_340_; size_t v___x_341_; lean_object* v___x_342_; 
lean_del_object(v___x_331_);
v___x_340_ = lean_usize_of_nat(v___x_333_);
lean_dec(v___x_333_);
v___x_341_ = lean_usize_of_nat(v___x_334_);
v___x_342_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(v_preNode_292_, v_postNode_293_, v___x_294_, v_vs_329_, v___x_340_, v___x_341_, v___x_335_, v___y_298_, v___y_299_);
lean_dec_ref(v_vs_329_);
return v___x_342_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__15(lean_object* v_preNode_344_, lean_object* v_postNode_345_, lean_object* v___x_346_, lean_object* v_t_347_, lean_object* v___y_348_, lean_object* v___y_349_){
_start:
{
lean_object* v_root_351_; lean_object* v_tail_352_; lean_object* v___x_353_; 
v_root_351_ = lean_ctor_get(v_t_347_, 0);
lean_inc_ref(v_root_351_);
v_tail_352_ = lean_ctor_get(v_t_347_, 1);
lean_inc_ref(v_tail_352_);
lean_dec_ref(v_t_347_);
lean_inc(v___x_346_);
lean_inc_ref(v_postNode_345_);
lean_inc_ref(v_preNode_344_);
v___x_353_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21(v_preNode_344_, v_postNode_345_, v___x_346_, v_root_351_, v___y_348_, v___y_349_);
if (lean_ptr_tag(v___x_353_) == 0)
{
lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_367_; 
v_isSharedCheck_367_ = !lean_is_exclusive(v___x_353_);
if (v_isSharedCheck_367_ == 0)
{
lean_object* v_unused_368_; 
v_unused_368_ = lean_ctor_get(v___x_353_, 0);
lean_dec(v_unused_368_);
v___x_355_ = v___x_353_;
v_isShared_356_ = v_isSharedCheck_367_;
goto v_resetjp_354_;
}
else
{
lean_dec(v___x_353_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_367_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; uint8_t v___x_360_; 
v___x_357_ = lean_unsigned_to_nat(0u);
v___x_358_ = lean_array_get_size(v_tail_352_);
v___x_359_ = lean_box(0);
v___x_360_ = lean_nat_dec_lt(v___x_357_, v___x_358_);
if (v___x_360_ == 0)
{
lean_object* v___x_362_; 
lean_dec_ref(v_tail_352_);
lean_dec(v___x_346_);
lean_dec_ref(v_postNode_345_);
lean_dec_ref(v_preNode_344_);
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 0, v___x_359_);
v___x_362_ = v___x_355_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___x_359_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
return v___x_362_;
}
}
else
{
size_t v___x_364_; size_t v___x_365_; lean_object* v___x_366_; 
lean_del_object(v___x_355_);
v___x_364_ = ((size_t)0ULL);
v___x_365_ = lean_usize_of_nat(v___x_358_);
v___x_366_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(v_preNode_344_, v_postNode_345_, v___x_346_, v_tail_352_, v___x_364_, v___x_365_, v___x_359_, v___y_348_, v___y_349_);
lean_dec_ref(v_tail_352_);
return v___x_366_;
}
}
}
else
{
lean_dec_ref(v_tail_352_);
lean_dec(v___x_346_);
lean_dec_ref(v_postNode_345_);
lean_dec_ref(v_preNode_344_);
return v___x_353_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11(lean_object* v_preNode_369_, lean_object* v_postNode_370_, lean_object* v___x_371_, lean_object* v_t_372_, lean_object* v_start_373_, lean_object* v___y_374_, lean_object* v___y_375_){
_start:
{
lean_object* v___x_377_; uint8_t v___x_378_; 
v___x_377_ = lean_unsigned_to_nat(0u);
v___x_378_ = lean_nat_dec_eq(v_start_373_, v___x_377_);
if (v___x_378_ == 0)
{
lean_object* v_root_379_; lean_object* v_tail_380_; size_t v_shift_381_; lean_object* v_tailOff_382_; uint8_t v___x_383_; 
v_root_379_ = lean_ctor_get(v_t_372_, 0);
lean_inc_ref(v_root_379_);
v_tail_380_ = lean_ctor_get(v_t_372_, 1);
lean_inc_ref(v_tail_380_);
v_shift_381_ = lean_ctor_get_usize(v_t_372_, 4);
v_tailOff_382_ = lean_ctor_get(v_t_372_, 3);
lean_inc(v_tailOff_382_);
lean_dec_ref(v_t_372_);
v___x_383_ = lean_nat_dec_le(v_tailOff_382_, v_start_373_);
if (v___x_383_ == 0)
{
size_t v___x_384_; lean_object* v___x_385_; 
lean_dec(v_tailOff_382_);
v___x_384_ = lean_usize_of_nat(v_start_373_);
lean_inc(v___x_371_);
lean_inc_ref(v_postNode_370_);
lean_inc_ref(v_preNode_369_);
v___x_385_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13(v_preNode_369_, v_postNode_370_, v___x_371_, v_root_379_, v___x_384_, v_shift_381_, v___y_374_, v___y_375_);
if (lean_ptr_tag(v___x_385_) == 0)
{
lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_398_; 
v_isSharedCheck_398_ = !lean_is_exclusive(v___x_385_);
if (v_isSharedCheck_398_ == 0)
{
lean_object* v_unused_399_; 
v_unused_399_ = lean_ctor_get(v___x_385_, 0);
lean_dec(v_unused_399_);
v___x_387_ = v___x_385_;
v_isShared_388_ = v_isSharedCheck_398_;
goto v_resetjp_386_;
}
else
{
lean_dec(v___x_385_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_398_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v___x_389_; lean_object* v___x_390_; uint8_t v___x_391_; 
v___x_389_ = lean_array_get_size(v_tail_380_);
v___x_390_ = lean_box(0);
v___x_391_ = lean_nat_dec_lt(v___x_377_, v___x_389_);
if (v___x_391_ == 0)
{
lean_object* v___x_393_; 
lean_dec_ref(v_tail_380_);
lean_dec(v___x_371_);
lean_dec_ref(v_postNode_370_);
lean_dec_ref(v_preNode_369_);
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 0, v___x_390_);
v___x_393_ = v___x_387_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_390_);
v___x_393_ = v_reuseFailAlloc_394_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
return v___x_393_;
}
}
else
{
size_t v___x_395_; size_t v___x_396_; lean_object* v___x_397_; 
lean_del_object(v___x_387_);
v___x_395_ = ((size_t)0ULL);
v___x_396_ = lean_usize_of_nat(v___x_389_);
v___x_397_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(v_preNode_369_, v_postNode_370_, v___x_371_, v_tail_380_, v___x_395_, v___x_396_, v___x_390_, v___y_374_, v___y_375_);
lean_dec_ref(v_tail_380_);
return v___x_397_;
}
}
}
else
{
lean_dec_ref(v_tail_380_);
lean_dec(v___x_371_);
lean_dec_ref(v_postNode_370_);
lean_dec_ref(v_preNode_369_);
return v___x_385_;
}
}
else
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; uint8_t v___x_403_; 
lean_dec_ref(v_root_379_);
v___x_400_ = lean_nat_sub(v_start_373_, v_tailOff_382_);
lean_dec(v_tailOff_382_);
v___x_401_ = lean_array_get_size(v_tail_380_);
v___x_402_ = lean_box(0);
v___x_403_ = lean_nat_dec_lt(v___x_400_, v___x_401_);
if (v___x_403_ == 0)
{
lean_object* v___x_404_; 
lean_dec(v___x_400_);
lean_dec_ref(v_tail_380_);
lean_dec(v___x_371_);
lean_dec_ref(v_postNode_370_);
lean_dec_ref(v_preNode_369_);
v___x_404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_404_, 0, v___x_402_);
return v___x_404_;
}
else
{
size_t v___x_405_; size_t v___x_406_; lean_object* v___x_407_; 
v___x_405_ = lean_usize_of_nat(v___x_400_);
lean_dec(v___x_400_);
v___x_406_ = lean_usize_of_nat(v___x_401_);
v___x_407_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(v_preNode_369_, v_postNode_370_, v___x_371_, v_tail_380_, v___x_405_, v___x_406_, v___x_402_, v___y_374_, v___y_375_);
lean_dec_ref(v_tail_380_);
return v___x_407_;
}
}
}
else
{
lean_object* v___x_408_; 
v___x_408_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__15(v_preNode_369_, v_postNode_370_, v___x_371_, v_t_372_, v___y_374_, v___y_375_);
return v___x_408_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7(lean_object* v_preNode_409_, lean_object* v_postNode_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v___y_413_, lean_object* v___y_414_){
_start:
{
switch(lean_ptr_tag(v_a_412_))
{
case 0:
{
lean_object* v_i_416_; lean_object* v_t_417_; lean_object* v___x_418_; 
v_i_416_ = lean_ctor_get(v_a_412_, 0);
lean_inc_ref(v_i_416_);
v_t_417_ = lean_ctor_get(v_a_412_, 1);
lean_inc_ref(v_t_417_);
lean_dec_ref_known(v_a_412_, 2);
v___x_418_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_416_, v_a_411_);
v_a_411_ = v___x_418_;
v_a_412_ = v_t_417_;
goto _start;
}
case 1:
{
if (!lean_is_scalar(v_a_411_))
{
lean_object* v_i_422_; lean_object* v_children_423_; lean_object* v_val_424_; lean_object* v___x_425_; 
v_i_422_ = lean_ctor_get(v_a_412_, 0);
lean_inc_ref_n(v_i_422_, 2);
v_children_423_ = lean_ctor_get(v_a_412_, 1);
lean_inc_ref_n(v_children_423_, 2);
lean_dec_ref_known(v_a_412_, 2);
v_val_424_ = lean_ctor_get(v_a_411_, 0);
lean_inc_n(v_val_424_, 2);
lean_inc_ref(v_preNode_409_);
lean_inc(v___y_414_);
lean_inc_ref(v___y_413_);
v___x_425_ = lean_apply_6(v_preNode_409_, v_val_424_, v_i_422_, v_children_423_, v___y_413_, v___y_414_, lean_box(0));
if (lean_ptr_tag(v___x_425_) == 0)
{
lean_object* v_a_426_; uint8_t v___x_427_; 
v_a_426_ = lean_ctor_get(v___x_425_, 0);
lean_inc(v_a_426_);
lean_dec_ref_known(v___x_425_, 1);
v___x_427_ = lean_unbox(v_a_426_);
lean_dec(v_a_426_);
if (v___x_427_ == 0)
{
lean_object* v___x_428_; 
lean_dec_ref_known(v_a_411_, 1);
lean_dec_ref(v_preNode_409_);
lean_inc(v___y_414_);
lean_inc_ref(v___y_413_);
v___x_428_ = lean_apply_6(v_postNode_410_, v_val_424_, v_i_422_, v_children_423_, v___y_413_, v___y_414_, lean_box(0));
return v___x_428_;
}
else
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_429_ = l_Lean_Elab_Info_updateContext_x3f(v_a_411_, v_i_422_);
v___x_430_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_children_423_);
lean_inc_ref(v_postNode_410_);
v___x_431_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11(v_preNode_409_, v_postNode_410_, v___x_429_, v_children_423_, v___x_430_, v___y_413_, v___y_414_);
if (lean_ptr_tag(v___x_431_) == 0)
{
lean_object* v___x_432_; 
lean_dec_ref_known(v___x_431_, 1);
lean_inc(v___y_414_);
lean_inc_ref(v___y_413_);
v___x_432_ = lean_apply_6(v_postNode_410_, v_val_424_, v_i_422_, v_children_423_, v___y_413_, v___y_414_, lean_box(0));
return v___x_432_;
}
else
{
lean_dec(v_val_424_);
lean_dec_ref(v_children_423_);
lean_dec_ref(v_i_422_);
lean_dec_ref(v_postNode_410_);
return v___x_431_;
}
}
}
else
{
lean_object* v_a_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_440_; 
lean_dec(v_val_424_);
lean_dec_ref(v_children_423_);
lean_dec_ref(v_i_422_);
lean_dec_ref_known(v_a_411_, 1);
lean_dec_ref(v_postNode_410_);
lean_dec_ref(v_preNode_409_);
v_a_433_ = lean_ctor_get(v___x_425_, 0);
v_isSharedCheck_440_ = !lean_is_exclusive(v___x_425_);
if (v_isSharedCheck_440_ == 0)
{
v___x_435_ = v___x_425_;
v_isShared_436_ = v_isSharedCheck_440_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_a_433_);
lean_dec(v___x_425_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_440_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v___x_438_; 
if (v_isShared_436_ == 0)
{
v___x_438_ = v___x_435_;
goto v_reusejp_437_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v_a_433_);
v___x_438_ = v_reuseFailAlloc_439_;
goto v_reusejp_437_;
}
v_reusejp_437_:
{
return v___x_438_;
}
}
}
}
else
{
lean_object* v___x_420_; lean_object* v___x_421_; 
lean_dec_ref_known(v_a_412_, 2);
lean_dec_ref(v_postNode_410_);
lean_dec_ref(v_preNode_409_);
v___x_420_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___closed__3);
v___x_421_ = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__10(v___x_420_, v___y_413_, v___y_414_);
return v___x_421_;
}
}
case 2:
{
lean_object* v___x_442_; uint8_t v_isShared_443_; uint8_t v_isSharedCheck_448_; 
lean_dec(v_a_411_);
lean_dec_ref(v_postNode_410_);
lean_dec_ref(v_preNode_409_);
v_isSharedCheck_448_ = !lean_is_exclusive(v_a_412_);
if (v_isSharedCheck_448_ == 0)
{
lean_object* v_unused_449_; 
v_unused_449_ = lean_ctor_get(v_a_412_, 0);
lean_dec(v_unused_449_);
v___x_442_ = v_a_412_;
v_isShared_443_ = v_isSharedCheck_448_;
goto v_resetjp_441_;
}
else
{
lean_dec(v_a_412_);
v___x_442_ = lean_box(0);
v_isShared_443_ = v_isSharedCheck_448_;
goto v_resetjp_441_;
}
v_resetjp_441_:
{
lean_object* v___x_444_; lean_object* v___x_446_; 
v___x_444_ = lean_box(0);
if (v_isShared_443_ == 0)
{
lean_ctor_set_tag(v___x_442_, 0);
lean_ctor_set(v___x_442_, 0, v___x_444_);
v___x_446_ = v___x_442_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v___x_444_);
v___x_446_ = v_reuseFailAlloc_447_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
return v___x_446_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(lean_object* v_preNode_450_, lean_object* v_postNode_451_, lean_object* v___x_452_, lean_object* v_as_453_, size_t v_i_454_, size_t v_stop_455_, lean_object* v_b_456_, lean_object* v___y_457_, lean_object* v___y_458_){
_start:
{
uint8_t v___x_460_; 
v___x_460_ = lean_usize_dec_eq(v_i_454_, v_stop_455_);
if (v___x_460_ == 0)
{
lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_461_ = lean_array_uget_borrowed(v_as_453_, v_i_454_);
lean_inc(v___x_461_);
lean_inc(v___x_452_);
lean_inc_ref(v_postNode_451_);
lean_inc_ref(v_preNode_450_);
v___x_462_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7(v_preNode_450_, v_postNode_451_, v___x_452_, v___x_461_, v___y_457_, v___y_458_);
if (lean_ptr_tag(v___x_462_) == 0)
{
lean_object* v_a_463_; size_t v___x_464_; size_t v___x_465_; 
v_a_463_ = lean_ctor_get(v___x_462_, 0);
lean_inc(v_a_463_);
lean_dec_ref_known(v___x_462_, 1);
v___x_464_ = ((size_t)1ULL);
v___x_465_ = lean_usize_add(v_i_454_, v___x_464_);
v_i_454_ = v___x_465_;
v_b_456_ = v_a_463_;
goto _start;
}
else
{
lean_dec(v___x_452_);
lean_dec_ref(v_postNode_451_);
lean_dec_ref(v_preNode_450_);
return v___x_462_;
}
}
else
{
lean_object* v___x_467_; 
lean_dec(v___x_452_);
lean_dec_ref(v_postNode_451_);
lean_dec_ref(v_preNode_450_);
v___x_467_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_467_, 0, v_b_456_);
return v___x_467_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14___boxed(lean_object* v_preNode_468_, lean_object* v_postNode_469_, lean_object* v___x_470_, lean_object* v_as_471_, lean_object* v_i_472_, lean_object* v_stop_473_, lean_object* v_b_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_){
_start:
{
size_t v_i_boxed_478_; size_t v_stop_boxed_479_; lean_object* v_res_480_; 
v_i_boxed_478_ = lean_unbox_usize(v_i_472_);
lean_dec(v_i_472_);
v_stop_boxed_479_ = lean_unbox_usize(v_stop_473_);
lean_dec(v_stop_473_);
v_res_480_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__14(v_preNode_468_, v_postNode_469_, v___x_470_, v_as_471_, v_i_boxed_478_, v_stop_boxed_479_, v_b_474_, v___y_475_, v___y_476_);
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
lean_dec_ref(v_as_471_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22___boxed(lean_object* v_preNode_481_, lean_object* v_postNode_482_, lean_object* v___x_483_, lean_object* v_as_484_, lean_object* v_i_485_, lean_object* v_stop_486_, lean_object* v_b_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_){
_start:
{
size_t v_i_boxed_491_; size_t v_stop_boxed_492_; lean_object* v_res_493_; 
v_i_boxed_491_ = lean_unbox_usize(v_i_485_);
lean_dec(v_i_485_);
v_stop_boxed_492_ = lean_unbox_usize(v_stop_486_);
lean_dec(v_stop_486_);
v_res_493_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__22(v_preNode_481_, v_postNode_482_, v___x_483_, v_as_484_, v_i_boxed_491_, v_stop_boxed_492_, v_b_487_, v___y_488_, v___y_489_);
lean_dec(v___y_489_);
lean_dec_ref(v___y_488_);
lean_dec_ref(v_as_484_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__15___boxed(lean_object* v_preNode_494_, lean_object* v_postNode_495_, lean_object* v___x_496_, lean_object* v_t_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
lean_object* v_res_501_; 
v_res_501_ = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__15(v_preNode_494_, v_postNode_495_, v___x_496_, v_t_497_, v___y_498_, v___y_499_);
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
return v_res_501_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21___boxed(lean_object* v_preNode_502_, lean_object* v_postNode_503_, lean_object* v___x_504_, lean_object* v_x_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13_spec__21(v_preNode_502_, v_postNode_503_, v___x_504_, v_x_505_, v___y_506_, v___y_507_);
lean_dec(v___y_507_);
lean_dec_ref(v___y_506_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7___boxed(lean_object* v_preNode_510_, lean_object* v_postNode_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_){
_start:
{
lean_object* v_res_517_; 
v_res_517_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7(v_preNode_510_, v_postNode_511_, v_a_512_, v_a_513_, v___y_514_, v___y_515_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
return v_res_517_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11___boxed(lean_object* v_preNode_518_, lean_object* v_postNode_519_, lean_object* v___x_520_, lean_object* v_t_521_, lean_object* v_start_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_){
_start:
{
lean_object* v_res_526_; 
v_res_526_ = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11(v_preNode_518_, v_postNode_519_, v___x_520_, v_t_521_, v_start_522_, v___y_523_, v___y_524_);
lean_dec(v___y_524_);
lean_dec_ref(v___y_523_);
lean_dec(v_start_522_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13___boxed(lean_object* v_preNode_527_, lean_object* v_postNode_528_, lean_object* v___x_529_, lean_object* v_x_530_, lean_object* v_x_531_, lean_object* v_x_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_){
_start:
{
size_t v_x_19373__boxed_536_; size_t v_x_19374__boxed_537_; lean_object* v_res_538_; 
v_x_19373__boxed_536_ = lean_unbox_usize(v_x_531_);
lean_dec(v_x_531_);
v_x_19374__boxed_537_ = lean_unbox_usize(v_x_532_);
lean_dec(v_x_532_);
v_res_538_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7_spec__11_spec__13(v_preNode_527_, v_postNode_528_, v___x_529_, v_x_530_, v_x_19373__boxed_536_, v_x_19374__boxed_537_, v___y_533_, v___y_534_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__0(uint8_t v___x_539_, lean_object* v_x_540_, lean_object* v_x_541_, lean_object* v_x_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_546_ = lean_box(v___x_539_);
v___x_547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_547_, 0, v___x_546_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__0___boxed(lean_object* v___x_548_, lean_object* v_x_549_, lean_object* v_x_550_, lean_object* v_x_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_){
_start:
{
uint8_t v___x_19704__boxed_555_; lean_object* v_res_556_; 
v___x_19704__boxed_555_ = lean_unbox(v___x_548_);
v_res_556_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__0(v___x_19704__boxed_555_, v_x_549_, v_x_550_, v_x_551_, v___y_552_, v___y_553_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec_ref(v_x_551_);
lean_dec_ref(v_x_550_);
lean_dec_ref(v_x_549_);
return v_res_556_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(lean_object* v_a_557_, lean_object* v_x_558_){
_start:
{
if (!lean_is_scalar(v_x_558_))
{
lean_object* v_key_560_; lean_object* v_tail_561_; uint8_t v___x_562_; 
v_key_560_ = lean_ctor_get(v_x_558_, 0);
v_tail_561_ = lean_ctor_get(v_x_558_, 2);
v___x_562_ = l_Lean_Syntax_instBEqRange_beq(v_key_560_, v_a_557_);
if (v___x_562_ == 0)
{
v_x_558_ = v_tail_561_;
goto _start;
}
else
{
return v___x_562_;
}
}
else
{
uint8_t v___x_559_; 
v___x_559_ = 0;
return v___x_559_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg___boxed(lean_object* v_a_564_, lean_object* v_x_565_){
_start:
{
uint8_t v_res_566_; lean_object* v_r_567_; 
v_res_566_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(v_a_564_, v_x_565_);
lean_dec(v_x_565_);
lean_dec_ref(v_a_564_);
v_r_567_ = lean_box(v_res_566_);
return v_r_567_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17___redArg(lean_object* v_x_568_, lean_object* v_x_569_){
_start:
{
if (!lean_is_scalar(v_x_569_))
{
lean_object* v_key_570_; lean_object* v_value_571_; lean_object* v_tail_572_; lean_object* v___x_574_; uint8_t v_isShared_575_; uint8_t v_isSharedCheck_595_; 
v_key_570_ = lean_ctor_get(v_x_569_, 0);
v_value_571_ = lean_ctor_get(v_x_569_, 1);
v_tail_572_ = lean_ctor_get(v_x_569_, 2);
v_isSharedCheck_595_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_595_ == 0)
{
v___x_574_ = v_x_569_;
v_isShared_575_ = v_isSharedCheck_595_;
goto v_resetjp_573_;
}
else
{
lean_inc(v_tail_572_);
lean_inc(v_value_571_);
lean_inc(v_key_570_);
lean_dec(v_x_569_);
v___x_574_ = lean_box(0);
v_isShared_575_ = v_isSharedCheck_595_;
goto v_resetjp_573_;
}
v_resetjp_573_:
{
lean_object* v___x_576_; uint64_t v___x_577_; uint64_t v___x_578_; uint64_t v___x_579_; uint64_t v_fold_580_; uint64_t v___x_581_; uint64_t v___x_582_; uint64_t v___x_583_; size_t v___x_584_; size_t v___x_585_; size_t v___x_586_; size_t v___x_587_; size_t v___x_588_; lean_object* v___x_589_; lean_object* v___x_591_; 
v___x_576_ = lean_array_get_size(v_x_568_);
v___x_577_ = l_Lean_Syntax_instHashableRange_hash(v_key_570_);
v___x_578_ = 32ULL;
v___x_579_ = lean_uint64_shift_right(v___x_577_, v___x_578_);
v_fold_580_ = lean_uint64_xor(v___x_577_, v___x_579_);
v___x_581_ = 16ULL;
v___x_582_ = lean_uint64_shift_right(v_fold_580_, v___x_581_);
v___x_583_ = lean_uint64_xor(v_fold_580_, v___x_582_);
v___x_584_ = lean_uint64_to_usize(v___x_583_);
v___x_585_ = lean_usize_of_nat(v___x_576_);
v___x_586_ = ((size_t)1ULL);
v___x_587_ = lean_usize_sub(v___x_585_, v___x_586_);
v___x_588_ = lean_usize_land(v___x_584_, v___x_587_);
v___x_589_ = lean_array_uget_borrowed(v_x_568_, v___x_588_);
lean_inc(v___x_589_);
if (v_isShared_575_ == 0)
{
lean_ctor_set(v___x_574_, 2, v___x_589_);
v___x_591_ = v___x_574_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_key_570_);
lean_ctor_set(v_reuseFailAlloc_594_, 1, v_value_571_);
lean_ctor_set(v_reuseFailAlloc_594_, 2, v___x_589_);
v___x_591_ = v_reuseFailAlloc_594_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
lean_object* v___x_592_; 
v___x_592_ = lean_array_uset(v_x_568_, v___x_588_, v___x_591_);
v_x_568_ = v___x_592_;
v_x_569_ = v_tail_572_;
goto _start;
}
}
}
else
{
return v_x_568_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6___redArg(lean_object* v_i_596_, lean_object* v_source_597_, lean_object* v_target_598_){
_start:
{
lean_object* v___x_599_; uint8_t v___x_600_; 
v___x_599_ = lean_array_get_size(v_source_597_);
v___x_600_ = lean_nat_dec_lt(v_i_596_, v___x_599_);
if (v___x_600_ == 0)
{
lean_dec_ref(v_source_597_);
lean_dec(v_i_596_);
return v_target_598_;
}
else
{
lean_object* v_xs_601_; lean_object* v_es_602_; lean_object* v___x_603_; lean_object* v_source_604_; lean_object* v_target_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v_xs_601_ = lean_ensure_exclusive_array(v_source_597_);
v_es_602_ = lean_array_fget_borrowed(v_xs_601_, v_i_596_);
v___x_603_ = lean_box(0);
v_source_604_ = lean_array_fset_exclusive_no_dec(v_xs_601_, v_i_596_, v___x_603_);
v_target_605_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17___redArg(v_target_598_, v_es_602_);
v___x_606_ = lean_unsigned_to_nat(1u);
v___x_607_ = lean_nat_add(v_i_596_, v___x_606_);
lean_dec(v_i_596_);
v_i_596_ = v___x_607_;
v_source_597_ = v_source_604_;
v_target_598_ = v_target_605_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4___redArg(lean_object* v_data_609_){
_start:
{
lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v_nbuckets_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; 
v___x_610_ = lean_array_get_size(v_data_609_);
v___x_611_ = lean_unsigned_to_nat(2u);
v_nbuckets_612_ = lean_nat_mul(v___x_610_, v___x_611_);
v___x_613_ = lean_unsigned_to_nat(0u);
v___x_614_ = lean_box(0);
v___x_615_ = lean_mk_array(v_nbuckets_612_, v___x_614_);
v___x_616_ = lean_array_propagate_mark(v_data_609_, v___x_615_);
v___x_617_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6___redArg(v___x_613_, v_data_609_, v___x_616_);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6___redArg(lean_object* v_m_618_, lean_object* v_a_619_, lean_object* v_b_620_){
_start:
{
lean_object* v_size_621_; lean_object* v_buckets_622_; lean_object* v___x_623_; uint64_t v___x_624_; uint64_t v___x_625_; uint64_t v___x_626_; uint64_t v_fold_627_; uint64_t v___x_628_; uint64_t v___x_629_; uint64_t v___x_630_; size_t v___x_631_; size_t v___x_632_; size_t v___x_633_; size_t v___x_634_; size_t v___x_635_; lean_object* v_bkt_636_; uint8_t v___x_637_; 
v_size_621_ = lean_ctor_get(v_m_618_, 0);
v_buckets_622_ = lean_ctor_get(v_m_618_, 1);
v___x_623_ = lean_array_get_size(v_buckets_622_);
v___x_624_ = l_Lean_Syntax_instHashableRange_hash(v_a_619_);
v___x_625_ = 32ULL;
v___x_626_ = lean_uint64_shift_right(v___x_624_, v___x_625_);
v_fold_627_ = lean_uint64_xor(v___x_624_, v___x_626_);
v___x_628_ = 16ULL;
v___x_629_ = lean_uint64_shift_right(v_fold_627_, v___x_628_);
v___x_630_ = lean_uint64_xor(v_fold_627_, v___x_629_);
v___x_631_ = lean_uint64_to_usize(v___x_630_);
v___x_632_ = lean_usize_of_nat(v___x_623_);
v___x_633_ = ((size_t)1ULL);
v___x_634_ = lean_usize_sub(v___x_632_, v___x_633_);
v___x_635_ = lean_usize_land(v___x_631_, v___x_634_);
v_bkt_636_ = lean_array_uget_borrowed(v_buckets_622_, v___x_635_);
v___x_637_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(v_a_619_, v_bkt_636_);
if (v___x_637_ == 0)
{
lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_658_; 
lean_inc_ref(v_buckets_622_);
lean_inc(v_size_621_);
v_isSharedCheck_658_ = !lean_is_exclusive(v_m_618_);
if (v_isSharedCheck_658_ == 0)
{
lean_object* v_unused_659_; lean_object* v_unused_660_; 
v_unused_659_ = lean_ctor_get(v_m_618_, 1);
lean_dec(v_unused_659_);
v_unused_660_ = lean_ctor_get(v_m_618_, 0);
lean_dec(v_unused_660_);
v___x_639_ = v_m_618_;
v_isShared_640_ = v_isSharedCheck_658_;
goto v_resetjp_638_;
}
else
{
lean_dec(v_m_618_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_658_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_641_; lean_object* v_size_x27_642_; lean_object* v___x_643_; lean_object* v_buckets_x27_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; uint8_t v___x_650_; 
v___x_641_ = lean_unsigned_to_nat(1u);
v_size_x27_642_ = lean_nat_add(v_size_621_, v___x_641_);
lean_dec(v_size_621_);
lean_inc(v_bkt_636_);
v___x_643_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_643_, 0, v_a_619_);
lean_ctor_set(v___x_643_, 1, v_b_620_);
lean_ctor_set(v___x_643_, 2, v_bkt_636_);
v_buckets_x27_644_ = lean_array_uset(v_buckets_622_, v___x_635_, v___x_643_);
v___x_645_ = lean_unsigned_to_nat(4u);
v___x_646_ = lean_nat_mul(v_size_x27_642_, v___x_645_);
v___x_647_ = lean_unsigned_to_nat(3u);
v___x_648_ = lean_nat_div(v___x_646_, v___x_647_);
lean_dec(v___x_646_);
v___x_649_ = lean_array_get_size(v_buckets_x27_644_);
v___x_650_ = lean_nat_dec_le(v___x_648_, v___x_649_);
lean_dec(v___x_648_);
if (v___x_650_ == 0)
{
lean_object* v_val_651_; lean_object* v___x_653_; 
v_val_651_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4___redArg(v_buckets_x27_644_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 1, v_val_651_);
lean_ctor_set(v___x_639_, 0, v_size_x27_642_);
v___x_653_ = v___x_639_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_size_x27_642_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v_val_651_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
return v___x_653_;
}
}
else
{
lean_object* v___x_656_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 1, v_buckets_x27_644_);
lean_ctor_set(v___x_639_, 0, v_size_x27_642_);
v___x_656_ = v___x_639_;
goto v_reusejp_655_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v_size_x27_642_);
lean_ctor_set(v_reuseFailAlloc_657_, 1, v_buckets_x27_644_);
v___x_656_ = v_reuseFailAlloc_657_;
goto v_reusejp_655_;
}
v_reusejp_655_:
{
return v___x_656_;
}
}
}
}
else
{
lean_dec(v_b_620_);
lean_dec_ref(v_a_619_);
return v_m_618_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(lean_object* v_m_661_, lean_object* v_a_662_){
_start:
{
lean_object* v_buckets_663_; lean_object* v___x_664_; uint64_t v___x_665_; uint64_t v___x_666_; uint64_t v___x_667_; uint64_t v_fold_668_; uint64_t v___x_669_; uint64_t v___x_670_; uint64_t v___x_671_; size_t v___x_672_; size_t v___x_673_; size_t v___x_674_; size_t v___x_675_; size_t v___x_676_; lean_object* v___x_677_; uint8_t v___x_678_; 
v_buckets_663_ = lean_ctor_get(v_m_661_, 1);
v___x_664_ = lean_array_get_size(v_buckets_663_);
v___x_665_ = l_Lean_Syntax_instHashableRange_hash(v_a_662_);
v___x_666_ = 32ULL;
v___x_667_ = lean_uint64_shift_right(v___x_665_, v___x_666_);
v_fold_668_ = lean_uint64_xor(v___x_665_, v___x_667_);
v___x_669_ = 16ULL;
v___x_670_ = lean_uint64_shift_right(v_fold_668_, v___x_669_);
v___x_671_ = lean_uint64_xor(v_fold_668_, v___x_670_);
v___x_672_ = lean_uint64_to_usize(v___x_671_);
v___x_673_ = lean_usize_of_nat(v___x_664_);
v___x_674_ = ((size_t)1ULL);
v___x_675_ = lean_usize_sub(v___x_673_, v___x_674_);
v___x_676_ = lean_usize_land(v___x_672_, v___x_675_);
v___x_677_ = lean_array_uget_borrowed(v_buckets_663_, v___x_676_);
v___x_678_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(v_a_662_, v___x_677_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg___boxed(lean_object* v_m_679_, lean_object* v_a_680_){
_start:
{
uint8_t v_res_681_; lean_object* v_r_682_; 
v_res_681_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(v_m_679_, v_a_680_);
lean_dec_ref(v_a_680_);
lean_dec_ref(v_m_679_);
v_r_682_ = lean_box(v_res_681_);
return v_r_682_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5___redArg(lean_object* v_a_683_, lean_object* v_b_684_, lean_object* v_x_685_){
_start:
{
if (!lean_is_scalar(v_x_685_))
{
lean_object* v_key_686_; lean_object* v_value_687_; lean_object* v_tail_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_700_; 
v_key_686_ = lean_ctor_get(v_x_685_, 0);
v_value_687_ = lean_ctor_get(v_x_685_, 1);
v_tail_688_ = lean_ctor_get(v_x_685_, 2);
v_isSharedCheck_700_ = !lean_is_exclusive(v_x_685_);
if (v_isSharedCheck_700_ == 0)
{
v___x_690_ = v_x_685_;
v_isShared_691_ = v_isSharedCheck_700_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_tail_688_);
lean_inc(v_value_687_);
lean_inc(v_key_686_);
lean_dec(v_x_685_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_700_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
uint8_t v___x_692_; 
v___x_692_ = l_Lean_Syntax_instBEqRange_beq(v_key_686_, v_a_683_);
if (v___x_692_ == 0)
{
lean_object* v___x_693_; lean_object* v___x_695_; 
v___x_693_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5___redArg(v_a_683_, v_b_684_, v_tail_688_);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 2, v___x_693_);
v___x_695_ = v___x_690_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v_key_686_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v_value_687_);
lean_ctor_set(v_reuseFailAlloc_696_, 2, v___x_693_);
v___x_695_ = v_reuseFailAlloc_696_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
return v___x_695_;
}
}
else
{
lean_object* v___x_698_; 
lean_dec(v_value_687_);
lean_dec(v_key_686_);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 1, v_b_684_);
lean_ctor_set(v___x_690_, 0, v_a_683_);
v___x_698_ = v___x_690_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v_a_683_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v_b_684_);
lean_ctor_set(v_reuseFailAlloc_699_, 2, v_tail_688_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
return v___x_698_;
}
}
}
}
else
{
lean_dec(v_b_684_);
lean_dec_ref(v_a_683_);
return v_x_685_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3___redArg(lean_object* v_m_701_, lean_object* v_a_702_, lean_object* v_b_703_){
_start:
{
lean_object* v_size_704_; lean_object* v_buckets_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_748_; 
v_size_704_ = lean_ctor_get(v_m_701_, 0);
v_buckets_705_ = lean_ctor_get(v_m_701_, 1);
v_isSharedCheck_748_ = !lean_is_exclusive(v_m_701_);
if (v_isSharedCheck_748_ == 0)
{
v___x_707_ = v_m_701_;
v_isShared_708_ = v_isSharedCheck_748_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_buckets_705_);
lean_inc(v_size_704_);
lean_dec(v_m_701_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_748_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v___x_709_; uint64_t v___x_710_; uint64_t v___x_711_; uint64_t v___x_712_; uint64_t v_fold_713_; uint64_t v___x_714_; uint64_t v___x_715_; uint64_t v___x_716_; size_t v___x_717_; size_t v___x_718_; size_t v___x_719_; size_t v___x_720_; size_t v___x_721_; lean_object* v_bkt_722_; uint8_t v___x_723_; 
v___x_709_ = lean_array_get_size(v_buckets_705_);
v___x_710_ = l_Lean_Syntax_instHashableRange_hash(v_a_702_);
v___x_711_ = 32ULL;
v___x_712_ = lean_uint64_shift_right(v___x_710_, v___x_711_);
v_fold_713_ = lean_uint64_xor(v___x_710_, v___x_712_);
v___x_714_ = 16ULL;
v___x_715_ = lean_uint64_shift_right(v_fold_713_, v___x_714_);
v___x_716_ = lean_uint64_xor(v_fold_713_, v___x_715_);
v___x_717_ = lean_uint64_to_usize(v___x_716_);
v___x_718_ = lean_usize_of_nat(v___x_709_);
v___x_719_ = ((size_t)1ULL);
v___x_720_ = lean_usize_sub(v___x_718_, v___x_719_);
v___x_721_ = lean_usize_land(v___x_717_, v___x_720_);
v_bkt_722_ = lean_array_uget_borrowed(v_buckets_705_, v___x_721_);
v___x_723_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(v_a_702_, v_bkt_722_);
if (v___x_723_ == 0)
{
lean_object* v___x_724_; lean_object* v_size_x27_725_; lean_object* v___x_726_; lean_object* v_buckets_x27_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; uint8_t v___x_733_; 
v___x_724_ = lean_unsigned_to_nat(1u);
v_size_x27_725_ = lean_nat_add(v_size_704_, v___x_724_);
lean_dec(v_size_704_);
lean_inc(v_bkt_722_);
v___x_726_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_726_, 0, v_a_702_);
lean_ctor_set(v___x_726_, 1, v_b_703_);
lean_ctor_set(v___x_726_, 2, v_bkt_722_);
v_buckets_x27_727_ = lean_array_uset(v_buckets_705_, v___x_721_, v___x_726_);
v___x_728_ = lean_unsigned_to_nat(4u);
v___x_729_ = lean_nat_mul(v_size_x27_725_, v___x_728_);
v___x_730_ = lean_unsigned_to_nat(3u);
v___x_731_ = lean_nat_div(v___x_729_, v___x_730_);
lean_dec(v___x_729_);
v___x_732_ = lean_array_get_size(v_buckets_x27_727_);
v___x_733_ = lean_nat_dec_le(v___x_731_, v___x_732_);
lean_dec(v___x_731_);
if (v___x_733_ == 0)
{
lean_object* v_val_734_; lean_object* v___x_736_; 
v_val_734_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4___redArg(v_buckets_x27_727_);
if (v_isShared_708_ == 0)
{
lean_ctor_set(v___x_707_, 1, v_val_734_);
lean_ctor_set(v___x_707_, 0, v_size_x27_725_);
v___x_736_ = v___x_707_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v_size_x27_725_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_val_734_);
v___x_736_ = v_reuseFailAlloc_737_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
return v___x_736_;
}
}
else
{
lean_object* v___x_739_; 
if (v_isShared_708_ == 0)
{
lean_ctor_set(v___x_707_, 1, v_buckets_x27_727_);
lean_ctor_set(v___x_707_, 0, v_size_x27_725_);
v___x_739_ = v___x_707_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v_size_x27_725_);
lean_ctor_set(v_reuseFailAlloc_740_, 1, v_buckets_x27_727_);
v___x_739_ = v_reuseFailAlloc_740_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
return v___x_739_;
}
}
}
else
{
lean_object* v___x_741_; lean_object* v_buckets_x27_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_746_; 
lean_inc(v_bkt_722_);
v___x_741_ = lean_box(0);
v_buckets_x27_742_ = lean_array_uset(v_buckets_705_, v___x_721_, v___x_741_);
v___x_743_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5___redArg(v_a_702_, v_b_703_, v_bkt_722_);
v___x_744_ = lean_array_uset(v_buckets_x27_742_, v___x_721_, v___x_743_);
if (v_isShared_708_ == 0)
{
lean_ctor_set(v___x_707_, 1, v___x_744_);
v___x_746_ = v___x_707_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v_size_704_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v___x_744_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
return v___x_746_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg(lean_object* v_str_749_, lean_object* v_val_750_, lean_object* v_info_751_, lean_object* v___x_752_, lean_object* v_val_753_, uint8_t v___x_754_, lean_object* v_as_x27_755_, lean_object* v_b_756_, lean_object* v___y_757_){
_start:
{
if (!lean_is_scalar(v_as_x27_755_))
{
lean_object* v_head_760_; lean_object* v_tail_761_; lean_object* v___x_762_; lean_object* v___x_775_; lean_object* v_env_776_; lean_object* v___x_777_; 
v_head_760_ = lean_ctor_get(v_as_x27_755_, 0);
v_tail_761_ = lean_ctor_get(v_as_x27_755_, 1);
v___x_762_ = lean_box(0);
v___x_775_ = lean_st_ref_get(v___y_757_);
v_env_776_ = lean_ctor_get(v___x_775_, 0);
lean_inc_ref(v_env_776_);
lean_dec(v___x_775_);
v___x_777_ = l_Lean_Environment_find_x3f(v_env_776_, v_head_760_, v___x_754_);
lean_dec_ref(v_env_776_);
if (lean_obj_tag(v___x_777_) == 1)
{
lean_object* v_val_778_; 
v_val_778_ = lean_ctor_get(v___x_777_, 0);
lean_inc(v_val_778_);
lean_dec_ref_known(v___x_777_, 1);
if (lean_obj_tag(v_val_778_) == 6)
{
lean_object* v_val_779_; lean_object* v_numFields_780_; lean_object* v___x_781_; uint8_t v___x_782_; 
v_val_779_ = lean_ctor_get(v_val_778_, 0);
lean_inc_ref(v_val_779_);
lean_dec_ref_known(v_val_778_, 1);
v_numFields_780_ = lean_ctor_get(v_val_779_, 4);
lean_inc(v_numFields_780_);
lean_dec_ref(v_val_779_);
v___x_781_ = lean_unsigned_to_nat(0u);
v___x_782_ = lean_nat_dec_lt(v___x_781_, v_numFields_780_);
lean_dec(v_numFields_780_);
if (v___x_782_ == 0)
{
goto v___jp_763_;
}
else
{
v_as_x27_755_ = v_tail_761_;
v_b_756_ = v___x_762_;
goto _start;
}
}
else
{
lean_dec(v_val_778_);
goto v___jp_763_;
}
}
else
{
lean_dec(v___x_777_);
goto v___jp_763_;
}
v___jp_763_:
{
if (lean_obj_tag(v_head_760_) == 1)
{
lean_object* v_str_764_; uint8_t v___x_765_; 
v_str_764_ = lean_ctor_get(v_head_760_, 1);
v___x_765_ = lean_string_dec_eq(v_str_764_, v_str_749_);
if (v___x_765_ == 0)
{
v_as_x27_755_ = v_tail_761_;
v_b_756_ = v___x_762_;
goto _start;
}
else
{
lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_767_ = lean_st_ref_take(v_val_750_);
v___x_768_ = l_Lean_Elab_Info_stx(v_info_751_);
lean_inc_ref(v_head_760_);
lean_inc(v___x_752_);
v___x_769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_769_, 0, v___x_752_);
lean_ctor_set(v___x_769_, 1, v_head_760_);
v___x_770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_770_, 0, v___x_768_);
lean_ctor_set(v___x_770_, 1, v___x_769_);
lean_inc_ref(v_val_753_);
v___x_771_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3___redArg(v___x_767_, v_val_753_, v___x_770_);
v___x_772_ = lean_st_ref_put(v_val_750_, v___x_771_);
v_as_x27_755_ = v_tail_761_;
v_b_756_ = v___x_762_;
goto _start;
}
}
else
{
v_as_x27_755_ = v_tail_761_;
v_b_756_ = v___x_762_;
goto _start;
}
}
}
else
{
lean_object* v___x_759_; 
lean_dec_ref(v_val_753_);
lean_dec(v___x_752_);
v___x_759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_759_, 0, v_b_756_);
return v___x_759_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg___boxed(lean_object* v_str_784_, lean_object* v_val_785_, lean_object* v_info_786_, lean_object* v___x_787_, lean_object* v_val_788_, lean_object* v___x_789_, lean_object* v_as_x27_790_, lean_object* v_b_791_, lean_object* v___y_792_, lean_object* v___y_793_){
_start:
{
uint8_t v___x_20044__boxed_794_; lean_object* v_res_795_; 
v___x_20044__boxed_794_ = lean_unbox(v___x_789_);
v_res_795_ = l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg(v_str_784_, v_val_785_, v_info_786_, v___x_787_, v_val_788_, v___x_20044__boxed_794_, v_as_x27_790_, v_b_791_, v___y_792_);
lean_dec(v___y_792_);
lean_dec(v_as_x27_790_);
lean_dec_ref(v_info_786_);
lean_dec(v_val_785_);
lean_dec_ref(v_str_784_);
return v_res_795_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1(lean_object* v_ty_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v___x_802_; 
v___x_802_ = l_Lean_instantiateMVars___at___00Lean_Linter_constructorNameAsVariable_spec__4___redArg(v_ty_796_, v___y_798_);
if (lean_ptr_tag(v___x_802_) == 0)
{
lean_object* v_a_803_; lean_object* v___x_804_; 
v_a_803_ = lean_ctor_get(v___x_802_, 0);
lean_inc(v_a_803_);
lean_dec_ref_known(v___x_802_, 1);
v___x_804_ = l_Lean_Meta_whnfR(v_a_803_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
return v___x_804_;
}
else
{
return v___x_802_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1___boxed(lean_object* v_ty_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_){
_start:
{
lean_object* v_res_811_; 
v_res_811_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1(v_ty_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_);
lean_dec(v___y_809_);
lean_dec_ref(v___y_808_);
lean_dec(v___y_807_);
lean_dec_ref(v___y_806_);
return v_res_811_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2(lean_object* v_val_812_, lean_object* v___x_813_, lean_object* v_val_814_, lean_object* v___x_815_, lean_object* v_val_816_, lean_object* v_ci_817_, lean_object* v_info_818_, lean_object* v_x_819_, lean_object* v___y_820_, lean_object* v___y_821_){
_start:
{
if (lean_ptr_tag(v_info_818_) == 1)
{
lean_object* v_i_823_; lean_object* v_expr_824_; 
v_i_823_ = lean_ctor_get(v_info_818_, 0);
v_expr_824_ = lean_ctor_get(v_i_823_, 3);
switch(lean_ptr_tag(v_expr_824_))
{
case 1:
{
lean_object* v_lctx_825_; lean_object* v_expectedType_x3f_826_; uint8_t v_isBinder_827_; lean_object* v_fvarId_828_; lean_object* v___x_829_; 
v_lctx_825_ = lean_ctor_get(v_i_823_, 1);
v_expectedType_x3f_826_ = lean_ctor_get(v_i_823_, 2);
v_isBinder_827_ = lean_ctor_get_uint8(v_i_823_, sizeof(void*)*4);
v_fvarId_828_ = lean_ctor_get(v_expr_824_, 0);
v___x_829_ = l_Lean_Elab_Info_range_x3f(v_info_818_);
if (lean_obj_tag(v___x_829_) == 1)
{
lean_object* v_val_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_982_; 
v_val_830_ = lean_ctor_get(v___x_829_, 0);
v_isSharedCheck_982_ = !lean_is_exclusive(v___x_829_);
if (v_isSharedCheck_982_ == 0)
{
v___x_832_ = v___x_829_;
v_isShared_833_ = v_isSharedCheck_982_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_val_830_);
lean_dec(v___x_829_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_982_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_834_ = lean_st_ref_get(v_val_812_);
v___x_835_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(v___x_834_, v_val_830_);
lean_dec(v___x_834_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; lean_object* v___x_837_; 
v___x_836_ = l_Lean_Elab_Info_stx(v_info_818_);
v___x_837_ = l_Lean_Syntax_getHeadInfo(v___x_836_);
if (lean_obj_tag(v___x_837_) == 0)
{
lean_dec_ref_known(v___x_837_, 4);
if (v_isBinder_827_ == 0)
{
lean_object* v___x_839_; 
lean_dec(v___x_836_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_833_ == 0)
{
lean_ctor_set_tag(v___x_832_, 0);
lean_ctor_set(v___x_832_, 0, v___x_813_);
v___x_839_ = v___x_832_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_840_; 
v_reuseFailAlloc_840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_840_, 0, v___x_813_);
v___x_839_ = v_reuseFailAlloc_840_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
return v___x_839_;
}
}
else
{
lean_object* v___x_841_; 
v___x_841_ = lean_local_ctx_find(v_lctx_825_, v_fvarId_828_);
if (lean_obj_tag(v___x_841_) == 1)
{
lean_object* v_val_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_972_; 
v_val_842_ = lean_ctor_get(v___x_841_, 0);
v_isSharedCheck_972_ = !lean_is_exclusive(v___x_841_);
if (v_isSharedCheck_972_ == 0)
{
v___x_844_ = v___x_841_;
v_isShared_845_ = v_isSharedCheck_972_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_val_842_);
lean_dec(v___x_841_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_972_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v_start_846_; uint8_t v___x_847_; 
v_start_846_ = lean_ctor_get(v_val_830_, 0);
v___x_847_ = l_Lean_Syntax_Range_contains(v_val_814_, v_start_846_, v___x_835_);
if (v___x_847_ == 0)
{
lean_object* v___x_849_; 
lean_dec(v_val_842_);
lean_dec(v___x_836_);
lean_del_object(v___x_832_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_845_ == 0)
{
lean_ctor_set_tag(v___x_844_, 0);
lean_ctor_set(v___x_844_, 0, v___x_813_);
v___x_849_ = v___x_844_;
goto v_reusejp_848_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v___x_813_);
v___x_849_ = v_reuseFailAlloc_850_;
goto v_reusejp_848_;
}
v_reusejp_848_:
{
return v___x_849_;
}
}
else
{
lean_object* v___x_851_; uint8_t v___x_852_; 
v___x_851_ = l_Lean_LocalDecl_userName(v_val_842_);
lean_dec(v_val_842_);
v___x_852_ = l_Lean_Name_hasMacroScopes(v___x_851_);
lean_dec(v___x_851_);
if (v___x_852_ == 0)
{
lean_object* v_toCommandContextInfo_853_; lean_object* v_options_854_; lean_object* v___x_855_; 
v_toCommandContextInfo_853_ = lean_ctor_get(v_ci_817_, 0);
v_options_854_ = lean_ctor_get(v_toCommandContextInfo_853_, 4);
lean_inc_ref(v_options_854_);
v___x_855_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(v_options_854_, v___y_821_);
if (lean_ptr_tag(v___x_855_) == 0)
{
lean_object* v_a_856_; lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_960_; 
v_a_856_ = lean_ctor_get(v___x_855_, 0);
v_isSharedCheck_960_ = !lean_is_exclusive(v___x_855_);
if (v_isSharedCheck_960_ == 0)
{
v___x_858_ = v___x_855_;
v_isShared_859_ = v_isSharedCheck_960_;
goto v_resetjp_857_;
}
else
{
lean_inc(v_a_856_);
lean_dec(v___x_855_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_960_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
uint8_t v___x_860_; 
v___x_860_ = l_Lean_Linter_getLinterValue(v___x_815_, v_a_856_);
lean_dec(v_a_856_);
if (v___x_860_ == 0)
{
lean_object* v___x_862_; 
lean_del_object(v___x_844_);
lean_dec(v___x_836_);
lean_del_object(v___x_832_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 0, v___x_813_);
v___x_862_ = v___x_858_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v___x_813_);
v___x_862_ = v_reuseFailAlloc_863_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
return v___x_862_;
}
}
else
{
lean_object* v___x_864_; 
v___x_864_ = l_Lean_Syntax_getId(v___x_836_);
lean_dec(v___x_836_);
if (lean_obj_tag(v___x_864_) == 1)
{
lean_object* v_pre_865_; lean_object* v_str_866_; lean_object* v_ty_868_; lean_object* v___y_869_; lean_object* v___y_870_; 
v_pre_865_ = lean_ctor_get(v___x_864_, 0);
v_str_866_ = lean_ctor_get(v___x_864_, 1);
lean_inc_ref(v_str_866_);
if (lean_obj_tag(v_pre_865_) == 0)
{
lean_del_object(v___x_858_);
if (lean_obj_tag(v_expectedType_x3f_826_) == 1)
{
lean_object* v_val_927_; 
lean_del_object(v___x_832_);
v_val_927_ = lean_ctor_get(v_expectedType_x3f_826_, 0);
lean_inc(v_val_927_);
v_ty_868_ = v_val_927_;
v___y_869_ = v___y_820_;
v___y_870_ = v___y_821_;
goto v___jp_867_;
}
else
{
lean_object* v___x_928_; lean_object* v___x_929_; 
lean_inc_ref(v_expr_824_);
v___x_928_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_928_, 0, v_expr_824_);
lean_inc_ref(v_ci_817_);
lean_inc_ref(v_i_823_);
v___x_929_ = l_Lean_Elab_TermInfo_runMetaM___redArg(v_i_823_, v_ci_817_, v___x_928_);
if (lean_ptr_tag(v___x_929_) == 0)
{
lean_object* v_a_930_; 
lean_del_object(v___x_832_);
v_a_930_ = lean_ctor_get(v___x_929_, 0);
lean_inc(v_a_930_);
lean_dec_ref_known(v___x_929_, 1);
v_ty_868_ = v_a_930_;
v___y_869_ = v___y_820_;
v___y_870_ = v___y_821_;
goto v___jp_867_;
}
else
{
lean_object* v___x_932_; uint8_t v_isShared_933_; uint8_t v_isSharedCheck_951_; 
lean_dec_ref(v_str_866_);
lean_dec_ref_known(v___x_864_, 2);
lean_del_object(v___x_844_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
v_isSharedCheck_951_ = !lean_is_exclusive(v_val_830_);
if (v_isSharedCheck_951_ == 0)
{
lean_object* v_unused_952_; lean_object* v_unused_953_; 
v_unused_952_ = lean_ctor_get(v_val_830_, 1);
lean_dec(v_unused_952_);
v_unused_953_ = lean_ctor_get(v_val_830_, 0);
lean_dec(v_unused_953_);
v___x_932_ = v_val_830_;
v_isShared_933_ = v_isSharedCheck_951_;
goto v_resetjp_931_;
}
else
{
lean_dec(v_val_830_);
v___x_932_ = lean_box(0);
v_isShared_933_ = v_isSharedCheck_951_;
goto v_resetjp_931_;
}
v_resetjp_931_:
{
lean_object* v_a_934_; lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_950_; 
v_a_934_ = lean_ctor_get(v___x_929_, 0);
v_isSharedCheck_950_ = !lean_is_exclusive(v___x_929_);
if (v_isSharedCheck_950_ == 0)
{
v___x_936_ = v___x_929_;
v_isShared_937_ = v_isSharedCheck_950_;
goto v_resetjp_935_;
}
else
{
lean_inc(v_a_934_);
lean_dec(v___x_929_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_950_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
lean_object* v_ref_938_; lean_object* v___x_939_; lean_object* v___x_941_; 
v_ref_938_ = lean_ctor_get(v___y_820_, 7);
v___x_939_ = lean_io_error_to_string(v_a_934_);
if (v_isShared_833_ == 0)
{
lean_ctor_set_tag(v___x_832_, 3);
lean_ctor_set(v___x_832_, 0, v___x_939_);
v___x_941_ = v___x_832_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v___x_939_);
v___x_941_ = v_reuseFailAlloc_949_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
lean_object* v___x_942_; lean_object* v___x_944_; 
v___x_942_ = l_Lean_MessageData_ofFormat(v___x_941_);
lean_inc(v_ref_938_);
if (v_isShared_933_ == 0)
{
lean_ctor_set(v___x_932_, 1, v___x_942_);
lean_ctor_set(v___x_932_, 0, v_ref_938_);
v___x_944_ = v___x_932_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v_ref_938_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v___x_942_);
v___x_944_ = v_reuseFailAlloc_948_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
lean_object* v___x_946_; 
if (v_isShared_937_ == 0)
{
lean_ctor_set(v___x_936_, 0, v___x_944_);
v___x_946_ = v___x_936_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v___x_944_);
v___x_946_ = v_reuseFailAlloc_947_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
return v___x_946_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_955_; 
lean_dec_ref(v_str_866_);
lean_dec_ref_known(v___x_864_, 2);
lean_del_object(v___x_844_);
lean_del_object(v___x_832_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 0, v___x_813_);
v___x_955_ = v___x_858_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v___x_813_);
v___x_955_ = v_reuseFailAlloc_956_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
return v___x_955_;
}
}
v___jp_867_:
{
lean_object* v___f_871_; lean_object* v___x_872_; 
v___f_871_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__1___boxed), 6, 1);
lean_closure_set(v___f_871_, 0, v_ty_868_);
lean_inc_ref(v_i_823_);
v___x_872_ = l_Lean_Elab_TermInfo_runMetaM___redArg(v_i_823_, v_ci_817_, v___f_871_);
if (lean_ptr_tag(v___x_872_) == 0)
{
lean_object* v_a_873_; lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_903_; 
lean_del_object(v___x_844_);
v_a_873_ = lean_ctor_get(v___x_872_, 0);
v_isSharedCheck_903_ = !lean_is_exclusive(v___x_872_);
if (v_isSharedCheck_903_ == 0)
{
v___x_875_ = v___x_872_;
v_isShared_876_ = v_isSharedCheck_903_;
goto v_resetjp_874_;
}
else
{
lean_inc(v_a_873_);
lean_dec(v___x_872_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_903_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
lean_object* v___x_877_; 
v___x_877_ = l_Lean_Expr_getAppFn_x27(v_a_873_);
lean_dec(v_a_873_);
if (lean_ptr_tag(v___x_877_) == 4)
{
lean_object* v_declName_878_; lean_object* v___x_879_; lean_object* v_env_880_; lean_object* v___x_881_; 
v_declName_878_ = lean_ctor_get(v___x_877_, 0);
lean_inc(v_declName_878_);
lean_dec_ref_known(v___x_877_, 2);
v___x_879_ = lean_st_ref_get(v___y_870_);
v_env_880_ = lean_ctor_get(v___x_879_, 0);
lean_inc_ref(v_env_880_);
lean_dec(v___x_879_);
v___x_881_ = l_Lean_Environment_find_x3f(v_env_880_, v_declName_878_, v___x_835_);
lean_dec(v_declName_878_);
lean_dec_ref(v_env_880_);
if (lean_obj_tag(v___x_881_) == 1)
{
lean_object* v_val_882_; 
v_val_882_ = lean_ctor_get(v___x_881_, 0);
lean_inc(v_val_882_);
lean_dec_ref_known(v___x_881_, 1);
if (lean_obj_tag(v_val_882_) == 5)
{
lean_object* v_val_883_; lean_object* v_ctors_884_; lean_object* v___x_885_; 
lean_del_object(v___x_875_);
v_val_883_ = lean_ctor_get(v_val_882_, 0);
lean_inc_ref(v_val_883_);
lean_dec_ref_known(v_val_882_, 1);
v_ctors_884_ = lean_ctor_get(v_val_883_, 4);
lean_inc(v_ctors_884_);
lean_dec_ref(v_val_883_);
v___x_885_ = l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg(v_str_866_, v_val_812_, v_info_818_, v___x_864_, v_val_830_, v___x_835_, v_ctors_884_, v___x_813_, v___y_870_);
lean_dec(v_ctors_884_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_str_866_);
if (lean_ptr_tag(v___x_885_) == 0)
{
lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_892_; 
v_isSharedCheck_892_ = !lean_is_exclusive(v___x_885_);
if (v_isSharedCheck_892_ == 0)
{
lean_object* v_unused_893_; 
v_unused_893_ = lean_ctor_get(v___x_885_, 0);
lean_dec(v_unused_893_);
v___x_887_ = v___x_885_;
v_isShared_888_ = v_isSharedCheck_892_;
goto v_resetjp_886_;
}
else
{
lean_dec(v___x_885_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_892_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
lean_object* v___x_890_; 
if (v_isShared_888_ == 0)
{
lean_ctor_set(v___x_887_, 0, v___x_813_);
v___x_890_ = v___x_887_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v___x_813_);
v___x_890_ = v_reuseFailAlloc_891_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
return v___x_890_;
}
}
}
else
{
return v___x_885_;
}
}
else
{
lean_object* v___x_895_; 
lean_dec(v_val_882_);
lean_dec_ref(v_str_866_);
lean_dec_ref_known(v___x_864_, 2);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
if (v_isShared_876_ == 0)
{
lean_ctor_set(v___x_875_, 0, v___x_813_);
v___x_895_ = v___x_875_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_896_; 
v_reuseFailAlloc_896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_896_, 0, v___x_813_);
v___x_895_ = v_reuseFailAlloc_896_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
return v___x_895_;
}
}
}
else
{
lean_object* v___x_898_; 
lean_dec(v___x_881_);
lean_dec_ref(v_str_866_);
lean_dec_ref_known(v___x_864_, 2);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
if (v_isShared_876_ == 0)
{
lean_ctor_set(v___x_875_, 0, v___x_813_);
v___x_898_ = v___x_875_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v___x_813_);
v___x_898_ = v_reuseFailAlloc_899_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
return v___x_898_;
}
}
}
else
{
lean_object* v___x_901_; 
lean_dec_ref(v___x_877_);
lean_dec_ref(v_str_866_);
lean_dec_ref_known(v___x_864_, 2);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
if (v_isShared_876_ == 0)
{
lean_ctor_set(v___x_875_, 0, v___x_813_);
v___x_901_ = v___x_875_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v___x_813_);
v___x_901_ = v_reuseFailAlloc_902_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
return v___x_901_;
}
}
}
}
else
{
lean_object* v___x_905_; uint8_t v_isShared_906_; uint8_t v_isSharedCheck_924_; 
lean_dec_ref(v_str_866_);
lean_dec_ref_known(v___x_864_, 2);
lean_dec_ref_known(v_info_818_, 1);
v_isSharedCheck_924_ = !lean_is_exclusive(v_val_830_);
if (v_isSharedCheck_924_ == 0)
{
lean_object* v_unused_925_; lean_object* v_unused_926_; 
v_unused_925_ = lean_ctor_get(v_val_830_, 1);
lean_dec(v_unused_925_);
v_unused_926_ = lean_ctor_get(v_val_830_, 0);
lean_dec(v_unused_926_);
v___x_905_ = v_val_830_;
v_isShared_906_ = v_isSharedCheck_924_;
goto v_resetjp_904_;
}
else
{
lean_dec(v_val_830_);
v___x_905_ = lean_box(0);
v_isShared_906_ = v_isSharedCheck_924_;
goto v_resetjp_904_;
}
v_resetjp_904_:
{
lean_object* v_a_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_923_; 
v_a_907_ = lean_ctor_get(v___x_872_, 0);
v_isSharedCheck_923_ = !lean_is_exclusive(v___x_872_);
if (v_isSharedCheck_923_ == 0)
{
v___x_909_ = v___x_872_;
v_isShared_910_ = v_isSharedCheck_923_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_a_907_);
lean_dec(v___x_872_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_923_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v_ref_911_; lean_object* v___x_912_; lean_object* v___x_914_; 
v_ref_911_ = lean_ctor_get(v___y_869_, 7);
v___x_912_ = lean_io_error_to_string(v_a_907_);
if (v_isShared_845_ == 0)
{
lean_ctor_set_tag(v___x_844_, 3);
lean_ctor_set(v___x_844_, 0, v___x_912_);
v___x_914_ = v___x_844_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v___x_912_);
v___x_914_ = v_reuseFailAlloc_922_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
lean_object* v___x_915_; lean_object* v___x_917_; 
v___x_915_ = l_Lean_MessageData_ofFormat(v___x_914_);
lean_inc(v_ref_911_);
if (v_isShared_906_ == 0)
{
lean_ctor_set(v___x_905_, 1, v___x_915_);
lean_ctor_set(v___x_905_, 0, v_ref_911_);
v___x_917_ = v___x_905_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_ref_911_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v___x_915_);
v___x_917_ = v_reuseFailAlloc_921_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
lean_object* v___x_919_; 
if (v_isShared_910_ == 0)
{
lean_ctor_set(v___x_909_, 0, v___x_917_);
v___x_919_ = v___x_909_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v___x_917_);
v___x_919_ = v_reuseFailAlloc_920_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
return v___x_919_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_958_; 
lean_dec(v___x_864_);
lean_del_object(v___x_844_);
lean_del_object(v___x_832_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 0, v___x_813_);
v___x_958_ = v___x_858_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v___x_813_);
v___x_958_ = v_reuseFailAlloc_959_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
return v___x_958_;
}
}
}
}
}
else
{
lean_object* v_a_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_968_; 
lean_del_object(v___x_844_);
lean_dec(v___x_836_);
lean_del_object(v___x_832_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
v_a_961_ = lean_ctor_get(v___x_855_, 0);
v_isSharedCheck_968_ = !lean_is_exclusive(v___x_855_);
if (v_isSharedCheck_968_ == 0)
{
v___x_963_ = v___x_855_;
v_isShared_964_ = v_isSharedCheck_968_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_a_961_);
lean_dec(v___x_855_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_968_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___x_966_; 
if (v_isShared_964_ == 0)
{
v___x_966_ = v___x_963_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_a_961_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
}
else
{
lean_object* v___x_970_; 
lean_dec(v___x_836_);
lean_del_object(v___x_832_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_845_ == 0)
{
lean_ctor_set_tag(v___x_844_, 0);
lean_ctor_set(v___x_844_, 0, v___x_813_);
v___x_970_ = v___x_844_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_971_; 
v_reuseFailAlloc_971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_971_, 0, v___x_813_);
v___x_970_ = v_reuseFailAlloc_971_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
return v___x_970_;
}
}
}
}
}
else
{
lean_object* v___x_974_; 
lean_dec(v___x_841_);
lean_dec(v___x_836_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_833_ == 0)
{
lean_ctor_set_tag(v___x_832_, 0);
lean_ctor_set(v___x_832_, 0, v___x_813_);
v___x_974_ = v___x_832_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_975_; 
v_reuseFailAlloc_975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_975_, 0, v___x_813_);
v___x_974_ = v_reuseFailAlloc_975_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
return v___x_974_;
}
}
}
}
else
{
lean_object* v___x_977_; 
lean_dec(v___x_837_);
lean_dec(v___x_836_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_833_ == 0)
{
lean_ctor_set_tag(v___x_832_, 0);
lean_ctor_set(v___x_832_, 0, v___x_813_);
v___x_977_ = v___x_832_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v___x_813_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
else
{
lean_object* v___x_980_; 
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_833_ == 0)
{
lean_ctor_set_tag(v___x_832_, 0);
lean_ctor_set(v___x_832_, 0, v___x_813_);
v___x_980_ = v___x_832_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v___x_813_);
v___x_980_ = v_reuseFailAlloc_981_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
return v___x_980_;
}
}
}
}
else
{
lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_989_; 
lean_dec(v___x_829_);
lean_dec_ref(v_ci_817_);
v_isSharedCheck_989_ = !lean_is_exclusive(v_info_818_);
if (v_isSharedCheck_989_ == 0)
{
lean_object* v_unused_990_; 
v_unused_990_ = lean_ctor_get(v_info_818_, 0);
lean_dec(v_unused_990_);
v___x_984_ = v_info_818_;
v_isShared_985_ = v_isSharedCheck_989_;
goto v_resetjp_983_;
}
else
{
lean_dec(v_info_818_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_989_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v___x_987_; 
if (v_isShared_985_ == 0)
{
lean_ctor_set_tag(v___x_984_, 0);
lean_ctor_set(v___x_984_, 0, v___x_813_);
v___x_987_ = v___x_984_;
goto v_reusejp_986_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v___x_813_);
v___x_987_ = v_reuseFailAlloc_988_;
goto v_reusejp_986_;
}
v_reusejp_986_:
{
return v___x_987_;
}
}
}
}
case 4:
{
uint8_t v_isBinder_991_; lean_object* v___x_992_; 
lean_dec_ref(v_ci_817_);
v_isBinder_991_ = lean_ctor_get_uint8(v_i_823_, sizeof(void*)*4);
v___x_992_ = l_Lean_Elab_Info_range_x3f(v_info_818_);
if (lean_obj_tag(v___x_992_) == 1)
{
lean_object* v_val_993_; lean_object* v___x_995_; uint8_t v_isShared_996_; uint8_t v_isSharedCheck_1011_; 
v_val_993_ = lean_ctor_get(v___x_992_, 0);
v_isSharedCheck_1011_ = !lean_is_exclusive(v___x_992_);
if (v_isSharedCheck_1011_ == 0)
{
v___x_995_ = v___x_992_;
v_isShared_996_ = v_isSharedCheck_1011_;
goto v_resetjp_994_;
}
else
{
lean_inc(v_val_993_);
lean_dec(v___x_992_);
v___x_995_ = lean_box(0);
v_isShared_996_ = v_isSharedCheck_1011_;
goto v_resetjp_994_;
}
v_resetjp_994_:
{
lean_object* v___x_997_; lean_object* v___x_998_; 
v___x_997_ = l_Lean_Elab_Info_stx(v_info_818_);
lean_dec_ref_known(v_info_818_, 1);
v___x_998_ = l_Lean_Syntax_getHeadInfo(v___x_997_);
lean_dec(v___x_997_);
if (lean_obj_tag(v___x_998_) == 0)
{
lean_dec_ref_known(v___x_998_, 4);
if (v_isBinder_991_ == 0)
{
lean_object* v___x_1000_; 
lean_dec(v_val_993_);
if (v_isShared_996_ == 0)
{
lean_ctor_set_tag(v___x_995_, 0);
lean_ctor_set(v___x_995_, 0, v___x_813_);
v___x_1000_ = v___x_995_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v___x_813_);
v___x_1000_ = v_reuseFailAlloc_1001_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
return v___x_1000_;
}
}
else
{
lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1006_; 
v___x_1002_ = lean_st_ref_take(v_val_816_);
v___x_1003_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6___redArg(v___x_1002_, v_val_993_, v___x_813_);
v___x_1004_ = lean_st_ref_put(v_val_816_, v___x_1003_);
if (v_isShared_996_ == 0)
{
lean_ctor_set_tag(v___x_995_, 0);
lean_ctor_set(v___x_995_, 0, v___x_1004_);
v___x_1006_ = v___x_995_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v___x_1004_);
v___x_1006_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
return v___x_1006_;
}
}
}
else
{
lean_object* v___x_1009_; 
lean_dec(v___x_998_);
lean_dec(v_val_993_);
if (v_isShared_996_ == 0)
{
lean_ctor_set_tag(v___x_995_, 0);
lean_ctor_set(v___x_995_, 0, v___x_813_);
v___x_1009_ = v___x_995_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v___x_813_);
v___x_1009_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
return v___x_1009_;
}
}
}
}
else
{
lean_object* v___x_1013_; uint8_t v_isShared_1014_; uint8_t v_isSharedCheck_1018_; 
lean_dec(v___x_992_);
v_isSharedCheck_1018_ = !lean_is_exclusive(v_info_818_);
if (v_isSharedCheck_1018_ == 0)
{
lean_object* v_unused_1019_; 
v_unused_1019_ = lean_ctor_get(v_info_818_, 0);
lean_dec(v_unused_1019_);
v___x_1013_ = v_info_818_;
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
else
{
lean_dec(v_info_818_);
v___x_1013_ = lean_box(0);
v_isShared_1014_ = v_isSharedCheck_1018_;
goto v_resetjp_1012_;
}
v_resetjp_1012_:
{
lean_object* v___x_1016_; 
if (v_isShared_1014_ == 0)
{
lean_ctor_set_tag(v___x_1013_, 0);
lean_ctor_set(v___x_1013_, 0, v___x_813_);
v___x_1016_ = v___x_1013_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v___x_813_);
v___x_1016_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
return v___x_1016_;
}
}
}
}
default: 
{
lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1026_; 
lean_dec_ref(v_ci_817_);
v_isSharedCheck_1026_ = !lean_is_exclusive(v_info_818_);
if (v_isSharedCheck_1026_ == 0)
{
lean_object* v_unused_1027_; 
v_unused_1027_ = lean_ctor_get(v_info_818_, 0);
lean_dec(v_unused_1027_);
v___x_1021_ = v_info_818_;
v_isShared_1022_ = v_isSharedCheck_1026_;
goto v_resetjp_1020_;
}
else
{
lean_dec(v_info_818_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1026_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v___x_1024_; 
if (v_isShared_1022_ == 0)
{
lean_ctor_set_tag(v___x_1021_, 0);
lean_ctor_set(v___x_1021_, 0, v___x_813_);
v___x_1024_ = v___x_1021_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1025_; 
v_reuseFailAlloc_1025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1025_, 0, v___x_813_);
v___x_1024_ = v_reuseFailAlloc_1025_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
return v___x_1024_;
}
}
}
}
}
else
{
lean_object* v___x_1028_; 
lean_dec_ref(v_info_818_);
lean_dec_ref(v_ci_817_);
v___x_1028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1028_, 0, v___x_813_);
return v___x_1028_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2___boxed(lean_object* v_val_1029_, lean_object* v___x_1030_, lean_object* v_val_1031_, lean_object* v___x_1032_, lean_object* v_val_1033_, lean_object* v_ci_1034_, lean_object* v_info_1035_, lean_object* v_x_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v_res_1040_; 
v_res_1040_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2(v_val_1029_, v___x_1030_, v_val_1031_, v___x_1032_, v_val_1033_, v_ci_1034_, v_info_1035_, v_x_1036_, v___y_1037_, v___y_1038_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec_ref(v_x_1036_);
lean_dec(v_val_1033_);
lean_dec_ref(v___x_1032_);
lean_dec_ref(v_val_1031_);
lean_dec(v_val_1029_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9(uint8_t v___x_1041_, lean_object* v_val_1042_, lean_object* v_val_1043_, lean_object* v_val_1044_, lean_object* v_as_1045_, size_t v_sz_1046_, size_t v_i_1047_, lean_object* v_b_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_){
_start:
{
uint8_t v___x_1052_; 
v___x_1052_ = lean_usize_dec_lt(v_i_1047_, v_sz_1046_);
if (v___x_1052_ == 0)
{
lean_object* v___x_1053_; 
lean_dec(v_val_1044_);
lean_dec_ref(v_val_1043_);
lean_dec(v_val_1042_);
v___x_1053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1053_, 0, v_b_1048_);
return v___x_1053_;
}
else
{
lean_object* v___x_1054_; lean_object* v___f_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___f_1058_; lean_object* v_a_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1054_ = lean_box(v___x_1041_);
v___f_1055_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1055_, 0, v___x_1054_);
v___x_1056_ = l_Lean_Linter_linter_constructorNameAsVariable;
v___x_1057_ = lean_box(0);
lean_inc(v_val_1044_);
lean_inc_ref(v_val_1043_);
lean_inc(v_val_1042_);
v___f_1058_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2___boxed), 11, 5);
lean_closure_set(v___f_1058_, 0, v_val_1042_);
lean_closure_set(v___f_1058_, 1, v___x_1057_);
lean_closure_set(v___f_1058_, 2, v_val_1043_);
lean_closure_set(v___f_1058_, 3, v___x_1056_);
lean_closure_set(v___f_1058_, 4, v_val_1044_);
v_a_1059_ = lean_array_uget_borrowed(v_as_1045_, v_i_1047_);
v___x_1060_ = lean_box(0);
lean_inc(v_a_1059_);
v___x_1061_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7(v___f_1055_, v___f_1058_, v___x_1060_, v_a_1059_, v___y_1049_, v___y_1050_);
if (lean_ptr_tag(v___x_1061_) == 0)
{
size_t v___x_1062_; size_t v___x_1063_; 
lean_dec_ref_known(v___x_1061_, 1);
v___x_1062_ = ((size_t)1ULL);
v___x_1063_ = lean_usize_add(v_i_1047_, v___x_1062_);
v_i_1047_ = v___x_1063_;
v_b_1048_ = v___x_1057_;
goto _start;
}
else
{
lean_dec(v_val_1044_);
lean_dec_ref(v_val_1043_);
lean_dec(v_val_1042_);
return v___x_1061_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___boxed(lean_object* v___x_1065_, lean_object* v_val_1066_, lean_object* v_val_1067_, lean_object* v_val_1068_, lean_object* v_as_1069_, lean_object* v_sz_1070_, lean_object* v_i_1071_, lean_object* v_b_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_){
_start:
{
uint8_t v___x_20548__boxed_1076_; size_t v_sz_boxed_1077_; size_t v_i_boxed_1078_; lean_object* v_res_1079_; 
v___x_20548__boxed_1076_ = lean_unbox(v___x_1065_);
v_sz_boxed_1077_ = lean_unbox_usize(v_sz_1070_);
lean_dec(v_sz_1070_);
v_i_boxed_1078_ = lean_unbox_usize(v_i_1071_);
lean_dec(v_i_1071_);
v_res_1079_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9(v___x_20548__boxed_1076_, v_val_1066_, v_val_1067_, v_val_1068_, v_as_1069_, v_sz_boxed_1077_, v_i_boxed_1078_, v_b_1072_, v___y_1073_, v___y_1074_);
lean_dec(v___y_1074_);
lean_dec_ref(v___y_1073_);
lean_dec_ref(v_as_1069_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(lean_object* v_as_1080_, size_t v_lo_1081_, size_t v_hi_1082_, size_t v_i_1083_, size_t v_k_1084_){
_start:
{
uint8_t v___x_1085_; 
v___x_1085_ = lean_usize_dec_lt(v_k_1084_, v_hi_1082_);
if (v___x_1085_ == 0)
{
uint8_t v___x_1086_; 
v___x_1086_ = lean_usize_dec_eq(v_lo_1081_, v_hi_1082_);
if (v___x_1086_ == 0)
{
lean_object* v_as_1087_; uint8_t v___x_1088_; 
v_as_1087_ = lean_array_uswap(v_as_1080_, v_i_1083_, v_hi_1082_);
v___x_1088_ = lean_usize_dec_le(v_hi_1082_, v_i_1083_);
if (v___x_1088_ == 0)
{
lean_object* v___x_1089_; size_t v___x_1090_; size_t v___x_1091_; 
v___x_1089_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(v_as_1087_, v_lo_1081_, v_i_1083_, v_lo_1081_, v_lo_1081_);
v___x_1090_ = ((size_t)1ULL);
v___x_1091_ = lean_usize_add(v_i_1083_, v___x_1090_);
v_as_1080_ = v___x_1089_;
v_lo_1081_ = v___x_1091_;
v_i_1083_ = v___x_1091_;
v_k_1084_ = v___x_1091_;
goto _start;
}
else
{
return v_as_1087_;
}
}
else
{
return v_as_1080_;
}
}
else
{
lean_object* v___y_1094_; uint8_t v___x_1106_; 
v___x_1106_ = lean_usize_dec_eq(v_k_1084_, v_lo_1081_);
if (v___x_1106_ == 0)
{
v___y_1094_ = v_as_1080_;
goto v___jp_1093_;
}
else
{
size_t v___x_1107_; size_t v___x_1108_; size_t v___x_1109_; size_t v_mid_1110_; lean_object* v___y_1112_; lean_object* v___y_1118_; lean_object* v___x_1123_; lean_object* v___x_1124_; uint8_t v___x_1125_; 
v___x_1107_ = lean_usize_sub(v_hi_1082_, v_lo_1081_);
v___x_1108_ = ((size_t)1ULL);
v___x_1109_ = lean_usize_shift_right(v___x_1107_, v___x_1108_);
v_mid_1110_ = lean_usize_add(v_lo_1081_, v___x_1109_);
v___x_1123_ = lean_array_uget_borrowed(v_as_1080_, v_mid_1110_);
v___x_1124_ = lean_array_uget_borrowed(v_as_1080_, v_lo_1081_);
v___x_1125_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v___x_1123_, v___x_1124_);
if (v___x_1125_ == 0)
{
v___y_1118_ = v_as_1080_;
goto v___jp_1117_;
}
else
{
lean_object* v___x_1126_; 
v___x_1126_ = lean_array_uswap(v_as_1080_, v_lo_1081_, v_mid_1110_);
v___y_1118_ = v___x_1126_;
goto v___jp_1117_;
}
v___jp_1111_:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; uint8_t v___x_1115_; 
v___x_1113_ = lean_array_uget_borrowed(v___y_1112_, v_mid_1110_);
v___x_1114_ = lean_array_uget_borrowed(v___y_1112_, v_hi_1082_);
v___x_1115_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v___x_1113_, v___x_1114_);
if (v___x_1115_ == 0)
{
v___y_1094_ = v___y_1112_;
goto v___jp_1093_;
}
else
{
lean_object* v___x_1116_; 
v___x_1116_ = lean_array_uswap(v___y_1112_, v_mid_1110_, v_hi_1082_);
v___y_1094_ = v___x_1116_;
goto v___jp_1093_;
}
}
v___jp_1117_:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; uint8_t v___x_1121_; 
v___x_1119_ = lean_array_uget_borrowed(v___y_1118_, v_hi_1082_);
v___x_1120_ = lean_array_uget_borrowed(v___y_1118_, v_lo_1081_);
v___x_1121_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v___x_1119_, v___x_1120_);
if (v___x_1121_ == 0)
{
v___y_1112_ = v___y_1118_;
goto v___jp_1111_;
}
else
{
lean_object* v___x_1122_; 
v___x_1122_ = lean_array_uswap(v___y_1118_, v_lo_1081_, v_hi_1082_);
v___y_1112_ = v___x_1122_;
goto v___jp_1111_;
}
}
}
v___jp_1093_:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; uint8_t v___x_1097_; 
v___x_1095_ = lean_array_uget_borrowed(v___y_1094_, v_k_1084_);
v___x_1096_ = lean_array_uget_borrowed(v___y_1094_, v_hi_1082_);
v___x_1097_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v___x_1095_, v___x_1096_);
if (v___x_1097_ == 0)
{
size_t v___x_1098_; size_t v___x_1099_; 
v___x_1098_ = ((size_t)1ULL);
v___x_1099_ = lean_usize_add(v_k_1084_, v___x_1098_);
v_as_1080_ = v___y_1094_;
v_k_1084_ = v___x_1099_;
goto _start;
}
else
{
lean_object* v___x_1101_; size_t v___x_1102_; size_t v___x_1103_; size_t v___x_1104_; 
v___x_1101_ = lean_array_uswap(v___y_1094_, v_i_1083_, v_k_1084_);
v___x_1102_ = ((size_t)1ULL);
v___x_1103_ = lean_usize_add(v_i_1083_, v___x_1102_);
v___x_1104_ = lean_usize_add(v_k_1084_, v___x_1102_);
v_as_1080_ = v___x_1101_;
v_i_1083_ = v___x_1103_;
v_k_1084_ = v___x_1104_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg___boxed(lean_object* v_as_1127_, lean_object* v_lo_1128_, lean_object* v_hi_1129_, lean_object* v_i_1130_, lean_object* v_k_1131_){
_start:
{
size_t v_lo_boxed_1132_; size_t v_hi_boxed_1133_; size_t v_i_boxed_1134_; size_t v_k_boxed_1135_; lean_object* v_res_1136_; 
v_lo_boxed_1132_ = lean_unbox_usize(v_lo_1128_);
lean_dec(v_lo_1128_);
v_hi_boxed_1133_ = lean_unbox_usize(v_hi_1129_);
lean_dec(v_hi_1129_);
v_i_boxed_1134_ = lean_unbox_usize(v_i_1130_);
lean_dec(v_i_1130_);
v_k_boxed_1135_ = lean_unbox_usize(v_k_1131_);
lean_dec(v_k_1131_);
v_res_1136_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(v_as_1127_, v_lo_boxed_1132_, v_hi_boxed_1133_, v_i_boxed_1134_, v_k_boxed_1135_);
return v_res_1136_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28(lean_object* v_opts_1137_, lean_object* v_opt_1138_){
_start:
{
lean_object* v_name_1139_; lean_object* v_defValue_1140_; lean_object* v_map_1141_; lean_object* v___x_1142_; 
v_name_1139_ = lean_ctor_get(v_opt_1138_, 0);
v_defValue_1140_ = lean_ctor_get(v_opt_1138_, 1);
v_map_1141_ = lean_ctor_get(v_opts_1137_, 0);
v___x_1142_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1141_, v_name_1139_);
if (!lean_is_scalar(v___x_1142_))
{
lean_object* v_val_1144_; 
v_val_1144_ = lean_ctor_get(v___x_1142_, 0);
lean_inc(v_val_1144_);
lean_dec_ref_known(v___x_1142_, 1);
if (lean_obj_tag(v_val_1144_) == 1)
{
uint8_t v_v_1145_; 
v_v_1145_ = lean_ctor_get_uint8(v_val_1144_, 0);
lean_dec_ref_known(v_val_1144_, 0);
return v_v_1145_;
}
else
{
uint8_t v___x_1146_; 
lean_dec(v_val_1144_);
v___x_1146_ = lean_unbox(v_defValue_1140_);
return v___x_1146_;
}
}
else
{
uint8_t v___x_1143_; 
v___x_1143_ = lean_unbox(v_defValue_1140_);
return v___x_1143_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28___boxed(lean_object* v_opts_1147_, lean_object* v_opt_1148_){
_start:
{
uint8_t v_res_1149_; lean_object* v_r_1150_; 
v_res_1149_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28(v_opts_1147_, v_opt_1148_);
lean_dec_ref(v_opt_1148_);
lean_dec_ref(v_opts_1147_);
v_r_1150_ = lean_box(v_res_1149_);
return v_r_1150_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0(uint8_t v_suppressElabErrors_1152_, lean_object* v_x_1153_){
_start:
{
if (lean_obj_tag(v_x_1153_) == 1)
{
lean_object* v_pre_1154_; 
v_pre_1154_ = lean_ctor_get(v_x_1153_, 0);
if (lean_obj_tag(v_pre_1154_) == 0)
{
lean_object* v_str_1155_; lean_object* v___x_1156_; uint8_t v___x_1157_; 
v_str_1155_ = lean_ctor_get(v_x_1153_, 1);
v___x_1156_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___closed__0));
v___x_1157_ = lean_string_dec_eq(v_str_1155_, v___x_1156_);
if (v___x_1157_ == 0)
{
return v___x_1157_;
}
else
{
return v_suppressElabErrors_1152_;
}
}
else
{
uint8_t v___x_1158_; 
v___x_1158_ = 0;
return v___x_1158_;
}
}
else
{
uint8_t v___x_1159_; 
v___x_1159_ = 0;
return v___x_1159_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___boxed(lean_object* v_suppressElabErrors_1160_, lean_object* v_x_1161_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1162_; uint8_t v_res_1163_; lean_object* v_r_1164_; 
v_suppressElabErrors_boxed_1162_ = lean_unbox(v_suppressElabErrors_1160_);
v_res_1163_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0(v_suppressElabErrors_boxed_1162_, v_x_1161_);
lean_dec(v_x_1161_);
v_r_1164_ = lean_box(v_res_1163_);
return v_r_1164_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0(void){
_start:
{
lean_object* v___x_1165_; 
v___x_1165_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1165_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1(void){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1166_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0);
v___x_1167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1166_);
return v___x_1167_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2(void){
_start:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1168_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1);
v___x_1169_ = lean_unsigned_to_nat(0u);
v___x_1170_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1169_);
lean_ctor_set(v___x_1170_, 1, v___x_1169_);
lean_ctor_set(v___x_1170_, 2, v___x_1169_);
lean_ctor_set(v___x_1170_, 3, v___x_1169_);
lean_ctor_set(v___x_1170_, 4, v___x_1168_);
lean_ctor_set(v___x_1170_, 5, v___x_1168_);
lean_ctor_set(v___x_1170_, 6, v___x_1168_);
lean_ctor_set(v___x_1170_, 7, v___x_1168_);
lean_ctor_set(v___x_1170_, 8, v___x_1168_);
lean_ctor_set(v___x_1170_, 9, v___x_1168_);
lean_ctor_set(v___x_1170_, 10, v___x_1168_);
return v___x_1170_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3(void){
_start:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; 
v___x_1171_ = lean_unsigned_to_nat(32u);
v___x_1172_ = lean_mk_empty_array_with_capacity(v___x_1171_);
v___x_1173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1173_, 0, v___x_1172_);
return v___x_1173_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4(void){
_start:
{
size_t v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; 
v___x_1174_ = ((size_t)5ULL);
v___x_1175_ = lean_unsigned_to_nat(0u);
v___x_1176_ = lean_unsigned_to_nat(32u);
v___x_1177_ = lean_mk_empty_array_with_capacity(v___x_1176_);
v___x_1178_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3);
v___x_1179_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1179_, 0, v___x_1178_);
lean_ctor_set(v___x_1179_, 1, v___x_1177_);
lean_ctor_set(v___x_1179_, 2, v___x_1175_);
lean_ctor_set(v___x_1179_, 3, v___x_1175_);
lean_ctor_set_usize(v___x_1179_, 4, v___x_1174_);
return v___x_1179_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5(void){
_start:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1180_ = lean_box(1);
v___x_1181_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4);
v___x_1182_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1);
v___x_1183_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1182_);
lean_ctor_set(v___x_1183_, 1, v___x_1181_);
lean_ctor_set(v___x_1183_, 2, v___x_1180_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(lean_object* v_msgData_1184_, lean_object* v___y_1185_){
_start:
{
lean_object* v___x_1187_; lean_object* v_env_1188_; uint8_t v___x_1189_; lean_object* v_env_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v_scopes_1193_; lean_object* v___x_1194_; lean_object* v_opts_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; 
v___x_1187_ = lean_st_ref_get(v___y_1185_);
v_env_1188_ = lean_ctor_get(v___x_1187_, 0);
lean_inc_ref(v_env_1188_);
lean_dec(v___x_1187_);
v___x_1189_ = 0;
v_env_1190_ = l_Lean_Environment_setRecordingDeps(v_env_1188_, v___x_1189_);
v___x_1191_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1192_ = lean_st_ref_get(v___y_1185_);
v_scopes_1193_ = lean_ctor_get(v___x_1192_, 2);
lean_inc(v_scopes_1193_);
lean_dec(v___x_1192_);
v___x_1194_ = l_List_head_x21___redArg(v___x_1191_, v_scopes_1193_);
lean_dec(v_scopes_1193_);
v_opts_1195_ = lean_ctor_get(v___x_1194_, 1);
lean_inc_ref(v_opts_1195_);
lean_dec(v___x_1194_);
v___x_1196_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2);
v___x_1197_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5);
v___x_1198_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1198_, 0, v_env_1190_);
lean_ctor_set(v___x_1198_, 1, v___x_1196_);
lean_ctor_set(v___x_1198_, 2, v___x_1197_);
lean_ctor_set(v___x_1198_, 3, v_opts_1195_);
v___x_1199_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1198_);
lean_ctor_set(v___x_1199_, 1, v_msgData_1184_);
v___x_1200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1200_, 0, v___x_1199_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___boxed(lean_object* v_msgData_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_){
_start:
{
lean_object* v_res_1204_; 
v_res_1204_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(v_msgData_1201_, v___y_1202_);
lean_dec(v___y_1202_);
return v_res_1204_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18(lean_object* v_ref_1206_, lean_object* v_msgData_1207_, uint8_t v_severity_1208_, uint8_t v_isSilent_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
lean_object* v___y_1214_; lean_object* v___y_1215_; uint8_t v___y_1216_; lean_object* v___y_1217_; lean_object* v___y_1218_; lean_object* v___y_1219_; uint8_t v___y_1220_; lean_object* v___y_1221_; uint8_t v___y_1279_; uint8_t v___y_1280_; lean_object* v___y_1281_; lean_object* v___y_1282_; uint8_t v___y_1305_; lean_object* v___y_1306_; uint8_t v___y_1307_; lean_object* v___y_1308_; uint8_t v___y_1312_; uint8_t v___y_1313_; uint8_t v___x_1328_; uint8_t v___y_1330_; uint8_t v___x_1340_; 
v___x_1328_ = 2;
v___x_1340_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1208_, v___x_1328_);
if (v___x_1340_ == 0)
{
v___y_1330_ = v___x_1340_;
goto v___jp_1329_;
}
else
{
uint8_t v___x_1341_; 
lean_inc_ref(v_msgData_1207_);
v___x_1341_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1207_);
if (v___x_1341_ == 0)
{
v___y_1330_ = v___x_1341_;
goto v___jp_1329_;
}
else
{
lean_object* v___x_1342_; lean_object* v___x_1343_; 
lean_dec_ref(v_msgData_1207_);
v___x_1342_ = lean_box(0);
v___x_1343_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1343_, 0, v___x_1342_);
return v___x_1343_;
}
}
v___jp_1213_:
{
lean_object* v___x_1222_; 
v___x_1222_ = l_Lean_Elab_Command_getScope___redArg(v___y_1221_);
if (lean_ptr_tag(v___x_1222_) == 0)
{
lean_object* v_a_1223_; lean_object* v_currNamespace_1224_; lean_object* v___x_1225_; 
v_a_1223_ = lean_ctor_get(v___x_1222_, 0);
lean_inc(v_a_1223_);
lean_dec_ref_known(v___x_1222_, 1);
v_currNamespace_1224_ = lean_ctor_get(v_a_1223_, 2);
lean_inc(v_currNamespace_1224_);
lean_dec(v_a_1223_);
v___x_1225_ = l_Lean_Elab_Command_getScope___redArg(v___y_1221_);
if (lean_ptr_tag(v___x_1225_) == 0)
{
lean_object* v_a_1226_; lean_object* v___x_1228_; uint8_t v_isShared_1229_; uint8_t v_isSharedCheck_1261_; 
v_a_1226_ = lean_ctor_get(v___x_1225_, 0);
v_isSharedCheck_1261_ = !lean_is_exclusive(v___x_1225_);
if (v_isSharedCheck_1261_ == 0)
{
v___x_1228_ = v___x_1225_;
v_isShared_1229_ = v_isSharedCheck_1261_;
goto v_resetjp_1227_;
}
else
{
lean_inc(v_a_1226_);
lean_dec(v___x_1225_);
v___x_1228_ = lean_box(0);
v_isShared_1229_ = v_isSharedCheck_1261_;
goto v_resetjp_1227_;
}
v_resetjp_1227_:
{
lean_object* v_openDecls_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v_env_1235_; lean_object* v_messages_1236_; lean_object* v_scopes_1237_; lean_object* v_usedQuotCtxts_1238_; lean_object* v_nextMacroScope_1239_; lean_object* v_maxRecDepth_1240_; lean_object* v_ngen_1241_; lean_object* v_auxDeclNGen_1242_; lean_object* v_infoState_1243_; lean_object* v_traceState_1244_; lean_object* v_snapshotTasks_1245_; lean_object* v_prevLinterStates_1246_; lean_object* v_codeQualityEntryTasks_1247_; lean_object* v___x_1249_; uint8_t v_isShared_1250_; uint8_t v_isSharedCheck_1260_; 
v_openDecls_1230_ = lean_ctor_get(v_a_1226_, 3);
lean_inc(v_openDecls_1230_);
lean_dec(v_a_1226_);
v___x_1231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1231_, 0, v_currNamespace_1224_);
lean_ctor_set(v___x_1231_, 1, v_openDecls_1230_);
v___x_1232_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1232_, 0, v___x_1231_);
lean_ctor_set(v___x_1232_, 1, v___y_1215_);
lean_inc_ref(v___y_1217_);
lean_inc_ref(v___y_1219_);
v___x_1233_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1233_, 0, v___y_1219_);
lean_ctor_set(v___x_1233_, 1, v___y_1218_);
lean_ctor_set(v___x_1233_, 2, v___y_1214_);
lean_ctor_set(v___x_1233_, 3, v___y_1217_);
lean_ctor_set(v___x_1233_, 4, v___x_1232_);
lean_ctor_set_uint8(v___x_1233_, sizeof(void*)*5, v___y_1220_);
lean_ctor_set_uint8(v___x_1233_, sizeof(void*)*5 + 1, v___y_1216_);
lean_ctor_set_uint8(v___x_1233_, sizeof(void*)*5 + 2, v_isSilent_1209_);
v___x_1234_ = lean_st_ref_take(v___y_1221_);
v_env_1235_ = lean_ctor_get(v___x_1234_, 0);
v_messages_1236_ = lean_ctor_get(v___x_1234_, 1);
v_scopes_1237_ = lean_ctor_get(v___x_1234_, 2);
v_usedQuotCtxts_1238_ = lean_ctor_get(v___x_1234_, 3);
v_nextMacroScope_1239_ = lean_ctor_get(v___x_1234_, 4);
v_maxRecDepth_1240_ = lean_ctor_get(v___x_1234_, 5);
v_ngen_1241_ = lean_ctor_get(v___x_1234_, 6);
v_auxDeclNGen_1242_ = lean_ctor_get(v___x_1234_, 7);
v_infoState_1243_ = lean_ctor_get(v___x_1234_, 8);
v_traceState_1244_ = lean_ctor_get(v___x_1234_, 9);
v_snapshotTasks_1245_ = lean_ctor_get(v___x_1234_, 10);
v_prevLinterStates_1246_ = lean_ctor_get(v___x_1234_, 11);
v_codeQualityEntryTasks_1247_ = lean_ctor_get(v___x_1234_, 12);
v_isSharedCheck_1260_ = !lean_is_exclusive(v___x_1234_);
if (v_isSharedCheck_1260_ == 0)
{
v___x_1249_ = v___x_1234_;
v_isShared_1250_ = v_isSharedCheck_1260_;
goto v_resetjp_1248_;
}
else
{
lean_inc(v_codeQualityEntryTasks_1247_);
lean_inc(v_prevLinterStates_1246_);
lean_inc(v_snapshotTasks_1245_);
lean_inc(v_traceState_1244_);
lean_inc(v_infoState_1243_);
lean_inc(v_auxDeclNGen_1242_);
lean_inc(v_ngen_1241_);
lean_inc(v_maxRecDepth_1240_);
lean_inc(v_nextMacroScope_1239_);
lean_inc(v_usedQuotCtxts_1238_);
lean_inc(v_scopes_1237_);
lean_inc(v_messages_1236_);
lean_inc(v_env_1235_);
lean_dec(v___x_1234_);
v___x_1249_ = lean_box(0);
v_isShared_1250_ = v_isSharedCheck_1260_;
goto v_resetjp_1248_;
}
v_resetjp_1248_:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1254_; 
v___x_1251_ = lean_box(0);
v___x_1252_ = l_Lean_MessageLog_add(v___x_1233_, v_messages_1236_);
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 1, v___x_1252_);
v___x_1254_ = v___x_1249_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v_env_1235_);
lean_ctor_set(v_reuseFailAlloc_1259_, 1, v___x_1252_);
lean_ctor_set(v_reuseFailAlloc_1259_, 2, v_scopes_1237_);
lean_ctor_set(v_reuseFailAlloc_1259_, 3, v_usedQuotCtxts_1238_);
lean_ctor_set(v_reuseFailAlloc_1259_, 4, v_nextMacroScope_1239_);
lean_ctor_set(v_reuseFailAlloc_1259_, 5, v_maxRecDepth_1240_);
lean_ctor_set(v_reuseFailAlloc_1259_, 6, v_ngen_1241_);
lean_ctor_set(v_reuseFailAlloc_1259_, 7, v_auxDeclNGen_1242_);
lean_ctor_set(v_reuseFailAlloc_1259_, 8, v_infoState_1243_);
lean_ctor_set(v_reuseFailAlloc_1259_, 9, v_traceState_1244_);
lean_ctor_set(v_reuseFailAlloc_1259_, 10, v_snapshotTasks_1245_);
lean_ctor_set(v_reuseFailAlloc_1259_, 11, v_prevLinterStates_1246_);
lean_ctor_set(v_reuseFailAlloc_1259_, 12, v_codeQualityEntryTasks_1247_);
v___x_1254_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
lean_object* v___x_1255_; lean_object* v___x_1257_; 
v___x_1255_ = lean_st_ref_put(v___y_1221_, v___x_1254_);
if (v_isShared_1229_ == 0)
{
lean_ctor_set(v___x_1228_, 0, v___x_1251_);
v___x_1257_ = v___x_1228_;
goto v_reusejp_1256_;
}
else
{
lean_object* v_reuseFailAlloc_1258_; 
v_reuseFailAlloc_1258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1258_, 0, v___x_1251_);
v___x_1257_ = v_reuseFailAlloc_1258_;
goto v_reusejp_1256_;
}
v_reusejp_1256_:
{
return v___x_1257_;
}
}
}
}
}
else
{
lean_object* v_a_1262_; lean_object* v___x_1264_; uint8_t v_isShared_1265_; uint8_t v_isSharedCheck_1269_; 
lean_dec(v_currNamespace_1224_);
lean_dec_ref(v___y_1218_);
lean_dec_ref(v___y_1215_);
lean_dec(v___y_1214_);
v_a_1262_ = lean_ctor_get(v___x_1225_, 0);
v_isSharedCheck_1269_ = !lean_is_exclusive(v___x_1225_);
if (v_isSharedCheck_1269_ == 0)
{
v___x_1264_ = v___x_1225_;
v_isShared_1265_ = v_isSharedCheck_1269_;
goto v_resetjp_1263_;
}
else
{
lean_inc(v_a_1262_);
lean_dec(v___x_1225_);
v___x_1264_ = lean_box(0);
v_isShared_1265_ = v_isSharedCheck_1269_;
goto v_resetjp_1263_;
}
v_resetjp_1263_:
{
lean_object* v___x_1267_; 
if (v_isShared_1265_ == 0)
{
v___x_1267_ = v___x_1264_;
goto v_reusejp_1266_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1268_, 0, v_a_1262_);
v___x_1267_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1266_;
}
v_reusejp_1266_:
{
return v___x_1267_;
}
}
}
}
else
{
lean_object* v_a_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1277_; 
lean_dec_ref(v___y_1218_);
lean_dec_ref(v___y_1215_);
lean_dec(v___y_1214_);
v_a_1270_ = lean_ctor_get(v___x_1222_, 0);
v_isSharedCheck_1277_ = !lean_is_exclusive(v___x_1222_);
if (v_isSharedCheck_1277_ == 0)
{
v___x_1272_ = v___x_1222_;
v_isShared_1273_ = v_isSharedCheck_1277_;
goto v_resetjp_1271_;
}
else
{
lean_inc(v_a_1270_);
lean_dec(v___x_1222_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1277_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v___x_1275_; 
if (v_isShared_1273_ == 0)
{
v___x_1275_ = v___x_1272_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v_a_1270_);
v___x_1275_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
return v___x_1275_;
}
}
}
}
v___jp_1278_:
{
lean_object* v_fileName_1283_; lean_object* v_fileMap_1284_; uint8_t v_suppressElabErrors_1285_; lean_object* v___x_1286_; lean_object* v___f_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v_a_1290_; lean_object* v___x_1292_; uint8_t v_isShared_1293_; uint8_t v_isSharedCheck_1303_; 
v_fileName_1283_ = lean_ctor_get(v___y_1210_, 0);
v_fileMap_1284_ = lean_ctor_get(v___y_1210_, 1);
v_suppressElabErrors_1285_ = lean_ctor_get_uint8(v___y_1210_, sizeof(void*)*10);
v___x_1286_ = lean_box(v_suppressElabErrors_1285_);
v___f_1287_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1287_, 0, v___x_1286_);
v___x_1288_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1207_);
v___x_1289_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(v___x_1288_, v___y_1211_);
v_a_1290_ = lean_ctor_get(v___x_1289_, 0);
v_isSharedCheck_1303_ = !lean_is_exclusive(v___x_1289_);
if (v_isSharedCheck_1303_ == 0)
{
v___x_1292_ = v___x_1289_;
v_isShared_1293_ = v_isSharedCheck_1303_;
goto v_resetjp_1291_;
}
else
{
lean_inc(v_a_1290_);
lean_dec(v___x_1289_);
v___x_1292_ = lean_box(0);
v_isShared_1293_ = v_isSharedCheck_1303_;
goto v_resetjp_1291_;
}
v_resetjp_1291_:
{
lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
lean_inc_ref_n(v_fileMap_1284_, 2);
v___x_1294_ = l_Lean_FileMap_toPosition(v_fileMap_1284_, v___y_1281_);
lean_dec(v___y_1281_);
v___x_1295_ = l_Lean_FileMap_toPosition(v_fileMap_1284_, v___y_1282_);
lean_dec(v___y_1282_);
v___x_1296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1296_, 0, v___x_1295_);
v___x_1297_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___closed__0));
if (v_suppressElabErrors_1285_ == 0)
{
lean_del_object(v___x_1292_);
lean_dec_ref(v___f_1287_);
v___y_1214_ = v___x_1296_;
v___y_1215_ = v_a_1290_;
v___y_1216_ = v___y_1279_;
v___y_1217_ = v___x_1297_;
v___y_1218_ = v___x_1294_;
v___y_1219_ = v_fileName_1283_;
v___y_1220_ = v___y_1280_;
v___y_1221_ = v___y_1211_;
goto v___jp_1213_;
}
else
{
uint8_t v___x_1298_; 
lean_inc(v_a_1290_);
v___x_1298_ = l_Lean_MessageData_hasTag(v___f_1287_, v_a_1290_);
if (v___x_1298_ == 0)
{
lean_object* v___x_1299_; lean_object* v___x_1301_; 
lean_dec_ref_known(v___x_1296_, 1);
lean_dec_ref(v___x_1294_);
lean_dec(v_a_1290_);
v___x_1299_ = lean_box(0);
if (v_isShared_1293_ == 0)
{
lean_ctor_set(v___x_1292_, 0, v___x_1299_);
v___x_1301_ = v___x_1292_;
goto v_reusejp_1300_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v___x_1299_);
v___x_1301_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1300_;
}
v_reusejp_1300_:
{
return v___x_1301_;
}
}
else
{
lean_del_object(v___x_1292_);
v___y_1214_ = v___x_1296_;
v___y_1215_ = v_a_1290_;
v___y_1216_ = v___y_1279_;
v___y_1217_ = v___x_1297_;
v___y_1218_ = v___x_1294_;
v___y_1219_ = v_fileName_1283_;
v___y_1220_ = v___y_1280_;
v___y_1221_ = v___y_1211_;
goto v___jp_1213_;
}
}
}
}
v___jp_1304_:
{
lean_object* v___x_1309_; 
v___x_1309_ = l_Lean_Syntax_getTailPos_x3f(v___y_1306_, v___y_1307_);
lean_dec(v___y_1306_);
if (!lean_is_scalar(v___x_1309_))
{
lean_object* v_val_1310_; 
v_val_1310_ = lean_ctor_get(v___x_1309_, 0);
lean_inc(v_val_1310_);
lean_dec_ref_known(v___x_1309_, 1);
v___y_1279_ = v___y_1305_;
v___y_1280_ = v___y_1307_;
v___y_1281_ = v___y_1308_;
v___y_1282_ = v_val_1310_;
goto v___jp_1278_;
}
else
{
lean_inc(v___y_1308_);
v___y_1279_ = v___y_1305_;
v___y_1280_ = v___y_1307_;
v___y_1281_ = v___y_1308_;
v___y_1282_ = v___y_1308_;
goto v___jp_1278_;
}
}
v___jp_1311_:
{
lean_object* v___x_1314_; 
v___x_1314_ = l_Lean_Elab_Command_getRef___redArg(v___y_1210_);
if (lean_ptr_tag(v___x_1314_) == 0)
{
lean_object* v_a_1315_; lean_object* v_ref_1316_; lean_object* v___x_1317_; 
v_a_1315_ = lean_ctor_get(v___x_1314_, 0);
lean_inc(v_a_1315_);
lean_dec_ref_known(v___x_1314_, 1);
v_ref_1316_ = l_Lean_replaceRef(v_ref_1206_, v_a_1315_);
lean_dec(v_a_1315_);
v___x_1317_ = l_Lean_Syntax_getPos_x3f(v_ref_1316_, v___y_1312_);
if (!lean_is_scalar(v___x_1317_))
{
lean_object* v_val_1319_; 
v_val_1319_ = lean_ctor_get(v___x_1317_, 0);
lean_inc(v_val_1319_);
lean_dec_ref_known(v___x_1317_, 1);
v___y_1305_ = v___y_1313_;
v___y_1306_ = v_ref_1316_;
v___y_1307_ = v___y_1312_;
v___y_1308_ = v_val_1319_;
goto v___jp_1304_;
}
else
{
lean_object* v___x_1318_; 
v___x_1318_ = lean_unsigned_to_nat(0u);
v___y_1305_ = v___y_1313_;
v___y_1306_ = v_ref_1316_;
v___y_1307_ = v___y_1312_;
v___y_1308_ = v___x_1318_;
goto v___jp_1304_;
}
}
else
{
lean_object* v_a_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1327_; 
lean_dec_ref(v_msgData_1207_);
v_a_1320_ = lean_ctor_get(v___x_1314_, 0);
v_isSharedCheck_1327_ = !lean_is_exclusive(v___x_1314_);
if (v_isSharedCheck_1327_ == 0)
{
v___x_1322_ = v___x_1314_;
v_isShared_1323_ = v_isSharedCheck_1327_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_a_1320_);
lean_dec(v___x_1314_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1327_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1325_; 
if (v_isShared_1323_ == 0)
{
v___x_1325_ = v___x_1322_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v_a_1320_);
v___x_1325_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
return v___x_1325_;
}
}
}
}
v___jp_1329_:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v_scopes_1333_; lean_object* v___x_1334_; lean_object* v_opts_1335_; uint8_t v___x_1336_; uint8_t v___x_1337_; 
v___x_1331_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1332_ = lean_st_ref_get(v___y_1211_);
v_scopes_1333_ = lean_ctor_get(v___x_1332_, 2);
lean_inc(v_scopes_1333_);
lean_dec(v___x_1332_);
v___x_1334_ = l_List_head_x21___redArg(v___x_1331_, v_scopes_1333_);
lean_dec(v_scopes_1333_);
v_opts_1335_ = lean_ctor_get(v___x_1334_, 1);
lean_inc_ref(v_opts_1335_);
lean_dec(v___x_1334_);
v___x_1336_ = 1;
v___x_1337_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1208_, v___x_1336_);
if (v___x_1337_ == 0)
{
lean_dec_ref(v_opts_1335_);
v___y_1312_ = v___y_1330_;
v___y_1313_ = v_severity_1208_;
goto v___jp_1311_;
}
else
{
lean_object* v___x_1338_; uint8_t v___x_1339_; 
v___x_1338_ = l_Lean_warningAsError;
v___x_1339_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28(v_opts_1335_, v___x_1338_);
lean_dec_ref(v_opts_1335_);
if (v___x_1339_ == 0)
{
v___y_1312_ = v___y_1330_;
v___y_1313_ = v_severity_1208_;
goto v___jp_1311_;
}
else
{
v___y_1312_ = v___y_1330_;
v___y_1313_ = v___x_1328_;
goto v___jp_1311_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___boxed(lean_object* v_ref_1344_, lean_object* v_msgData_1345_, lean_object* v_severity_1346_, lean_object* v_isSilent_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_){
_start:
{
uint8_t v_severity_boxed_1351_; uint8_t v_isSilent_boxed_1352_; lean_object* v_res_1353_; 
v_severity_boxed_1351_ = lean_unbox(v_severity_1346_);
v_isSilent_boxed_1352_ = lean_unbox(v_isSilent_1347_);
v_res_1353_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18(v_ref_1344_, v_msgData_1345_, v_severity_boxed_1351_, v_isSilent_boxed_1352_, v___y_1348_, v___y_1349_);
lean_dec(v___y_1349_);
lean_dec_ref(v___y_1348_);
lean_dec(v_ref_1344_);
return v_res_1353_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13(lean_object* v_ref_1354_, lean_object* v_msgData_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
uint8_t v___x_1359_; uint8_t v___x_1360_; lean_object* v___x_1361_; 
v___x_1359_ = 1;
v___x_1360_ = 0;
v___x_1361_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18(v_ref_1354_, v_msgData_1355_, v___x_1359_, v___x_1360_, v___y_1356_, v___y_1357_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13___boxed(lean_object* v_ref_1362_, lean_object* v_msgData_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_){
_start:
{
lean_object* v_res_1367_; 
v_res_1367_ = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13(v_ref_1362_, v_msgData_1363_, v___y_1364_, v___y_1365_);
lean_dec(v___y_1365_);
lean_dec_ref(v___y_1364_);
lean_dec(v_ref_1362_);
return v_res_1367_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1(void){
_start:
{
lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1369_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__0));
v___x_1370_ = l_Lean_stringToMessageData(v___x_1369_);
return v___x_1370_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3(void){
_start:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1372_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__2));
v___x_1373_ = l_Lean_stringToMessageData(v___x_1372_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8(lean_object* v_linterOption_1374_, lean_object* v_stx_1375_, lean_object* v_msg_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_){
_start:
{
lean_object* v_name_1380_; lean_object* v___x_1382_; uint8_t v_isShared_1383_; uint8_t v_isSharedCheck_1398_; 
v_name_1380_ = lean_ctor_get(v_linterOption_1374_, 0);
v_isSharedCheck_1398_ = !lean_is_exclusive(v_linterOption_1374_);
if (v_isSharedCheck_1398_ == 0)
{
lean_object* v_unused_1399_; 
v_unused_1399_ = lean_ctor_get(v_linterOption_1374_, 1);
lean_dec(v_unused_1399_);
v___x_1382_ = v_linterOption_1374_;
v_isShared_1383_ = v_isSharedCheck_1398_;
goto v_resetjp_1381_;
}
else
{
lean_inc(v_name_1380_);
lean_dec(v_linterOption_1374_);
v___x_1382_ = lean_box(0);
v_isShared_1383_ = v_isSharedCheck_1398_;
goto v_resetjp_1381_;
}
v_resetjp_1381_:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1387_; 
v___x_1384_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1, &l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1);
lean_inc(v_name_1380_);
v___x_1385_ = l_Lean_MessageData_ofName(v_name_1380_);
if (v_isShared_1383_ == 0)
{
lean_ctor_set_tag(v___x_1382_, 7);
lean_ctor_set(v___x_1382_, 1, v___x_1385_);
lean_ctor_set(v___x_1382_, 0, v___x_1384_);
v___x_1387_ = v___x_1382_;
goto v_reusejp_1386_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v___x_1384_);
lean_ctor_set(v_reuseFailAlloc_1397_, 1, v___x_1385_);
v___x_1387_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1386_;
}
v_reusejp_1386_:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v_disable_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; 
v___x_1388_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3, &l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3);
v___x_1389_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___x_1387_);
lean_ctor_set(v___x_1389_, 1, v___x_1388_);
v_disable_1390_ = l_Lean_MessageData_note(v___x_1389_);
v___x_1391_ = l_Lean_Linter_linterMessageTag;
v___x_1392_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1392_, 0, v_msg_1376_);
lean_ctor_set(v___x_1392_, 1, v_disable_1390_);
v___x_1393_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1391_);
lean_ctor_set(v___x_1393_, 1, v___x_1392_);
v___x_1394_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1394_, 0, v_name_1380_);
lean_ctor_set(v___x_1394_, 1, v___x_1393_);
lean_inc(v_stx_1375_);
v___x_1395_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v___x_1395_, 0, v_stx_1375_);
lean_ctor_set(v___x_1395_, 1, v___x_1394_);
v___x_1396_ = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13(v_stx_1375_, v___x_1395_, v___y_1377_, v___y_1378_);
lean_dec(v_stx_1375_);
return v___x_1396_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___boxed(lean_object* v_linterOption_1400_, lean_object* v_stx_1401_, lean_object* v_msg_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
lean_object* v_res_1406_; 
v_res_1406_ = l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8(v_linterOption_1400_, v_stx_1401_, v_msg_1402_, v___y_1403_, v___y_1404_);
lean_dec(v___y_1404_);
lean_dec_ref(v___y_1403_);
return v_res_1406_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1(void){
_start:
{
lean_object* v___x_1408_; lean_object* v___x_1409_; 
v___x_1408_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__0));
v___x_1409_ = l_Lean_stringToMessageData(v___x_1408_);
return v___x_1409_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3(void){
_start:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1411_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__2));
v___x_1412_ = l_Lean_stringToMessageData(v___x_1411_);
return v___x_1412_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5(void){
_start:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1414_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__4));
v___x_1415_ = l_Lean_stringToMessageData(v___x_1414_);
return v___x_1415_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7(void){
_start:
{
lean_object* v___x_1417_; lean_object* v___x_1418_; 
v___x_1417_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__6));
v___x_1418_ = l_Lean_stringToMessageData(v___x_1417_);
return v___x_1418_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9(void){
_start:
{
lean_object* v___x_1420_; lean_object* v___x_1421_; 
v___x_1420_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__8));
v___x_1421_ = l_Lean_stringToMessageData(v___x_1420_);
return v___x_1421_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11(void){
_start:
{
lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1423_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__10));
v___x_1424_ = l_Lean_stringToMessageData(v___x_1423_);
return v___x_1424_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10(lean_object* v_val_1425_, lean_object* v_as_1426_, size_t v_sz_1427_, size_t v_i_1428_, lean_object* v_b_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_){
_start:
{
lean_object* v_a_1434_; uint8_t v___x_1438_; 
v___x_1438_ = lean_usize_dec_lt(v_i_1428_, v_sz_1427_);
if (v___x_1438_ == 0)
{
lean_object* v___x_1439_; 
v___x_1439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1439_, 0, v_b_1429_);
return v___x_1439_;
}
else
{
lean_object* v_a_1440_; lean_object* v_snd_1441_; lean_object* v_snd_1442_; lean_object* v_fst_1443_; lean_object* v___x_1445_; uint8_t v_isShared_1446_; uint8_t v_isSharedCheck_1487_; 
v_a_1440_ = lean_array_uget(v_as_1426_, v_i_1428_);
v_snd_1441_ = lean_ctor_get(v_a_1440_, 1);
lean_inc(v_snd_1441_);
v_snd_1442_ = lean_ctor_get(v_snd_1441_, 1);
lean_inc(v_snd_1442_);
v_fst_1443_ = lean_ctor_get(v_a_1440_, 0);
v_isSharedCheck_1487_ = !lean_is_exclusive(v_a_1440_);
if (v_isSharedCheck_1487_ == 0)
{
lean_object* v_unused_1488_; 
v_unused_1488_ = lean_ctor_get(v_a_1440_, 1);
lean_dec(v_unused_1488_);
v___x_1445_ = v_a_1440_;
v_isShared_1446_ = v_isSharedCheck_1487_;
goto v_resetjp_1444_;
}
else
{
lean_inc(v_fst_1443_);
lean_dec(v_a_1440_);
v___x_1445_ = lean_box(0);
v_isShared_1446_ = v_isSharedCheck_1487_;
goto v_resetjp_1444_;
}
v_resetjp_1444_:
{
lean_object* v_fst_1447_; lean_object* v___x_1449_; uint8_t v_isShared_1450_; uint8_t v_isSharedCheck_1485_; 
v_fst_1447_ = lean_ctor_get(v_snd_1441_, 0);
v_isSharedCheck_1485_ = !lean_is_exclusive(v_snd_1441_);
if (v_isSharedCheck_1485_ == 0)
{
lean_object* v_unused_1486_; 
v_unused_1486_ = lean_ctor_get(v_snd_1441_, 1);
lean_dec(v_unused_1486_);
v___x_1449_ = v_snd_1441_;
v_isShared_1450_ = v_isSharedCheck_1485_;
goto v_resetjp_1448_;
}
else
{
lean_inc(v_fst_1447_);
lean_dec(v_snd_1441_);
v___x_1449_ = lean_box(0);
v_isShared_1450_ = v_isSharedCheck_1485_;
goto v_resetjp_1448_;
}
v_resetjp_1448_:
{
lean_object* v_fst_1451_; lean_object* v_snd_1452_; lean_object* v___x_1454_; uint8_t v_isShared_1455_; uint8_t v_isSharedCheck_1484_; 
v_fst_1451_ = lean_ctor_get(v_snd_1442_, 0);
v_snd_1452_ = lean_ctor_get(v_snd_1442_, 1);
v_isSharedCheck_1484_ = !lean_is_exclusive(v_snd_1442_);
if (v_isSharedCheck_1484_ == 0)
{
v___x_1454_ = v_snd_1442_;
v_isShared_1455_ = v_isSharedCheck_1484_;
goto v_resetjp_1453_;
}
else
{
lean_inc(v_snd_1452_);
lean_inc(v_fst_1451_);
lean_dec(v_snd_1442_);
v___x_1454_ = lean_box(0);
v_isShared_1455_ = v_isSharedCheck_1484_;
goto v_resetjp_1453_;
}
v_resetjp_1453_:
{
lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; uint8_t v___x_1459_; 
v___x_1456_ = l_Lean_Linter_linter_constructorNameAsVariable;
v___x_1457_ = lean_box(0);
v___x_1458_ = lean_st_ref_get(v_val_1425_);
v___x_1459_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(v___x_1458_, v_fst_1443_);
lean_dec(v_fst_1443_);
lean_dec(v___x_1458_);
if (v___x_1459_ == 0)
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1463_; 
v___x_1460_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1);
v___x_1461_ = l_Lean_MessageData_ofName(v_fst_1451_);
lean_inc_ref(v___x_1461_);
if (v_isShared_1455_ == 0)
{
lean_ctor_set_tag(v___x_1454_, 7);
lean_ctor_set(v___x_1454_, 1, v___x_1461_);
lean_ctor_set(v___x_1454_, 0, v___x_1460_);
v___x_1463_ = v___x_1454_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v___x_1460_);
lean_ctor_set(v_reuseFailAlloc_1483_, 1, v___x_1461_);
v___x_1463_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
lean_object* v___x_1464_; lean_object* v___x_1466_; 
v___x_1464_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3);
if (v_isShared_1450_ == 0)
{
lean_ctor_set_tag(v___x_1449_, 7);
lean_ctor_set(v___x_1449_, 1, v___x_1464_);
lean_ctor_set(v___x_1449_, 0, v___x_1463_);
v___x_1466_ = v___x_1449_;
goto v_reusejp_1465_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v___x_1463_);
lean_ctor_set(v_reuseFailAlloc_1482_, 1, v___x_1464_);
v___x_1466_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1465_;
}
v_reusejp_1465_:
{
lean_object* v___x_1467_; lean_object* v___x_1469_; 
v___x_1467_ = l_Lean_MessageData_ofName(v_snd_1452_);
lean_inc_ref(v___x_1467_);
if (v_isShared_1446_ == 0)
{
lean_ctor_set_tag(v___x_1445_, 7);
lean_ctor_set(v___x_1445_, 1, v___x_1467_);
lean_ctor_set(v___x_1445_, 0, v___x_1466_);
v___x_1469_ = v___x_1445_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1481_; 
v_reuseFailAlloc_1481_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1481_, 0, v___x_1466_);
lean_ctor_set(v_reuseFailAlloc_1481_, 1, v___x_1467_);
v___x_1469_ = v_reuseFailAlloc_1481_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1470_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5);
v___x_1471_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1469_);
lean_ctor_set(v___x_1471_, 1, v___x_1470_);
v___x_1472_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7);
v___x_1473_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1472_);
lean_ctor_set(v___x_1473_, 1, v___x_1461_);
v___x_1474_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9);
v___x_1475_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1473_);
lean_ctor_set(v___x_1475_, 1, v___x_1474_);
v___x_1476_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1476_, 0, v___x_1475_);
lean_ctor_set(v___x_1476_, 1, v___x_1467_);
v___x_1477_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11);
v___x_1478_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1476_);
lean_ctor_set(v___x_1478_, 1, v___x_1477_);
v___x_1479_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1479_, 0, v___x_1471_);
lean_ctor_set(v___x_1479_, 1, v___x_1478_);
v___x_1480_ = l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8(v___x_1456_, v_fst_1447_, v___x_1479_, v___y_1430_, v___y_1431_);
if (lean_ptr_tag(v___x_1480_) == 0)
{
lean_dec_ref_known(v___x_1480_, 1);
v_a_1434_ = v___x_1457_;
goto v___jp_1433_;
}
else
{
return v___x_1480_;
}
}
}
}
}
else
{
lean_del_object(v___x_1454_);
lean_dec(v_snd_1452_);
lean_dec(v_fst_1451_);
lean_del_object(v___x_1449_);
lean_dec(v_fst_1447_);
lean_del_object(v___x_1445_);
v_a_1434_ = v___x_1457_;
goto v___jp_1433_;
}
}
}
}
}
v___jp_1433_:
{
size_t v___x_1435_; size_t v___x_1436_; 
v___x_1435_ = ((size_t)1ULL);
v___x_1436_ = lean_usize_add(v_i_1428_, v___x_1435_);
v_i_1428_ = v___x_1436_;
v_b_1429_ = v_a_1434_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___boxed(lean_object* v_val_1489_, lean_object* v_as_1490_, lean_object* v_sz_1491_, lean_object* v_i_1492_, lean_object* v_b_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_){
_start:
{
size_t v_sz_boxed_1497_; size_t v_i_boxed_1498_; lean_object* v_res_1499_; 
v_sz_boxed_1497_ = lean_unbox_usize(v_sz_1491_);
lean_dec(v_sz_1491_);
v_i_boxed_1498_ = lean_unbox_usize(v_i_1492_);
lean_dec(v_i_1492_);
v_res_1499_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10(v_val_1489_, v_as_1490_, v_sz_boxed_1497_, v_i_boxed_1498_, v_b_1493_, v___y_1494_, v___y_1495_);
lean_dec(v___y_1495_);
lean_dec_ref(v___y_1494_);
lean_dec_ref(v_as_1490_);
lean_dec(v_val_1489_);
return v_res_1499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0(lean_object* v___y_1500_, lean_object* v___y_1501_){
_start:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v_scopes_1505_; lean_object* v___x_1506_; lean_object* v_opts_1507_; lean_object* v___x_1508_; 
v___x_1503_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1504_ = lean_st_ref_get(v___y_1501_);
v_scopes_1505_ = lean_ctor_get(v___x_1504_, 2);
lean_inc(v_scopes_1505_);
lean_dec(v___x_1504_);
v___x_1506_ = l_List_head_x21___redArg(v___x_1503_, v_scopes_1505_);
lean_dec(v_scopes_1505_);
v_opts_1507_ = lean_ctor_get(v___x_1506_, 1);
lean_inc_ref(v_opts_1507_);
lean_dec(v___x_1506_);
v___x_1508_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(v_opts_1507_, v___y_1501_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0___boxed(lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_){
_start:
{
lean_object* v_res_1512_; 
v_res_1512_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0(v___y_1509_, v___y_1510_);
lean_dec(v___y_1510_);
lean_dec_ref(v___y_1509_);
return v_res_1512_;
}
}
static lean_object* _init_l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v___x_1513_ = lean_box(0);
v___x_1514_ = lean_unsigned_to_nat(16u);
v___x_1515_ = lean_mk_array(v___x_1514_, v___x_1513_);
return v___x_1515_;
}
}
static lean_object* _init_l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; 
v___x_1516_ = lean_obj_once(&l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0, &l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0_once, _init_l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0);
v___x_1517_ = lean_unsigned_to_nat(0u);
v___x_1518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1517_);
lean_ctor_set(v___x_1518_, 1, v___x_1516_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_constructorNameAsVariable___lam__1(lean_object* v___f_1519_, lean_object* v_cmdStx_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_){
_start:
{
lean_object* v___x_1524_; lean_object* v_a_1525_; lean_object* v___x_1527_; uint8_t v_isShared_1528_; uint8_t v_isSharedCheck_1599_; 
v___x_1524_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0(v___y_1521_, v___y_1522_);
v_a_1525_ = lean_ctor_get(v___x_1524_, 0);
v_isSharedCheck_1599_ = !lean_is_exclusive(v___x_1524_);
if (v_isSharedCheck_1599_ == 0)
{
v___x_1527_ = v___x_1524_;
v_isShared_1528_ = v_isSharedCheck_1599_;
goto v_resetjp_1526_;
}
else
{
lean_inc(v_a_1525_);
lean_dec(v___x_1524_);
v___x_1527_ = lean_box(0);
v_isShared_1528_ = v_isSharedCheck_1599_;
goto v_resetjp_1526_;
}
v_resetjp_1526_:
{
lean_object* v___x_1529_; uint8_t v___x_1530_; 
v___x_1529_ = l_Lean_Linter_linter_constructorNameAsVariable;
v___x_1530_ = l_Lean_Linter_getLinterValue(v___x_1529_, v_a_1525_);
lean_dec(v_a_1525_);
if (v___x_1530_ == 0)
{
lean_object* v___x_1531_; lean_object* v___x_1533_; 
lean_dec_ref(v___f_1519_);
v___x_1531_ = lean_box(0);
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 0, v___x_1531_);
v___x_1533_ = v___x_1527_;
goto v_reusejp_1532_;
}
else
{
lean_object* v_reuseFailAlloc_1534_; 
v_reuseFailAlloc_1534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1534_, 0, v___x_1531_);
v___x_1533_ = v_reuseFailAlloc_1534_;
goto v_reusejp_1532_;
}
v_reusejp_1532_:
{
return v___x_1533_;
}
}
else
{
uint8_t v___x_1535_; lean_object* v___x_1536_; 
v___x_1535_ = 0;
v___x_1536_ = l_Lean_Syntax_getRange_x3f(v_cmdStx_1520_, v___x_1535_);
if (lean_obj_tag(v___x_1536_) == 1)
{
lean_object* v_val_1537_; lean_object* v___x_1538_; lean_object* v_infoState_1539_; lean_object* v_trees_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; size_t v_sz_1547_; size_t v___x_1548_; lean_object* v___x_1549_; 
lean_del_object(v___x_1527_);
v_val_1537_ = lean_ctor_get(v___x_1536_, 0);
lean_inc(v_val_1537_);
lean_dec_ref_known(v___x_1536_, 1);
v___x_1538_ = lean_st_ref_get(v___y_1522_);
v_infoState_1539_ = lean_ctor_get(v___x_1538_, 8);
lean_inc_ref(v_infoState_1539_);
lean_dec(v___x_1538_);
v_trees_1540_ = lean_ctor_get(v_infoState_1539_, 2);
lean_inc_ref(v_trees_1540_);
lean_dec_ref(v_infoState_1539_);
v___x_1541_ = l_Lean_PersistentArray_toArray___redArg(v_trees_1540_);
lean_dec_ref(v_trees_1540_);
v___x_1542_ = lean_unsigned_to_nat(0u);
v___x_1543_ = lean_obj_once(&l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1, &l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1_once, _init_l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1);
v___x_1544_ = lean_st_mk_ref(v___x_1543_);
v___x_1545_ = lean_st_mk_ref(v___x_1543_);
v___x_1546_ = lean_box(0);
v_sz_1547_ = lean_array_size(v___x_1541_);
v___x_1548_ = ((size_t)0ULL);
lean_inc(v___x_1545_);
lean_inc(v___x_1544_);
v___x_1549_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9(v___x_1530_, v___x_1544_, v_val_1537_, v___x_1545_, v___x_1541_, v_sz_1547_, v___x_1548_, v___x_1546_, v___y_1521_, v___y_1522_);
lean_dec_ref(v___x_1541_);
if (lean_ptr_tag(v___x_1549_) == 0)
{
lean_object* v___x_1550_; lean_object* v___y_1552_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___y_1566_; lean_object* v___y_1567_; lean_object* v___y_1576_; lean_object* v___y_1577_; lean_object* v___y_1578_; lean_object* v___y_1579_; lean_object* v___y_1582_; lean_object* v_size_1588_; lean_object* v_buckets_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; uint8_t v___x_1592_; 
lean_dec_ref_known(v___x_1549_, 1);
v___x_1550_ = lean_st_ref_get(v___x_1544_);
lean_dec(v___x_1544_);
v_size_1588_ = lean_ctor_get(v___x_1550_, 0);
lean_inc(v_size_1588_);
v_buckets_1589_ = lean_ctor_get(v___x_1550_, 1);
lean_inc_ref(v_buckets_1589_);
lean_dec(v___x_1550_);
v___x_1590_ = lean_mk_empty_array_with_capacity(v_size_1588_);
lean_dec(v_size_1588_);
v___x_1591_ = lean_array_get_size(v_buckets_1589_);
v___x_1592_ = lean_nat_dec_lt(v___x_1542_, v___x_1591_);
if (v___x_1592_ == 0)
{
lean_dec_ref(v_buckets_1589_);
v___y_1582_ = v___x_1590_;
goto v___jp_1581_;
}
else
{
size_t v___x_1593_; lean_object* v___x_1594_; 
v___x_1593_ = lean_usize_of_nat(v___x_1591_);
v___x_1594_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_constructorNameAsVariable_spec__13(v_buckets_1589_, v___x_1548_, v___x_1593_, v___x_1590_);
lean_dec_ref(v_buckets_1589_);
v___y_1582_ = v___x_1594_;
goto v___jp_1581_;
}
v___jp_1551_:
{
size_t v_sz_1553_; lean_object* v___x_1554_; 
v_sz_1553_ = lean_array_size(v___y_1552_);
v___x_1554_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10(v___x_1545_, v___y_1552_, v_sz_1553_, v___x_1548_, v___x_1546_, v___y_1521_, v___y_1522_);
lean_dec_ref(v___y_1552_);
lean_dec(v___x_1545_);
if (lean_ptr_tag(v___x_1554_) == 0)
{
lean_object* v___x_1556_; uint8_t v_isShared_1557_; uint8_t v_isSharedCheck_1561_; 
v_isSharedCheck_1561_ = !lean_is_exclusive(v___x_1554_);
if (v_isSharedCheck_1561_ == 0)
{
lean_object* v_unused_1562_; 
v_unused_1562_ = lean_ctor_get(v___x_1554_, 0);
lean_dec(v_unused_1562_);
v___x_1556_ = v___x_1554_;
v_isShared_1557_ = v_isSharedCheck_1561_;
goto v_resetjp_1555_;
}
else
{
lean_dec(v___x_1554_);
v___x_1556_ = lean_box(0);
v_isShared_1557_ = v_isSharedCheck_1561_;
goto v_resetjp_1555_;
}
v_resetjp_1555_:
{
lean_object* v___x_1559_; 
if (v_isShared_1557_ == 0)
{
lean_ctor_set(v___x_1556_, 0, v___x_1546_);
v___x_1559_ = v___x_1556_;
goto v_reusejp_1558_;
}
else
{
lean_object* v_reuseFailAlloc_1560_; 
v_reuseFailAlloc_1560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1560_, 0, v___x_1546_);
v___x_1559_ = v_reuseFailAlloc_1560_;
goto v_reusejp_1558_;
}
v_reusejp_1558_:
{
return v___x_1559_;
}
}
}
else
{
return v___x_1554_;
}
}
v___jp_1563_:
{
size_t v___x_1568_; lean_object* v___x_1569_; uint8_t v___x_1570_; 
v___x_1568_ = lean_usize_of_nat(v___y_1566_);
v___x_1569_ = lean_usize_to_nat(v___x_1568_);
v___x_1570_ = lean_nat_dec_eq(v___x_1569_, v___y_1566_);
lean_dec(v___x_1569_);
if (v___x_1570_ == 0)
{
lean_object* v___x_1571_; 
v___x_1571_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1519_, v___y_1566_, v___y_1564_, v___y_1565_, v___y_1567_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1567_);
lean_dec(v___y_1566_);
v___y_1552_ = v___x_1571_;
goto v___jp_1551_;
}
else
{
size_t v_lo_1572_; size_t v_hi_1573_; lean_object* v___x_1574_; 
lean_dec(v___y_1566_);
lean_dec_ref(v___f_1519_);
v_lo_1572_ = lean_usize_of_nat(v___y_1565_);
lean_dec(v___y_1565_);
v_hi_1573_ = lean_usize_of_nat(v___y_1567_);
lean_dec(v___y_1567_);
v___x_1574_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(v___y_1564_, v_lo_1572_, v_hi_1573_, v_lo_1572_, v_lo_1572_);
v___y_1552_ = v___x_1574_;
goto v___jp_1551_;
}
}
v___jp_1575_:
{
uint8_t v___x_1580_; 
v___x_1580_ = lean_nat_dec_le(v___y_1579_, v___y_1577_);
if (v___x_1580_ == 0)
{
lean_dec(v___y_1577_);
lean_inc(v___y_1579_);
v___y_1564_ = v___y_1576_;
v___y_1565_ = v___y_1579_;
v___y_1566_ = v___y_1578_;
v___y_1567_ = v___y_1579_;
goto v___jp_1563_;
}
else
{
v___y_1564_ = v___y_1576_;
v___y_1565_ = v___y_1579_;
v___y_1566_ = v___y_1578_;
v___y_1567_ = v___y_1577_;
goto v___jp_1563_;
}
}
v___jp_1581_:
{
lean_object* v___x_1583_; uint8_t v___x_1584_; 
v___x_1583_ = lean_array_get_size(v___y_1582_);
v___x_1584_ = lean_nat_dec_eq(v___x_1583_, v___x_1542_);
if (v___x_1584_ == 0)
{
lean_object* v___x_1585_; lean_object* v___x_1586_; uint8_t v___x_1587_; 
v___x_1585_ = lean_unsigned_to_nat(1u);
v___x_1586_ = lean_nat_sub(v___x_1583_, v___x_1585_);
v___x_1587_ = lean_nat_dec_le(v___x_1542_, v___x_1586_);
if (v___x_1587_ == 0)
{
lean_inc(v___x_1586_);
v___y_1576_ = v___y_1582_;
v___y_1577_ = v___x_1586_;
v___y_1578_ = v___x_1583_;
v___y_1579_ = v___x_1586_;
goto v___jp_1575_;
}
else
{
v___y_1576_ = v___y_1582_;
v___y_1577_ = v___x_1586_;
v___y_1578_ = v___x_1583_;
v___y_1579_ = v___x_1542_;
goto v___jp_1575_;
}
}
else
{
lean_dec_ref(v___f_1519_);
v___y_1552_ = v___y_1582_;
goto v___jp_1551_;
}
}
}
else
{
lean_dec(v___x_1545_);
lean_dec(v___x_1544_);
lean_dec_ref(v___f_1519_);
return v___x_1549_;
}
}
else
{
lean_object* v___x_1595_; lean_object* v___x_1597_; 
lean_dec(v___x_1536_);
lean_dec_ref(v___f_1519_);
v___x_1595_ = lean_box(0);
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 0, v___x_1595_);
v___x_1597_ = v___x_1527_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1595_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
return v___x_1597_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_constructorNameAsVariable___lam__1___boxed(lean_object* v___f_1600_, lean_object* v_cmdStx_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_){
_start:
{
lean_object* v_res_1605_; 
v_res_1605_ = l_Lean_Linter_constructorNameAsVariable___lam__1(v___f_1600_, v_cmdStx_1601_, v___y_1602_, v___y_1603_);
lean_dec(v___y_1603_);
lean_dec_ref(v___y_1602_);
lean_dec(v_cmdStx_1601_);
return v_res_1605_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1(lean_object* v_00_u03b2_1617_, lean_object* v_m_1618_, lean_object* v_a_1619_){
_start:
{
uint8_t v___x_1620_; 
v___x_1620_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(v_m_1618_, v_a_1619_);
return v___x_1620_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___boxed(lean_object* v_00_u03b2_1621_, lean_object* v_m_1622_, lean_object* v_a_1623_){
_start:
{
uint8_t v_res_1624_; lean_object* v_r_1625_; 
v_res_1624_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1(v_00_u03b2_1621_, v_m_1622_, v_a_1623_);
lean_dec_ref(v_a_1623_);
lean_dec_ref(v_m_1622_);
v_r_1625_ = lean_box(v_res_1624_);
return v_r_1625_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3(lean_object* v_00_u03b2_1626_, lean_object* v_m_1627_, lean_object* v_a_1628_, lean_object* v_b_1629_){
_start:
{
lean_object* v___x_1630_; 
v___x_1630_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3___redArg(v_m_1627_, v_a_1628_, v_b_1629_);
return v___x_1630_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5(lean_object* v_str_1631_, lean_object* v_val_1632_, lean_object* v_info_1633_, lean_object* v___x_1634_, lean_object* v_val_1635_, uint8_t v___x_1636_, lean_object* v_as_1637_, lean_object* v_as_x27_1638_, lean_object* v_b_1639_, lean_object* v_a_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_){
_start:
{
lean_object* v___x_1644_; 
v___x_1644_ = l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg(v_str_1631_, v_val_1632_, v_info_1633_, v___x_1634_, v_val_1635_, v___x_1636_, v_as_x27_1638_, v_b_1639_, v___y_1642_);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___boxed(lean_object* v_str_1645_, lean_object* v_val_1646_, lean_object* v_info_1647_, lean_object* v___x_1648_, lean_object* v_val_1649_, lean_object* v___x_1650_, lean_object* v_as_1651_, lean_object* v_as_x27_1652_, lean_object* v_b_1653_, lean_object* v_a_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_){
_start:
{
uint8_t v___x_21526__boxed_1658_; lean_object* v_res_1659_; 
v___x_21526__boxed_1658_ = lean_unbox(v___x_1650_);
v_res_1659_ = l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5(v_str_1645_, v_val_1646_, v_info_1647_, v___x_1648_, v_val_1649_, v___x_21526__boxed_1658_, v_as_1651_, v_as_x27_1652_, v_b_1653_, v_a_1654_, v___y_1655_, v___y_1656_);
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
lean_dec(v_as_x27_1652_);
lean_dec(v_as_1651_);
lean_dec_ref(v_info_1647_);
lean_dec(v_val_1646_);
lean_dec_ref(v_str_1645_);
return v_res_1659_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6(lean_object* v_00_u03b2_1660_, lean_object* v_m_1661_, lean_object* v_a_1662_, lean_object* v_b_1663_){
_start:
{
lean_object* v___x_1664_; 
v___x_1664_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6___redArg(v_m_1661_, v_a_1662_, v_b_1663_);
return v___x_1664_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11(lean_object* v_n_1665_, lean_object* v_as_1666_, size_t v_lo_1667_, size_t v_hi_1668_, size_t v_i_1669_, size_t v_k_1670_, lean_object* v_hli_1671_, lean_object* v_hik_1672_, lean_object* v_hkh_1673_, lean_object* v_hhn_1674_){
_start:
{
lean_object* v___x_1675_; 
v___x_1675_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(v_as_1666_, v_lo_1667_, v_hi_1668_, v_i_1669_, v_k_1670_);
return v___x_1675_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___boxed(lean_object* v_n_1676_, lean_object* v_as_1677_, lean_object* v_lo_1678_, lean_object* v_hi_1679_, lean_object* v_i_1680_, lean_object* v_k_1681_, lean_object* v_hli_1682_, lean_object* v_hik_1683_, lean_object* v_hkh_1684_, lean_object* v_hhn_1685_){
_start:
{
size_t v_lo_boxed_1686_; size_t v_hi_boxed_1687_; size_t v_i_boxed_1688_; size_t v_k_boxed_1689_; lean_object* v_res_1690_; 
v_lo_boxed_1686_ = lean_unbox_usize(v_lo_1678_);
lean_dec(v_lo_1678_);
v_hi_boxed_1687_ = lean_unbox_usize(v_hi_1679_);
lean_dec(v_hi_1679_);
v_i_boxed_1688_ = lean_unbox_usize(v_i_1680_);
lean_dec(v_i_1680_);
v_k_boxed_1689_ = lean_unbox_usize(v_k_1681_);
lean_dec(v_k_1681_);
v_res_1690_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11(v_n_1676_, v_as_1677_, v_lo_boxed_1686_, v_hi_boxed_1687_, v_i_boxed_1688_, v_k_boxed_1689_, v_hli_1682_, v_hik_1683_, v_hkh_1684_, v_hhn_1685_);
lean_dec(v_n_1676_);
return v_res_1690_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1(lean_object* v_00_u03b2_1691_, lean_object* v_a_1692_, lean_object* v_x_1693_){
_start:
{
uint8_t v___x_1694_; 
v___x_1694_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(v_a_1692_, v_x_1693_);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1695_, lean_object* v_a_1696_, lean_object* v_x_1697_){
_start:
{
uint8_t v_res_1698_; lean_object* v_r_1699_; 
v_res_1698_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1(v_00_u03b2_1695_, v_a_1696_, v_x_1697_);
lean_dec(v_x_1697_);
lean_dec_ref(v_a_1696_);
v_r_1699_ = lean_box(v_res_1698_);
return v_r_1699_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4(lean_object* v_00_u03b2_1700_, lean_object* v_data_1701_){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4___redArg(v_data_1701_);
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5(lean_object* v_00_u03b2_1703_, lean_object* v_a_1704_, lean_object* v_b_1705_, lean_object* v_x_1706_){
_start:
{
lean_object* v___x_1707_; 
v___x_1707_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5___redArg(v_a_1704_, v_b_1705_, v_x_1706_);
return v___x_1707_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_1708_, lean_object* v_i_1709_, lean_object* v_source_1710_, lean_object* v_target_1711_){
_start:
{
lean_object* v___x_1712_; 
v___x_1712_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6___redArg(v_i_1709_, v_source_1710_, v_target_1711_);
return v___x_1712_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27(lean_object* v_msgData_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_){
_start:
{
lean_object* v___x_1717_; 
v___x_1717_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(v_msgData_1713_, v___y_1715_);
return v___x_1717_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___boxed(lean_object* v_msgData_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_){
_start:
{
lean_object* v_res_1722_; 
v_res_1722_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27(v_msgData_1718_, v___y_1719_, v___y_1720_);
lean_dec(v___y_1720_);
lean_dec_ref(v___y_1719_);
return v_res_1722_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17(lean_object* v_00_u03b2_1723_, lean_object* v_x_1724_, lean_object* v_x_1725_){
_start:
{
lean_object* v___x_1726_; 
v___x_1726_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17___redArg(v_x_1724_, v_x_1725_);
return v___x_1726_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1728_; lean_object* v___x_1729_; 
v___x_1728_ = ((lean_object*)(l_Lean_Linter_constructorNameAsVariable));
v___x_1729_ = l_Lean_Elab_Command_addLinter(v___x_1728_);
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2____boxed(lean_object* v_a_1730_){
_start:
{
lean_object* v_res_1731_; 
v_res_1731_ = l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2_();
return v_res_1731_;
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
res = l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_4011908533____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_linter_constructorNameAsVariable = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_linter_constructorNameAsVariable);
lean_dec_ref(res);
res = l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2_();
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
