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
lean_object* v_val_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_989_; 
v_val_830_ = lean_ctor_get(v___x_829_, 0);
v_isSharedCheck_989_ = !lean_is_exclusive(v___x_829_);
if (v_isSharedCheck_989_ == 0)
{
v___x_832_ = v___x_829_;
v_isShared_833_ = v_isSharedCheck_989_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_val_830_);
lean_dec(v___x_829_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_989_;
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
lean_object* v_val_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_979_; 
v_val_842_ = lean_ctor_get(v___x_841_, 0);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_841_);
if (v_isSharedCheck_979_ == 0)
{
v___x_844_ = v___x_841_;
v_isShared_845_ = v_isSharedCheck_979_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_val_842_);
lean_dec(v___x_841_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_979_;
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
lean_object* v_a_856_; lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_967_; 
v_a_856_ = lean_ctor_get(v___x_855_, 0);
v_isSharedCheck_967_ = !lean_is_exclusive(v___x_855_);
if (v_isSharedCheck_967_ == 0)
{
v___x_858_ = v___x_855_;
v_isShared_859_ = v_isSharedCheck_967_;
goto v_resetjp_857_;
}
else
{
lean_inc(v_a_856_);
lean_dec(v___x_855_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_967_;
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
lean_object* v_val_929_; 
v_val_929_ = lean_ctor_get(v_expectedType_x3f_826_, 0);
lean_inc(v_val_929_);
v_ty_868_ = v_val_929_;
v___y_869_ = v___y_820_;
v___y_870_ = v___y_821_;
goto v___jp_867_;
}
else
{
lean_object* v___x_930_; lean_object* v___x_931_; 
lean_inc_ref(v_expr_824_);
v___x_930_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_930_, 0, v_expr_824_);
lean_inc_ref(v_ci_817_);
lean_inc_ref(v_i_823_);
v___x_931_ = l_Lean_Elab_TermInfo_runMetaM___redArg(v_i_823_, v_ci_817_, v___x_930_);
if (lean_ptr_tag(v___x_931_) == 0)
{
lean_object* v_a_932_; 
v_a_932_ = lean_ctor_get(v___x_931_, 0);
lean_inc(v_a_932_);
lean_dec_ref_known(v___x_931_, 1);
v_ty_868_ = v_a_932_;
v___y_869_ = v___y_820_;
v___y_870_ = v___y_821_;
goto v___jp_867_;
}
else
{
lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_959_; 
lean_dec_ref(v_str_866_);
lean_dec_ref_known(v___x_864_, 2);
lean_del_object(v___x_844_);
lean_del_object(v___x_832_);
lean_dec_ref(v_ci_817_);
v_isSharedCheck_959_ = !lean_is_exclusive(v_info_818_);
if (v_isSharedCheck_959_ == 0)
{
lean_object* v_unused_960_; 
v_unused_960_ = lean_ctor_get(v_info_818_, 0);
lean_dec(v_unused_960_);
v___x_934_ = v_info_818_;
v_isShared_935_ = v_isSharedCheck_959_;
goto v_resetjp_933_;
}
else
{
lean_dec(v_info_818_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_959_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
lean_object* v___x_937_; uint8_t v_isShared_938_; uint8_t v_isSharedCheck_956_; 
v_isSharedCheck_956_ = !lean_is_exclusive(v_val_830_);
if (v_isSharedCheck_956_ == 0)
{
lean_object* v_unused_957_; lean_object* v_unused_958_; 
v_unused_957_ = lean_ctor_get(v_val_830_, 1);
lean_dec(v_unused_957_);
v_unused_958_ = lean_ctor_get(v_val_830_, 0);
lean_dec(v_unused_958_);
v___x_937_ = v_val_830_;
v_isShared_938_ = v_isSharedCheck_956_;
goto v_resetjp_936_;
}
else
{
lean_dec(v_val_830_);
v___x_937_ = lean_box(0);
v_isShared_938_ = v_isSharedCheck_956_;
goto v_resetjp_936_;
}
v_resetjp_936_:
{
lean_object* v_a_939_; lean_object* v___x_941_; uint8_t v_isShared_942_; uint8_t v_isSharedCheck_955_; 
v_a_939_ = lean_ctor_get(v___x_931_, 0);
v_isSharedCheck_955_ = !lean_is_exclusive(v___x_931_);
if (v_isSharedCheck_955_ == 0)
{
v___x_941_ = v___x_931_;
v_isShared_942_ = v_isSharedCheck_955_;
goto v_resetjp_940_;
}
else
{
lean_inc(v_a_939_);
lean_dec(v___x_931_);
v___x_941_ = lean_box(0);
v_isShared_942_ = v_isSharedCheck_955_;
goto v_resetjp_940_;
}
v_resetjp_940_:
{
lean_object* v_ref_943_; lean_object* v___x_944_; lean_object* v___x_946_; 
v_ref_943_ = lean_ctor_get(v___y_820_, 7);
v___x_944_ = lean_io_error_to_string(v_a_939_);
if (v_isShared_935_ == 0)
{
lean_ctor_set_tag(v___x_934_, 3);
lean_ctor_set(v___x_934_, 0, v___x_944_);
v___x_946_ = v___x_934_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v___x_944_);
v___x_946_ = v_reuseFailAlloc_954_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
lean_object* v___x_947_; lean_object* v___x_949_; 
v___x_947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_947_, 0, v___x_946_);
lean_inc(v_ref_943_);
if (v_isShared_938_ == 0)
{
lean_ctor_set(v___x_937_, 1, v___x_947_);
lean_ctor_set(v___x_937_, 0, v_ref_943_);
v___x_949_ = v___x_937_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v_ref_943_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v___x_947_);
v___x_949_ = v_reuseFailAlloc_953_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
lean_object* v___x_951_; 
if (v_isShared_942_ == 0)
{
lean_ctor_set(v___x_941_, 0, v___x_949_);
v___x_951_ = v___x_941_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v___x_949_);
v___x_951_ = v_reuseFailAlloc_952_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
return v___x_951_;
}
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
lean_object* v___x_962_; 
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
v___x_962_ = v___x_858_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v___x_813_);
v___x_962_ = v_reuseFailAlloc_963_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
return v___x_962_;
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
lean_del_object(v___x_832_);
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
lean_object* v___x_905_; uint8_t v_isShared_906_; uint8_t v_isSharedCheck_926_; 
lean_dec_ref(v_str_866_);
lean_dec_ref_known(v___x_864_, 2);
lean_dec_ref_known(v_info_818_, 1);
v_isSharedCheck_926_ = !lean_is_exclusive(v_val_830_);
if (v_isSharedCheck_926_ == 0)
{
lean_object* v_unused_927_; lean_object* v_unused_928_; 
v_unused_927_ = lean_ctor_get(v_val_830_, 1);
lean_dec(v_unused_927_);
v_unused_928_ = lean_ctor_get(v_val_830_, 0);
lean_dec(v_unused_928_);
v___x_905_ = v_val_830_;
v_isShared_906_ = v_isSharedCheck_926_;
goto v_resetjp_904_;
}
else
{
lean_dec(v_val_830_);
v___x_905_ = lean_box(0);
v_isShared_906_ = v_isSharedCheck_926_;
goto v_resetjp_904_;
}
v_resetjp_904_:
{
lean_object* v_a_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_925_; 
v_a_907_ = lean_ctor_get(v___x_872_, 0);
v_isSharedCheck_925_ = !lean_is_exclusive(v___x_872_);
if (v_isSharedCheck_925_ == 0)
{
v___x_909_ = v___x_872_;
v_isShared_910_ = v_isSharedCheck_925_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_a_907_);
lean_dec(v___x_872_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_925_;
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
lean_object* v_reuseFailAlloc_924_; 
v_reuseFailAlloc_924_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_924_, 0, v___x_912_);
v___x_914_ = v_reuseFailAlloc_924_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
lean_object* v___x_916_; 
if (v_isShared_833_ == 0)
{
lean_ctor_set_tag(v___x_832_, 0);
lean_ctor_set(v___x_832_, 0, v___x_914_);
v___x_916_ = v___x_832_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_923_; 
v_reuseFailAlloc_923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_923_, 0, v___x_914_);
v___x_916_ = v_reuseFailAlloc_923_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
lean_object* v___x_918_; 
lean_inc(v_ref_911_);
if (v_isShared_906_ == 0)
{
lean_ctor_set(v___x_905_, 1, v___x_916_);
lean_ctor_set(v___x_905_, 0, v_ref_911_);
v___x_918_ = v___x_905_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v_ref_911_);
lean_ctor_set(v_reuseFailAlloc_922_, 1, v___x_916_);
v___x_918_ = v_reuseFailAlloc_922_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
lean_object* v___x_920_; 
if (v_isShared_910_ == 0)
{
lean_ctor_set(v___x_909_, 0, v___x_918_);
v___x_920_ = v___x_909_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v___x_918_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
return v___x_920_;
}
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
lean_object* v___x_965_; 
lean_dec(v___x_864_);
lean_del_object(v___x_844_);
lean_del_object(v___x_832_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 0, v___x_813_);
v___x_965_ = v___x_858_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v___x_813_);
v___x_965_ = v_reuseFailAlloc_966_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
return v___x_965_;
}
}
}
}
}
else
{
lean_object* v_a_968_; lean_object* v___x_970_; uint8_t v_isShared_971_; uint8_t v_isSharedCheck_975_; 
lean_del_object(v___x_844_);
lean_dec(v___x_836_);
lean_del_object(v___x_832_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
v_a_968_ = lean_ctor_get(v___x_855_, 0);
v_isSharedCheck_975_ = !lean_is_exclusive(v___x_855_);
if (v_isSharedCheck_975_ == 0)
{
v___x_970_ = v___x_855_;
v_isShared_971_ = v_isSharedCheck_975_;
goto v_resetjp_969_;
}
else
{
lean_inc(v_a_968_);
lean_dec(v___x_855_);
v___x_970_ = lean_box(0);
v_isShared_971_ = v_isSharedCheck_975_;
goto v_resetjp_969_;
}
v_resetjp_969_:
{
lean_object* v___x_973_; 
if (v_isShared_971_ == 0)
{
v___x_973_ = v___x_970_;
goto v_reusejp_972_;
}
else
{
lean_object* v_reuseFailAlloc_974_; 
v_reuseFailAlloc_974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_974_, 0, v_a_968_);
v___x_973_ = v_reuseFailAlloc_974_;
goto v_reusejp_972_;
}
v_reusejp_972_:
{
return v___x_973_;
}
}
}
}
else
{
lean_object* v___x_977_; 
lean_dec(v___x_836_);
lean_del_object(v___x_832_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_845_ == 0)
{
lean_ctor_set_tag(v___x_844_, 0);
lean_ctor_set(v___x_844_, 0, v___x_813_);
v___x_977_ = v___x_844_;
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
}
}
else
{
lean_object* v___x_981_; 
lean_dec(v___x_841_);
lean_dec(v___x_836_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_833_ == 0)
{
lean_ctor_set_tag(v___x_832_, 0);
lean_ctor_set(v___x_832_, 0, v___x_813_);
v___x_981_ = v___x_832_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_982_; 
v_reuseFailAlloc_982_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_982_, 0, v___x_813_);
v___x_981_ = v_reuseFailAlloc_982_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
return v___x_981_;
}
}
}
}
else
{
lean_object* v___x_984_; 
lean_dec(v___x_837_);
lean_dec(v___x_836_);
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_833_ == 0)
{
lean_ctor_set_tag(v___x_832_, 0);
lean_ctor_set(v___x_832_, 0, v___x_813_);
v___x_984_ = v___x_832_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v___x_813_);
v___x_984_ = v_reuseFailAlloc_985_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
return v___x_984_;
}
}
}
else
{
lean_object* v___x_987_; 
lean_dec(v_val_830_);
lean_dec_ref_known(v_info_818_, 1);
lean_dec_ref(v_ci_817_);
if (v_isShared_833_ == 0)
{
lean_ctor_set_tag(v___x_832_, 0);
lean_ctor_set(v___x_832_, 0, v___x_813_);
v___x_987_ = v___x_832_;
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
else
{
lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_996_; 
lean_dec(v___x_829_);
lean_dec_ref(v_ci_817_);
v_isSharedCheck_996_ = !lean_is_exclusive(v_info_818_);
if (v_isSharedCheck_996_ == 0)
{
lean_object* v_unused_997_; 
v_unused_997_ = lean_ctor_get(v_info_818_, 0);
lean_dec(v_unused_997_);
v___x_991_ = v_info_818_;
v_isShared_992_ = v_isSharedCheck_996_;
goto v_resetjp_990_;
}
else
{
lean_dec(v_info_818_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_996_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_994_; 
if (v_isShared_992_ == 0)
{
lean_ctor_set_tag(v___x_991_, 0);
lean_ctor_set(v___x_991_, 0, v___x_813_);
v___x_994_ = v___x_991_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v___x_813_);
v___x_994_ = v_reuseFailAlloc_995_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
return v___x_994_;
}
}
}
}
case 4:
{
uint8_t v_isBinder_998_; lean_object* v___x_999_; 
lean_dec_ref(v_ci_817_);
v_isBinder_998_ = lean_ctor_get_uint8(v_i_823_, sizeof(void*)*4);
v___x_999_ = l_Lean_Elab_Info_range_x3f(v_info_818_);
if (lean_obj_tag(v___x_999_) == 1)
{
lean_object* v_val_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1018_; 
v_val_1000_ = lean_ctor_get(v___x_999_, 0);
v_isSharedCheck_1018_ = !lean_is_exclusive(v___x_999_);
if (v_isSharedCheck_1018_ == 0)
{
v___x_1002_ = v___x_999_;
v_isShared_1003_ = v_isSharedCheck_1018_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_val_1000_);
lean_dec(v___x_999_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1018_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1004_ = l_Lean_Elab_Info_stx(v_info_818_);
lean_dec_ref_known(v_info_818_, 1);
v___x_1005_ = l_Lean_Syntax_getHeadInfo(v___x_1004_);
lean_dec(v___x_1004_);
if (lean_obj_tag(v___x_1005_) == 0)
{
lean_dec_ref_known(v___x_1005_, 4);
if (v_isBinder_998_ == 0)
{
lean_object* v___x_1007_; 
lean_dec(v_val_1000_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set_tag(v___x_1002_, 0);
lean_ctor_set(v___x_1002_, 0, v___x_813_);
v___x_1007_ = v___x_1002_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v___x_813_);
v___x_1007_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
return v___x_1007_;
}
}
else
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1013_; 
v___x_1009_ = lean_st_ref_take(v_val_816_);
v___x_1010_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6___redArg(v___x_1009_, v_val_1000_, v___x_813_);
v___x_1011_ = lean_st_ref_put(v_val_816_, v___x_1010_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set_tag(v___x_1002_, 0);
lean_ctor_set(v___x_1002_, 0, v___x_1011_);
v___x_1013_ = v___x_1002_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v___x_1011_);
v___x_1013_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
return v___x_1013_;
}
}
}
else
{
lean_object* v___x_1016_; 
lean_dec(v___x_1005_);
lean_dec(v_val_1000_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set_tag(v___x_1002_, 0);
lean_ctor_set(v___x_1002_, 0, v___x_813_);
v___x_1016_ = v___x_1002_;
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
else
{
lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1025_; 
lean_dec(v___x_999_);
v_isSharedCheck_1025_ = !lean_is_exclusive(v_info_818_);
if (v_isSharedCheck_1025_ == 0)
{
lean_object* v_unused_1026_; 
v_unused_1026_ = lean_ctor_get(v_info_818_, 0);
lean_dec(v_unused_1026_);
v___x_1020_ = v_info_818_;
v_isShared_1021_ = v_isSharedCheck_1025_;
goto v_resetjp_1019_;
}
else
{
lean_dec(v_info_818_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1025_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
lean_object* v___x_1023_; 
if (v_isShared_1021_ == 0)
{
lean_ctor_set_tag(v___x_1020_, 0);
lean_ctor_set(v___x_1020_, 0, v___x_813_);
v___x_1023_ = v___x_1020_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v___x_813_);
v___x_1023_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
return v___x_1023_;
}
}
}
}
default: 
{
lean_object* v___x_1028_; uint8_t v_isShared_1029_; uint8_t v_isSharedCheck_1033_; 
lean_dec_ref(v_ci_817_);
v_isSharedCheck_1033_ = !lean_is_exclusive(v_info_818_);
if (v_isSharedCheck_1033_ == 0)
{
lean_object* v_unused_1034_; 
v_unused_1034_ = lean_ctor_get(v_info_818_, 0);
lean_dec(v_unused_1034_);
v___x_1028_ = v_info_818_;
v_isShared_1029_ = v_isSharedCheck_1033_;
goto v_resetjp_1027_;
}
else
{
lean_dec(v_info_818_);
v___x_1028_ = lean_box(0);
v_isShared_1029_ = v_isSharedCheck_1033_;
goto v_resetjp_1027_;
}
v_resetjp_1027_:
{
lean_object* v___x_1031_; 
if (v_isShared_1029_ == 0)
{
lean_ctor_set_tag(v___x_1028_, 0);
lean_ctor_set(v___x_1028_, 0, v___x_813_);
v___x_1031_ = v___x_1028_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v___x_813_);
v___x_1031_ = v_reuseFailAlloc_1032_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
return v___x_1031_;
}
}
}
}
}
else
{
lean_object* v___x_1035_; 
lean_dec_ref(v_info_818_);
lean_dec_ref(v_ci_817_);
v___x_1035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1035_, 0, v___x_813_);
return v___x_1035_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2___boxed(lean_object* v_val_1036_, lean_object* v___x_1037_, lean_object* v_val_1038_, lean_object* v___x_1039_, lean_object* v_val_1040_, lean_object* v_ci_1041_, lean_object* v_info_1042_, lean_object* v_x_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
lean_object* v_res_1047_; 
v_res_1047_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2(v_val_1036_, v___x_1037_, v_val_1038_, v___x_1039_, v_val_1040_, v_ci_1041_, v_info_1042_, v_x_1043_, v___y_1044_, v___y_1045_);
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
lean_dec_ref(v_x_1043_);
lean_dec(v_val_1040_);
lean_dec_ref(v___x_1039_);
lean_dec_ref(v_val_1038_);
lean_dec(v_val_1036_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9(uint8_t v___x_1048_, lean_object* v_val_1049_, lean_object* v_val_1050_, lean_object* v_val_1051_, lean_object* v_as_1052_, size_t v_sz_1053_, size_t v_i_1054_, lean_object* v_b_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
uint8_t v___x_1059_; 
v___x_1059_ = lean_usize_dec_lt(v_i_1054_, v_sz_1053_);
if (v___x_1059_ == 0)
{
lean_object* v___x_1060_; 
lean_dec(v_val_1051_);
lean_dec_ref(v_val_1050_);
lean_dec(v_val_1049_);
v___x_1060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1060_, 0, v_b_1055_);
return v___x_1060_;
}
else
{
lean_object* v___x_1061_; lean_object* v___f_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___f_1065_; lean_object* v_a_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; 
v___x_1061_ = lean_box(v___x_1048_);
v___f_1062_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1062_, 0, v___x_1061_);
v___x_1063_ = l_Lean_Linter_linter_constructorNameAsVariable;
v___x_1064_ = lean_box(0);
lean_inc(v_val_1051_);
lean_inc_ref(v_val_1050_);
lean_inc(v_val_1049_);
v___f_1065_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___lam__2___boxed), 11, 5);
lean_closure_set(v___f_1065_, 0, v_val_1049_);
lean_closure_set(v___f_1065_, 1, v___x_1064_);
lean_closure_set(v___f_1065_, 2, v_val_1050_);
lean_closure_set(v___f_1065_, 3, v___x_1063_);
lean_closure_set(v___f_1065_, 4, v_val_1051_);
v_a_1066_ = lean_array_uget_borrowed(v_as_1052_, v_i_1054_);
v___x_1067_ = lean_box(0);
lean_inc(v_a_1066_);
v___x_1068_ = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_constructorNameAsVariable_spec__7(v___f_1062_, v___f_1065_, v___x_1067_, v_a_1066_, v___y_1056_, v___y_1057_);
if (lean_ptr_tag(v___x_1068_) == 0)
{
size_t v___x_1069_; size_t v___x_1070_; 
lean_dec_ref_known(v___x_1068_, 1);
v___x_1069_ = ((size_t)1ULL);
v___x_1070_ = lean_usize_add(v_i_1054_, v___x_1069_);
v_i_1054_ = v___x_1070_;
v_b_1055_ = v___x_1064_;
goto _start;
}
else
{
lean_dec(v_val_1051_);
lean_dec_ref(v_val_1050_);
lean_dec(v_val_1049_);
return v___x_1068_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9___boxed(lean_object* v___x_1072_, lean_object* v_val_1073_, lean_object* v_val_1074_, lean_object* v_val_1075_, lean_object* v_as_1076_, lean_object* v_sz_1077_, lean_object* v_i_1078_, lean_object* v_b_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_){
_start:
{
uint8_t v___x_20562__boxed_1083_; size_t v_sz_boxed_1084_; size_t v_i_boxed_1085_; lean_object* v_res_1086_; 
v___x_20562__boxed_1083_ = lean_unbox(v___x_1072_);
v_sz_boxed_1084_ = lean_unbox_usize(v_sz_1077_);
lean_dec(v_sz_1077_);
v_i_boxed_1085_ = lean_unbox_usize(v_i_1078_);
lean_dec(v_i_1078_);
v_res_1086_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9(v___x_20562__boxed_1083_, v_val_1073_, v_val_1074_, v_val_1075_, v_as_1076_, v_sz_boxed_1084_, v_i_boxed_1085_, v_b_1079_, v___y_1080_, v___y_1081_);
lean_dec(v___y_1081_);
lean_dec_ref(v___y_1080_);
lean_dec_ref(v_as_1076_);
return v_res_1086_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(lean_object* v_as_1087_, size_t v_lo_1088_, size_t v_hi_1089_, size_t v_i_1090_, size_t v_k_1091_){
_start:
{
uint8_t v___x_1092_; 
v___x_1092_ = lean_usize_dec_lt(v_k_1091_, v_hi_1089_);
if (v___x_1092_ == 0)
{
uint8_t v___x_1093_; 
v___x_1093_ = lean_usize_dec_eq(v_lo_1088_, v_hi_1089_);
if (v___x_1093_ == 0)
{
lean_object* v_as_1094_; uint8_t v___x_1095_; 
v_as_1094_ = lean_array_uswap(v_as_1087_, v_i_1090_, v_hi_1089_);
v___x_1095_ = lean_usize_dec_le(v_hi_1089_, v_i_1090_);
if (v___x_1095_ == 0)
{
lean_object* v___x_1096_; size_t v___x_1097_; size_t v___x_1098_; 
v___x_1096_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(v_as_1094_, v_lo_1088_, v_i_1090_, v_lo_1088_, v_lo_1088_);
v___x_1097_ = ((size_t)1ULL);
v___x_1098_ = lean_usize_add(v_i_1090_, v___x_1097_);
v_as_1087_ = v___x_1096_;
v_lo_1088_ = v___x_1098_;
v_i_1090_ = v___x_1098_;
v_k_1091_ = v___x_1098_;
goto _start;
}
else
{
return v_as_1094_;
}
}
else
{
return v_as_1087_;
}
}
else
{
lean_object* v___y_1101_; uint8_t v___x_1113_; 
v___x_1113_ = lean_usize_dec_eq(v_k_1091_, v_lo_1088_);
if (v___x_1113_ == 0)
{
v___y_1101_ = v_as_1087_;
goto v___jp_1100_;
}
else
{
size_t v___x_1114_; size_t v___x_1115_; size_t v___x_1116_; size_t v_mid_1117_; lean_object* v___y_1119_; lean_object* v___y_1125_; lean_object* v___x_1130_; lean_object* v___x_1131_; uint8_t v___x_1132_; 
v___x_1114_ = lean_usize_sub(v_hi_1089_, v_lo_1088_);
v___x_1115_ = ((size_t)1ULL);
v___x_1116_ = lean_usize_shift_right(v___x_1114_, v___x_1115_);
v_mid_1117_ = lean_usize_add(v_lo_1088_, v___x_1116_);
v___x_1130_ = lean_array_uget_borrowed(v_as_1087_, v_mid_1117_);
v___x_1131_ = lean_array_uget_borrowed(v_as_1087_, v_lo_1088_);
v___x_1132_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v___x_1130_, v___x_1131_);
if (v___x_1132_ == 0)
{
v___y_1125_ = v_as_1087_;
goto v___jp_1124_;
}
else
{
lean_object* v___x_1133_; 
v___x_1133_ = lean_array_uswap(v_as_1087_, v_lo_1088_, v_mid_1117_);
v___y_1125_ = v___x_1133_;
goto v___jp_1124_;
}
v___jp_1118_:
{
lean_object* v___x_1120_; lean_object* v___x_1121_; uint8_t v___x_1122_; 
v___x_1120_ = lean_array_uget_borrowed(v___y_1119_, v_mid_1117_);
v___x_1121_ = lean_array_uget_borrowed(v___y_1119_, v_hi_1089_);
v___x_1122_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v___x_1120_, v___x_1121_);
if (v___x_1122_ == 0)
{
v___y_1101_ = v___y_1119_;
goto v___jp_1100_;
}
else
{
lean_object* v___x_1123_; 
v___x_1123_ = lean_array_uswap(v___y_1119_, v_mid_1117_, v_hi_1089_);
v___y_1101_ = v___x_1123_;
goto v___jp_1100_;
}
}
v___jp_1124_:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; uint8_t v___x_1128_; 
v___x_1126_ = lean_array_uget_borrowed(v___y_1125_, v_hi_1089_);
v___x_1127_ = lean_array_uget_borrowed(v___y_1125_, v_lo_1088_);
v___x_1128_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v___x_1126_, v___x_1127_);
if (v___x_1128_ == 0)
{
v___y_1119_ = v___y_1125_;
goto v___jp_1118_;
}
else
{
lean_object* v___x_1129_; 
v___x_1129_ = lean_array_uswap(v___y_1125_, v_lo_1088_, v_hi_1089_);
v___y_1119_ = v___x_1129_;
goto v___jp_1118_;
}
}
}
v___jp_1100_:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; uint8_t v___x_1104_; 
v___x_1102_ = lean_array_uget_borrowed(v___y_1101_, v_k_1091_);
v___x_1103_ = lean_array_uget_borrowed(v___y_1101_, v_hi_1089_);
v___x_1104_ = l_Lean_Linter_constructorNameAsVariable___lam__0(v___x_1102_, v___x_1103_);
if (v___x_1104_ == 0)
{
size_t v___x_1105_; size_t v___x_1106_; 
v___x_1105_ = ((size_t)1ULL);
v___x_1106_ = lean_usize_add(v_k_1091_, v___x_1105_);
v_as_1087_ = v___y_1101_;
v_k_1091_ = v___x_1106_;
goto _start;
}
else
{
lean_object* v___x_1108_; size_t v___x_1109_; size_t v___x_1110_; size_t v___x_1111_; 
v___x_1108_ = lean_array_uswap(v___y_1101_, v_i_1090_, v_k_1091_);
v___x_1109_ = ((size_t)1ULL);
v___x_1110_ = lean_usize_add(v_i_1090_, v___x_1109_);
v___x_1111_ = lean_usize_add(v_k_1091_, v___x_1109_);
v_as_1087_ = v___x_1108_;
v_i_1090_ = v___x_1110_;
v_k_1091_ = v___x_1111_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg___boxed(lean_object* v_as_1134_, lean_object* v_lo_1135_, lean_object* v_hi_1136_, lean_object* v_i_1137_, lean_object* v_k_1138_){
_start:
{
size_t v_lo_boxed_1139_; size_t v_hi_boxed_1140_; size_t v_i_boxed_1141_; size_t v_k_boxed_1142_; lean_object* v_res_1143_; 
v_lo_boxed_1139_ = lean_unbox_usize(v_lo_1135_);
lean_dec(v_lo_1135_);
v_hi_boxed_1140_ = lean_unbox_usize(v_hi_1136_);
lean_dec(v_hi_1136_);
v_i_boxed_1141_ = lean_unbox_usize(v_i_1137_);
lean_dec(v_i_1137_);
v_k_boxed_1142_ = lean_unbox_usize(v_k_1138_);
lean_dec(v_k_1138_);
v_res_1143_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(v_as_1134_, v_lo_boxed_1139_, v_hi_boxed_1140_, v_i_boxed_1141_, v_k_boxed_1142_);
return v_res_1143_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28(lean_object* v_opts_1144_, lean_object* v_opt_1145_){
_start:
{
lean_object* v_name_1146_; lean_object* v_defValue_1147_; lean_object* v_map_1148_; lean_object* v___x_1149_; 
v_name_1146_ = lean_ctor_get(v_opt_1145_, 0);
v_defValue_1147_ = lean_ctor_get(v_opt_1145_, 1);
v_map_1148_ = lean_ctor_get(v_opts_1144_, 0);
v___x_1149_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1148_, v_name_1146_);
if (!lean_is_scalar(v___x_1149_))
{
lean_object* v_val_1151_; 
v_val_1151_ = lean_ctor_get(v___x_1149_, 0);
lean_inc(v_val_1151_);
lean_dec_ref_known(v___x_1149_, 1);
if (lean_obj_tag(v_val_1151_) == 1)
{
uint8_t v_v_1152_; 
v_v_1152_ = lean_ctor_get_uint8(v_val_1151_, 0);
lean_dec_ref_known(v_val_1151_, 0);
return v_v_1152_;
}
else
{
uint8_t v___x_1153_; 
lean_dec(v_val_1151_);
v___x_1153_ = lean_unbox(v_defValue_1147_);
return v___x_1153_;
}
}
else
{
uint8_t v___x_1150_; 
v___x_1150_ = lean_unbox(v_defValue_1147_);
return v___x_1150_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28___boxed(lean_object* v_opts_1154_, lean_object* v_opt_1155_){
_start:
{
uint8_t v_res_1156_; lean_object* v_r_1157_; 
v_res_1156_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28(v_opts_1154_, v_opt_1155_);
lean_dec_ref(v_opt_1155_);
lean_dec_ref(v_opts_1154_);
v_r_1157_ = lean_box(v_res_1156_);
return v_r_1157_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0(uint8_t v_suppressElabErrors_1159_, lean_object* v_x_1160_){
_start:
{
if (lean_obj_tag(v_x_1160_) == 1)
{
lean_object* v_pre_1161_; 
v_pre_1161_ = lean_ctor_get(v_x_1160_, 0);
if (lean_obj_tag(v_pre_1161_) == 0)
{
lean_object* v_str_1162_; lean_object* v___x_1163_; uint8_t v___x_1164_; 
v_str_1162_ = lean_ctor_get(v_x_1160_, 1);
v___x_1163_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___closed__0));
v___x_1164_ = lean_string_dec_eq(v_str_1162_, v___x_1163_);
if (v___x_1164_ == 0)
{
return v___x_1164_;
}
else
{
return v_suppressElabErrors_1159_;
}
}
else
{
uint8_t v___x_1165_; 
v___x_1165_ = 0;
return v___x_1165_;
}
}
else
{
uint8_t v___x_1166_; 
v___x_1166_ = 0;
return v___x_1166_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___boxed(lean_object* v_suppressElabErrors_1167_, lean_object* v_x_1168_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1169_; uint8_t v_res_1170_; lean_object* v_r_1171_; 
v_suppressElabErrors_boxed_1169_ = lean_unbox(v_suppressElabErrors_1167_);
v_res_1170_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0(v_suppressElabErrors_boxed_1169_, v_x_1168_);
lean_dec(v_x_1168_);
v_r_1171_ = lean_box(v_res_1170_);
return v_r_1171_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0(void){
_start:
{
lean_object* v___x_1172_; 
v___x_1172_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1172_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1(void){
_start:
{
lean_object* v___x_1173_; lean_object* v___x_1174_; 
v___x_1173_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__0);
v___x_1174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1173_);
return v___x_1174_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2(void){
_start:
{
lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
v___x_1175_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1);
v___x_1176_ = lean_unsigned_to_nat(0u);
v___x_1177_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1176_);
lean_ctor_set(v___x_1177_, 1, v___x_1176_);
lean_ctor_set(v___x_1177_, 2, v___x_1176_);
lean_ctor_set(v___x_1177_, 3, v___x_1176_);
lean_ctor_set(v___x_1177_, 4, v___x_1175_);
lean_ctor_set(v___x_1177_, 5, v___x_1175_);
lean_ctor_set(v___x_1177_, 6, v___x_1175_);
lean_ctor_set(v___x_1177_, 7, v___x_1175_);
lean_ctor_set(v___x_1177_, 8, v___x_1175_);
lean_ctor_set(v___x_1177_, 9, v___x_1175_);
lean_ctor_set(v___x_1177_, 10, v___x_1175_);
return v___x_1177_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3(void){
_start:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1178_ = lean_unsigned_to_nat(32u);
v___x_1179_ = lean_mk_empty_array_with_capacity(v___x_1178_);
v___x_1180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1179_);
return v___x_1180_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4(void){
_start:
{
size_t v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___x_1181_ = ((size_t)5ULL);
v___x_1182_ = lean_unsigned_to_nat(0u);
v___x_1183_ = lean_unsigned_to_nat(32u);
v___x_1184_ = lean_mk_empty_array_with_capacity(v___x_1183_);
v___x_1185_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__3);
v___x_1186_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1186_, 0, v___x_1185_);
lean_ctor_set(v___x_1186_, 1, v___x_1184_);
lean_ctor_set(v___x_1186_, 2, v___x_1182_);
lean_ctor_set(v___x_1186_, 3, v___x_1182_);
lean_ctor_set_usize(v___x_1186_, 4, v___x_1181_);
return v___x_1186_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5(void){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; 
v___x_1187_ = lean_box(1);
v___x_1188_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__4);
v___x_1189_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__1);
v___x_1190_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1190_, 0, v___x_1189_);
lean_ctor_set(v___x_1190_, 1, v___x_1188_);
lean_ctor_set(v___x_1190_, 2, v___x_1187_);
return v___x_1190_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(lean_object* v_msgData_1191_, lean_object* v___y_1192_){
_start:
{
lean_object* v___x_1194_; lean_object* v_env_1195_; uint8_t v___x_1196_; lean_object* v_env_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v_scopes_1200_; lean_object* v___x_1201_; lean_object* v_opts_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; 
v___x_1194_ = lean_st_ref_get(v___y_1192_);
v_env_1195_ = lean_ctor_get(v___x_1194_, 0);
lean_inc_ref(v_env_1195_);
lean_dec(v___x_1194_);
v___x_1196_ = 0;
v_env_1197_ = l_Lean_Environment_setRecordingDeps(v_env_1195_, v___x_1196_);
v___x_1198_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1199_ = lean_st_ref_get(v___y_1192_);
v_scopes_1200_ = lean_ctor_get(v___x_1199_, 2);
lean_inc(v_scopes_1200_);
lean_dec(v___x_1199_);
v___x_1201_ = l_List_head_x21___redArg(v___x_1198_, v_scopes_1200_);
lean_dec(v_scopes_1200_);
v_opts_1202_ = lean_ctor_get(v___x_1201_, 1);
lean_inc_ref(v_opts_1202_);
lean_dec(v___x_1201_);
v___x_1203_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__2);
v___x_1204_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___closed__5);
v___x_1205_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1205_, 0, v_env_1197_);
lean_ctor_set(v___x_1205_, 1, v___x_1203_);
lean_ctor_set(v___x_1205_, 2, v___x_1204_);
lean_ctor_set(v___x_1205_, 3, v_opts_1202_);
v___x_1206_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1206_, 0, v___x_1205_);
lean_ctor_set(v___x_1206_, 1, v_msgData_1191_);
v___x_1207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1206_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg___boxed(lean_object* v_msgData_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_){
_start:
{
lean_object* v_res_1211_; 
v_res_1211_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(v_msgData_1208_, v___y_1209_);
lean_dec(v___y_1209_);
return v_res_1211_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18(lean_object* v_ref_1213_, lean_object* v_msgData_1214_, uint8_t v_severity_1215_, uint8_t v_isSilent_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_){
_start:
{
lean_object* v___y_1221_; lean_object* v___y_1222_; uint8_t v___y_1223_; lean_object* v___y_1224_; lean_object* v___y_1225_; lean_object* v___y_1226_; uint8_t v___y_1227_; lean_object* v___y_1228_; uint8_t v___y_1286_; uint8_t v___y_1287_; lean_object* v___y_1288_; lean_object* v___y_1289_; uint8_t v___y_1312_; lean_object* v___y_1313_; uint8_t v___y_1314_; lean_object* v___y_1315_; uint8_t v___y_1319_; uint8_t v___y_1320_; uint8_t v___x_1335_; uint8_t v___y_1337_; uint8_t v___x_1347_; 
v___x_1335_ = 2;
v___x_1347_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1215_, v___x_1335_);
if (v___x_1347_ == 0)
{
v___y_1337_ = v___x_1347_;
goto v___jp_1336_;
}
else
{
uint8_t v___x_1348_; 
lean_inc_ref(v_msgData_1214_);
v___x_1348_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1214_);
if (v___x_1348_ == 0)
{
v___y_1337_ = v___x_1348_;
goto v___jp_1336_;
}
else
{
lean_object* v___x_1349_; lean_object* v___x_1350_; 
lean_dec_ref(v_msgData_1214_);
v___x_1349_ = lean_box(0);
v___x_1350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1350_, 0, v___x_1349_);
return v___x_1350_;
}
}
v___jp_1220_:
{
lean_object* v___x_1229_; 
v___x_1229_ = l_Lean_Elab_Command_getScope___redArg(v___y_1228_);
if (lean_ptr_tag(v___x_1229_) == 0)
{
lean_object* v_a_1230_; lean_object* v_currNamespace_1231_; lean_object* v___x_1232_; 
v_a_1230_ = lean_ctor_get(v___x_1229_, 0);
lean_inc(v_a_1230_);
lean_dec_ref_known(v___x_1229_, 1);
v_currNamespace_1231_ = lean_ctor_get(v_a_1230_, 2);
lean_inc(v_currNamespace_1231_);
lean_dec(v_a_1230_);
v___x_1232_ = l_Lean_Elab_Command_getScope___redArg(v___y_1228_);
if (lean_ptr_tag(v___x_1232_) == 0)
{
lean_object* v_a_1233_; lean_object* v___x_1235_; uint8_t v_isShared_1236_; uint8_t v_isSharedCheck_1268_; 
v_a_1233_ = lean_ctor_get(v___x_1232_, 0);
v_isSharedCheck_1268_ = !lean_is_exclusive(v___x_1232_);
if (v_isSharedCheck_1268_ == 0)
{
v___x_1235_ = v___x_1232_;
v_isShared_1236_ = v_isSharedCheck_1268_;
goto v_resetjp_1234_;
}
else
{
lean_inc(v_a_1233_);
lean_dec(v___x_1232_);
v___x_1235_ = lean_box(0);
v_isShared_1236_ = v_isSharedCheck_1268_;
goto v_resetjp_1234_;
}
v_resetjp_1234_:
{
lean_object* v_openDecls_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v_env_1242_; lean_object* v_messages_1243_; lean_object* v_scopes_1244_; lean_object* v_usedQuotCtxts_1245_; lean_object* v_nextMacroScope_1246_; lean_object* v_maxRecDepth_1247_; lean_object* v_ngen_1248_; lean_object* v_auxDeclNGen_1249_; lean_object* v_infoState_1250_; lean_object* v_traceState_1251_; lean_object* v_snapshotTasks_1252_; lean_object* v_prevLinterStates_1253_; lean_object* v_codeQualityEntryTasks_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1267_; 
v_openDecls_1237_ = lean_ctor_get(v_a_1233_, 3);
lean_inc(v_openDecls_1237_);
lean_dec(v_a_1233_);
v___x_1238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1238_, 0, v_currNamespace_1231_);
lean_ctor_set(v___x_1238_, 1, v_openDecls_1237_);
v___x_1239_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1239_, 0, v___x_1238_);
lean_ctor_set(v___x_1239_, 1, v___y_1222_);
lean_inc_ref(v___y_1224_);
lean_inc_ref(v___y_1225_);
v___x_1240_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1240_, 0, v___y_1225_);
lean_ctor_set(v___x_1240_, 1, v___y_1226_);
lean_ctor_set(v___x_1240_, 2, v___y_1221_);
lean_ctor_set(v___x_1240_, 3, v___y_1224_);
lean_ctor_set(v___x_1240_, 4, v___x_1239_);
lean_ctor_set_uint8(v___x_1240_, sizeof(void*)*5, v___y_1227_);
lean_ctor_set_uint8(v___x_1240_, sizeof(void*)*5 + 1, v___y_1223_);
lean_ctor_set_uint8(v___x_1240_, sizeof(void*)*5 + 2, v_isSilent_1216_);
v___x_1241_ = lean_st_ref_take(v___y_1228_);
v_env_1242_ = lean_ctor_get(v___x_1241_, 0);
v_messages_1243_ = lean_ctor_get(v___x_1241_, 1);
v_scopes_1244_ = lean_ctor_get(v___x_1241_, 2);
v_usedQuotCtxts_1245_ = lean_ctor_get(v___x_1241_, 3);
v_nextMacroScope_1246_ = lean_ctor_get(v___x_1241_, 4);
v_maxRecDepth_1247_ = lean_ctor_get(v___x_1241_, 5);
v_ngen_1248_ = lean_ctor_get(v___x_1241_, 6);
v_auxDeclNGen_1249_ = lean_ctor_get(v___x_1241_, 7);
v_infoState_1250_ = lean_ctor_get(v___x_1241_, 8);
v_traceState_1251_ = lean_ctor_get(v___x_1241_, 9);
v_snapshotTasks_1252_ = lean_ctor_get(v___x_1241_, 10);
v_prevLinterStates_1253_ = lean_ctor_get(v___x_1241_, 11);
v_codeQualityEntryTasks_1254_ = lean_ctor_get(v___x_1241_, 12);
v_isSharedCheck_1267_ = !lean_is_exclusive(v___x_1241_);
if (v_isSharedCheck_1267_ == 0)
{
v___x_1256_ = v___x_1241_;
v_isShared_1257_ = v_isSharedCheck_1267_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_codeQualityEntryTasks_1254_);
lean_inc(v_prevLinterStates_1253_);
lean_inc(v_snapshotTasks_1252_);
lean_inc(v_traceState_1251_);
lean_inc(v_infoState_1250_);
lean_inc(v_auxDeclNGen_1249_);
lean_inc(v_ngen_1248_);
lean_inc(v_maxRecDepth_1247_);
lean_inc(v_nextMacroScope_1246_);
lean_inc(v_usedQuotCtxts_1245_);
lean_inc(v_scopes_1244_);
lean_inc(v_messages_1243_);
lean_inc(v_env_1242_);
lean_dec(v___x_1241_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1267_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1261_; 
v___x_1258_ = lean_box(0);
v___x_1259_ = l_Lean_MessageLog_add(v___x_1240_, v_messages_1243_);
if (v_isShared_1257_ == 0)
{
lean_ctor_set(v___x_1256_, 1, v___x_1259_);
v___x_1261_ = v___x_1256_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1266_; 
v_reuseFailAlloc_1266_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1266_, 0, v_env_1242_);
lean_ctor_set(v_reuseFailAlloc_1266_, 1, v___x_1259_);
lean_ctor_set(v_reuseFailAlloc_1266_, 2, v_scopes_1244_);
lean_ctor_set(v_reuseFailAlloc_1266_, 3, v_usedQuotCtxts_1245_);
lean_ctor_set(v_reuseFailAlloc_1266_, 4, v_nextMacroScope_1246_);
lean_ctor_set(v_reuseFailAlloc_1266_, 5, v_maxRecDepth_1247_);
lean_ctor_set(v_reuseFailAlloc_1266_, 6, v_ngen_1248_);
lean_ctor_set(v_reuseFailAlloc_1266_, 7, v_auxDeclNGen_1249_);
lean_ctor_set(v_reuseFailAlloc_1266_, 8, v_infoState_1250_);
lean_ctor_set(v_reuseFailAlloc_1266_, 9, v_traceState_1251_);
lean_ctor_set(v_reuseFailAlloc_1266_, 10, v_snapshotTasks_1252_);
lean_ctor_set(v_reuseFailAlloc_1266_, 11, v_prevLinterStates_1253_);
lean_ctor_set(v_reuseFailAlloc_1266_, 12, v_codeQualityEntryTasks_1254_);
v___x_1261_ = v_reuseFailAlloc_1266_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
lean_object* v___x_1262_; lean_object* v___x_1264_; 
v___x_1262_ = lean_st_ref_put(v___y_1228_, v___x_1261_);
if (v_isShared_1236_ == 0)
{
lean_ctor_set(v___x_1235_, 0, v___x_1258_);
v___x_1264_ = v___x_1235_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v___x_1258_);
v___x_1264_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
return v___x_1264_;
}
}
}
}
}
else
{
lean_object* v_a_1269_; lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1276_; 
lean_dec(v_currNamespace_1231_);
lean_dec_ref(v___y_1226_);
lean_dec_ref(v___y_1222_);
lean_dec(v___y_1221_);
v_a_1269_ = lean_ctor_get(v___x_1232_, 0);
v_isSharedCheck_1276_ = !lean_is_exclusive(v___x_1232_);
if (v_isSharedCheck_1276_ == 0)
{
v___x_1271_ = v___x_1232_;
v_isShared_1272_ = v_isSharedCheck_1276_;
goto v_resetjp_1270_;
}
else
{
lean_inc(v_a_1269_);
lean_dec(v___x_1232_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1276_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
lean_object* v___x_1274_; 
if (v_isShared_1272_ == 0)
{
v___x_1274_ = v___x_1271_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v_a_1269_);
v___x_1274_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
return v___x_1274_;
}
}
}
}
else
{
lean_object* v_a_1277_; lean_object* v___x_1279_; uint8_t v_isShared_1280_; uint8_t v_isSharedCheck_1284_; 
lean_dec_ref(v___y_1226_);
lean_dec_ref(v___y_1222_);
lean_dec(v___y_1221_);
v_a_1277_ = lean_ctor_get(v___x_1229_, 0);
v_isSharedCheck_1284_ = !lean_is_exclusive(v___x_1229_);
if (v_isSharedCheck_1284_ == 0)
{
v___x_1279_ = v___x_1229_;
v_isShared_1280_ = v_isSharedCheck_1284_;
goto v_resetjp_1278_;
}
else
{
lean_inc(v_a_1277_);
lean_dec(v___x_1229_);
v___x_1279_ = lean_box(0);
v_isShared_1280_ = v_isSharedCheck_1284_;
goto v_resetjp_1278_;
}
v_resetjp_1278_:
{
lean_object* v___x_1282_; 
if (v_isShared_1280_ == 0)
{
v___x_1282_ = v___x_1279_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v_a_1277_);
v___x_1282_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
return v___x_1282_;
}
}
}
}
v___jp_1285_:
{
lean_object* v_fileName_1290_; lean_object* v_fileMap_1291_; uint8_t v_suppressElabErrors_1292_; lean_object* v___x_1293_; lean_object* v___f_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v_a_1297_; lean_object* v___x_1299_; uint8_t v_isShared_1300_; uint8_t v_isSharedCheck_1310_; 
v_fileName_1290_ = lean_ctor_get(v___y_1217_, 0);
v_fileMap_1291_ = lean_ctor_get(v___y_1217_, 1);
v_suppressElabErrors_1292_ = lean_ctor_get_uint8(v___y_1217_, sizeof(void*)*10);
v___x_1293_ = lean_box(v_suppressElabErrors_1292_);
v___f_1294_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1294_, 0, v___x_1293_);
v___x_1295_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1214_);
v___x_1296_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(v___x_1295_, v___y_1218_);
v_a_1297_ = lean_ctor_get(v___x_1296_, 0);
v_isSharedCheck_1310_ = !lean_is_exclusive(v___x_1296_);
if (v_isSharedCheck_1310_ == 0)
{
v___x_1299_ = v___x_1296_;
v_isShared_1300_ = v_isSharedCheck_1310_;
goto v_resetjp_1298_;
}
else
{
lean_inc(v_a_1297_);
lean_dec(v___x_1296_);
v___x_1299_ = lean_box(0);
v_isShared_1300_ = v_isSharedCheck_1310_;
goto v_resetjp_1298_;
}
v_resetjp_1298_:
{
lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; 
lean_inc_ref_n(v_fileMap_1291_, 2);
v___x_1301_ = l_Lean_FileMap_toPosition(v_fileMap_1291_, v___y_1288_);
lean_dec(v___y_1288_);
v___x_1302_ = l_Lean_FileMap_toPosition(v_fileMap_1291_, v___y_1289_);
lean_dec(v___y_1289_);
v___x_1303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1302_);
v___x_1304_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___closed__0));
if (v_suppressElabErrors_1292_ == 0)
{
lean_del_object(v___x_1299_);
lean_dec_ref(v___f_1294_);
v___y_1221_ = v___x_1303_;
v___y_1222_ = v_a_1297_;
v___y_1223_ = v___y_1286_;
v___y_1224_ = v___x_1304_;
v___y_1225_ = v_fileName_1290_;
v___y_1226_ = v___x_1301_;
v___y_1227_ = v___y_1287_;
v___y_1228_ = v___y_1218_;
goto v___jp_1220_;
}
else
{
uint8_t v___x_1305_; 
lean_inc(v_a_1297_);
v___x_1305_ = l_Lean_MessageData_hasTag(v___f_1294_, v_a_1297_);
if (v___x_1305_ == 0)
{
lean_object* v___x_1306_; lean_object* v___x_1308_; 
lean_dec_ref_known(v___x_1303_, 1);
lean_dec_ref(v___x_1301_);
lean_dec(v_a_1297_);
v___x_1306_ = lean_box(0);
if (v_isShared_1300_ == 0)
{
lean_ctor_set(v___x_1299_, 0, v___x_1306_);
v___x_1308_ = v___x_1299_;
goto v_reusejp_1307_;
}
else
{
lean_object* v_reuseFailAlloc_1309_; 
v_reuseFailAlloc_1309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1309_, 0, v___x_1306_);
v___x_1308_ = v_reuseFailAlloc_1309_;
goto v_reusejp_1307_;
}
v_reusejp_1307_:
{
return v___x_1308_;
}
}
else
{
lean_del_object(v___x_1299_);
v___y_1221_ = v___x_1303_;
v___y_1222_ = v_a_1297_;
v___y_1223_ = v___y_1286_;
v___y_1224_ = v___x_1304_;
v___y_1225_ = v_fileName_1290_;
v___y_1226_ = v___x_1301_;
v___y_1227_ = v___y_1287_;
v___y_1228_ = v___y_1218_;
goto v___jp_1220_;
}
}
}
}
v___jp_1311_:
{
lean_object* v___x_1316_; 
v___x_1316_ = l_Lean_Syntax_getTailPos_x3f(v___y_1313_, v___y_1314_);
lean_dec(v___y_1313_);
if (!lean_is_scalar(v___x_1316_))
{
lean_object* v_val_1317_; 
v_val_1317_ = lean_ctor_get(v___x_1316_, 0);
lean_inc(v_val_1317_);
lean_dec_ref_known(v___x_1316_, 1);
v___y_1286_ = v___y_1312_;
v___y_1287_ = v___y_1314_;
v___y_1288_ = v___y_1315_;
v___y_1289_ = v_val_1317_;
goto v___jp_1285_;
}
else
{
lean_inc(v___y_1315_);
v___y_1286_ = v___y_1312_;
v___y_1287_ = v___y_1314_;
v___y_1288_ = v___y_1315_;
v___y_1289_ = v___y_1315_;
goto v___jp_1285_;
}
}
v___jp_1318_:
{
lean_object* v___x_1321_; 
v___x_1321_ = l_Lean_Elab_Command_getRef___redArg(v___y_1217_);
if (lean_ptr_tag(v___x_1321_) == 0)
{
lean_object* v_a_1322_; lean_object* v_ref_1323_; lean_object* v___x_1324_; 
v_a_1322_ = lean_ctor_get(v___x_1321_, 0);
lean_inc(v_a_1322_);
lean_dec_ref_known(v___x_1321_, 1);
v_ref_1323_ = l_Lean_replaceRef(v_ref_1213_, v_a_1322_);
lean_dec(v_a_1322_);
v___x_1324_ = l_Lean_Syntax_getPos_x3f(v_ref_1323_, v___y_1319_);
if (!lean_is_scalar(v___x_1324_))
{
lean_object* v_val_1326_; 
v_val_1326_ = lean_ctor_get(v___x_1324_, 0);
lean_inc(v_val_1326_);
lean_dec_ref_known(v___x_1324_, 1);
v___y_1312_ = v___y_1320_;
v___y_1313_ = v_ref_1323_;
v___y_1314_ = v___y_1319_;
v___y_1315_ = v_val_1326_;
goto v___jp_1311_;
}
else
{
lean_object* v___x_1325_; 
v___x_1325_ = lean_unsigned_to_nat(0u);
v___y_1312_ = v___y_1320_;
v___y_1313_ = v_ref_1323_;
v___y_1314_ = v___y_1319_;
v___y_1315_ = v___x_1325_;
goto v___jp_1311_;
}
}
else
{
lean_object* v_a_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1334_; 
lean_dec_ref(v_msgData_1214_);
v_a_1327_ = lean_ctor_get(v___x_1321_, 0);
v_isSharedCheck_1334_ = !lean_is_exclusive(v___x_1321_);
if (v_isSharedCheck_1334_ == 0)
{
v___x_1329_ = v___x_1321_;
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_a_1327_);
lean_dec(v___x_1321_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1332_; 
if (v_isShared_1330_ == 0)
{
v___x_1332_ = v___x_1329_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v_a_1327_);
v___x_1332_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
return v___x_1332_;
}
}
}
}
v___jp_1336_:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v_scopes_1340_; lean_object* v___x_1341_; lean_object* v_opts_1342_; uint8_t v___x_1343_; uint8_t v___x_1344_; 
v___x_1338_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1339_ = lean_st_ref_get(v___y_1218_);
v_scopes_1340_ = lean_ctor_get(v___x_1339_, 2);
lean_inc(v_scopes_1340_);
lean_dec(v___x_1339_);
v___x_1341_ = l_List_head_x21___redArg(v___x_1338_, v_scopes_1340_);
lean_dec(v_scopes_1340_);
v_opts_1342_ = lean_ctor_get(v___x_1341_, 1);
lean_inc_ref(v_opts_1342_);
lean_dec(v___x_1341_);
v___x_1343_ = 1;
v___x_1344_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1215_, v___x_1343_);
if (v___x_1344_ == 0)
{
lean_dec_ref(v_opts_1342_);
v___y_1319_ = v___y_1337_;
v___y_1320_ = v_severity_1215_;
goto v___jp_1318_;
}
else
{
lean_object* v___x_1345_; uint8_t v___x_1346_; 
v___x_1345_ = l_Lean_warningAsError;
v___x_1346_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__28(v_opts_1342_, v___x_1345_);
lean_dec_ref(v_opts_1342_);
if (v___x_1346_ == 0)
{
v___y_1319_ = v___y_1337_;
v___y_1320_ = v_severity_1215_;
goto v___jp_1318_;
}
else
{
v___y_1319_ = v___y_1337_;
v___y_1320_ = v___x_1335_;
goto v___jp_1318_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18___boxed(lean_object* v_ref_1351_, lean_object* v_msgData_1352_, lean_object* v_severity_1353_, lean_object* v_isSilent_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
uint8_t v_severity_boxed_1358_; uint8_t v_isSilent_boxed_1359_; lean_object* v_res_1360_; 
v_severity_boxed_1358_ = lean_unbox(v_severity_1353_);
v_isSilent_boxed_1359_ = lean_unbox(v_isSilent_1354_);
v_res_1360_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18(v_ref_1351_, v_msgData_1352_, v_severity_boxed_1358_, v_isSilent_boxed_1359_, v___y_1355_, v___y_1356_);
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec(v_ref_1351_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13(lean_object* v_ref_1361_, lean_object* v_msgData_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_){
_start:
{
uint8_t v___x_1366_; uint8_t v___x_1367_; lean_object* v___x_1368_; 
v___x_1366_ = 1;
v___x_1367_ = 0;
v___x_1368_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18(v_ref_1361_, v_msgData_1362_, v___x_1366_, v___x_1367_, v___y_1363_, v___y_1364_);
return v___x_1368_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13___boxed(lean_object* v_ref_1369_, lean_object* v_msgData_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_){
_start:
{
lean_object* v_res_1374_; 
v_res_1374_ = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13(v_ref_1369_, v_msgData_1370_, v___y_1371_, v___y_1372_);
lean_dec(v___y_1372_);
lean_dec_ref(v___y_1371_);
lean_dec(v_ref_1369_);
return v_res_1374_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1(void){
_start:
{
lean_object* v___x_1376_; lean_object* v___x_1377_; 
v___x_1376_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__0));
v___x_1377_ = l_Lean_stringToMessageData(v___x_1376_);
return v___x_1377_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3(void){
_start:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; 
v___x_1379_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__2));
v___x_1380_ = l_Lean_stringToMessageData(v___x_1379_);
return v___x_1380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8(lean_object* v_linterOption_1381_, lean_object* v_stx_1382_, lean_object* v_msg_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_){
_start:
{
lean_object* v_name_1387_; lean_object* v___x_1389_; uint8_t v_isShared_1390_; uint8_t v_isSharedCheck_1405_; 
v_name_1387_ = lean_ctor_get(v_linterOption_1381_, 0);
v_isSharedCheck_1405_ = !lean_is_exclusive(v_linterOption_1381_);
if (v_isSharedCheck_1405_ == 0)
{
lean_object* v_unused_1406_; 
v_unused_1406_ = lean_ctor_get(v_linterOption_1381_, 1);
lean_dec(v_unused_1406_);
v___x_1389_ = v_linterOption_1381_;
v_isShared_1390_ = v_isSharedCheck_1405_;
goto v_resetjp_1388_;
}
else
{
lean_inc(v_name_1387_);
lean_dec(v_linterOption_1381_);
v___x_1389_ = lean_box(0);
v_isShared_1390_ = v_isSharedCheck_1405_;
goto v_resetjp_1388_;
}
v_resetjp_1388_:
{
lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1394_; 
v___x_1391_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1, &l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__1);
lean_inc(v_name_1387_);
v___x_1392_ = l_Lean_MessageData_ofName(v_name_1387_);
if (v_isShared_1390_ == 0)
{
lean_ctor_set_tag(v___x_1389_, 8);
lean_ctor_set(v___x_1389_, 1, v___x_1392_);
lean_ctor_set(v___x_1389_, 0, v___x_1391_);
v___x_1394_ = v___x_1389_;
goto v_reusejp_1393_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v___x_1391_);
lean_ctor_set(v_reuseFailAlloc_1404_, 1, v___x_1392_);
v___x_1394_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1393_;
}
v_reusejp_1393_:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v_disable_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1395_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3, &l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___closed__3);
v___x_1396_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1396_, 0, v___x_1394_);
lean_ctor_set(v___x_1396_, 1, v___x_1395_);
v_disable_1397_ = l_Lean_MessageData_note(v___x_1396_);
v___x_1398_ = l_Lean_Linter_linterMessageTag;
v___x_1399_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1399_, 0, v_msg_1383_);
lean_ctor_set(v___x_1399_, 1, v_disable_1397_);
v___x_1400_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1398_);
lean_ctor_set(v___x_1400_, 1, v___x_1399_);
v___x_1401_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1401_, 0, v_name_1387_);
lean_ctor_set(v___x_1401_, 1, v___x_1400_);
lean_inc(v_stx_1382_);
v___x_1402_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_1402_, 0, v_stx_1382_);
lean_ctor_set(v___x_1402_, 1, v___x_1401_);
v___x_1403_ = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13(v_stx_1382_, v___x_1402_, v___y_1384_, v___y_1385_);
lean_dec(v_stx_1382_);
return v___x_1403_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8___boxed(lean_object* v_linterOption_1407_, lean_object* v_stx_1408_, lean_object* v_msg_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_){
_start:
{
lean_object* v_res_1413_; 
v_res_1413_ = l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8(v_linterOption_1407_, v_stx_1408_, v_msg_1409_, v___y_1410_, v___y_1411_);
lean_dec(v___y_1411_);
lean_dec_ref(v___y_1410_);
return v_res_1413_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1(void){
_start:
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1415_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__0));
v___x_1416_ = l_Lean_stringToMessageData(v___x_1415_);
return v___x_1416_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3(void){
_start:
{
lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1418_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__2));
v___x_1419_ = l_Lean_stringToMessageData(v___x_1418_);
return v___x_1419_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5(void){
_start:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1421_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__4));
v___x_1422_ = l_Lean_stringToMessageData(v___x_1421_);
return v___x_1422_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7(void){
_start:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; 
v___x_1424_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__6));
v___x_1425_ = l_Lean_stringToMessageData(v___x_1424_);
return v___x_1425_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9(void){
_start:
{
lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1427_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__8));
v___x_1428_ = l_Lean_stringToMessageData(v___x_1427_);
return v___x_1428_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11(void){
_start:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1430_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__10));
v___x_1431_ = l_Lean_stringToMessageData(v___x_1430_);
return v___x_1431_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10(lean_object* v_val_1432_, lean_object* v_as_1433_, size_t v_sz_1434_, size_t v_i_1435_, lean_object* v_b_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_){
_start:
{
lean_object* v_a_1441_; uint8_t v___x_1445_; 
v___x_1445_ = lean_usize_dec_lt(v_i_1435_, v_sz_1434_);
if (v___x_1445_ == 0)
{
lean_object* v___x_1446_; 
v___x_1446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1446_, 0, v_b_1436_);
return v___x_1446_;
}
else
{
lean_object* v_a_1447_; lean_object* v_snd_1448_; lean_object* v_snd_1449_; lean_object* v_fst_1450_; lean_object* v___x_1452_; uint8_t v_isShared_1453_; uint8_t v_isSharedCheck_1494_; 
v_a_1447_ = lean_array_uget(v_as_1433_, v_i_1435_);
v_snd_1448_ = lean_ctor_get(v_a_1447_, 1);
lean_inc(v_snd_1448_);
v_snd_1449_ = lean_ctor_get(v_snd_1448_, 1);
lean_inc(v_snd_1449_);
v_fst_1450_ = lean_ctor_get(v_a_1447_, 0);
v_isSharedCheck_1494_ = !lean_is_exclusive(v_a_1447_);
if (v_isSharedCheck_1494_ == 0)
{
lean_object* v_unused_1495_; 
v_unused_1495_ = lean_ctor_get(v_a_1447_, 1);
lean_dec(v_unused_1495_);
v___x_1452_ = v_a_1447_;
v_isShared_1453_ = v_isSharedCheck_1494_;
goto v_resetjp_1451_;
}
else
{
lean_inc(v_fst_1450_);
lean_dec(v_a_1447_);
v___x_1452_ = lean_box(0);
v_isShared_1453_ = v_isSharedCheck_1494_;
goto v_resetjp_1451_;
}
v_resetjp_1451_:
{
lean_object* v_fst_1454_; lean_object* v___x_1456_; uint8_t v_isShared_1457_; uint8_t v_isSharedCheck_1492_; 
v_fst_1454_ = lean_ctor_get(v_snd_1448_, 0);
v_isSharedCheck_1492_ = !lean_is_exclusive(v_snd_1448_);
if (v_isSharedCheck_1492_ == 0)
{
lean_object* v_unused_1493_; 
v_unused_1493_ = lean_ctor_get(v_snd_1448_, 1);
lean_dec(v_unused_1493_);
v___x_1456_ = v_snd_1448_;
v_isShared_1457_ = v_isSharedCheck_1492_;
goto v_resetjp_1455_;
}
else
{
lean_inc(v_fst_1454_);
lean_dec(v_snd_1448_);
v___x_1456_ = lean_box(0);
v_isShared_1457_ = v_isSharedCheck_1492_;
goto v_resetjp_1455_;
}
v_resetjp_1455_:
{
lean_object* v_fst_1458_; lean_object* v_snd_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1491_; 
v_fst_1458_ = lean_ctor_get(v_snd_1449_, 0);
v_snd_1459_ = lean_ctor_get(v_snd_1449_, 1);
v_isSharedCheck_1491_ = !lean_is_exclusive(v_snd_1449_);
if (v_isSharedCheck_1491_ == 0)
{
v___x_1461_ = v_snd_1449_;
v_isShared_1462_ = v_isSharedCheck_1491_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_snd_1459_);
lean_inc(v_fst_1458_);
lean_dec(v_snd_1449_);
v___x_1461_ = lean_box(0);
v_isShared_1462_ = v_isSharedCheck_1491_;
goto v_resetjp_1460_;
}
v_resetjp_1460_:
{
lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; uint8_t v___x_1466_; 
v___x_1463_ = l_Lean_Linter_linter_constructorNameAsVariable;
v___x_1464_ = lean_box(0);
v___x_1465_ = lean_st_ref_get(v_val_1432_);
v___x_1466_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(v___x_1465_, v_fst_1450_);
lean_dec(v_fst_1450_);
lean_dec(v___x_1465_);
if (v___x_1466_ == 0)
{
lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1470_; 
v___x_1467_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__1);
v___x_1468_ = l_Lean_MessageData_ofName(v_fst_1458_);
lean_inc_ref(v___x_1468_);
if (v_isShared_1462_ == 0)
{
lean_ctor_set_tag(v___x_1461_, 8);
lean_ctor_set(v___x_1461_, 1, v___x_1468_);
lean_ctor_set(v___x_1461_, 0, v___x_1467_);
v___x_1470_ = v___x_1461_;
goto v_reusejp_1469_;
}
else
{
lean_object* v_reuseFailAlloc_1490_; 
v_reuseFailAlloc_1490_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1490_, 0, v___x_1467_);
lean_ctor_set(v_reuseFailAlloc_1490_, 1, v___x_1468_);
v___x_1470_ = v_reuseFailAlloc_1490_;
goto v_reusejp_1469_;
}
v_reusejp_1469_:
{
lean_object* v___x_1471_; lean_object* v___x_1473_; 
v___x_1471_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__3);
if (v_isShared_1457_ == 0)
{
lean_ctor_set_tag(v___x_1456_, 8);
lean_ctor_set(v___x_1456_, 1, v___x_1471_);
lean_ctor_set(v___x_1456_, 0, v___x_1470_);
v___x_1473_ = v___x_1456_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v___x_1470_);
lean_ctor_set(v_reuseFailAlloc_1489_, 1, v___x_1471_);
v___x_1473_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
lean_object* v___x_1474_; lean_object* v___x_1476_; 
v___x_1474_ = l_Lean_MessageData_ofName(v_snd_1459_);
lean_inc_ref(v___x_1474_);
if (v_isShared_1453_ == 0)
{
lean_ctor_set_tag(v___x_1452_, 8);
lean_ctor_set(v___x_1452_, 1, v___x_1474_);
lean_ctor_set(v___x_1452_, 0, v___x_1473_);
v___x_1476_ = v___x_1452_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1473_);
lean_ctor_set(v_reuseFailAlloc_1488_, 1, v___x_1474_);
v___x_1476_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___x_1477_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__5);
v___x_1478_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1476_);
lean_ctor_set(v___x_1478_, 1, v___x_1477_);
v___x_1479_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__7);
v___x_1480_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1479_);
lean_ctor_set(v___x_1480_, 1, v___x_1468_);
v___x_1481_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__9);
v___x_1482_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1480_);
lean_ctor_set(v___x_1482_, 1, v___x_1481_);
v___x_1483_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1482_);
lean_ctor_set(v___x_1483_, 1, v___x_1474_);
v___x_1484_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___closed__11);
v___x_1485_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1483_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
v___x_1486_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1486_, 0, v___x_1478_);
lean_ctor_set(v___x_1486_, 1, v___x_1485_);
v___x_1487_ = l_Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8(v___x_1463_, v_fst_1454_, v___x_1486_, v___y_1437_, v___y_1438_);
if (lean_ptr_tag(v___x_1487_) == 0)
{
lean_dec_ref_known(v___x_1487_, 1);
v_a_1441_ = v___x_1464_;
goto v___jp_1440_;
}
else
{
return v___x_1487_;
}
}
}
}
}
else
{
lean_del_object(v___x_1461_);
lean_dec(v_snd_1459_);
lean_dec(v_fst_1458_);
lean_del_object(v___x_1456_);
lean_dec(v_fst_1454_);
lean_del_object(v___x_1452_);
v_a_1441_ = v___x_1464_;
goto v___jp_1440_;
}
}
}
}
}
v___jp_1440_:
{
size_t v___x_1442_; size_t v___x_1443_; 
v___x_1442_ = ((size_t)1ULL);
v___x_1443_ = lean_usize_add(v_i_1435_, v___x_1442_);
v_i_1435_ = v___x_1443_;
v_b_1436_ = v_a_1441_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10___boxed(lean_object* v_val_1496_, lean_object* v_as_1497_, lean_object* v_sz_1498_, lean_object* v_i_1499_, lean_object* v_b_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
size_t v_sz_boxed_1504_; size_t v_i_boxed_1505_; lean_object* v_res_1506_; 
v_sz_boxed_1504_ = lean_unbox_usize(v_sz_1498_);
lean_dec(v_sz_1498_);
v_i_boxed_1505_ = lean_unbox_usize(v_i_1499_);
lean_dec(v_i_1499_);
v_res_1506_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10(v_val_1496_, v_as_1497_, v_sz_boxed_1504_, v_i_boxed_1505_, v_b_1500_, v___y_1501_, v___y_1502_);
lean_dec(v___y_1502_);
lean_dec_ref(v___y_1501_);
lean_dec_ref(v_as_1497_);
lean_dec(v_val_1496_);
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0(lean_object* v___y_1507_, lean_object* v___y_1508_){
_start:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v_scopes_1512_; lean_object* v___x_1513_; lean_object* v_opts_1514_; lean_object* v___x_1515_; 
v___x_1510_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1511_ = lean_st_ref_get(v___y_1508_);
v_scopes_1512_ = lean_ctor_get(v___x_1511_, 2);
lean_inc(v_scopes_1512_);
lean_dec(v___x_1511_);
v___x_1513_ = l_List_head_x21___redArg(v___x_1510_, v_scopes_1512_);
lean_dec(v_scopes_1512_);
v_opts_1514_ = lean_ctor_get(v___x_1513_, 1);
lean_inc_ref(v_opts_1514_);
lean_dec(v___x_1513_);
v___x_1515_ = l_Lean_Options_toLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__2___redArg(v_opts_1514_, v___y_1508_);
return v___x_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0___boxed(lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_){
_start:
{
lean_object* v_res_1519_; 
v_res_1519_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0(v___y_1516_, v___y_1517_);
lean_dec(v___y_1517_);
lean_dec_ref(v___y_1516_);
return v_res_1519_;
}
}
static lean_object* _init_l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1520_ = lean_box(0);
v___x_1521_ = lean_unsigned_to_nat(16u);
v___x_1522_ = lean_mk_array(v___x_1521_, v___x_1520_);
return v___x_1522_;
}
}
static lean_object* _init_l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1523_ = lean_obj_once(&l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0, &l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0_once, _init_l_Lean_Linter_constructorNameAsVariable___lam__1___closed__0);
v___x_1524_ = lean_unsigned_to_nat(0u);
v___x_1525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1524_);
lean_ctor_set(v___x_1525_, 1, v___x_1523_);
return v___x_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_constructorNameAsVariable___lam__1(lean_object* v___f_1526_, lean_object* v_cmdStx_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_){
_start:
{
lean_object* v___x_1531_; lean_object* v_a_1532_; lean_object* v___x_1534_; uint8_t v_isShared_1535_; uint8_t v_isSharedCheck_1606_; 
v___x_1531_ = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_constructorNameAsVariable_spec__0(v___y_1528_, v___y_1529_);
v_a_1532_ = lean_ctor_get(v___x_1531_, 0);
v_isSharedCheck_1606_ = !lean_is_exclusive(v___x_1531_);
if (v_isSharedCheck_1606_ == 0)
{
v___x_1534_ = v___x_1531_;
v_isShared_1535_ = v_isSharedCheck_1606_;
goto v_resetjp_1533_;
}
else
{
lean_inc(v_a_1532_);
lean_dec(v___x_1531_);
v___x_1534_ = lean_box(0);
v_isShared_1535_ = v_isSharedCheck_1606_;
goto v_resetjp_1533_;
}
v_resetjp_1533_:
{
lean_object* v___x_1536_; uint8_t v___x_1537_; 
v___x_1536_ = l_Lean_Linter_linter_constructorNameAsVariable;
v___x_1537_ = l_Lean_Linter_getLinterValue(v___x_1536_, v_a_1532_);
lean_dec(v_a_1532_);
if (v___x_1537_ == 0)
{
lean_object* v___x_1538_; lean_object* v___x_1540_; 
lean_dec_ref(v___f_1526_);
v___x_1538_ = lean_box(0);
if (v_isShared_1535_ == 0)
{
lean_ctor_set(v___x_1534_, 0, v___x_1538_);
v___x_1540_ = v___x_1534_;
goto v_reusejp_1539_;
}
else
{
lean_object* v_reuseFailAlloc_1541_; 
v_reuseFailAlloc_1541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1541_, 0, v___x_1538_);
v___x_1540_ = v_reuseFailAlloc_1541_;
goto v_reusejp_1539_;
}
v_reusejp_1539_:
{
return v___x_1540_;
}
}
else
{
uint8_t v___x_1542_; lean_object* v___x_1543_; 
v___x_1542_ = 0;
v___x_1543_ = l_Lean_Syntax_getRange_x3f(v_cmdStx_1527_, v___x_1542_);
if (lean_obj_tag(v___x_1543_) == 1)
{
lean_object* v_val_1544_; lean_object* v___x_1545_; lean_object* v_infoState_1546_; lean_object* v_trees_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; size_t v_sz_1554_; size_t v___x_1555_; lean_object* v___x_1556_; 
lean_del_object(v___x_1534_);
v_val_1544_ = lean_ctor_get(v___x_1543_, 0);
lean_inc(v_val_1544_);
lean_dec_ref_known(v___x_1543_, 1);
v___x_1545_ = lean_st_ref_get(v___y_1529_);
v_infoState_1546_ = lean_ctor_get(v___x_1545_, 8);
lean_inc_ref(v_infoState_1546_);
lean_dec(v___x_1545_);
v_trees_1547_ = lean_ctor_get(v_infoState_1546_, 2);
lean_inc_ref(v_trees_1547_);
lean_dec_ref(v_infoState_1546_);
v___x_1548_ = l_Lean_PersistentArray_toArray___redArg(v_trees_1547_);
lean_dec_ref(v_trees_1547_);
v___x_1549_ = lean_unsigned_to_nat(0u);
v___x_1550_ = lean_obj_once(&l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1, &l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1_once, _init_l_Lean_Linter_constructorNameAsVariable___lam__1___closed__1);
v___x_1551_ = lean_st_mk_ref(v___x_1550_);
v___x_1552_ = lean_st_mk_ref(v___x_1550_);
v___x_1553_ = lean_box(0);
v_sz_1554_ = lean_array_size(v___x_1548_);
v___x_1555_ = ((size_t)0ULL);
lean_inc(v___x_1552_);
lean_inc(v___x_1551_);
v___x_1556_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__9(v___x_1537_, v___x_1551_, v_val_1544_, v___x_1552_, v___x_1548_, v_sz_1554_, v___x_1555_, v___x_1553_, v___y_1528_, v___y_1529_);
lean_dec_ref(v___x_1548_);
if (lean_ptr_tag(v___x_1556_) == 0)
{
lean_object* v___x_1557_; lean_object* v___y_1559_; lean_object* v___y_1571_; lean_object* v___y_1572_; lean_object* v___y_1573_; lean_object* v___y_1574_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1585_; lean_object* v___y_1586_; lean_object* v___y_1589_; lean_object* v_size_1595_; lean_object* v_buckets_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; uint8_t v___x_1599_; 
lean_dec_ref_known(v___x_1556_, 1);
v___x_1557_ = lean_st_ref_get(v___x_1551_);
lean_dec(v___x_1551_);
v_size_1595_ = lean_ctor_get(v___x_1557_, 0);
lean_inc(v_size_1595_);
v_buckets_1596_ = lean_ctor_get(v___x_1557_, 1);
lean_inc_ref(v_buckets_1596_);
lean_dec(v___x_1557_);
v___x_1597_ = lean_mk_empty_array_with_capacity(v_size_1595_);
lean_dec(v_size_1595_);
v___x_1598_ = lean_array_get_size(v_buckets_1596_);
v___x_1599_ = lean_nat_dec_lt(v___x_1549_, v___x_1598_);
if (v___x_1599_ == 0)
{
lean_dec_ref(v_buckets_1596_);
v___y_1589_ = v___x_1597_;
goto v___jp_1588_;
}
else
{
size_t v___x_1600_; lean_object* v___x_1601_; 
v___x_1600_ = lean_usize_of_nat(v___x_1598_);
v___x_1601_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Linter_constructorNameAsVariable_spec__13(v_buckets_1596_, v___x_1555_, v___x_1600_, v___x_1597_);
lean_dec_ref(v_buckets_1596_);
v___y_1589_ = v___x_1601_;
goto v___jp_1588_;
}
v___jp_1558_:
{
size_t v_sz_1560_; lean_object* v___x_1561_; 
v_sz_1560_ = lean_array_size(v___y_1559_);
v___x_1561_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Linter_constructorNameAsVariable_spec__10(v___x_1552_, v___y_1559_, v_sz_1560_, v___x_1555_, v___x_1553_, v___y_1528_, v___y_1529_);
lean_dec_ref(v___y_1559_);
lean_dec(v___x_1552_);
if (lean_ptr_tag(v___x_1561_) == 0)
{
lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1568_; 
v_isSharedCheck_1568_ = !lean_is_exclusive(v___x_1561_);
if (v_isSharedCheck_1568_ == 0)
{
lean_object* v_unused_1569_; 
v_unused_1569_ = lean_ctor_get(v___x_1561_, 0);
lean_dec(v_unused_1569_);
v___x_1563_ = v___x_1561_;
v_isShared_1564_ = v_isSharedCheck_1568_;
goto v_resetjp_1562_;
}
else
{
lean_dec(v___x_1561_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1568_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
lean_object* v___x_1566_; 
if (v_isShared_1564_ == 0)
{
lean_ctor_set(v___x_1563_, 0, v___x_1553_);
v___x_1566_ = v___x_1563_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1567_; 
v_reuseFailAlloc_1567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1567_, 0, v___x_1553_);
v___x_1566_ = v_reuseFailAlloc_1567_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
return v___x_1566_;
}
}
}
else
{
return v___x_1561_;
}
}
v___jp_1570_:
{
size_t v___x_1575_; lean_object* v___x_1576_; uint8_t v___x_1577_; 
v___x_1575_ = lean_usize_of_nat(v___y_1573_);
v___x_1576_ = lean_usize_to_nat(v___x_1575_);
v___x_1577_ = lean_nat_dec_eq(v___x_1576_, v___y_1573_);
lean_dec(v___x_1576_);
if (v___x_1577_ == 0)
{
lean_object* v___x_1578_; 
v___x_1578_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1526_, v___y_1573_, v___y_1571_, v___y_1572_, v___y_1574_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1574_);
lean_dec(v___y_1573_);
v___y_1559_ = v___x_1578_;
goto v___jp_1558_;
}
else
{
size_t v_lo_1579_; size_t v_hi_1580_; lean_object* v___x_1581_; 
lean_dec(v___y_1573_);
lean_dec_ref(v___f_1526_);
v_lo_1579_ = lean_usize_of_nat(v___y_1572_);
lean_dec(v___y_1572_);
v_hi_1580_ = lean_usize_of_nat(v___y_1574_);
lean_dec(v___y_1574_);
v___x_1581_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(v___y_1571_, v_lo_1579_, v_hi_1580_, v_lo_1579_, v_lo_1579_);
v___y_1559_ = v___x_1581_;
goto v___jp_1558_;
}
}
v___jp_1582_:
{
uint8_t v___x_1587_; 
v___x_1587_ = lean_nat_dec_le(v___y_1586_, v___y_1584_);
if (v___x_1587_ == 0)
{
lean_dec(v___y_1584_);
lean_inc(v___y_1586_);
v___y_1571_ = v___y_1583_;
v___y_1572_ = v___y_1586_;
v___y_1573_ = v___y_1585_;
v___y_1574_ = v___y_1586_;
goto v___jp_1570_;
}
else
{
v___y_1571_ = v___y_1583_;
v___y_1572_ = v___y_1586_;
v___y_1573_ = v___y_1585_;
v___y_1574_ = v___y_1584_;
goto v___jp_1570_;
}
}
v___jp_1588_:
{
lean_object* v___x_1590_; uint8_t v___x_1591_; 
v___x_1590_ = lean_array_get_size(v___y_1589_);
v___x_1591_ = lean_nat_dec_eq(v___x_1590_, v___x_1549_);
if (v___x_1591_ == 0)
{
lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v___x_1594_; 
v___x_1592_ = lean_unsigned_to_nat(1u);
v___x_1593_ = lean_nat_sub(v___x_1590_, v___x_1592_);
v___x_1594_ = lean_nat_dec_le(v___x_1549_, v___x_1593_);
if (v___x_1594_ == 0)
{
lean_inc(v___x_1593_);
v___y_1583_ = v___y_1589_;
v___y_1584_ = v___x_1593_;
v___y_1585_ = v___x_1590_;
v___y_1586_ = v___x_1593_;
goto v___jp_1582_;
}
else
{
v___y_1583_ = v___y_1589_;
v___y_1584_ = v___x_1593_;
v___y_1585_ = v___x_1590_;
v___y_1586_ = v___x_1549_;
goto v___jp_1582_;
}
}
else
{
lean_dec_ref(v___f_1526_);
v___y_1559_ = v___y_1589_;
goto v___jp_1558_;
}
}
}
else
{
lean_dec(v___x_1552_);
lean_dec(v___x_1551_);
lean_dec_ref(v___f_1526_);
return v___x_1556_;
}
}
else
{
lean_object* v___x_1602_; lean_object* v___x_1604_; 
lean_dec(v___x_1543_);
lean_dec_ref(v___f_1526_);
v___x_1602_ = lean_box(0);
if (v_isShared_1535_ == 0)
{
lean_ctor_set(v___x_1534_, 0, v___x_1602_);
v___x_1604_ = v___x_1534_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1605_; 
v_reuseFailAlloc_1605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1605_, 0, v___x_1602_);
v___x_1604_ = v_reuseFailAlloc_1605_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
return v___x_1604_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_constructorNameAsVariable___lam__1___boxed(lean_object* v___f_1607_, lean_object* v_cmdStx_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_){
_start:
{
lean_object* v_res_1612_; 
v_res_1612_ = l_Lean_Linter_constructorNameAsVariable___lam__1(v___f_1607_, v_cmdStx_1608_, v___y_1609_, v___y_1610_);
lean_dec(v___y_1610_);
lean_dec_ref(v___y_1609_);
lean_dec(v_cmdStx_1608_);
return v_res_1612_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1(lean_object* v_00_u03b2_1624_, lean_object* v_m_1625_, lean_object* v_a_1626_){
_start:
{
uint8_t v___x_1627_; 
v___x_1627_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___redArg(v_m_1625_, v_a_1626_);
return v___x_1627_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1___boxed(lean_object* v_00_u03b2_1628_, lean_object* v_m_1629_, lean_object* v_a_1630_){
_start:
{
uint8_t v_res_1631_; lean_object* v_r_1632_; 
v_res_1631_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1(v_00_u03b2_1628_, v_m_1629_, v_a_1630_);
lean_dec_ref(v_a_1630_);
lean_dec_ref(v_m_1629_);
v_r_1632_ = lean_box(v_res_1631_);
return v_r_1632_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3(lean_object* v_00_u03b2_1633_, lean_object* v_m_1634_, lean_object* v_a_1635_, lean_object* v_b_1636_){
_start:
{
lean_object* v___x_1637_; 
v___x_1637_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3___redArg(v_m_1634_, v_a_1635_, v_b_1636_);
return v___x_1637_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5(lean_object* v_str_1638_, lean_object* v_val_1639_, lean_object* v_info_1640_, lean_object* v___x_1641_, lean_object* v_val_1642_, uint8_t v___x_1643_, lean_object* v_as_1644_, lean_object* v_as_x27_1645_, lean_object* v_b_1646_, lean_object* v_a_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_){
_start:
{
lean_object* v___x_1651_; 
v___x_1651_ = l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___redArg(v_str_1638_, v_val_1639_, v_info_1640_, v___x_1641_, v_val_1642_, v___x_1643_, v_as_x27_1645_, v_b_1646_, v___y_1649_);
return v___x_1651_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5___boxed(lean_object* v_str_1652_, lean_object* v_val_1653_, lean_object* v_info_1654_, lean_object* v___x_1655_, lean_object* v_val_1656_, lean_object* v___x_1657_, lean_object* v_as_1658_, lean_object* v_as_x27_1659_, lean_object* v_b_1660_, lean_object* v_a_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_){
_start:
{
uint8_t v___x_21540__boxed_1665_; lean_object* v_res_1666_; 
v___x_21540__boxed_1665_ = lean_unbox(v___x_1657_);
v_res_1666_ = l_List_forIn_x27_loop___at___00Lean_Linter_constructorNameAsVariable_spec__5(v_str_1652_, v_val_1653_, v_info_1654_, v___x_1655_, v_val_1656_, v___x_21540__boxed_1665_, v_as_1658_, v_as_x27_1659_, v_b_1660_, v_a_1661_, v___y_1662_, v___y_1663_);
lean_dec(v___y_1663_);
lean_dec_ref(v___y_1662_);
lean_dec(v_as_x27_1659_);
lean_dec(v_as_1658_);
lean_dec_ref(v_info_1654_);
lean_dec(v_val_1653_);
lean_dec_ref(v_str_1652_);
return v_res_1666_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6(lean_object* v_00_u03b2_1667_, lean_object* v_m_1668_, lean_object* v_a_1669_, lean_object* v_b_1670_){
_start:
{
lean_object* v___x_1671_; 
v___x_1671_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Linter_constructorNameAsVariable_spec__6___redArg(v_m_1668_, v_a_1669_, v_b_1670_);
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11(lean_object* v_n_1672_, lean_object* v_as_1673_, size_t v_lo_1674_, size_t v_hi_1675_, size_t v_i_1676_, size_t v_k_1677_, lean_object* v_hli_1678_, lean_object* v_hik_1679_, lean_object* v_hkh_1680_, lean_object* v_hhn_1681_){
_start:
{
lean_object* v___x_1682_; 
v___x_1682_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___redArg(v_as_1673_, v_lo_1674_, v_hi_1675_, v_i_1676_, v_k_1677_);
return v___x_1682_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11___boxed(lean_object* v_n_1683_, lean_object* v_as_1684_, lean_object* v_lo_1685_, lean_object* v_hi_1686_, lean_object* v_i_1687_, lean_object* v_k_1688_, lean_object* v_hli_1689_, lean_object* v_hik_1690_, lean_object* v_hkh_1691_, lean_object* v_hhn_1692_){
_start:
{
size_t v_lo_boxed_1693_; size_t v_hi_boxed_1694_; size_t v_i_boxed_1695_; size_t v_k_boxed_1696_; lean_object* v_res_1697_; 
v_lo_boxed_1693_ = lean_unbox_usize(v_lo_1685_);
lean_dec(v_lo_1685_);
v_hi_boxed_1694_ = lean_unbox_usize(v_hi_1686_);
lean_dec(v_hi_1686_);
v_i_boxed_1695_ = lean_unbox_usize(v_i_1687_);
lean_dec(v_i_1687_);
v_k_boxed_1696_ = lean_unbox_usize(v_k_1688_);
lean_dec(v_k_1688_);
v_res_1697_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Linter_constructorNameAsVariable_spec__11(v_n_1683_, v_as_1684_, v_lo_boxed_1693_, v_hi_boxed_1694_, v_i_boxed_1695_, v_k_boxed_1696_, v_hli_1689_, v_hik_1690_, v_hkh_1691_, v_hhn_1692_);
lean_dec(v_n_1683_);
return v_res_1697_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1(lean_object* v_00_u03b2_1698_, lean_object* v_a_1699_, lean_object* v_x_1700_){
_start:
{
uint8_t v___x_1701_; 
v___x_1701_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___redArg(v_a_1699_, v_x_1700_);
return v___x_1701_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1702_, lean_object* v_a_1703_, lean_object* v_x_1704_){
_start:
{
uint8_t v_res_1705_; lean_object* v_r_1706_; 
v_res_1705_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Linter_constructorNameAsVariable_spec__1_spec__1(v_00_u03b2_1702_, v_a_1703_, v_x_1704_);
lean_dec(v_x_1704_);
lean_dec_ref(v_a_1703_);
v_r_1706_ = lean_box(v_res_1705_);
return v_r_1706_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4(lean_object* v_00_u03b2_1707_, lean_object* v_data_1708_){
_start:
{
lean_object* v___x_1709_; 
v___x_1709_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4___redArg(v_data_1708_);
return v___x_1709_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5(lean_object* v_00_u03b2_1710_, lean_object* v_a_1711_, lean_object* v_b_1712_, lean_object* v_x_1713_){
_start:
{
lean_object* v___x_1714_; 
v___x_1714_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__5___redArg(v_a_1711_, v_b_1712_, v_x_1713_);
return v___x_1714_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_1715_, lean_object* v_i_1716_, lean_object* v_source_1717_, lean_object* v_target_1718_){
_start:
{
lean_object* v___x_1719_; 
v___x_1719_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6___redArg(v_i_1716_, v_source_1717_, v_target_1718_);
return v___x_1719_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27(lean_object* v_msgData_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_){
_start:
{
lean_object* v___x_1724_; 
v___x_1724_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___redArg(v_msgData_1720_, v___y_1722_);
return v___x_1724_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27___boxed(lean_object* v_msgData_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_){
_start:
{
lean_object* v_res_1729_; 
v_res_1729_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_constructorNameAsVariable_spec__8_spec__13_spec__18_spec__27(v_msgData_1725_, v___y_1726_, v___y_1727_);
lean_dec(v___y_1727_);
lean_dec_ref(v___y_1726_);
return v_res_1729_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17(lean_object* v_00_u03b2_1730_, lean_object* v_x_1731_, lean_object* v_x_1732_){
_start:
{
lean_object* v___x_1733_; 
v___x_1733_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Linter_constructorNameAsVariable_spec__3_spec__4_spec__6_spec__17___redArg(v_x_1731_, v_x_1732_);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1735_; lean_object* v___x_1736_; 
v___x_1735_ = ((lean_object*)(l_Lean_Linter_constructorNameAsVariable));
v___x_1736_ = l_Lean_Elab_Command_addLinter(v___x_1735_);
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2____boxed(lean_object* v_a_1737_){
_start:
{
lean_object* v_res_1738_; 
v_res_1738_ = l___private_Lean_Linter_ConstructorAsVariable_0__Lean_Linter_initFn_00___x40_Lean_Linter_ConstructorAsVariable_3137021433____hygCtx___hyg_2_();
return v_res_1738_;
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
