// Lean compiler output
// Module: Lean.Linter.Coe
// Imports: public import Lean.Elab.Command public import Lean.Elab.InfoTree.Util import Lean.Linter.Init import all Lean.Elab.Term.TermElabM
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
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
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
extern lean_object* l_Lean_Linter_linterMessageTag;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Command_getScope___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
extern lean_object* l_Lean_Elab_Term_instImpl_00___x40_Lean_Elab_Term_TermElabM_2377040249____hygCtx___hyg_9_;
lean_object* l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_instInhabitedDeprecationEntry_default;
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_deprecatedAttr;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Name_getRoot(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_addLinter(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__0_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__0_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__0_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__1_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "deprecatedCoercions"};
static const lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__1_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__1_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__2_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__0_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__2_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__2_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__1_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(225, 120, 31, 12, 27, 111, 143, 243)}};
static const lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__2_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__2_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__3_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "Validate that no deprecated coercions are used."};
static const lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__3_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__3_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__4_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__3_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__4_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__4_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__5_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__5_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__5_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__6_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linter"};
static const lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__6_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__6_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__7_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Coe"};
static const lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__7_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__7_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__8_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__5_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__8_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__8_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__6_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__8_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__8_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__7_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(104, 245, 251, 188, 163, 69, 36, 187)}};
static const lean_ctor_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__8_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__8_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__0_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(21, 194, 173, 54, 161, 152, 189, 121)}};
static const lean_ctor_object l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__8_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__8_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__1_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(154, 196, 227, 214, 191, 242, 190, 69)}};
static const lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__8_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__8_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_Coe_linter_deprecatedCoercions;
LEAN_EXPORT lean_object* l_Lean_Linter_Coe_shouldWarnOnDeprecatedCoercions___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_Coe_shouldWarnOnDeprecatedCoercions___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_Coe_shouldWarnOnDeprecatedCoercions___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_Coe_shouldWarnOnDeprecatedCoercions(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_Coe_coercionsBannedInCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optionCoe"};
static const lean_object* l_Lean_Linter_Coe_coercionsBannedInCore___closed__0 = (const lean_object*)&l_Lean_Linter_Coe_coercionsBannedInCore___closed__0_value;
static const lean_ctor_object l_Lean_Linter_Coe_coercionsBannedInCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_Coe_coercionsBannedInCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(194, 177, 38, 83, 111, 228, 202, 47)}};
static const lean_object* l_Lean_Linter_Coe_coercionsBannedInCore___closed__1 = (const lean_object*)&l_Lean_Linter_Coe_coercionsBannedInCore___closed__1_value;
static const lean_string_object l_Lean_Linter_Coe_coercionsBannedInCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "instCoeSubarrayArray"};
static const lean_object* l_Lean_Linter_Coe_coercionsBannedInCore___closed__2 = (const lean_object*)&l_Lean_Linter_Coe_coercionsBannedInCore___closed__2_value;
static const lean_ctor_object l_Lean_Linter_Coe_coercionsBannedInCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_Coe_coercionsBannedInCore___closed__2_value),LEAN_SCALAR_PTR_LITERAL(110, 140, 157, 8, 27, 14, 210, 57)}};
static const lean_object* l_Lean_Linter_Coe_coercionsBannedInCore___closed__3 = (const lean_object*)&l_Lean_Linter_Coe_coercionsBannedInCore___closed__3_value;
static const lean_array_object l_Lean_Linter_Coe_coercionsBannedInCore___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l_Lean_Linter_Coe_coercionsBannedInCore___closed__1_value),((lean_object*)&l_Lean_Linter_Coe_coercionsBannedInCore___closed__3_value)}};
static const lean_object* l_Lean_Linter_Coe_coercionsBannedInCore___closed__4 = (const lean_object*)&l_Lean_Linter_Coe_coercionsBannedInCore___closed__4_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_Coe_coercionsBannedInCore = (const lean_object*)&l_Lean_Linter_Coe_coercionsBannedInCore___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Linter_Coe_coeLinter_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Linter_Coe_coeLinter_spec__6___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__9___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___lam__0___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4_spec__5(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "deprecatedAttr"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__0_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__5_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__6_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__1_value_aux_1),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 246, 23, 143, 159, 138, 155, 162)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "This term uses the deprecated coercion `"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__2_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__3;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__4_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__5;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "This term uses the coercion `"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__6 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__6_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__7;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "`, which is banned in Lean's core library."};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__8 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__8_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__9;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "elab"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__10 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__10_value;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "linterCoe"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__11 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__11_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 173, 243, 24, 185, 201, 144)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__12_value_aux_0),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__11_value),LEAN_SCALAR_PTR_LITERAL(185, 49, 173, 29, 145, 193, 214, 13)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__12 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__12_value;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Init"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__13 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__13_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__13_value),LEAN_SCALAR_PTR_LITERAL(152, 102, 12, 179, 200, 220, 30, 26)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__14 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__14_value;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__15 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__15_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__15_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__16 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__16_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__16_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__17 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__17_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__14_value),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__17_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__18 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__18_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_instMonadCommandElabM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Command_instMonadCommandElabM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "unexpected context-free info tree node"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__2 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__2_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "_private.Lean.Elab.InfoTree.Util.0.Lean.Elab.InfoTree.visitM'.go"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__1 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__1_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Elab.InfoTree.Util"};
static const lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__0 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__3;
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__0___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21_spec__24___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21_spec__24___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21_spec__24___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21_spec__24(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__20(lean_object*, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_Coe_coeLinter___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_Coe_coeLinter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Linter_Coe_coeLinter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_Coe_coeLinter___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Linter_Coe_coeLinter___closed__0 = (const lean_object*)&l_Lean_Linter_Coe_coeLinter___closed__0_value;
static const lean_string_object l_Lean_Linter_Coe_coeLinter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "coeLinter"};
static const lean_object* l_Lean_Linter_Coe_coeLinter___closed__1 = (const lean_object*)&l_Lean_Linter_Coe_coeLinter___closed__1_value;
static const lean_ctor_object l_Lean_Linter_Coe_coeLinter___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__5_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Linter_Coe_coeLinter___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_Coe_coeLinter___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__6_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l_Lean_Linter_Coe_coeLinter___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_Coe_coeLinter___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__7_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(104, 245, 251, 188, 163, 69, 36, 187)}};
static const lean_ctor_object l_Lean_Linter_Coe_coeLinter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_Coe_coeLinter___closed__2_value_aux_2),((lean_object*)&l_Lean_Linter_Coe_coeLinter___closed__1_value),LEAN_SCALAR_PTR_LITERAL(235, 112, 251, 217, 194, 245, 186, 89)}};
static const lean_object* l_Lean_Linter_Coe_coeLinter___closed__2 = (const lean_object*)&l_Lean_Linter_Coe_coeLinter___closed__2_value;
static const lean_ctor_object l_Lean_Linter_Coe_coeLinter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Linter_Coe_coeLinter___closed__0_value),((lean_object*)&l_Lean_Linter_Coe_coeLinter___closed__2_value)}};
static const lean_object* l_Lean_Linter_Coe_coeLinter___closed__3 = (const lean_object*)&l_Lean_Linter_Coe_coeLinter___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_Coe_coeLinter = (const lean_object*)&l_Lean_Linter_Coe_coeLinter___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_650813316____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_650813316____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_42_ = ((lean_object*)(l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__2_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_));
v___x_43_ = ((lean_object*)(l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__4_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_));
v___x_44_ = ((lean_object*)(l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn___closed__8_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4__spec__0(v___x_42_, v___x_43_, v___x_44_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4____boxed(lean_object* v_a_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4_();
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_Coe_shouldWarnOnDeprecatedCoercions___redArg___lam__0(lean_object* v_toPure_49_, lean_object* v_____do__lift_50_){
_start:
{
lean_object* v___x_51_; lean_object* v_name_52_; lean_object* v_map_53_; uint8_t v___x_54_; lean_object* v___x_55_; 
v___x_51_ = l_Lean_Linter_Coe_linter_deprecatedCoercions;
v_name_52_ = lean_ctor_get(v___x_51_, 0);
v_map_53_ = lean_ctor_get(v_____do__lift_50_, 0);
v___x_54_ = 1;
v___x_55_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_53_, v_name_52_);
if (!lean_is_scalar(v___x_55_))
{
lean_object* v_val_58_; 
v_val_58_ = lean_ctor_get(v___x_55_, 0);
lean_inc(v_val_58_);
lean_dec_ref_known(v___x_55_, 1);
if (lean_obj_tag(v_val_58_) == 1)
{
uint8_t v_v_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v_v_59_ = lean_ctor_get_uint8(v_val_58_, 0);
lean_dec_ref_known(v_val_58_, 0);
v___x_60_ = lean_box(v_v_59_);
v___x_61_ = lean_apply_2(v_toPure_49_, lean_box(0), v___x_60_);
return v___x_61_;
}
else
{
lean_object* v___x_62_; lean_object* v___x_63_; 
lean_dec(v_val_58_);
v___x_62_ = lean_box(v___x_54_);
v___x_63_ = lean_apply_2(v_toPure_49_, lean_box(0), v___x_62_);
return v___x_63_;
}
}
else
{
lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_56_ = lean_box(v___x_54_);
v___x_57_ = lean_apply_2(v_toPure_49_, lean_box(0), v___x_56_);
return v___x_57_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_Coe_shouldWarnOnDeprecatedCoercions___redArg___lam__0___boxed(lean_object* v_toPure_64_, lean_object* v_____do__lift_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l_Lean_Linter_Coe_shouldWarnOnDeprecatedCoercions___redArg___lam__0(v_toPure_64_, v_____do__lift_65_);
lean_dec_ref(v_____do__lift_65_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_Coe_shouldWarnOnDeprecatedCoercions___redArg(lean_object* v_inst_67_, lean_object* v_inst_68_){
_start:
{
lean_object* v_toApplicative_69_; lean_object* v_toBind_70_; lean_object* v_getOptions_71_; lean_object* v_toPure_72_; lean_object* v___f_73_; lean_object* v___x_74_; 
v_toApplicative_69_ = lean_ctor_get(v_inst_67_, 0);
lean_inc_ref(v_toApplicative_69_);
v_toBind_70_ = lean_ctor_get(v_inst_67_, 1);
lean_inc(v_toBind_70_);
lean_dec_ref(v_inst_67_);
v_getOptions_71_ = lean_ctor_get(v_inst_68_, 0);
lean_inc(v_getOptions_71_);
lean_dec_ref(v_inst_68_);
v_toPure_72_ = lean_ctor_get(v_toApplicative_69_, 1);
lean_inc(v_toPure_72_);
lean_dec_ref(v_toApplicative_69_);
v___f_73_ = lean_alloc_closure((void*)(l_Lean_Linter_Coe_shouldWarnOnDeprecatedCoercions___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_73_, 0, v_toPure_72_);
v___x_74_ = lean_apply_4(v_toBind_70_, lean_box(0), lean_box(0), v_getOptions_71_, v___f_73_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_Coe_shouldWarnOnDeprecatedCoercions(lean_object* v_m_75_, lean_object* v_inst_76_, lean_object* v_inst_77_){
_start:
{
lean_object* v___x_78_; 
v___x_78_ = l_Lean_Linter_Coe_shouldWarnOnDeprecatedCoercions___redArg(v_inst_76_, v_inst_77_);
return v___x_78_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0___redArg(lean_object* v___y_92_){
_start:
{
lean_object* v___x_94_; lean_object* v_env_95_; lean_object* v___x_96_; lean_object* v_mainModule_97_; uint8_t v_tag_98_; 
v___x_94_ = lean_st_ref_get(v___y_92_);
v_env_95_ = lean_ctor_get(v___x_94_, 0);
lean_inc_ref(v_env_95_);
lean_dec(v___x_94_);
v___x_96_ = l_Lean_Environment_header(v_env_95_);
lean_dec_ref(v_env_95_);
v_mainModule_97_ = lean_ctor_get(v___x_96_, 0);
lean_inc(v_mainModule_97_);
lean_dec_ref(v___x_96_);
v_tag_98_ = 0;
struct lean_results_1 _res = {v_mainModule_97_, v_tag_98_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0___redArg___boxed(lean_object* v___y_99_, lean_object* v___y_100_){
_start:
{
lean_object* v_res_101_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0___redArg(v___y_99_);
v_res_101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_101_, 0, _res.v0);
}
lean_dec(v___y_99_);
return v_res_101_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0(lean_object* v___y_102_, lean_object* v___y_103_){
_start:
{
return l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0___redArg(v___y_103_);
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0___boxed(lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
lean_object* v_res_110_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0(v___y_107_, v___y_108_);
v_res_110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_110_, 0, _res.v0);
}
lean_dec(v___y_108_);
lean_dec_ref(v___y_107_);
return v_res_110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2___redArg(lean_object* v___y_111_){
_start:
{
lean_object* v___x_113_; lean_object* v_infoState_114_; lean_object* v_trees_115_; uint8_t v_tag_116_; 
v___x_113_ = lean_st_ref_get(v___y_111_);
v_infoState_114_ = lean_ctor_get(v___x_113_, 8);
lean_inc_ref(v_infoState_114_);
lean_dec(v___x_113_);
v_trees_115_ = lean_ctor_get(v_infoState_114_, 2);
lean_inc_ref(v_trees_115_);
lean_dec_ref(v_infoState_114_);
v_tag_116_ = 0;
struct lean_results_1 _res = {v_trees_115_, v_tag_116_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2___redArg___boxed(lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
lean_object* v_res_119_; 
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2___redArg(v___y_117_);
v_res_119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_119_, 0, _res.v0);
}
lean_dec(v___y_117_);
return v_res_119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2(lean_object* v___y_120_, lean_object* v___y_121_){
_start:
{
return l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2___redArg(v___y_121_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2___boxed(lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
lean_object* v_res_128_; 
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2(v___y_125_, v___y_126_);
v_res_128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_128_, 0, _res.v0);
}
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
return v_res_128_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Linter_Coe_coeLinter_spec__6(lean_object* v_a_129_, lean_object* v_x_130_){
_start:
{
if (!lean_is_scalar(v_x_130_))
{
lean_object* v_head_132_; lean_object* v_tail_133_; uint8_t v___x_134_; 
v_head_132_ = lean_ctor_get(v_x_130_, 0);
v_tail_133_ = lean_ctor_get(v_x_130_, 1);
v___x_134_ = lean_name_eq(v_a_129_, v_head_132_);
if (v___x_134_ == 0)
{
v_x_130_ = v_tail_133_;
goto _start;
}
else
{
return v___x_134_;
}
}
else
{
uint8_t v___x_131_; 
v___x_131_ = 0;
return v___x_131_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Linter_Coe_coeLinter_spec__6___boxed(lean_object* v_a_136_, lean_object* v_x_137_){
_start:
{
uint8_t v_res_138_; lean_object* v_r_139_; 
v_res_138_ = l_List_elem___at___00Lean_Linter_Coe_coeLinter_spec__6(v_a_136_, v_x_137_);
lean_dec(v_x_137_);
lean_dec(v_a_136_);
v_r_139_ = lean_box(v_res_138_);
return v_r_139_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_140_; 
v___x_140_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_140_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_141_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__0);
v___x_142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
return v___x_142_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__2(void){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_143_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__1);
v___x_144_ = lean_unsigned_to_nat(0u);
v___x_145_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_145_, 0, v___x_144_);
lean_ctor_set(v___x_145_, 1, v___x_144_);
lean_ctor_set(v___x_145_, 2, v___x_144_);
lean_ctor_set(v___x_145_, 3, v___x_144_);
lean_ctor_set(v___x_145_, 4, v___x_143_);
lean_ctor_set(v___x_145_, 5, v___x_143_);
lean_ctor_set(v___x_145_, 6, v___x_143_);
lean_ctor_set(v___x_145_, 7, v___x_143_);
lean_ctor_set(v___x_145_, 8, v___x_143_);
lean_ctor_set(v___x_145_, 9, v___x_143_);
lean_ctor_set(v___x_145_, 10, v___x_143_);
return v___x_145_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_146_ = lean_unsigned_to_nat(32u);
v___x_147_ = lean_mk_empty_array_with_capacity(v___x_146_);
v___x_148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_148_, 0, v___x_147_);
return v___x_148_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__4(void){
_start:
{
size_t v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_149_ = ((size_t)5ULL);
v___x_150_ = lean_unsigned_to_nat(0u);
v___x_151_ = lean_unsigned_to_nat(32u);
v___x_152_ = lean_mk_empty_array_with_capacity(v___x_151_);
v___x_153_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__3);
v___x_154_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_154_, 0, v___x_153_);
lean_ctor_set(v___x_154_, 1, v___x_152_);
lean_ctor_set(v___x_154_, 2, v___x_150_);
lean_ctor_set(v___x_154_, 3, v___x_150_);
lean_ctor_set_usize(v___x_154_, 4, v___x_149_);
return v___x_154_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__5(void){
_start:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_155_ = lean_box(1);
v___x_156_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__4);
v___x_157_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__1);
v___x_158_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_158_, 0, v___x_157_);
lean_ctor_set(v___x_158_, 1, v___x_156_);
lean_ctor_set(v___x_158_, 2, v___x_155_);
return v___x_158_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg(lean_object* v_msgData_159_, lean_object* v___y_160_){
_start:
{
lean_object* v___x_162_; lean_object* v_env_163_; uint8_t v___x_164_; lean_object* v_env_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v_scopes_168_; lean_object* v___x_169_; lean_object* v_opts_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v_tag_175_; 
v___x_162_ = lean_st_ref_get(v___y_160_);
v_env_163_ = lean_ctor_get(v___x_162_, 0);
lean_inc_ref(v_env_163_);
lean_dec(v___x_162_);
v___x_164_ = 0;
v_env_165_ = l_Lean_Environment_setRecordingDeps(v_env_163_, v___x_164_);
v___x_166_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_167_ = lean_st_ref_get(v___y_160_);
v_scopes_168_ = lean_ctor_get(v___x_167_, 2);
lean_inc(v_scopes_168_);
lean_dec(v___x_167_);
v___x_169_ = l_List_head_x21___redArg(v___x_166_, v_scopes_168_);
lean_dec(v_scopes_168_);
v_opts_170_ = lean_ctor_get(v___x_169_, 1);
lean_inc_ref(v_opts_170_);
lean_dec(v___x_169_);
v___x_171_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__2);
v___x_172_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___closed__5);
v___x_173_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_173_, 0, v_env_165_);
lean_ctor_set(v___x_173_, 1, v___x_171_);
lean_ctor_set(v___x_173_, 2, v___x_172_);
lean_ctor_set(v___x_173_, 3, v_opts_170_);
v___x_174_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_174_, 0, v___x_173_);
lean_ctor_set(v___x_174_, 1, v_msgData_159_);
v_tag_175_ = 0;
struct lean_results_1 _res = {v___x_174_, v_tag_175_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg___boxed(lean_object* v_msgData_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
lean_object* v_res_179_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg(v_msgData_176_, v___y_177_);
v_res_179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_179_, 0, _res.v0);
}
lean_dec(v___y_177_);
return v_res_179_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__9(lean_object* v_opts_180_, lean_object* v_opt_181_){
_start:
{
lean_object* v_name_182_; lean_object* v_defValue_183_; lean_object* v_map_184_; lean_object* v___x_185_; 
v_name_182_ = lean_ctor_get(v_opt_181_, 0);
v_defValue_183_ = lean_ctor_get(v_opt_181_, 1);
v_map_184_ = lean_ctor_get(v_opts_180_, 0);
v___x_185_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_184_, v_name_182_);
if (!lean_is_scalar(v___x_185_))
{
lean_object* v_val_187_; 
v_val_187_ = lean_ctor_get(v___x_185_, 0);
lean_inc(v_val_187_);
lean_dec_ref_known(v___x_185_, 1);
if (lean_obj_tag(v_val_187_) == 1)
{
uint8_t v_v_188_; 
v_v_188_ = lean_ctor_get_uint8(v_val_187_, 0);
lean_dec_ref_known(v_val_187_, 0);
return v_v_188_;
}
else
{
uint8_t v___x_189_; 
lean_dec(v_val_187_);
v___x_189_ = lean_unbox(v_defValue_183_);
return v___x_189_;
}
}
else
{
uint8_t v___x_186_; 
v___x_186_ = lean_unbox(v_defValue_183_);
return v___x_186_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__9___boxed(lean_object* v_opts_190_, lean_object* v_opt_191_){
_start:
{
uint8_t v_res_192_; lean_object* v_r_193_; 
v_res_192_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__9(v_opts_190_, v_opt_191_);
lean_dec_ref(v_opt_191_);
lean_dec_ref(v_opts_190_);
v_r_193_ = lean_box(v_res_192_);
return v_r_193_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___lam__0(uint8_t v_suppressElabErrors_195_, lean_object* v_x_196_){
_start:
{
if (lean_obj_tag(v_x_196_) == 1)
{
lean_object* v_pre_197_; 
v_pre_197_ = lean_ctor_get(v_x_196_, 0);
if (lean_obj_tag(v_pre_197_) == 0)
{
lean_object* v_str_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v_str_198_ = lean_ctor_get(v_x_196_, 1);
v___x_199_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___lam__0___closed__0));
v___x_200_ = lean_string_dec_eq(v_str_198_, v___x_199_);
if (v___x_200_ == 0)
{
return v___x_200_;
}
else
{
return v_suppressElabErrors_195_;
}
}
else
{
uint8_t v___x_201_; 
v___x_201_ = 0;
return v___x_201_;
}
}
else
{
uint8_t v___x_202_; 
v___x_202_ = 0;
return v___x_202_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___lam__0___boxed(lean_object* v_suppressElabErrors_203_, lean_object* v_x_204_){
_start:
{
uint8_t v_suppressElabErrors_boxed_205_; uint8_t v_res_206_; lean_object* v_r_207_; 
v_suppressElabErrors_boxed_205_ = lean_unbox(v_suppressElabErrors_203_);
v_res_206_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___lam__0(v_suppressElabErrors_boxed_205_, v_x_204_);
lean_dec(v_x_204_);
v_r_207_ = lean_box(v_res_206_);
return v_r_207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7(lean_object* v_ref_209_, lean_object* v_msgData_210_, uint8_t v_severity_211_, uint8_t v_isSilent_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
lean_object* v___y_217_; lean_object* v___y_218_; lean_object* v___y_219_; uint8_t v___y_220_; uint8_t v___y_221_; lean_object* v___y_222_; lean_object* v___y_223_; lean_object* v___y_224_; lean_object* v___y_262_; uint8_t v___y_263_; uint8_t v___y_264_; lean_object* v___y_265_; uint8_t v___y_282_; lean_object* v___y_283_; uint8_t v___y_284_; lean_object* v___y_285_; uint8_t v___y_289_; uint8_t v___y_290_; uint8_t v___x_298_; uint8_t v___y_300_; uint8_t v___x_310_; 
v___x_298_ = 2;
v___x_310_ = l_Lean_instBEqMessageSeverity_beq(v_severity_211_, v___x_298_);
if (v___x_310_ == 0)
{
v___y_300_ = v___x_310_;
goto v___jp_299_;
}
else
{
uint8_t v___x_311_; 
lean_inc_ref(v_msgData_210_);
v___x_311_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_210_);
if (v___x_311_ == 0)
{
v___y_300_ = v___x_311_;
goto v___jp_299_;
}
else
{
lean_object* v___x_312_; uint8_t v_tag_313_; 
lean_dec_ref(v_msgData_210_);
v___x_312_ = lean_box(0);
v_tag_313_ = 0;
struct lean_results_1 _res = {v___x_312_, v_tag_313_};
return _res;
}
}
v___jp_216_:
{
lean_object* v___y_225_; uint8_t v___y_226_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_224_);
v___y_225_ = _res.v0;
v___y_226_ = _res.v1;
}
if (v___y_226_ == 0)
{
lean_object* v_currNamespace_227_; lean_object* v___y_228_; uint8_t v___y_229_; 
v_currNamespace_227_ = lean_ctor_get(v___y_225_, 2);
lean_inc(v_currNamespace_227_);
lean_dec(v___y_225_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_224_);
v___y_228_ = _res.v0;
v___y_229_ = _res.v1;
}
if (v___y_229_ == 0)
{
lean_object* v_openDecls_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v_env_235_; lean_object* v_messages_236_; lean_object* v_scopes_237_; lean_object* v_usedQuotCtxts_238_; lean_object* v_nextMacroScope_239_; lean_object* v_maxRecDepth_240_; lean_object* v_ngen_241_; lean_object* v_auxDeclNGen_242_; lean_object* v_infoState_243_; lean_object* v_traceState_244_; lean_object* v_snapshotTasks_245_; lean_object* v_prevLinterStates_246_; lean_object* v_codeQualityEntryTasks_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_258_; 
v_openDecls_230_ = lean_ctor_get(v___y_228_, 3);
lean_inc(v_openDecls_230_);
lean_dec(v___y_228_);
v___x_231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_231_, 0, v_currNamespace_227_);
lean_ctor_set(v___x_231_, 1, v_openDecls_230_);
v___x_232_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_232_, 0, v___x_231_);
lean_ctor_set(v___x_232_, 1, v___y_219_);
lean_inc_ref(v___y_217_);
lean_inc_ref(v___y_222_);
v___x_233_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_233_, 0, v___y_222_);
lean_ctor_set(v___x_233_, 1, v___y_218_);
lean_ctor_set(v___x_233_, 2, v___y_223_);
lean_ctor_set(v___x_233_, 3, v___y_217_);
lean_ctor_set(v___x_233_, 4, v___x_232_);
lean_ctor_set_uint8(v___x_233_, sizeof(void*)*5, v___y_220_);
lean_ctor_set_uint8(v___x_233_, sizeof(void*)*5 + 1, v___y_221_);
lean_ctor_set_uint8(v___x_233_, sizeof(void*)*5 + 2, v_isSilent_212_);
v___x_234_ = lean_st_ref_take(v___y_224_);
v_env_235_ = lean_ctor_get(v___x_234_, 0);
v_messages_236_ = lean_ctor_get(v___x_234_, 1);
v_scopes_237_ = lean_ctor_get(v___x_234_, 2);
v_usedQuotCtxts_238_ = lean_ctor_get(v___x_234_, 3);
v_nextMacroScope_239_ = lean_ctor_get(v___x_234_, 4);
v_maxRecDepth_240_ = lean_ctor_get(v___x_234_, 5);
v_ngen_241_ = lean_ctor_get(v___x_234_, 6);
v_auxDeclNGen_242_ = lean_ctor_get(v___x_234_, 7);
v_infoState_243_ = lean_ctor_get(v___x_234_, 8);
v_traceState_244_ = lean_ctor_get(v___x_234_, 9);
v_snapshotTasks_245_ = lean_ctor_get(v___x_234_, 10);
v_prevLinterStates_246_ = lean_ctor_get(v___x_234_, 11);
v_codeQualityEntryTasks_247_ = lean_ctor_get(v___x_234_, 12);
v_isSharedCheck_258_ = !lean_is_exclusive(v___x_234_);
if (v_isSharedCheck_258_ == 0)
{
v___x_249_ = v___x_234_;
v_isShared_250_ = v_isSharedCheck_258_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_codeQualityEntryTasks_247_);
lean_inc(v_prevLinterStates_246_);
lean_inc(v_snapshotTasks_245_);
lean_inc(v_traceState_244_);
lean_inc(v_infoState_243_);
lean_inc(v_auxDeclNGen_242_);
lean_inc(v_ngen_241_);
lean_inc(v_maxRecDepth_240_);
lean_inc(v_nextMacroScope_239_);
lean_inc(v_usedQuotCtxts_238_);
lean_inc(v_scopes_237_);
lean_inc(v_messages_236_);
lean_inc(v_env_235_);
lean_dec(v___x_234_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_258_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_254_; 
v___x_251_ = lean_box(0);
v___x_252_ = l_Lean_MessageLog_add(v___x_233_, v_messages_236_);
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 1, v___x_252_);
v___x_254_ = v___x_249_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v_env_235_);
lean_ctor_set(v_reuseFailAlloc_257_, 1, v___x_252_);
lean_ctor_set(v_reuseFailAlloc_257_, 2, v_scopes_237_);
lean_ctor_set(v_reuseFailAlloc_257_, 3, v_usedQuotCtxts_238_);
lean_ctor_set(v_reuseFailAlloc_257_, 4, v_nextMacroScope_239_);
lean_ctor_set(v_reuseFailAlloc_257_, 5, v_maxRecDepth_240_);
lean_ctor_set(v_reuseFailAlloc_257_, 6, v_ngen_241_);
lean_ctor_set(v_reuseFailAlloc_257_, 7, v_auxDeclNGen_242_);
lean_ctor_set(v_reuseFailAlloc_257_, 8, v_infoState_243_);
lean_ctor_set(v_reuseFailAlloc_257_, 9, v_traceState_244_);
lean_ctor_set(v_reuseFailAlloc_257_, 10, v_snapshotTasks_245_);
lean_ctor_set(v_reuseFailAlloc_257_, 11, v_prevLinterStates_246_);
lean_ctor_set(v_reuseFailAlloc_257_, 12, v_codeQualityEntryTasks_247_);
v___x_254_ = v_reuseFailAlloc_257_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
lean_object* v___x_255_; uint8_t v_tag_256_; 
v___x_255_ = lean_st_ref_put(v___y_224_, v___x_254_);
v_tag_256_ = 0;
struct lean_results_1 _res = {v___x_251_, v_tag_256_};
return _res;
}
}
}
else
{
uint8_t v_tag_259_; 
lean_dec(v_currNamespace_227_);
lean_dec(v___y_223_);
lean_dec_ref(v___y_219_);
lean_dec_ref(v___y_218_);
v_tag_259_ = 1;
struct lean_results_1 _res = {v___y_228_, v_tag_259_};
return _res;
}
}
else
{
uint8_t v_tag_260_; 
lean_dec(v___y_223_);
lean_dec_ref(v___y_219_);
lean_dec_ref(v___y_218_);
v_tag_260_ = 1;
struct lean_results_1 _res = {v___y_225_, v_tag_260_};
return _res;
}
}
v___jp_261_:
{
lean_object* v_fileName_266_; lean_object* v_fileMap_267_; uint8_t v_suppressElabErrors_268_; lean_object* v___x_269_; lean_object* v___f_270_; lean_object* v___x_271_; lean_object* v___y_272_; uint8_t v___y_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v_fileName_266_ = lean_ctor_get(v___y_213_, 0);
v_fileMap_267_ = lean_ctor_get(v___y_213_, 1);
v_suppressElabErrors_268_ = lean_ctor_get_uint8(v___y_213_, sizeof(void*)*10);
v___x_269_ = lean_box(v_suppressElabErrors_268_);
v___f_270_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_270_, 0, v___x_269_);
v___x_271_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_210_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg(v___x_271_, v___y_214_);
v___y_272_ = _res.v0;
v___y_273_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_267_, 2);
v___x_274_ = l_Lean_FileMap_toPosition(v_fileMap_267_, v___y_262_);
lean_dec(v___y_262_);
v___x_275_ = l_Lean_FileMap_toPosition(v_fileMap_267_, v___y_265_);
lean_dec(v___y_265_);
v___x_276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_276_, 0, v___x_275_);
v___x_277_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___closed__0));
if (v_suppressElabErrors_268_ == 0)
{
lean_dec_ref(v___f_270_);
v___y_217_ = v___x_277_;
v___y_218_ = v___x_274_;
v___y_219_ = v___y_272_;
v___y_220_ = v___y_263_;
v___y_221_ = v___y_264_;
v___y_222_ = v_fileName_266_;
v___y_223_ = v___x_276_;
v___y_224_ = v___y_214_;
goto v___jp_216_;
}
else
{
uint8_t v___x_278_; 
lean_inc(v___y_272_);
v___x_278_ = l_Lean_MessageData_hasTag(v___f_270_, v___y_272_);
if (v___x_278_ == 0)
{
lean_object* v___x_279_; uint8_t v_tag_280_; 
lean_dec_ref_known(v___x_276_, 1);
lean_dec_ref(v___x_274_);
lean_dec(v___y_272_);
v___x_279_ = lean_box(0);
v_tag_280_ = 0;
struct lean_results_1 _res = {v___x_279_, v_tag_280_};
return _res;
}
else
{
v___y_217_ = v___x_277_;
v___y_218_ = v___x_274_;
v___y_219_ = v___y_272_;
v___y_220_ = v___y_263_;
v___y_221_ = v___y_264_;
v___y_222_ = v_fileName_266_;
v___y_223_ = v___x_276_;
v___y_224_ = v___y_214_;
goto v___jp_216_;
}
}
}
v___jp_281_:
{
lean_object* v___x_286_; 
v___x_286_ = l_Lean_Syntax_getTailPos_x3f(v___y_283_, v___y_282_);
lean_dec(v___y_283_);
if (!lean_is_scalar(v___x_286_))
{
lean_object* v_val_287_; 
v_val_287_ = lean_ctor_get(v___x_286_, 0);
lean_inc(v_val_287_);
lean_dec_ref_known(v___x_286_, 1);
v___y_262_ = v___y_285_;
v___y_263_ = v___y_282_;
v___y_264_ = v___y_284_;
v___y_265_ = v_val_287_;
goto v___jp_261_;
}
else
{
lean_inc(v___y_285_);
v___y_262_ = v___y_285_;
v___y_263_ = v___y_282_;
v___y_264_ = v___y_284_;
v___y_265_ = v___y_285_;
goto v___jp_261_;
}
}
v___jp_288_:
{
lean_object* v___y_291_; uint8_t v___y_292_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_213_);
v___y_291_ = _res.v0;
v___y_292_ = _res.v1;
}
if (v___y_292_ == 0)
{
lean_object* v_ref_293_; lean_object* v___x_294_; 
v_ref_293_ = l_Lean_replaceRef(v_ref_209_, v___y_291_);
lean_dec(v___y_291_);
v___x_294_ = l_Lean_Syntax_getPos_x3f(v_ref_293_, v___y_289_);
if (!lean_is_scalar(v___x_294_))
{
lean_object* v_val_296_; 
v_val_296_ = lean_ctor_get(v___x_294_, 0);
lean_inc(v_val_296_);
lean_dec_ref_known(v___x_294_, 1);
v___y_282_ = v___y_289_;
v___y_283_ = v_ref_293_;
v___y_284_ = v___y_290_;
v___y_285_ = v_val_296_;
goto v___jp_281_;
}
else
{
lean_object* v___x_295_; 
v___x_295_ = lean_unsigned_to_nat(0u);
v___y_282_ = v___y_289_;
v___y_283_ = v_ref_293_;
v___y_284_ = v___y_290_;
v___y_285_ = v___x_295_;
goto v___jp_281_;
}
}
else
{
uint8_t v_tag_297_; 
lean_dec_ref(v_msgData_210_);
v_tag_297_ = 1;
struct lean_results_1 _res = {v___y_291_, v_tag_297_};
return _res;
}
}
v___jp_299_:
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v_scopes_303_; lean_object* v___x_304_; lean_object* v_opts_305_; uint8_t v___x_306_; uint8_t v___x_307_; 
v___x_301_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_302_ = lean_st_ref_get(v___y_214_);
v_scopes_303_ = lean_ctor_get(v___x_302_, 2);
lean_inc(v_scopes_303_);
lean_dec(v___x_302_);
v___x_304_ = l_List_head_x21___redArg(v___x_301_, v_scopes_303_);
lean_dec(v_scopes_303_);
v_opts_305_ = lean_ctor_get(v___x_304_, 1);
lean_inc_ref(v_opts_305_);
lean_dec(v___x_304_);
v___x_306_ = 1;
v___x_307_ = l_Lean_instBEqMessageSeverity_beq(v_severity_211_, v___x_306_);
if (v___x_307_ == 0)
{
lean_dec_ref(v_opts_305_);
v___y_289_ = v___y_300_;
v___y_290_ = v_severity_211_;
goto v___jp_288_;
}
else
{
lean_object* v___x_308_; uint8_t v___x_309_; 
v___x_308_ = l_Lean_warningAsError;
v___x_309_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__9(v_opts_305_, v___x_308_);
lean_dec_ref(v_opts_305_);
if (v___x_309_ == 0)
{
v___y_289_ = v___y_300_;
v___y_290_ = v_severity_211_;
goto v___jp_288_;
}
else
{
v___y_289_ = v___y_300_;
v___y_290_ = v___x_298_;
goto v___jp_288_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7___boxed(lean_object* v_ref_314_, lean_object* v_msgData_315_, lean_object* v_severity_316_, lean_object* v_isSilent_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
uint8_t v_severity_boxed_321_; uint8_t v_isSilent_boxed_322_; lean_object* v_res_323_; 
v_severity_boxed_321_ = lean_unbox(v_severity_316_);
v_isSilent_boxed_322_ = lean_unbox(v_isSilent_317_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7(v_ref_314_, v_msgData_315_, v_severity_boxed_321_, v_isSilent_boxed_322_, v___y_318_, v___y_319_);
v_res_323_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_323_, 0, _res.v0);
}
lean_dec(v___y_319_);
lean_dec_ref(v___y_318_);
lean_dec(v_ref_314_);
return v_res_323_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5(lean_object* v_ref_324_, lean_object* v_msgData_325_, lean_object* v___y_326_, lean_object* v___y_327_){
_start:
{
uint8_t v___x_329_; uint8_t v___x_330_; 
v___x_329_ = 1;
v___x_330_ = 0;
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7(v_ref_324_, v_msgData_325_, v___x_329_, v___x_330_, v___y_326_, v___y_327_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5___boxed(lean_object* v_ref_333_, lean_object* v_msgData_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_){
_start:
{
lean_object* v_res_338_; 
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5(v_ref_333_, v_msgData_334_, v___y_335_, v___y_336_);
v_res_338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_338_, 0, _res.v0);
}
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v_ref_333_);
return v_res_338_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__1(void){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_340_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__0));
v___x_341_ = l_Lean_stringToMessageData(v___x_340_);
return v___x_341_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__3(void){
_start:
{
lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_343_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__2));
v___x_344_ = l_Lean_stringToMessageData(v___x_343_);
return v___x_344_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3(lean_object* v_linterOption_345_, lean_object* v_stx_346_, lean_object* v_msg_347_, lean_object* v___y_348_, lean_object* v___y_349_){
_start:
{
lean_object* v_name_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_370_; 
v_name_351_ = lean_ctor_get(v_linterOption_345_, 0);
v_isSharedCheck_370_ = !lean_is_exclusive(v_linterOption_345_);
if (v_isSharedCheck_370_ == 0)
{
lean_object* v_unused_371_; 
v_unused_371_ = lean_ctor_get(v_linterOption_345_, 1);
lean_dec(v_unused_371_);
v___x_353_ = v_linterOption_345_;
v_isShared_354_ = v_isSharedCheck_370_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_name_351_);
lean_dec(v_linterOption_345_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_370_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_358_; 
v___x_355_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__1, &l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__1_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__1);
lean_inc(v_name_351_);
v___x_356_ = l_Lean_MessageData_ofName(v_name_351_);
if (v_isShared_354_ == 0)
{
lean_ctor_set_tag(v___x_353_, 8);
lean_ctor_set(v___x_353_, 1, v___x_356_);
lean_ctor_set(v___x_353_, 0, v___x_355_);
v___x_358_ = v___x_353_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v___x_355_);
lean_ctor_set(v_reuseFailAlloc_369_, 1, v___x_356_);
v___x_358_ = v_reuseFailAlloc_369_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v_disable_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___y_367_; uint8_t v___y_368_; 
v___x_359_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__3, &l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__3_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___closed__3);
v___x_360_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_360_, 0, v___x_358_);
lean_ctor_set(v___x_360_, 1, v___x_359_);
v_disable_361_ = l_Lean_MessageData_note(v___x_360_);
v___x_362_ = l_Lean_Linter_linterMessageTag;
v___x_363_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_363_, 0, v_msg_347_);
lean_ctor_set(v___x_363_, 1, v_disable_361_);
v___x_364_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_364_, 0, v___x_362_);
lean_ctor_set(v___x_364_, 1, v___x_363_);
v___x_365_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_365_, 0, v_name_351_);
lean_ctor_set(v___x_365_, 1, v___x_364_);
lean_inc(v_stx_346_);
v___x_366_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_366_, 0, v_stx_346_);
lean_ctor_set(v___x_366_, 1, v___x_365_);
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5(v_stx_346_, v___x_366_, v___y_348_, v___y_349_);
v___y_367_ = _res.v0;
v___y_368_ = _res.v1;
}
lean_dec(v_stx_346_);
struct lean_results_1 _res = {v___y_367_, v___y_368_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3___boxed(lean_object* v_linterOption_372_, lean_object* v_stx_373_, lean_object* v_msg_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_){
_start:
{
lean_object* v_res_378_; 
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3(v_linterOption_372_, v_stx_373_, v_msg_374_, v___y_375_, v___y_376_);
v_res_378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_378_, 0, _res.v0);
}
lean_dec(v___y_376_);
lean_dec_ref(v___y_375_);
return v_res_378_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4_spec__5(lean_object* v_a_379_, lean_object* v_as_380_, size_t v_i_381_, size_t v_stop_382_){
_start:
{
uint8_t v___x_383_; 
v___x_383_ = lean_usize_dec_eq(v_i_381_, v_stop_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; uint8_t v___x_385_; 
v___x_384_ = lean_array_uget_borrowed(v_as_380_, v_i_381_);
v___x_385_ = lean_name_eq(v_a_379_, v___x_384_);
if (v___x_385_ == 0)
{
size_t v___x_386_; size_t v___x_387_; 
v___x_386_ = ((size_t)1ULL);
v___x_387_ = lean_usize_add(v_i_381_, v___x_386_);
v_i_381_ = v___x_387_;
goto _start;
}
else
{
return v___x_385_;
}
}
else
{
uint8_t v___x_389_; 
v___x_389_ = 0;
return v___x_389_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4_spec__5___boxed(lean_object* v_a_390_, lean_object* v_as_391_, lean_object* v_i_392_, lean_object* v_stop_393_){
_start:
{
size_t v_i_boxed_394_; size_t v_stop_boxed_395_; uint8_t v_res_396_; lean_object* v_r_397_; 
v_i_boxed_394_ = lean_unbox_usize(v_i_392_);
lean_dec(v_i_392_);
v_stop_boxed_395_ = lean_unbox_usize(v_stop_393_);
lean_dec(v_stop_393_);
v_res_396_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4_spec__5(v_a_390_, v_as_391_, v_i_boxed_394_, v_stop_boxed_395_);
lean_dec_ref(v_as_391_);
lean_dec(v_a_390_);
v_r_397_ = lean_box(v_res_396_);
return v_r_397_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4(lean_object* v_as_398_, lean_object* v_a_399_){
_start:
{
lean_object* v___x_400_; lean_object* v___x_401_; uint8_t v___x_402_; 
v___x_400_ = lean_unsigned_to_nat(0u);
v___x_401_ = lean_array_get_size(v_as_398_);
v___x_402_ = lean_nat_dec_lt(v___x_400_, v___x_401_);
if (v___x_402_ == 0)
{
return v___x_402_;
}
else
{
size_t v___x_403_; size_t v___x_404_; uint8_t v___x_405_; 
v___x_403_ = ((size_t)0ULL);
v___x_404_ = lean_usize_of_nat(v___x_401_);
v___x_405_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4_spec__5(v_a_399_, v_as_398_, v___x_403_, v___x_404_);
return v___x_405_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4___boxed(lean_object* v_as_406_, lean_object* v_a_407_){
_start:
{
uint8_t v_res_408_; lean_object* v_r_409_; 
v_res_408_ = l_Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4(v_as_406_, v_a_407_);
lean_dec(v_a_407_);
lean_dec_ref(v_as_406_);
v_r_409_ = lean_box(v_res_408_);
return v_r_409_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_416_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__2));
v___x_417_ = l_Lean_stringToMessageData(v___x_416_);
return v___x_417_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__5(void){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__4));
v___x_420_ = l_Lean_stringToMessageData(v___x_419_);
return v___x_420_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__7(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_422_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__6));
v___x_423_ = l_Lean_stringToMessageData(v___x_422_);
return v___x_423_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__9(void){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_425_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__8));
v___x_426_ = l_Lean_stringToMessageData(v___x_425_);
return v___x_426_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg(uint8_t v___x_444_, lean_object* v_i_445_, lean_object* v_a_446_, lean_object* v_as_x27_447_, lean_object* v_b_448_, lean_object* v___y_449_, lean_object* v___y_450_){
_start:
{
if (!lean_is_scalar(v_as_x27_447_))
{
lean_object* v_head_453_; lean_object* v_tail_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___y_459_; lean_object* v___y_460_; lean_object* v___x_493_; uint8_t v___x_494_; 
v_head_453_ = lean_ctor_get(v_as_x27_447_, 0);
v_tail_454_ = lean_ctor_get(v_as_x27_447_, 1);
v___x_455_ = lean_box(0);
v___x_456_ = l_Lean_Linter_instInhabitedDeprecationEntry_default;
v___x_457_ = l_Lean_Linter_Coe_linter_deprecatedCoercions;
v___x_493_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__12));
v___x_494_ = lean_name_eq(v_a_446_, v___x_493_);
if (v___x_494_ == 0)
{
lean_object* v___x_495_; lean_object* v___x_496_; uint8_t v___x_497_; 
v___x_495_ = l_Lean_Name_getRoot(v_a_446_);
v___x_496_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__18));
v___x_497_ = l_List_elem___at___00Lean_Linter_Coe_coeLinter_spec__6(v___x_495_, v___x_496_);
lean_dec(v___x_495_);
if (v___x_497_ == 0)
{
v___y_459_ = v___y_449_;
v___y_460_ = v___y_450_;
goto v___jp_458_;
}
else
{
goto v___jp_482_;
}
}
else
{
goto v___jp_482_;
}
v___jp_458_:
{
if (v___x_444_ == 0)
{
v_as_x27_447_ = v_tail_454_;
v_b_448_ = v___x_455_;
goto _start;
}
else
{
lean_object* v___x_463_; lean_object* v_env_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_463_ = lean_st_ref_get(v___y_460_);
v_env_464_ = lean_ctor_get(v___x_463_, 0);
lean_inc_ref(v_env_464_);
lean_dec(v___x_463_);
v___x_465_ = l_Lean_Linter_deprecatedAttr;
v___x_466_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_464_, v_head_453_);
lean_inc(v_head_453_);
v___x_467_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_456_, v___x_465_, v_env_464_, v_head_453_, v___x_466_);
lean_dec(v___x_466_);
lean_dec_ref(v_env_464_);
if (lean_obj_tag(v___x_467_) == 1)
{
lean_object* v_stx_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___y_476_; uint8_t v___y_477_; 
lean_dec_ref_known(v___x_467_, 1);
v_stx_468_ = lean_ctor_get(v_i_445_, 0);
v___x_469_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__1));
v___x_470_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__3, &l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__3);
lean_inc(v_head_453_);
v___x_471_ = l_Lean_MessageData_ofConstName(v_head_453_, v___x_444_);
v___x_472_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_472_, 0, v___x_470_);
lean_ctor_set(v___x_472_, 1, v___x_471_);
v___x_473_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__5, &l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__5);
v___x_474_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_474_, 0, v___x_472_);
lean_ctor_set(v___x_474_, 1, v___x_473_);
v___x_475_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_475_, 0, v___x_469_);
lean_ctor_set(v___x_475_, 1, v___x_474_);
lean_inc(v_stx_468_);
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_Coe_coeLinter_spec__3(v___x_457_, v_stx_468_, v___x_475_, v___y_459_, v___y_460_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
if (v___y_477_ == 0)
{
lean_dec(v___y_476_);
v_as_x27_447_ = v_tail_454_;
v_b_448_ = v___x_455_;
goto _start;
}
else
{
lean_dec_ref(v_i_445_);
struct lean_results_1 _res = {v___y_476_, v___y_477_};
return _res;
}
}
else
{
lean_dec(v___x_467_);
v_as_x27_447_ = v_tail_454_;
v_b_448_ = v___x_455_;
goto _start;
}
}
}
v___jp_482_:
{
lean_object* v___x_483_; uint8_t v___x_484_; 
v___x_483_ = ((lean_object*)(l_Lean_Linter_Coe_coercionsBannedInCore));
v___x_484_ = l_Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4(v___x_483_, v_head_453_);
if (v___x_484_ == 0)
{
v___y_459_ = v___y_449_;
v___y_460_ = v___y_450_;
goto v___jp_458_;
}
else
{
lean_object* v_stx_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___y_491_; uint8_t v___y_492_; 
v_stx_485_ = lean_ctor_get(v_i_445_, 0);
v___x_486_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__7, &l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__7_once, _init_l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__7);
lean_inc(v_head_453_);
v___x_487_ = l_Lean_MessageData_ofName(v_head_453_);
v___x_488_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_488_, 0, v___x_486_);
lean_ctor_set(v___x_488_, 1, v___x_487_);
v___x_489_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__9, &l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__9_once, _init_l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___closed__9);
v___x_490_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_490_, 0, v___x_488_);
lean_ctor_set(v___x_490_, 1, v___x_489_);
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5(v_stx_485_, v___x_490_, v___y_449_, v___y_450_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
if (v___y_492_ == 0)
{
lean_dec(v___y_491_);
v___y_459_ = v___y_449_;
v___y_460_ = v___y_450_;
goto v___jp_458_;
}
else
{
lean_dec_ref(v_i_445_);
struct lean_results_1 _res = {v___y_491_, v___y_492_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_452_; 
lean_dec_ref(v_i_445_);
v_tag_452_ = 0;
struct lean_results_1 _res = {v_b_448_, v_tag_452_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg___boxed(lean_object* v___x_498_, lean_object* v_i_499_, lean_object* v_a_500_, lean_object* v_as_x27_501_, lean_object* v_b_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_){
_start:
{
uint8_t v___x_9417__boxed_506_; lean_object* v_res_507_; 
v___x_9417__boxed_506_ = lean_unbox(v___x_498_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg(v___x_9417__boxed_506_, v_i_499_, v_a_500_, v_as_x27_501_, v_b_502_, v___y_503_, v___y_504_);
v_res_507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_507_, 0, _res.v0);
}
lean_dec(v___y_504_);
lean_dec_ref(v___y_503_);
lean_dec(v_as_x27_501_);
lean_dec(v_a_500_);
return v_res_507_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__1(lean_object* v___x_508_, uint8_t v___x_509_, lean_object* v_a_510_, lean_object* v___x_511_, uint8_t v___x_512_, lean_object* v_x_513_, lean_object* v_info_514_, lean_object* v_x_515_, lean_object* v___y_516_, lean_object* v___y_517_){
_start:
{
if (lean_ptr_tag(v_info_514_) == 10)
{
lean_object* v_i_519_; lean_object* v_value_520_; lean_object* v___x_521_; 
v_i_519_ = lean_ctor_get(v_info_514_, 0);
lean_inc_ref(v_i_519_);
lean_dec_ref_known(v_info_514_, 1);
v_value_520_ = lean_ctor_get(v_i_519_, 1);
v___x_521_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_value_520_, v___x_508_);
if (lean_obj_tag(v___x_521_) == 1)
{
lean_object* v_val_522_; lean_object* v___y_523_; uint8_t v___y_524_; 
v_val_522_ = lean_ctor_get(v___x_521_, 0);
lean_inc(v_val_522_);
lean_dec_ref_known(v___x_521_, 1);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg(v___x_509_, v_i_519_, v_a_510_, v_val_522_, v___x_511_, v___y_516_, v___y_517_);
v___y_523_ = _res.v0;
v___y_524_ = _res.v1;
}
lean_dec(v_val_522_);
if (v___y_524_ == 0)
{
uint8_t v_tag_525_; lean_object* v___x_526_; 
lean_dec(v___y_523_);
v_tag_525_ = 0;
v___x_526_ = lean_box(v___x_512_);
struct lean_results_1 _res = {v___x_526_, v_tag_525_};
return _res;
}
else
{
uint8_t v_tag_527_; 
v_tag_527_ = 1;
struct lean_results_1 _res = {v___y_523_, v_tag_527_};
return _res;
}
}
else
{
uint8_t v_tag_528_; lean_object* v___x_529_; 
lean_dec(v___x_521_);
lean_dec_ref(v_i_519_);
v_tag_528_ = 0;
v___x_529_ = lean_box(v___x_512_);
struct lean_results_1 _res = {v___x_529_, v_tag_528_};
return _res;
}
}
else
{
uint8_t v_tag_530_; lean_object* v___x_531_; 
lean_dec_ref(v_info_514_);
v_tag_530_ = 0;
v___x_531_ = lean_box(v___x_512_);
struct lean_results_1 _res = {v___x_531_, v_tag_530_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__1___boxed(lean_object* v___x_532_, lean_object* v___x_533_, lean_object* v_a_534_, lean_object* v___x_535_, lean_object* v___x_536_, lean_object* v_x_537_, lean_object* v_info_538_, lean_object* v_x_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
uint8_t v___x_9562__boxed_543_; uint8_t v___x_9565__boxed_544_; lean_object* v_res_545_; 
v___x_9562__boxed_543_ = lean_unbox(v___x_533_);
v___x_9565__boxed_544_ = lean_unbox(v___x_536_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__1(v___x_532_, v___x_9562__boxed_543_, v_a_534_, v___x_535_, v___x_9565__boxed_544_, v_x_537_, v_info_538_, v_x_539_, v___y_540_, v___y_541_);
v_res_545_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_545_, 0, _res.v0);
}
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec_ref(v_x_539_);
lean_dec_ref(v_x_537_);
lean_dec(v_a_534_);
lean_dec(v___x_532_);
return v_res_545_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__0(lean_object* v___x_546_, lean_object* v_x_547_, lean_object* v_x_548_, lean_object* v_x_549_, lean_object* v_x_550_, lean_object* v___y_551_){
_start:
{
uint8_t v_tag_553_; 
v_tag_553_ = 0;
struct lean_results_1 _res = {v___x_546_, v_tag_553_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__0___boxed(lean_object* v___x_554_, lean_object* v_x_555_, lean_object* v_x_556_, lean_object* v_x_557_, lean_object* v_x_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
lean_object* v_res_561_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__0(v___x_554_, v_x_555_, v_x_556_, v_x_557_, v_x_558_, v___y_559_);
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
lean_dec(v___y_559_);
lean_dec_ref(v_x_558_);
lean_dec_ref(v_x_557_);
lean_dec_ref(v_x_556_);
lean_dec_ref(v_x_555_);
return v_res_561_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__0(void){
_start:
{
lean_object* v___x_562_; 
v___x_562_ = l_instMonadEIO___redArg();
return v___x_562_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11(lean_object* v_msg_565_, lean_object* v___y_566_, lean_object* v___y_567_){
_start:
{
lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v_toApplicative_571_; lean_object* v___x_573_; uint8_t v_isShared_574_; uint8_t v_isSharedCheck_602_; 
v___x_569_ = lean_obj_once(&l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__0, &l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__0_once, _init_l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__0);
v___x_570_ = l_StateRefT_x27_instMonad___redArg(v___x_569_);
v_toApplicative_571_ = lean_ctor_get(v___x_570_, 0);
v_isSharedCheck_602_ = !lean_is_exclusive(v___x_570_);
if (v_isSharedCheck_602_ == 0)
{
lean_object* v_unused_603_; 
v_unused_603_ = lean_ctor_get(v___x_570_, 1);
lean_dec(v_unused_603_);
v___x_573_ = v___x_570_;
v_isShared_574_ = v_isSharedCheck_602_;
goto v_resetjp_572_;
}
else
{
lean_inc(v_toApplicative_571_);
lean_dec(v___x_570_);
v___x_573_ = lean_box(0);
v_isShared_574_ = v_isSharedCheck_602_;
goto v_resetjp_572_;
}
v_resetjp_572_:
{
lean_object* v_toFunctor_575_; lean_object* v_toSeq_576_; lean_object* v_toSeqLeft_577_; lean_object* v_toSeqRight_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_600_; 
v_toFunctor_575_ = lean_ctor_get(v_toApplicative_571_, 0);
v_toSeq_576_ = lean_ctor_get(v_toApplicative_571_, 2);
v_toSeqLeft_577_ = lean_ctor_get(v_toApplicative_571_, 3);
v_toSeqRight_578_ = lean_ctor_get(v_toApplicative_571_, 4);
v_isSharedCheck_600_ = !lean_is_exclusive(v_toApplicative_571_);
if (v_isSharedCheck_600_ == 0)
{
lean_object* v_unused_601_; 
v_unused_601_ = lean_ctor_get(v_toApplicative_571_, 1);
lean_dec(v_unused_601_);
v___x_580_ = v_toApplicative_571_;
v_isShared_581_ = v_isSharedCheck_600_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_toSeqRight_578_);
lean_inc(v_toSeqLeft_577_);
lean_inc(v_toSeq_576_);
lean_inc(v_toFunctor_575_);
lean_dec(v_toApplicative_571_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_600_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___f_582_; lean_object* v___f_583_; lean_object* v___f_584_; lean_object* v___f_585_; lean_object* v___x_586_; lean_object* v___f_587_; lean_object* v___f_588_; lean_object* v___f_589_; lean_object* v___x_591_; 
v___f_582_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__1));
v___f_583_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___closed__2));
lean_inc_ref(v_toFunctor_575_);
v___f_584_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_584_, 0, v_toFunctor_575_);
v___f_585_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_585_, 0, v_toFunctor_575_);
v___x_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_586_, 0, v___f_584_);
lean_ctor_set(v___x_586_, 1, v___f_585_);
v___f_587_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_587_, 0, v_toSeqRight_578_);
v___f_588_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_588_, 0, v_toSeqLeft_577_);
v___f_589_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_589_, 0, v_toSeq_576_);
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 4, v___f_587_);
lean_ctor_set(v___x_580_, 3, v___f_588_);
lean_ctor_set(v___x_580_, 2, v___f_589_);
lean_ctor_set(v___x_580_, 1, v___f_582_);
lean_ctor_set(v___x_580_, 0, v___x_586_);
v___x_591_ = v___x_580_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_599_; 
v_reuseFailAlloc_599_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_599_, 0, v___x_586_);
lean_ctor_set(v_reuseFailAlloc_599_, 1, v___f_582_);
lean_ctor_set(v_reuseFailAlloc_599_, 2, v___f_589_);
lean_ctor_set(v_reuseFailAlloc_599_, 3, v___f_588_);
lean_ctor_set(v_reuseFailAlloc_599_, 4, v___f_587_);
v___x_591_ = v_reuseFailAlloc_599_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
lean_object* v___x_593_; 
if (v_isShared_574_ == 0)
{
lean_ctor_set(v___x_573_, 1, v___f_583_);
lean_ctor_set(v___x_573_, 0, v___x_591_);
v___x_593_ = v___x_573_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_598_; 
v_reuseFailAlloc_598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_598_, 0, v___x_591_);
lean_ctor_set(v_reuseFailAlloc_598_, 1, v___f_583_);
v___x_593_ = v_reuseFailAlloc_598_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_5230__overap_596_; lean_object* v___x_597_; 
v___x_594_ = lean_box(0);
v___x_595_ = l_instInhabitedOfMonad___redArg(v___x_593_, v___x_594_);
v___x_5230__overap_596_ = lean_panic_fn_borrowed(v___x_595_, v_msg_565_);
lean_dec(v___x_595_);
lean_inc(v___y_567_);
lean_inc_ref(v___y_566_);
v___x_597_ = lean_apply_3(v___x_5230__overap_596_, v___y_566_, v___y_567_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_597_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_597_);
lean_dec_ref(v___x_597_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11___boxed(lean_object* v_msg_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_){
_start:
{
lean_object* v_res_608_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11(v_msg_604_, v___y_605_, v___y_606_);
v_res_608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_608_, 0, _res.v0);
}
lean_dec(v___y_606_);
lean_dec_ref(v___y_605_);
return v_res_608_;
}
}
static lean_object* _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__3(void){
_start:
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; 
v___x_612_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__2));
v___x_613_ = lean_unsigned_to_nat(23u);
v___x_614_ = lean_unsigned_to_nat(81u);
v___x_615_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__1));
v___x_616_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__0));
v___x_617_ = l_mkPanicMessageWithDecl(v___x_616_, v___x_615_, v___x_614_, v___x_613_, v___x_612_);
return v___x_617_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15___closed__0(void){
_start:
{
lean_object* v___x_618_; 
v___x_618_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__17(lean_object* v_preNode_619_, lean_object* v_postNode_620_, lean_object* v___x_621_, lean_object* v_x_622_, lean_object* v___y_623_, lean_object* v___y_624_){
_start:
{
if (lean_ptr_tag(v_x_622_) == 0)
{
lean_object* v_cs_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; uint8_t v___x_630_; 
v_cs_626_ = lean_ctor_get(v_x_622_, 0);
v___x_627_ = lean_unsigned_to_nat(0u);
v___x_628_ = lean_array_get_size(v_cs_626_);
v___x_629_ = lean_box(0);
v___x_630_ = lean_nat_dec_lt(v___x_627_, v___x_628_);
if (v___x_630_ == 0)
{
uint8_t v_tag_631_; 
lean_dec(v___x_621_);
lean_dec_ref(v_postNode_620_);
lean_dec_ref(v_preNode_619_);
v_tag_631_ = 0;
struct lean_results_1 _res = {v___x_629_, v_tag_631_};
return _res;
}
else
{
size_t v___x_632_; size_t v___x_633_; 
v___x_632_ = ((size_t)0ULL);
v___x_633_ = lean_usize_of_nat(v___x_628_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__18(v_preNode_619_, v_postNode_620_, v___x_621_, v_cs_626_, v___x_632_, v___x_633_, v___x_629_, v___y_623_, v___y_624_);
}
}
else
{
lean_object* v_vs_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; uint8_t v___x_640_; 
v_vs_636_ = lean_ctor_get(v_x_622_, 0);
v___x_637_ = lean_unsigned_to_nat(0u);
v___x_638_ = lean_array_get_size(v_vs_636_);
v___x_639_ = lean_box(0);
v___x_640_ = lean_nat_dec_lt(v___x_637_, v___x_638_);
if (v___x_640_ == 0)
{
uint8_t v_tag_641_; 
lean_dec(v___x_621_);
lean_dec_ref(v_postNode_620_);
lean_dec_ref(v_preNode_619_);
v_tag_641_ = 0;
struct lean_results_1 _res = {v___x_639_, v_tag_641_};
return _res;
}
else
{
size_t v___x_642_; size_t v___x_643_; 
v___x_642_ = ((size_t)0ULL);
v___x_643_ = lean_usize_of_nat(v___x_638_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__16(v_preNode_619_, v_postNode_620_, v___x_621_, v_vs_636_, v___x_642_, v___x_643_, v___x_639_, v___y_623_, v___y_624_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__18(lean_object* v_preNode_646_, lean_object* v_postNode_647_, lean_object* v___x_648_, lean_object* v_as_649_, size_t v_i_650_, size_t v_stop_651_, lean_object* v_b_652_, lean_object* v___y_653_, lean_object* v___y_654_){
_start:
{
uint8_t v___x_656_; 
v___x_656_ = lean_usize_dec_eq(v_i_650_, v_stop_651_);
if (v___x_656_ == 0)
{
lean_object* v___x_657_; lean_object* v___y_658_; uint8_t v___y_659_; 
v___x_657_ = lean_array_uget_borrowed(v_as_649_, v_i_650_);
lean_inc(v___x_648_);
lean_inc_ref(v_postNode_647_);
lean_inc_ref(v_preNode_646_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__17(v_preNode_646_, v_postNode_647_, v___x_648_, v___x_657_, v___y_653_, v___y_654_);
v___y_658_ = _res.v0;
v___y_659_ = _res.v1;
}
if (v___y_659_ == 0)
{
size_t v___x_660_; size_t v___x_661_; 
v___x_660_ = ((size_t)1ULL);
v___x_661_ = lean_usize_add(v_i_650_, v___x_660_);
v_i_650_ = v___x_661_;
v_b_652_ = v___y_658_;
goto _start;
}
else
{
lean_dec(v___x_648_);
lean_dec_ref(v_postNode_647_);
lean_dec_ref(v_preNode_646_);
struct lean_results_1 _res = {v___y_658_, v___y_659_};
return _res;
}
}
else
{
uint8_t v_tag_664_; 
lean_dec(v___x_648_);
lean_dec_ref(v_postNode_647_);
lean_dec_ref(v_preNode_646_);
v_tag_664_ = 0;
struct lean_results_1 _res = {v_b_652_, v_tag_664_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15(lean_object* v_preNode_665_, lean_object* v_postNode_666_, lean_object* v___x_667_, lean_object* v_x_668_, size_t v_x_669_, size_t v_x_670_, lean_object* v___y_671_, lean_object* v___y_672_){
_start:
{
if (lean_ptr_tag(v_x_668_) == 0)
{
lean_object* v_cs_674_; lean_object* v___x_675_; size_t v___x_676_; lean_object* v_j_677_; lean_object* v___x_678_; size_t v___x_679_; size_t v___x_680_; size_t v___x_681_; size_t v___x_682_; size_t v___x_683_; size_t v___x_684_; lean_object* v___y_685_; uint8_t v___y_686_; 
v_cs_674_ = lean_ctor_get(v_x_668_, 0);
v___x_675_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15___closed__0);
v___x_676_ = lean_usize_shift_right(v_x_669_, v_x_670_);
v_j_677_ = lean_usize_to_nat(v___x_676_);
v___x_678_ = lean_array_get_borrowed(v___x_675_, v_cs_674_, v_j_677_);
v___x_679_ = ((size_t)1ULL);
v___x_680_ = lean_usize_shift_left(v___x_679_, v_x_670_);
v___x_681_ = lean_usize_sub(v___x_680_, v___x_679_);
v___x_682_ = lean_usize_land(v_x_669_, v___x_681_);
v___x_683_ = ((size_t)5ULL);
v___x_684_ = lean_usize_sub(v_x_670_, v___x_683_);
lean_inc(v___x_667_);
lean_inc_ref(v_postNode_666_);
lean_inc_ref(v_preNode_665_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15(v_preNode_665_, v_postNode_666_, v___x_667_, v___x_678_, v___x_682_, v___x_684_, v___y_671_, v___y_672_);
v___y_685_ = _res.v0;
v___y_686_ = _res.v1;
}
if (v___y_686_ == 0)
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; uint8_t v___x_691_; 
lean_dec(v___y_685_);
v___x_687_ = lean_unsigned_to_nat(1u);
v___x_688_ = lean_nat_add(v_j_677_, v___x_687_);
lean_dec(v_j_677_);
v___x_689_ = lean_array_get_size(v_cs_674_);
v___x_690_ = lean_box(0);
v___x_691_ = lean_nat_dec_lt(v___x_688_, v___x_689_);
if (v___x_691_ == 0)
{
uint8_t v_tag_692_; 
lean_dec(v___x_688_);
lean_dec(v___x_667_);
lean_dec_ref(v_postNode_666_);
lean_dec_ref(v_preNode_665_);
v_tag_692_ = 0;
struct lean_results_1 _res = {v___x_690_, v_tag_692_};
return _res;
}
else
{
size_t v___x_693_; size_t v___x_694_; 
v___x_693_ = lean_usize_of_nat(v___x_688_);
lean_dec(v___x_688_);
v___x_694_ = lean_usize_of_nat(v___x_689_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__18(v_preNode_665_, v_postNode_666_, v___x_667_, v_cs_674_, v___x_693_, v___x_694_, v___x_690_, v___y_671_, v___y_672_);
}
}
else
{
lean_dec(v_j_677_);
lean_dec(v___x_667_);
lean_dec_ref(v_postNode_666_);
lean_dec_ref(v_preNode_665_);
struct lean_results_1 _res = {v___y_685_, v___y_686_};
return _res;
}
}
else
{
lean_object* v_vs_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; uint8_t v___x_701_; 
v_vs_697_ = lean_ctor_get(v_x_668_, 0);
v___x_698_ = lean_usize_to_nat(v_x_669_);
v___x_699_ = lean_array_get_size(v_vs_697_);
v___x_700_ = lean_box(0);
v___x_701_ = lean_nat_dec_lt(v___x_698_, v___x_699_);
if (v___x_701_ == 0)
{
uint8_t v_tag_702_; 
lean_dec(v___x_698_);
lean_dec(v___x_667_);
lean_dec_ref(v_postNode_666_);
lean_dec_ref(v_preNode_665_);
v_tag_702_ = 0;
struct lean_results_1 _res = {v___x_700_, v_tag_702_};
return _res;
}
else
{
size_t v___x_703_; size_t v___x_704_; 
v___x_703_ = lean_usize_of_nat(v___x_698_);
lean_dec(v___x_698_);
v___x_704_ = lean_usize_of_nat(v___x_699_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__16(v_preNode_665_, v_postNode_666_, v___x_667_, v_vs_697_, v___x_703_, v___x_704_, v___x_700_, v___y_671_, v___y_672_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__17(lean_object* v_preNode_707_, lean_object* v_postNode_708_, lean_object* v___x_709_, lean_object* v_t_710_, lean_object* v___y_711_, lean_object* v___y_712_){
_start:
{
lean_object* v_root_714_; lean_object* v_tail_715_; lean_object* v___y_716_; uint8_t v___y_717_; 
v_root_714_ = lean_ctor_get(v_t_710_, 0);
v_tail_715_ = lean_ctor_get(v_t_710_, 1);
lean_inc(v___x_709_);
lean_inc_ref(v_postNode_708_);
lean_inc_ref(v_preNode_707_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__17(v_preNode_707_, v_postNode_708_, v___x_709_, v_root_714_, v___y_711_, v___y_712_);
v___y_716_ = _res.v0;
v___y_717_ = _res.v1;
}
if (v___y_717_ == 0)
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; uint8_t v___x_721_; 
lean_dec(v___y_716_);
v___x_718_ = lean_unsigned_to_nat(0u);
v___x_719_ = lean_array_get_size(v_tail_715_);
v___x_720_ = lean_box(0);
v___x_721_ = lean_nat_dec_lt(v___x_718_, v___x_719_);
if (v___x_721_ == 0)
{
uint8_t v_tag_722_; 
lean_dec(v___x_709_);
lean_dec_ref(v_postNode_708_);
lean_dec_ref(v_preNode_707_);
v_tag_722_ = 0;
struct lean_results_1 _res = {v___x_720_, v_tag_722_};
return _res;
}
else
{
size_t v___x_723_; size_t v___x_724_; 
v___x_723_ = ((size_t)0ULL);
v___x_724_ = lean_usize_of_nat(v___x_719_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__16(v_preNode_707_, v_postNode_708_, v___x_709_, v_tail_715_, v___x_723_, v___x_724_, v___x_720_, v___y_711_, v___y_712_);
}
}
else
{
lean_dec(v___x_709_);
lean_dec_ref(v_postNode_708_);
lean_dec_ref(v_preNode_707_);
struct lean_results_1 _res = {v___y_716_, v___y_717_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12(lean_object* v_preNode_727_, lean_object* v_postNode_728_, lean_object* v___x_729_, lean_object* v_t_730_, lean_object* v_start_731_, lean_object* v___y_732_, lean_object* v___y_733_){
_start:
{
lean_object* v___x_735_; uint8_t v___x_736_; 
v___x_735_ = lean_unsigned_to_nat(0u);
v___x_736_ = lean_nat_dec_eq(v_start_731_, v___x_735_);
if (v___x_736_ == 0)
{
lean_object* v_root_737_; lean_object* v_tail_738_; size_t v_shift_739_; lean_object* v_tailOff_740_; uint8_t v___x_741_; 
v_root_737_ = lean_ctor_get(v_t_730_, 0);
v_tail_738_ = lean_ctor_get(v_t_730_, 1);
v_shift_739_ = lean_ctor_get_usize(v_t_730_, 4);
v_tailOff_740_ = lean_ctor_get(v_t_730_, 3);
v___x_741_ = lean_nat_dec_le(v_tailOff_740_, v_start_731_);
if (v___x_741_ == 0)
{
size_t v___x_742_; lean_object* v___y_743_; uint8_t v___y_744_; 
v___x_742_ = lean_usize_of_nat(v_start_731_);
lean_inc(v___x_729_);
lean_inc_ref(v_postNode_728_);
lean_inc_ref(v_preNode_727_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15(v_preNode_727_, v_postNode_728_, v___x_729_, v_root_737_, v___x_742_, v_shift_739_, v___y_732_, v___y_733_);
v___y_743_ = _res.v0;
v___y_744_ = _res.v1;
}
if (v___y_744_ == 0)
{
lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
lean_dec(v___y_743_);
v___x_745_ = lean_array_get_size(v_tail_738_);
v___x_746_ = lean_box(0);
v___x_747_ = lean_nat_dec_lt(v___x_735_, v___x_745_);
if (v___x_747_ == 0)
{
uint8_t v_tag_748_; 
lean_dec(v___x_729_);
lean_dec_ref(v_postNode_728_);
lean_dec_ref(v_preNode_727_);
v_tag_748_ = 0;
struct lean_results_1 _res = {v___x_746_, v_tag_748_};
return _res;
}
else
{
size_t v___x_749_; size_t v___x_750_; 
v___x_749_ = ((size_t)0ULL);
v___x_750_ = lean_usize_of_nat(v___x_745_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__16(v_preNode_727_, v_postNode_728_, v___x_729_, v_tail_738_, v___x_749_, v___x_750_, v___x_746_, v___y_732_, v___y_733_);
}
}
else
{
lean_dec(v___x_729_);
lean_dec_ref(v_postNode_728_);
lean_dec_ref(v_preNode_727_);
struct lean_results_1 _res = {v___y_743_, v___y_744_};
return _res;
}
}
else
{
lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; uint8_t v___x_756_; 
v___x_753_ = lean_nat_sub(v_start_731_, v_tailOff_740_);
v___x_754_ = lean_array_get_size(v_tail_738_);
v___x_755_ = lean_box(0);
v___x_756_ = lean_nat_dec_lt(v___x_753_, v___x_754_);
if (v___x_756_ == 0)
{
uint8_t v_tag_757_; 
lean_dec(v___x_753_);
lean_dec(v___x_729_);
lean_dec_ref(v_postNode_728_);
lean_dec_ref(v_preNode_727_);
v_tag_757_ = 0;
struct lean_results_1 _res = {v___x_755_, v_tag_757_};
return _res;
}
else
{
size_t v___x_758_; size_t v___x_759_; 
v___x_758_ = lean_usize_of_nat(v___x_753_);
lean_dec(v___x_753_);
v___x_759_ = lean_usize_of_nat(v___x_754_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__16(v_preNode_727_, v_postNode_728_, v___x_729_, v_tail_738_, v___x_758_, v___x_759_, v___x_755_, v___y_732_, v___y_733_);
}
}
}
else
{
return l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__17(v_preNode_727_, v_postNode_728_, v___x_729_, v_t_730_, v___y_732_, v___y_733_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8(lean_object* v_preNode_764_, lean_object* v_postNode_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v___y_768_, lean_object* v___y_769_){
_start:
{
switch(lean_ptr_tag(v_a_767_))
{
case 0:
{
lean_object* v_i_771_; lean_object* v_t_772_; lean_object* v___x_773_; 
v_i_771_ = lean_ctor_get(v_a_767_, 0);
lean_inc_ref(v_i_771_);
v_t_772_ = lean_ctor_get(v_a_767_, 1);
lean_inc_ref(v_t_772_);
lean_dec_ref_known(v_a_767_, 2);
v___x_773_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_771_, v_a_766_);
v_a_766_ = v___x_773_;
v_a_767_ = v_t_772_;
goto _start;
}
case 1:
{
if (!lean_is_scalar(v_a_766_))
{
lean_object* v_i_779_; lean_object* v_children_780_; lean_object* v_val_781_; lean_object* v___x_782_; 
v_i_779_ = lean_ctor_get(v_a_767_, 0);
lean_inc_ref_n(v_i_779_, 2);
v_children_780_ = lean_ctor_get(v_a_767_, 1);
lean_inc_ref_n(v_children_780_, 2);
lean_dec_ref_known(v_a_767_, 2);
v_val_781_ = lean_ctor_get(v_a_766_, 0);
lean_inc_n(v_val_781_, 2);
lean_inc_ref(v_preNode_764_);
lean_inc(v___y_769_);
lean_inc_ref(v___y_768_);
v___x_782_ = lean_apply_6(v_preNode_764_, v_val_781_, v_i_779_, v_children_780_, v___y_768_, v___y_769_, lean_box(0));
if (lean_ptr_tag(v___x_782_) == 0)
{
lean_object* v_a_783_; uint8_t v___x_784_; 
v_a_783_ = lean_ctor_get(v___x_782_, 0);
lean_inc(v_a_783_);
lean_dec_ref_known(v___x_782_, 1);
v___x_784_ = lean_unbox(v_a_783_);
lean_dec(v_a_783_);
if (v___x_784_ == 0)
{
lean_object* v___x_785_; 
lean_dec_ref_known(v_a_766_, 1);
lean_dec_ref(v_preNode_764_);
lean_inc(v___y_769_);
lean_inc_ref(v___y_768_);
v___x_785_ = lean_apply_6(v_postNode_765_, v_val_781_, v_i_779_, v_children_780_, v___y_768_, v___y_769_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_785_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_785_);
lean_dec_ref(v___x_785_);
return _res;
}
else
{
lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___y_788_; uint8_t v___y_789_; 
v___x_786_ = l_Lean_Elab_Info_updateContext_x3f(v_a_766_, v_i_779_);
v___x_787_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_postNode_765_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12(v_preNode_764_, v_postNode_765_, v___x_786_, v_children_780_, v___x_787_, v___y_768_, v___y_769_);
v___y_788_ = _res.v0;
v___y_789_ = _res.v1;
}
if (v___y_789_ == 0)
{
lean_object* v___x_790_; 
lean_dec(v___y_788_);
lean_inc(v___y_769_);
lean_inc_ref(v___y_768_);
v___x_790_ = lean_apply_6(v_postNode_765_, v_val_781_, v_i_779_, v_children_780_, v___y_768_, v___y_769_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_790_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_790_);
lean_dec_ref(v___x_790_);
return _res;
}
else
{
lean_dec(v_val_781_);
lean_dec_ref(v_children_780_);
lean_dec_ref(v_i_779_);
lean_dec_ref(v_postNode_765_);
struct lean_results_1 _res = {v___y_788_, v___y_789_};
return _res;
}
}
}
else
{
lean_object* v_a_791_; uint8_t v_tag_792_; 
lean_dec(v_val_781_);
lean_dec_ref(v_children_780_);
lean_dec_ref_known(v_a_766_, 1);
lean_dec_ref(v_i_779_);
lean_dec_ref(v_postNode_765_);
lean_dec_ref(v_preNode_764_);
v_a_791_ = lean_ctor_get(v___x_782_, 0);
lean_inc(v_a_791_);
lean_dec_ref_known(v___x_782_, 1);
v_tag_792_ = 1;
struct lean_results_1 _res = {v_a_791_, v_tag_792_};
return _res;
}
}
else
{
lean_object* v___x_776_; 
lean_dec_ref_known(v_a_767_, 2);
lean_dec_ref(v_postNode_765_);
lean_dec_ref(v_preNode_764_);
v___x_776_ = lean_obj_once(&l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__3, &l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__3_once, _init_l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___closed__3);
return l_panic___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__11(v___x_776_, v___y_768_, v___y_769_);
}
}
case 2:
{
lean_object* v___x_793_; uint8_t v_tag_794_; 
lean_dec_ref_known(v_a_767_, 1);
lean_dec(v_a_766_);
lean_dec_ref(v_postNode_765_);
lean_dec_ref(v_preNode_764_);
v___x_793_ = lean_box(0);
v_tag_794_ = 0;
struct lean_results_1 _res = {v___x_793_, v_tag_794_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__16(lean_object* v_preNode_795_, lean_object* v_postNode_796_, lean_object* v___x_797_, lean_object* v_as_798_, size_t v_i_799_, size_t v_stop_800_, lean_object* v_b_801_, lean_object* v___y_802_, lean_object* v___y_803_){
_start:
{
uint8_t v___x_805_; 
v___x_805_ = lean_usize_dec_eq(v_i_799_, v_stop_800_);
if (v___x_805_ == 0)
{
lean_object* v___x_806_; lean_object* v___y_807_; uint8_t v___y_808_; 
v___x_806_ = lean_array_uget_borrowed(v_as_798_, v_i_799_);
lean_inc(v___x_806_);
lean_inc(v___x_797_);
lean_inc_ref(v_postNode_796_);
lean_inc_ref(v_preNode_795_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8(v_preNode_795_, v_postNode_796_, v___x_797_, v___x_806_, v___y_802_, v___y_803_);
v___y_807_ = _res.v0;
v___y_808_ = _res.v1;
}
if (v___y_808_ == 0)
{
size_t v___x_809_; size_t v___x_810_; 
v___x_809_ = ((size_t)1ULL);
v___x_810_ = lean_usize_add(v_i_799_, v___x_809_);
v_i_799_ = v___x_810_;
v_b_801_ = v___y_807_;
goto _start;
}
else
{
lean_dec(v___x_797_);
lean_dec_ref(v_postNode_796_);
lean_dec_ref(v_preNode_795_);
struct lean_results_1 _res = {v___y_807_, v___y_808_};
return _res;
}
}
else
{
uint8_t v_tag_813_; 
lean_dec(v___x_797_);
lean_dec_ref(v_postNode_796_);
lean_dec_ref(v_preNode_795_);
v_tag_813_ = 0;
struct lean_results_1 _res = {v_b_801_, v_tag_813_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__16___boxed(lean_object* v_preNode_814_, lean_object* v_postNode_815_, lean_object* v___x_816_, lean_object* v_as_817_, lean_object* v_i_818_, lean_object* v_stop_819_, lean_object* v_b_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_){
_start:
{
size_t v_i_boxed_824_; size_t v_stop_boxed_825_; lean_object* v_res_826_; 
v_i_boxed_824_ = lean_unbox_usize(v_i_818_);
lean_dec(v_i_818_);
v_stop_boxed_825_ = lean_unbox_usize(v_stop_819_);
lean_dec(v_stop_819_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__16(v_preNode_814_, v_postNode_815_, v___x_816_, v_as_817_, v_i_boxed_824_, v_stop_boxed_825_, v_b_820_, v___y_821_, v___y_822_);
v_res_826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_826_, 0, _res.v0);
}
lean_dec(v___y_822_);
lean_dec_ref(v___y_821_);
lean_dec_ref(v_as_817_);
return v_res_826_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__18___boxed(lean_object* v_preNode_827_, lean_object* v_postNode_828_, lean_object* v___x_829_, lean_object* v_as_830_, lean_object* v_i_831_, lean_object* v_stop_832_, lean_object* v_b_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_){
_start:
{
size_t v_i_boxed_837_; size_t v_stop_boxed_838_; lean_object* v_res_839_; 
v_i_boxed_837_ = lean_unbox_usize(v_i_831_);
lean_dec(v_i_831_);
v_stop_boxed_838_ = lean_unbox_usize(v_stop_832_);
lean_dec(v_stop_832_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__18(v_preNode_827_, v_postNode_828_, v___x_829_, v_as_830_, v_i_boxed_837_, v_stop_boxed_838_, v_b_833_, v___y_834_, v___y_835_);
v_res_839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_839_, 0, _res.v0);
}
lean_dec(v___y_835_);
lean_dec_ref(v___y_834_);
lean_dec_ref(v_as_830_);
return v_res_839_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__17___boxed(lean_object* v_preNode_840_, lean_object* v_postNode_841_, lean_object* v___x_842_, lean_object* v_t_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_){
_start:
{
lean_object* v_res_847_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMFrom0___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__17(v_preNode_840_, v_postNode_841_, v___x_842_, v_t_843_, v___y_844_, v___y_845_);
v_res_847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_847_, 0, _res.v0);
}
lean_dec(v___y_845_);
lean_dec_ref(v___y_844_);
lean_dec_ref(v_t_843_);
return v_res_847_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__17___boxed(lean_object* v_preNode_848_, lean_object* v_postNode_849_, lean_object* v___x_850_, lean_object* v_x_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_){
_start:
{
lean_object* v_res_855_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forMAux___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15_spec__17(v_preNode_848_, v_postNode_849_, v___x_850_, v_x_851_, v___y_852_, v___y_853_);
v_res_855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_855_, 0, _res.v0);
}
lean_dec(v___y_853_);
lean_dec_ref(v___y_852_);
lean_dec_ref(v_x_851_);
return v_res_855_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8___boxed(lean_object* v_preNode_856_, lean_object* v_postNode_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_){
_start:
{
lean_object* v_res_863_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8(v_preNode_856_, v_postNode_857_, v_a_858_, v_a_859_, v___y_860_, v___y_861_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec(v___y_861_);
lean_dec_ref(v___y_860_);
return v_res_863_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12___boxed(lean_object* v_preNode_864_, lean_object* v_postNode_865_, lean_object* v___x_866_, lean_object* v_t_867_, lean_object* v_start_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
lean_object* v_res_872_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12(v_preNode_864_, v_postNode_865_, v___x_866_, v_t_867_, v_start_868_, v___y_869_, v___y_870_);
v_res_872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_872_, 0, _res.v0);
}
lean_dec(v___y_870_);
lean_dec_ref(v___y_869_);
lean_dec(v_start_868_);
lean_dec_ref(v_t_867_);
return v_res_872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15___boxed(lean_object* v_preNode_873_, lean_object* v_postNode_874_, lean_object* v___x_875_, lean_object* v_x_876_, lean_object* v_x_877_, lean_object* v_x_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_){
_start:
{
size_t v_x_9908__boxed_882_; size_t v_x_9909__boxed_883_; lean_object* v_res_884_; 
v_x_9908__boxed_882_ = lean_unbox_usize(v_x_877_);
lean_dec(v_x_877_);
v_x_9909__boxed_883_ = lean_unbox_usize(v_x_878_);
lean_dec(v_x_878_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_forFromMAux___at___00Lean_PersistentArray_forM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8_spec__12_spec__15(v_preNode_873_, v_postNode_874_, v___x_875_, v_x_876_, v_x_9908__boxed_882_, v_x_9909__boxed_883_, v___y_879_, v___y_880_);
v_res_884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_884_, 0, _res.v0);
}
lean_dec(v___y_880_);
lean_dec_ref(v___y_879_);
lean_dec_ref(v_x_876_);
return v_res_884_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23(uint8_t v___x_890_, lean_object* v_a_891_, lean_object* v_as_892_, size_t v_sz_893_, size_t v_i_894_, lean_object* v_b_895_, lean_object* v___y_896_, lean_object* v___y_897_){
_start:
{
uint8_t v___x_899_; 
v___x_899_ = lean_usize_dec_lt(v_i_894_, v_sz_893_);
if (v___x_899_ == 0)
{
uint8_t v_tag_900_; 
lean_dec(v_a_891_);
v_tag_900_ = 0;
struct lean_results_1 _res = {v_b_895_, v_tag_900_};
return _res;
}
else
{
lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___f_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___f_906_; lean_object* v___x_907_; lean_object* v_a_908_; lean_object* v___y_909_; uint8_t v___y_910_; 
lean_dec_ref(v_b_895_);
v___x_901_ = l_Lean_Elab_Term_instImpl_00___x40_Lean_Elab_Term_TermElabM_2377040249____hygCtx___hyg_9_;
v___x_902_ = lean_box(0);
v___f_903_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___closed__0));
v___x_904_ = lean_box(v___x_890_);
v___x_905_ = lean_box(v___x_899_);
lean_inc(v_a_891_);
v___f_906_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__1___boxed), 11, 5);
lean_closure_set(v___f_906_, 0, v___x_901_);
lean_closure_set(v___f_906_, 1, v___x_904_);
lean_closure_set(v___f_906_, 2, v_a_891_);
lean_closure_set(v___f_906_, 3, v___x_902_);
lean_closure_set(v___f_906_, 4, v___x_905_);
v___x_907_ = lean_box(0);
v_a_908_ = lean_array_uget_borrowed(v_as_892_, v_i_894_);
lean_inc(v_a_908_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8(v___f_906_, v___f_903_, v___x_907_, v_a_908_, v___y_896_, v___y_897_);
v___y_909_ = _res.v0;
v___y_910_ = _res.v1;
}
if (v___y_910_ == 0)
{
lean_object* v___x_911_; size_t v___x_912_; size_t v___x_913_; 
lean_dec(v___y_909_);
v___x_911_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___closed__1));
v___x_912_ = ((size_t)1ULL);
v___x_913_ = lean_usize_add(v_i_894_, v___x_912_);
v_i_894_ = v___x_913_;
v_b_895_ = v___x_911_;
goto _start;
}
else
{
uint8_t v_tag_916_; 
lean_dec(v_a_891_);
v_tag_916_ = 1;
struct lean_results_1 _res = {v___y_909_, v_tag_916_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___boxed(lean_object* v___x_917_, lean_object* v_a_918_, lean_object* v_as_919_, lean_object* v_sz_920_, lean_object* v_i_921_, lean_object* v_b_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_){
_start:
{
uint8_t v___x_10168__boxed_926_; size_t v_sz_boxed_927_; size_t v_i_boxed_928_; lean_object* v_res_929_; 
v___x_10168__boxed_926_ = lean_unbox(v___x_917_);
v_sz_boxed_927_ = lean_unbox_usize(v_sz_920_);
lean_dec(v_sz_920_);
v_i_boxed_928_ = lean_unbox_usize(v_i_921_);
lean_dec(v_i_921_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23(v___x_10168__boxed_926_, v_a_918_, v_as_919_, v_sz_boxed_927_, v_i_boxed_928_, v_b_922_, v___y_923_, v___y_924_);
v_res_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_929_, 0, _res.v0);
}
lean_dec(v___y_924_);
lean_dec_ref(v___y_923_);
lean_dec_ref(v_as_919_);
return v_res_929_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15(uint8_t v___x_930_, lean_object* v_a_931_, lean_object* v_as_932_, size_t v_sz_933_, size_t v_i_934_, lean_object* v_b_935_, lean_object* v___y_936_, lean_object* v___y_937_){
_start:
{
uint8_t v___x_939_; 
v___x_939_ = lean_usize_dec_lt(v_i_934_, v_sz_933_);
if (v___x_939_ == 0)
{
uint8_t v_tag_940_; 
lean_dec(v_a_931_);
v_tag_940_ = 0;
struct lean_results_1 _res = {v_b_935_, v_tag_940_};
return _res;
}
else
{
lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___f_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___f_946_; lean_object* v___x_947_; lean_object* v_a_948_; lean_object* v___y_949_; uint8_t v___y_950_; 
lean_dec_ref(v_b_935_);
v___x_941_ = l_Lean_Elab_Term_instImpl_00___x40_Lean_Elab_Term_TermElabM_2377040249____hygCtx___hyg_9_;
v___x_942_ = lean_box(0);
v___f_943_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___closed__0));
v___x_944_ = lean_box(v___x_930_);
v___x_945_ = lean_box(v___x_939_);
lean_inc(v_a_931_);
v___f_946_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__1___boxed), 11, 5);
lean_closure_set(v___f_946_, 0, v___x_941_);
lean_closure_set(v___f_946_, 1, v___x_944_);
lean_closure_set(v___f_946_, 2, v_a_931_);
lean_closure_set(v___f_946_, 3, v___x_942_);
lean_closure_set(v___f_946_, 4, v___x_945_);
v___x_947_ = lean_box(0);
v_a_948_ = lean_array_uget_borrowed(v_as_932_, v_i_934_);
lean_inc(v_a_948_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8(v___f_946_, v___f_943_, v___x_947_, v_a_948_, v___y_936_, v___y_937_);
v___y_949_ = _res.v0;
v___y_950_ = _res.v1;
}
if (v___y_950_ == 0)
{
lean_object* v___x_951_; size_t v___x_952_; size_t v___x_953_; 
lean_dec(v___y_949_);
v___x_951_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___closed__1));
v___x_952_ = ((size_t)1ULL);
v___x_953_ = lean_usize_add(v_i_934_, v___x_952_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23(v___x_930_, v_a_931_, v_as_932_, v_sz_933_, v___x_953_, v___x_951_, v___y_936_, v___y_937_);
}
else
{
uint8_t v_tag_956_; 
lean_dec(v_a_931_);
v_tag_956_ = 1;
struct lean_results_1 _res = {v___y_949_, v_tag_956_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___boxed(lean_object* v___x_957_, lean_object* v_a_958_, lean_object* v_as_959_, lean_object* v_sz_960_, lean_object* v_i_961_, lean_object* v_b_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_){
_start:
{
uint8_t v___x_10233__boxed_966_; size_t v_sz_boxed_967_; size_t v_i_boxed_968_; lean_object* v_res_969_; 
v___x_10233__boxed_966_ = lean_unbox(v___x_957_);
v_sz_boxed_967_ = lean_unbox_usize(v_sz_960_);
lean_dec(v_sz_960_);
v_i_boxed_968_ = lean_unbox_usize(v_i_961_);
lean_dec(v_i_961_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15(v___x_10233__boxed_966_, v_a_958_, v_as_959_, v_sz_boxed_967_, v_i_boxed_968_, v_b_962_, v___y_963_, v___y_964_);
v_res_969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_969_, 0, _res.v0);
}
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
lean_dec_ref(v_as_959_);
return v_res_969_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21_spec__24(uint8_t v___x_973_, lean_object* v_a_974_, lean_object* v_as_975_, size_t v_sz_976_, size_t v_i_977_, lean_object* v_b_978_, lean_object* v___y_979_, lean_object* v___y_980_){
_start:
{
uint8_t v___x_982_; 
v___x_982_ = lean_usize_dec_lt(v_i_977_, v_sz_976_);
if (v___x_982_ == 0)
{
uint8_t v_tag_983_; 
lean_dec(v_a_974_);
v_tag_983_ = 0;
struct lean_results_1 _res = {v_b_978_, v_tag_983_};
return _res;
}
else
{
lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___f_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___f_989_; lean_object* v___x_990_; lean_object* v_a_991_; lean_object* v___y_992_; uint8_t v___y_993_; 
lean_dec_ref(v_b_978_);
v___x_984_ = l_Lean_Elab_Term_instImpl_00___x40_Lean_Elab_Term_TermElabM_2377040249____hygCtx___hyg_9_;
v___x_985_ = lean_box(0);
v___f_986_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___closed__0));
v___x_987_ = lean_box(v___x_973_);
v___x_988_ = lean_box(v___x_982_);
lean_inc(v_a_974_);
v___f_989_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__1___boxed), 11, 5);
lean_closure_set(v___f_989_, 0, v___x_984_);
lean_closure_set(v___f_989_, 1, v___x_987_);
lean_closure_set(v___f_989_, 2, v_a_974_);
lean_closure_set(v___f_989_, 3, v___x_985_);
lean_closure_set(v___f_989_, 4, v___x_988_);
v___x_990_ = lean_box(0);
v_a_991_ = lean_array_uget_borrowed(v_as_975_, v_i_977_);
lean_inc(v_a_991_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8(v___f_989_, v___f_986_, v___x_990_, v_a_991_, v___y_979_, v___y_980_);
v___y_992_ = _res.v0;
v___y_993_ = _res.v1;
}
if (v___y_993_ == 0)
{
lean_object* v___x_994_; size_t v___x_995_; size_t v___x_996_; 
lean_dec(v___y_992_);
v___x_994_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21_spec__24___closed__0));
v___x_995_ = ((size_t)1ULL);
v___x_996_ = lean_usize_add(v_i_977_, v___x_995_);
v_i_977_ = v___x_996_;
v_b_978_ = v___x_994_;
goto _start;
}
else
{
uint8_t v_tag_999_; 
lean_dec(v_a_974_);
v_tag_999_ = 1;
struct lean_results_1 _res = {v___y_992_, v_tag_999_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21_spec__24___boxed(lean_object* v___x_1000_, lean_object* v_a_1001_, lean_object* v_as_1002_, lean_object* v_sz_1003_, lean_object* v_i_1004_, lean_object* v_b_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_){
_start:
{
uint8_t v___x_10296__boxed_1009_; size_t v_sz_boxed_1010_; size_t v_i_boxed_1011_; lean_object* v_res_1012_; 
v___x_10296__boxed_1009_ = lean_unbox(v___x_1000_);
v_sz_boxed_1010_ = lean_unbox_usize(v_sz_1003_);
lean_dec(v_sz_1003_);
v_i_boxed_1011_ = lean_unbox_usize(v_i_1004_);
lean_dec(v_i_1004_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21_spec__24(v___x_10296__boxed_1009_, v_a_1001_, v_as_1002_, v_sz_boxed_1010_, v_i_boxed_1011_, v_b_1005_, v___y_1006_, v___y_1007_);
v_res_1012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1012_, 0, _res.v0);
}
lean_dec(v___y_1007_);
lean_dec_ref(v___y_1006_);
lean_dec_ref(v_as_1002_);
return v_res_1012_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21(uint8_t v___x_1013_, lean_object* v_a_1014_, lean_object* v_as_1015_, size_t v_sz_1016_, size_t v_i_1017_, lean_object* v_b_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_){
_start:
{
uint8_t v___x_1022_; 
v___x_1022_ = lean_usize_dec_lt(v_i_1017_, v_sz_1016_);
if (v___x_1022_ == 0)
{
uint8_t v_tag_1023_; 
lean_dec(v_a_1014_);
v_tag_1023_ = 0;
struct lean_results_1 _res = {v_b_1018_, v_tag_1023_};
return _res;
}
else
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___f_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___f_1029_; lean_object* v___x_1030_; lean_object* v_a_1031_; lean_object* v___y_1032_; uint8_t v___y_1033_; 
lean_dec_ref(v_b_1018_);
v___x_1024_ = l_Lean_Elab_Term_instImpl_00___x40_Lean_Elab_Term_TermElabM_2377040249____hygCtx___hyg_9_;
v___x_1025_ = lean_box(0);
v___f_1026_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15_spec__23___closed__0));
v___x_1027_ = lean_box(v___x_1013_);
v___x_1028_ = lean_box(v___x_1022_);
lean_inc(v_a_1014_);
v___f_1029_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15___lam__1___boxed), 11, 5);
lean_closure_set(v___f_1029_, 0, v___x_1024_);
lean_closure_set(v___f_1029_, 1, v___x_1027_);
lean_closure_set(v___f_1029_, 2, v_a_1014_);
lean_closure_set(v___f_1029_, 3, v___x_1025_);
lean_closure_set(v___f_1029_, 4, v___x_1028_);
v___x_1030_ = lean_box(0);
v_a_1031_ = lean_array_uget_borrowed(v_as_1015_, v_i_1017_);
lean_inc(v_a_1031_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_visitM_x27_go___at___00Lean_Linter_Coe_coeLinter_spec__8(v___f_1029_, v___f_1026_, v___x_1030_, v_a_1031_, v___y_1019_, v___y_1020_);
v___y_1032_ = _res.v0;
v___y_1033_ = _res.v1;
}
if (v___y_1033_ == 0)
{
lean_object* v___x_1034_; size_t v___x_1035_; size_t v___x_1036_; 
lean_dec(v___y_1032_);
v___x_1034_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21_spec__24___closed__0));
v___x_1035_ = ((size_t)1ULL);
v___x_1036_ = lean_usize_add(v_i_1017_, v___x_1035_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21_spec__24(v___x_1013_, v_a_1014_, v_as_1015_, v_sz_1016_, v___x_1036_, v___x_1034_, v___y_1019_, v___y_1020_);
}
else
{
uint8_t v_tag_1039_; 
lean_dec(v_a_1014_);
v_tag_1039_ = 1;
struct lean_results_1 _res = {v___y_1032_, v_tag_1039_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21___boxed(lean_object* v___x_1040_, lean_object* v_a_1041_, lean_object* v_as_1042_, lean_object* v_sz_1043_, lean_object* v_i_1044_, lean_object* v_b_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
uint8_t v___x_10359__boxed_1049_; size_t v_sz_boxed_1050_; size_t v_i_boxed_1051_; lean_object* v_res_1052_; 
v___x_10359__boxed_1049_ = lean_unbox(v___x_1040_);
v_sz_boxed_1050_ = lean_unbox_usize(v_sz_1043_);
lean_dec(v_sz_1043_);
v_i_boxed_1051_ = lean_unbox_usize(v_i_1044_);
lean_dec(v_i_1044_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21(v___x_10359__boxed_1049_, v_a_1041_, v_as_1042_, v_sz_boxed_1050_, v_i_boxed_1051_, v_b_1045_, v___y_1046_, v___y_1047_);
v_res_1052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1052_, 0, _res.v0);
}
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec_ref(v_as_1042_);
return v_res_1052_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14(lean_object* v_init_1053_, uint8_t v___x_1054_, lean_object* v_a_1055_, lean_object* v_n_1056_, lean_object* v_b_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_){
_start:
{
if (lean_ptr_tag(v_n_1056_) == 0)
{
lean_object* v_cs_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; size_t v_sz_1064_; size_t v___x_1065_; lean_object* v___y_1066_; uint8_t v___y_1067_; 
v_cs_1061_ = lean_ctor_get(v_n_1056_, 0);
v___x_1062_ = lean_box(0);
v___x_1063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
lean_ctor_set(v___x_1063_, 1, v_b_1057_);
v_sz_1064_ = lean_array_size(v_cs_1061_);
v___x_1065_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__20(v_init_1053_, v___x_1054_, v_a_1055_, v_cs_1061_, v_sz_1064_, v___x_1065_, v___x_1063_, v___y_1058_, v___y_1059_);
v___y_1066_ = _res.v0;
v___y_1067_ = _res.v1;
}
if (v___y_1067_ == 0)
{
lean_object* v_fst_1068_; 
v_fst_1068_ = lean_ctor_get(v___y_1066_, 0);
if (!lean_is_scalar(v_fst_1068_))
{
lean_object* v_val_1072_; uint8_t v_tag_1073_; 
lean_inc_ref(v_fst_1068_);
lean_dec(v___y_1066_);
v_val_1072_ = lean_ctor_get(v_fst_1068_, 0);
lean_inc(v_val_1072_);
lean_dec_ref_known(v_fst_1068_, 1);
v_tag_1073_ = 0;
struct lean_results_1 _res = {v_val_1072_, v_tag_1073_};
return _res;
}
else
{
lean_object* v_snd_1069_; lean_object* v___x_1070_; uint8_t v_tag_1071_; 
v_snd_1069_ = lean_ctor_get(v___y_1066_, 1);
lean_inc(v_snd_1069_);
lean_dec(v___y_1066_);
v___x_1070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1070_, 0, v_snd_1069_);
v_tag_1071_ = 0;
struct lean_results_1 _res = {v___x_1070_, v_tag_1071_};
return _res;
}
}
else
{
uint8_t v_tag_1074_; 
v_tag_1074_ = 1;
struct lean_results_1 _res = {v___y_1066_, v_tag_1074_};
return _res;
}
}
else
{
lean_object* v_vs_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; size_t v_sz_1078_; size_t v___x_1079_; lean_object* v___y_1080_; uint8_t v___y_1081_; 
v_vs_1075_ = lean_ctor_get(v_n_1056_, 0);
v___x_1076_ = lean_box(0);
v___x_1077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
lean_ctor_set(v___x_1077_, 1, v_b_1057_);
v_sz_1078_ = lean_array_size(v_vs_1075_);
v___x_1079_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__21(v___x_1054_, v_a_1055_, v_vs_1075_, v_sz_1078_, v___x_1079_, v___x_1077_, v___y_1058_, v___y_1059_);
v___y_1080_ = _res.v0;
v___y_1081_ = _res.v1;
}
if (v___y_1081_ == 0)
{
lean_object* v_fst_1082_; 
v_fst_1082_ = lean_ctor_get(v___y_1080_, 0);
if (!lean_is_scalar(v_fst_1082_))
{
lean_object* v_val_1086_; uint8_t v_tag_1087_; 
lean_inc_ref(v_fst_1082_);
lean_dec(v___y_1080_);
v_val_1086_ = lean_ctor_get(v_fst_1082_, 0);
lean_inc(v_val_1086_);
lean_dec_ref_known(v_fst_1082_, 1);
v_tag_1087_ = 0;
struct lean_results_1 _res = {v_val_1086_, v_tag_1087_};
return _res;
}
else
{
lean_object* v_snd_1083_; lean_object* v___x_1084_; uint8_t v_tag_1085_; 
v_snd_1083_ = lean_ctor_get(v___y_1080_, 1);
lean_inc(v_snd_1083_);
lean_dec(v___y_1080_);
v___x_1084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1084_, 0, v_snd_1083_);
v_tag_1085_ = 0;
struct lean_results_1 _res = {v___x_1084_, v_tag_1085_};
return _res;
}
}
else
{
uint8_t v_tag_1088_; 
v_tag_1088_ = 1;
struct lean_results_1 _res = {v___y_1080_, v_tag_1088_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__20(lean_object* v_init_1089_, uint8_t v___x_1090_, lean_object* v_a_1091_, lean_object* v_as_1092_, size_t v_sz_1093_, size_t v_i_1094_, lean_object* v_b_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_){
_start:
{
uint8_t v___x_1099_; 
v___x_1099_ = lean_usize_dec_lt(v_i_1094_, v_sz_1093_);
if (v___x_1099_ == 0)
{
uint8_t v_tag_1100_; 
lean_dec(v_a_1091_);
v_tag_1100_ = 0;
struct lean_results_1 _res = {v_b_1095_, v_tag_1100_};
return _res;
}
else
{
lean_object* v_snd_1101_; lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1123_; 
v_snd_1101_ = lean_ctor_get(v_b_1095_, 1);
v_isSharedCheck_1123_ = !lean_is_exclusive(v_b_1095_);
if (v_isSharedCheck_1123_ == 0)
{
lean_object* v_unused_1124_; 
v_unused_1124_ = lean_ctor_get(v_b_1095_, 0);
lean_dec(v_unused_1124_);
v___x_1103_ = v_b_1095_;
v_isShared_1104_ = v_isSharedCheck_1123_;
goto v_resetjp_1102_;
}
else
{
lean_inc(v_snd_1101_);
lean_dec(v_b_1095_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1123_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
lean_object* v___x_1105_; lean_object* v_a_1106_; lean_object* v___y_1107_; uint8_t v___y_1108_; 
v___x_1105_ = lean_box(0);
v_a_1106_ = lean_array_uget_borrowed(v_as_1092_, v_i_1094_);
lean_inc(v_snd_1101_);
lean_inc(v_a_1091_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14(v_init_1089_, v___x_1090_, v_a_1091_, v_a_1106_, v_snd_1101_, v___y_1096_, v___y_1097_);
v___y_1107_ = _res.v0;
v___y_1108_ = _res.v1;
}
if (v___y_1108_ == 0)
{
if (lean_obj_tag(v___y_1107_) == 0)
{
lean_object* v___x_1109_; lean_object* v___x_1111_; 
lean_dec(v_a_1091_);
v___x_1109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1109_, 0, v___y_1107_);
if (v_isShared_1104_ == 0)
{
lean_ctor_set(v___x_1103_, 0, v___x_1109_);
v___x_1111_ = v___x_1103_;
goto v_reusejp_1110_;
}
else
{
lean_object* v_reuseFailAlloc_1113_; 
v_reuseFailAlloc_1113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1113_, 0, v___x_1109_);
lean_ctor_set(v_reuseFailAlloc_1113_, 1, v_snd_1101_);
v___x_1111_ = v_reuseFailAlloc_1113_;
goto v_reusejp_1110_;
}
v_reusejp_1110_:
{
uint8_t v_tag_1112_; 
v_tag_1112_ = 0;
struct lean_results_1 _res = {v___x_1111_, v_tag_1112_};
return _res;
}
}
else
{
lean_object* v_a_1114_; lean_object* v___x_1116_; 
lean_dec(v_snd_1101_);
v_a_1114_ = lean_ctor_get(v___y_1107_, 0);
lean_inc(v_a_1114_);
lean_dec_ref_known(v___y_1107_, 1);
if (v_isShared_1104_ == 0)
{
lean_ctor_set(v___x_1103_, 1, v_a_1114_);
lean_ctor_set(v___x_1103_, 0, v___x_1105_);
v___x_1116_ = v___x_1103_;
goto v_reusejp_1115_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v___x_1105_);
lean_ctor_set(v_reuseFailAlloc_1121_, 1, v_a_1114_);
v___x_1116_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1115_;
}
v_reusejp_1115_:
{
size_t v___x_1117_; size_t v___x_1118_; 
v___x_1117_ = ((size_t)1ULL);
v___x_1118_ = lean_usize_add(v_i_1094_, v___x_1117_);
v_i_1094_ = v___x_1118_;
v_b_1095_ = v___x_1116_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1122_; 
lean_del_object(v___x_1103_);
lean_dec(v_snd_1101_);
lean_dec(v_a_1091_);
v_tag_1122_ = 1;
struct lean_results_1 _res = {v___y_1107_, v_tag_1122_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__20___boxed(lean_object* v_init_1125_, lean_object* v___x_1126_, lean_object* v_a_1127_, lean_object* v_as_1128_, lean_object* v_sz_1129_, lean_object* v_i_1130_, lean_object* v_b_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_){
_start:
{
uint8_t v___x_10425__boxed_1135_; size_t v_sz_boxed_1136_; size_t v_i_boxed_1137_; lean_object* v_res_1138_; 
v___x_10425__boxed_1135_ = lean_unbox(v___x_1126_);
v_sz_boxed_1136_ = lean_unbox_usize(v_sz_1129_);
lean_dec(v_sz_1129_);
v_i_boxed_1137_ = lean_unbox_usize(v_i_1130_);
lean_dec(v_i_1130_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14_spec__20(v_init_1125_, v___x_10425__boxed_1135_, v_a_1127_, v_as_1128_, v_sz_boxed_1136_, v_i_boxed_1137_, v_b_1131_, v___y_1132_, v___y_1133_);
v_res_1138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1138_, 0, _res.v0);
}
lean_dec(v___y_1133_);
lean_dec_ref(v___y_1132_);
lean_dec_ref(v_as_1128_);
return v_res_1138_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14___boxed(lean_object* v_init_1139_, lean_object* v___x_1140_, lean_object* v_a_1141_, lean_object* v_n_1142_, lean_object* v_b_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_){
_start:
{
uint8_t v___x_10446__boxed_1147_; lean_object* v_res_1148_; 
v___x_10446__boxed_1147_ = lean_unbox(v___x_1140_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14(v_init_1139_, v___x_10446__boxed_1147_, v_a_1141_, v_n_1142_, v_b_1143_, v___y_1144_, v___y_1145_);
v_res_1148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1148_, 0, _res.v0);
}
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec_ref(v_n_1142_);
return v_res_1148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9(uint8_t v___x_1149_, lean_object* v_a_1150_, lean_object* v_t_1151_, lean_object* v_init_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_){
_start:
{
lean_object* v_root_1156_; lean_object* v_tail_1157_; lean_object* v___y_1158_; uint8_t v___y_1159_; 
v_root_1156_ = lean_ctor_get(v_t_1151_, 0);
v_tail_1157_ = lean_ctor_get(v_t_1151_, 1);
lean_inc(v_a_1150_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__14(v_init_1152_, v___x_1149_, v_a_1150_, v_root_1156_, v_init_1152_, v___y_1153_, v___y_1154_);
v___y_1158_ = _res.v0;
v___y_1159_ = _res.v1;
}
if (v___y_1159_ == 0)
{
if (lean_obj_tag(v___y_1158_) == 0)
{
lean_object* v_a_1160_; uint8_t v_tag_1161_; 
lean_dec(v_a_1150_);
v_a_1160_ = lean_ctor_get(v___y_1158_, 0);
lean_inc(v_a_1160_);
lean_dec_ref_known(v___y_1158_, 1);
v_tag_1161_ = 0;
struct lean_results_1 _res = {v_a_1160_, v_tag_1161_};
return _res;
}
else
{
lean_object* v_a_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; size_t v_sz_1165_; size_t v___x_1166_; lean_object* v___y_1167_; uint8_t v___y_1168_; 
v_a_1162_ = lean_ctor_get(v___y_1158_, 0);
lean_inc(v_a_1162_);
lean_dec_ref_known(v___y_1158_, 1);
v___x_1163_ = lean_box(0);
v___x_1164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1164_, 0, v___x_1163_);
lean_ctor_set(v___x_1164_, 1, v_a_1162_);
v_sz_1165_ = lean_array_size(v_tail_1157_);
v___x_1166_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9_spec__15(v___x_1149_, v_a_1150_, v_tail_1157_, v_sz_1165_, v___x_1166_, v___x_1164_, v___y_1153_, v___y_1154_);
v___y_1167_ = _res.v0;
v___y_1168_ = _res.v1;
}
if (v___y_1168_ == 0)
{
lean_object* v_fst_1169_; 
v_fst_1169_ = lean_ctor_get(v___y_1167_, 0);
if (!lean_is_scalar(v_fst_1169_))
{
lean_object* v_val_1172_; uint8_t v_tag_1173_; 
lean_inc_ref(v_fst_1169_);
lean_dec(v___y_1167_);
v_val_1172_ = lean_ctor_get(v_fst_1169_, 0);
lean_inc(v_val_1172_);
lean_dec_ref_known(v_fst_1169_, 1);
v_tag_1173_ = 0;
struct lean_results_1 _res = {v_val_1172_, v_tag_1173_};
return _res;
}
else
{
lean_object* v_snd_1170_; uint8_t v_tag_1171_; 
v_snd_1170_ = lean_ctor_get(v___y_1167_, 1);
lean_inc(v_snd_1170_);
lean_dec(v___y_1167_);
v_tag_1171_ = 0;
struct lean_results_1 _res = {v_snd_1170_, v_tag_1171_};
return _res;
}
}
else
{
uint8_t v_tag_1174_; 
v_tag_1174_ = 1;
struct lean_results_1 _res = {v___y_1167_, v_tag_1174_};
return _res;
}
}
}
else
{
uint8_t v_tag_1175_; 
lean_dec(v_a_1150_);
v_tag_1175_ = 1;
struct lean_results_1 _res = {v___y_1158_, v_tag_1175_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9___boxed(lean_object* v___x_1176_, lean_object* v_a_1177_, lean_object* v_t_1178_, lean_object* v_init_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
uint8_t v___x_10557__boxed_1183_; lean_object* v_res_1184_; 
v___x_10557__boxed_1183_ = lean_unbox(v___x_1176_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9(v___x_10557__boxed_1183_, v_a_1177_, v_t_1178_, v_init_1179_, v___y_1180_, v___y_1181_);
v_res_1184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1184_, 0, _res.v0);
}
lean_dec(v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec_ref(v_t_1178_);
return v_res_1184_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___x_1185_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_1186_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1185_);
return v___x_1186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg(lean_object* v_o_1187_, lean_object* v___y_1188_){
_start:
{
lean_object* v___x_1190_; lean_object* v_env_1191_; lean_object* v___x_1192_; lean_object* v_toEnvExtension_1193_; lean_object* v_asyncMode_1194_; lean_object* v___x_1195_; uint8_t v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v_state_1199_; lean_object* v_merged_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1208_; 
v___x_1190_ = lean_st_ref_get(v___y_1188_);
v_env_1191_ = lean_ctor_get(v___x_1190_, 0);
lean_inc_ref(v_env_1191_);
lean_dec(v___x_1190_);
v___x_1192_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_1193_ = lean_ctor_get(v___x_1192_, 0);
v_asyncMode_1194_ = lean_ctor_get(v_toEnvExtension_1193_, 2);
v___x_1195_ = lean_box(0);
v___x_1196_ = 0;
v___x_1197_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg___closed__0);
v___x_1198_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1197_, v_toEnvExtension_1193_, v_env_1191_, v_asyncMode_1194_, v___x_1195_, v___x_1196_);
lean_dec_ref(v_env_1191_);
v_state_1199_ = lean_ctor_get(v___x_1198_, 1);
lean_inc(v_state_1199_);
lean_dec(v___x_1198_);
v_merged_1200_ = lean_ctor_get(v_state_1199_, 0);
v_isSharedCheck_1208_ = !lean_is_exclusive(v_state_1199_);
if (v_isSharedCheck_1208_ == 0)
{
lean_object* v_unused_1209_; 
v_unused_1209_ = lean_ctor_get(v_state_1199_, 1);
lean_dec(v_unused_1209_);
v___x_1202_ = v_state_1199_;
v_isShared_1203_ = v_isSharedCheck_1208_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_merged_1200_);
lean_dec(v_state_1199_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1208_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
lean_object* v___x_1205_; 
if (v_isShared_1203_ == 0)
{
lean_ctor_set(v___x_1202_, 1, v_merged_1200_);
lean_ctor_set(v___x_1202_, 0, v_o_1187_);
v___x_1205_ = v___x_1202_;
goto v_reusejp_1204_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v_o_1187_);
lean_ctor_set(v_reuseFailAlloc_1207_, 1, v_merged_1200_);
v___x_1205_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1204_;
}
v_reusejp_1204_:
{
uint8_t v_tag_1206_; 
v_tag_1206_ = 0;
struct lean_results_1 _res = {v___x_1205_, v_tag_1206_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg___boxed(lean_object* v_o_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_){
_start:
{
lean_object* v_res_1213_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg(v_o_1210_, v___y_1211_);
v_res_1213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1213_, 0, _res.v0);
}
lean_dec(v___y_1211_);
return v_res_1213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1(lean_object* v___y_1214_, lean_object* v___y_1215_){
_start:
{
lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v_scopes_1219_; lean_object* v___x_1220_; lean_object* v_opts_1221_; 
v___x_1217_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1218_ = lean_st_ref_get(v___y_1215_);
v_scopes_1219_ = lean_ctor_get(v___x_1218_, 2);
lean_inc(v_scopes_1219_);
lean_dec(v___x_1218_);
v___x_1220_ = l_List_head_x21___redArg(v___x_1217_, v_scopes_1219_);
lean_dec(v_scopes_1219_);
v_opts_1221_ = lean_ctor_get(v___x_1220_, 1);
lean_inc_ref(v_opts_1221_);
lean_dec(v___x_1220_);
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg(v_opts_1221_, v___y_1215_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1___boxed(lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_){
_start:
{
lean_object* v_res_1227_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1(v___y_1224_, v___y_1225_);
v_res_1227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1227_, 0, _res.v0);
}
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
return v_res_1227_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_Coe_coeLinter___lam__0(lean_object* v_x_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_){
_start:
{
lean_object* v___y_1232_; uint8_t v___y_1233_; lean_object* v___y_1234_; uint8_t v___y_1235_; lean_object* v___x_1236_; uint8_t v___x_1237_; lean_object* v___y_1238_; uint8_t v___y_1239_; lean_object* v___x_1240_; lean_object* v___y_1241_; uint8_t v___y_1242_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Linter_Coe_coeLinter_spec__0___redArg(v___y_1230_);
v___y_1232_ = _res.v0;
v___y_1233_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1(v___y_1229_, v___y_1230_);
v___y_1234_ = _res.v0;
v___y_1235_ = _res.v1;
}
v___x_1236_ = l_Lean_Linter_Coe_linter_deprecatedCoercions;
v___x_1237_ = l_Lean_Linter_getLinterValue(v___x_1236_, v___y_1234_);
lean_dec(v___y_1234_);
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00Lean_Linter_Coe_coeLinter_spec__2___redArg(v___y_1230_);
v___y_1238_ = _res.v0;
v___y_1239_ = _res.v1;
}
v___x_1240_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Linter_Coe_coeLinter_spec__9(v___x_1237_, v___y_1232_, v___y_1238_, v___x_1240_, v___y_1229_, v___y_1230_);
v___y_1241_ = _res.v0;
v___y_1242_ = _res.v1;
}
lean_dec(v___y_1238_);
if (v___y_1242_ == 0)
{
uint8_t v_tag_1243_; 
lean_dec(v___y_1241_);
v_tag_1243_ = 0;
struct lean_results_1 _res = {v___x_1240_, v_tag_1243_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1241_, v___y_1242_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_Coe_coeLinter___lam__0___boxed(lean_object* v_x_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_){
_start:
{
lean_object* v_res_1248_; 
{
struct lean_results_1 _res = l_Lean_Linter_Coe_coeLinter___lam__0(v_x_1244_, v___y_1245_, v___y_1246_);
v_res_1248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1248_, 0, _res.v0);
}
lean_dec(v___y_1246_);
lean_dec_ref(v___y_1245_);
lean_dec(v_x_1244_);
return v_res_1248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1(lean_object* v_o_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_){
_start:
{
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___redArg(v_o_1260_, v___y_1262_);
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1___boxed(lean_object* v_o_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_){
_start:
{
lean_object* v_res_1270_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_Coe_coeLinter_spec__1_spec__1(v_o_1266_, v___y_1267_, v___y_1268_);
v_res_1270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1270_, 0, _res.v0);
}
lean_dec(v___y_1268_);
lean_dec_ref(v___y_1267_);
return v_res_1270_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7(uint8_t v___x_1271_, lean_object* v_i_1272_, lean_object* v_a_1273_, lean_object* v_as_1274_, lean_object* v_as_x27_1275_, lean_object* v_b_1276_, lean_object* v_a_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___redArg(v___x_1271_, v_i_1272_, v_a_1273_, v_as_x27_1275_, v_b_1276_, v___y_1278_, v___y_1279_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7___boxed(lean_object* v___x_1283_, lean_object* v_i_1284_, lean_object* v_a_1285_, lean_object* v_as_1286_, lean_object* v_as_x27_1287_, lean_object* v_b_1288_, lean_object* v_a_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_){
_start:
{
uint8_t v___x_10763__boxed_1293_; lean_object* v_res_1294_; 
v___x_10763__boxed_1293_ = lean_unbox(v___x_1283_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_Coe_coeLinter_spec__7(v___x_10763__boxed_1293_, v_i_1284_, v_a_1285_, v_as_1286_, v_as_x27_1287_, v_b_1288_, v_a_1289_, v___y_1290_, v___y_1291_);
v_res_1294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1294_, 0, _res.v0);
}
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec(v_as_x27_1287_);
lean_dec(v_as_1286_);
lean_dec(v_a_1285_);
return v_res_1294_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8(lean_object* v_msgData_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___redArg(v_msgData_1295_, v___y_1297_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8___boxed(lean_object* v_msgData_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v_res_1305_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_Coe_coeLinter_spec__5_spec__7_spec__8(v_msgData_1301_, v___y_1302_, v___y_1303_);
v_res_1305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1305_, 0, _res.v0);
}
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
return v_res_1305_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_650813316____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1307_; 
v___x_1307_ = ((lean_object*)(l_Lean_Linter_Coe_coeLinter));
return l_Lean_Elab_Command_addLinter(v___x_1307_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_650813316____hygCtx___hyg_2____boxed(lean_object* v_a_1310_){
_start:
{
lean_object* v_res_1311_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_650813316____hygCtx___hyg_2_();
v_res_1311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1311_, 0, _res.v0);
}
return v_res_1311_;
}
}
lean_object* runtime_initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_InfoTree_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Init(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Term_TermElabM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Linter_Coe(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_InfoTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Term_TermElabM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_2393295658____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_Coe_linter_deprecatedCoercions = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_Coe_linter_deprecatedCoercions);
lean_dec_ref(res);
res = l___private_Lean_Linter_Coe_0__Lean_Linter_Coe_initFn_00___x40_Lean_Linter_Coe_650813316____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Linter_Coe(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* initialize_Lean_Elab_InfoTree_Util(uint8_t builtin);
lean_object* initialize_Lean_Linter_Init(uint8_t builtin);
lean_object* initialize_Lean_Elab_Term_TermElabM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Linter_Coe(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_InfoTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Term_TermElabM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Linter_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Linter_Coe(builtin);
}
#ifdef __cplusplus
}
#endif
