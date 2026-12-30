// Lean compiler output
// Module: Lean.Linter.DefProp
// Imports: public import Lean.Linter.Basic public import Lean.Linter.Util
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
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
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
extern lean_object* l_Lean_Linter_linterSetsExt;
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Linter_getDeclsByBody(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_ConstantInfo_isDefinition(lean_object*);
lean_object* l_Lean_ConstantInfo_hints(lean_object*);
uint8_t l_Lean_ReducibilityHints_isAbbrev(lean_object*);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_liftTermElabM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t l_Lean_MessageLog_hasErrors(lean_object*);
lean_object* l_Lean_withSetOptionIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_addLinter(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_DefProp_0__Lean_Linter_initFn_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_DefProp_0__Lean_Linter_initFn_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "defProp"};
static const lean_object* l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(208, 155, 102, 62, 63, 148, 150, 28)}};
static const lean_object* l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 175, .m_capacity = 175, .m_length = 174, .m_data = "enable the `defProp` linter, which warns when a `def` is used to introduce a declaration whose type is a `Prop`; such a declaration should be written using `theorem` instead."};
static const lean_object* l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__3_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linter"};
static const lean_object* l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__0_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(53, 243, 121, 207, 53, 172, 203, 87)}};
static const lean_ctor_object l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__1_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(11, 14, 230, 184, 252, 64, 196, 245)}};
static const lean_object* l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_linter_defProp;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00Lean_Linter_DefProp_defPropLinter_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00Lean_Linter_DefProp_defPropLinter_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00Lean_Linter_DefProp_defPropLinter_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00Lean_Linter_DefProp_defPropLinter_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___lam__0___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__11___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Definition `"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__1;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "` is a proposition; use `theorem` instead of `def`"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__2_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9_spec__11___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9_spec__11___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9_spec__11(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7_spec__11___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7_spec__11___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7_spec__11(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_DefProp_defPropLinter___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_DefProp_defPropLinter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Linter_DefProp_defPropLinter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_DefProp_defPropLinter___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Linter_DefProp_defPropLinter___closed__0 = (const lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__0_value;
static const lean_closure_object l_Lean_Linter_DefProp_defPropLinter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_withSetOptionIn___boxed, .m_arity = 6, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__0_value)} };
static const lean_object* l_Lean_Linter_DefProp_defPropLinter___closed__1 = (const lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__1_value;
static const lean_string_object l_Lean_Linter_DefProp_defPropLinter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "DefProp"};
static const lean_object* l_Lean_Linter_DefProp_defPropLinter___closed__2 = (const lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__2_value;
static const lean_string_object l_Lean_Linter_DefProp_defPropLinter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "defPropLinter"};
static const lean_object* l_Lean_Linter_DefProp_defPropLinter___closed__3 = (const lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__3_value;
static const lean_ctor_object l_Lean_Linter_DefProp_defPropLinter___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__5_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Linter_DefProp_defPropLinter___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__6_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l_Lean_Linter_DefProp_defPropLinter___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__4_value_aux_1),((lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(101, 170, 97, 95, 31, 222, 192, 208)}};
static const lean_ctor_object l_Lean_Linter_DefProp_defPropLinter___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__4_value_aux_2),((lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__3_value),LEAN_SCALAR_PTR_LITERAL(157, 41, 87, 225, 127, 238, 120, 159)}};
static const lean_object* l_Lean_Linter_DefProp_defPropLinter___closed__4 = (const lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__4_value;
static const lean_ctor_object l_Lean_Linter_DefProp_defPropLinter___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__1_value),((lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__4_value)}};
static const lean_object* l_Lean_Linter_DefProp_defPropLinter___closed__5 = (const lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__5_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_DefProp_defPropLinter = (const lean_object*)&l_Lean_Linter_DefProp_defPropLinter___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_DefProp_0__Lean_Linter_DefProp_initFn_00___x40_Lean_Linter_DefProp_3668228144____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_DefProp_0__Lean_Linter_DefProp_initFn_00___x40_Lean_Linter_DefProp_3668228144____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_DefProp_0__Lean_Linter_initFn_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_DefProp_0__Lean_Linter_initFn_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Linter_DefProp_0__Lean_Linter_initFn_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_40_ = ((lean_object*)(l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__2_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_));
v___x_41_ = ((lean_object*)(l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__4_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_));
v___x_42_ = ((lean_object*)(l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn___closed__7_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Linter_DefProp_0__Lean_Linter_initFn_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4__spec__0(v___x_40_, v___x_41_, v___x_42_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4____boxed(lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4_();
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00Lean_Linter_DefProp_defPropLinter_spec__1___redArg(lean_object* v___y_47_){
_start:
{
lean_object* v___x_49_; lean_object* v_infoState_50_; lean_object* v_trees_51_; uint8_t v_tag_52_; 
v___x_49_ = lean_st_ref_get(v___y_47_);
v_infoState_50_ = lean_ctor_get(v___x_49_, 8);
lean_inc_ref(v_infoState_50_);
lean_dec(v___x_49_);
v_trees_51_ = lean_ctor_get(v_infoState_50_, 2);
lean_inc_ref(v_trees_51_);
lean_dec_ref(v_infoState_50_);
v_tag_52_ = 0;
struct lean_results_1 _res = {v_trees_51_, v_tag_52_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00Lean_Linter_DefProp_defPropLinter_spec__1___redArg___boxed(lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
lean_object* v_res_55_; 
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00Lean_Linter_DefProp_defPropLinter_spec__1___redArg(v___y_53_);
v_res_55_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_55_, 0, _res.v0);
}
lean_dec(v___y_53_);
return v_res_55_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00Lean_Linter_DefProp_defPropLinter_spec__1(lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
return l_Lean_Elab_getInfoTrees___at___00Lean_Linter_DefProp_defPropLinter_spec__1___redArg(v___y_57_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00Lean_Linter_DefProp_defPropLinter_spec__1___boxed(lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00Lean_Linter_DefProp_defPropLinter_spec__1(v___y_61_, v___y_62_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
return v_res_64_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_66_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_65_);
return v___x_66_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg(lean_object* v_o_67_, lean_object* v___y_68_){
_start:
{
lean_object* v___x_70_; lean_object* v_env_71_; lean_object* v___x_72_; lean_object* v_toEnvExtension_73_; lean_object* v_asyncMode_74_; lean_object* v___x_75_; uint8_t v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v_state_79_; lean_object* v_merged_80_; lean_object* v___x_82_; uint8_t v_isShared_83_; uint8_t v_isSharedCheck_88_; 
v___x_70_ = lean_st_ref_get(v___y_68_);
v_env_71_ = lean_ctor_get(v___x_70_, 0);
lean_inc_ref(v_env_71_);
lean_dec(v___x_70_);
v___x_72_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_73_ = lean_ctor_get(v___x_72_, 0);
v_asyncMode_74_ = lean_ctor_get(v_toEnvExtension_73_, 2);
v___x_75_ = lean_box(0);
v___x_76_ = 0;
v___x_77_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg___closed__0);
v___x_78_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_77_, v_toEnvExtension_73_, v_env_71_, v_asyncMode_74_, v___x_75_, v___x_76_);
lean_dec_ref(v_env_71_);
v_state_79_ = lean_ctor_get(v___x_78_, 1);
lean_inc(v_state_79_);
lean_dec(v___x_78_);
v_merged_80_ = lean_ctor_get(v_state_79_, 0);
v_isSharedCheck_88_ = !lean_is_exclusive(v_state_79_);
if (v_isSharedCheck_88_ == 0)
{
lean_object* v_unused_89_; 
v_unused_89_ = lean_ctor_get(v_state_79_, 1);
lean_dec(v_unused_89_);
v___x_82_ = v_state_79_;
v_isShared_83_ = v_isSharedCheck_88_;
goto v_resetjp_81_;
}
else
{
lean_inc(v_merged_80_);
lean_dec(v_state_79_);
v___x_82_ = lean_box(0);
v_isShared_83_ = v_isSharedCheck_88_;
goto v_resetjp_81_;
}
v_resetjp_81_:
{
lean_object* v___x_85_; 
if (v_isShared_83_ == 0)
{
lean_ctor_set(v___x_82_, 1, v_merged_80_);
lean_ctor_set(v___x_82_, 0, v_o_67_);
v___x_85_ = v___x_82_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v_o_67_);
lean_ctor_set(v_reuseFailAlloc_87_, 1, v_merged_80_);
v___x_85_ = v_reuseFailAlloc_87_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
uint8_t v_tag_86_; 
v_tag_86_ = 0;
struct lean_results_1 _res = {v___x_85_, v_tag_86_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg___boxed(lean_object* v_o_90_, lean_object* v___y_91_, lean_object* v___y_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg(v_o_90_, v___y_91_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec(v___y_91_);
return v_res_93_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0(lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v_scopes_99_; lean_object* v___x_100_; lean_object* v_opts_101_; 
v___x_97_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_98_ = lean_st_ref_get(v___y_95_);
v_scopes_99_ = lean_ctor_get(v___x_98_, 2);
lean_inc(v_scopes_99_);
lean_dec(v___x_98_);
v___x_100_ = l_List_head_x21___redArg(v___x_97_, v_scopes_99_);
lean_dec(v_scopes_99_);
v_opts_101_ = lean_ctor_get(v___x_100_, 1);
lean_inc_ref(v_opts_101_);
lean_dec(v___x_100_);
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg(v_opts_101_, v___y_95_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0___boxed(lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
lean_object* v_res_107_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0(v___y_104_, v___y_105_);
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
lean_dec(v___y_105_);
lean_dec_ref(v___y_104_);
return v_res_107_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_108_; 
v___x_108_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_108_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__1(void){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__0);
v___x_110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_110_, 0, v___x_109_);
return v___x_110_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__2(void){
_start:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_111_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__1);
v___x_112_ = lean_unsigned_to_nat(0u);
v___x_113_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_113_, 0, v___x_112_);
lean_ctor_set(v___x_113_, 1, v___x_112_);
lean_ctor_set(v___x_113_, 2, v___x_112_);
lean_ctor_set(v___x_113_, 3, v___x_112_);
lean_ctor_set(v___x_113_, 4, v___x_111_);
lean_ctor_set(v___x_113_, 5, v___x_111_);
lean_ctor_set(v___x_113_, 6, v___x_111_);
lean_ctor_set(v___x_113_, 7, v___x_111_);
lean_ctor_set(v___x_113_, 8, v___x_111_);
lean_ctor_set(v___x_113_, 9, v___x_111_);
lean_ctor_set(v___x_113_, 10, v___x_111_);
return v___x_113_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__3(void){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_114_ = lean_unsigned_to_nat(32u);
v___x_115_ = lean_mk_empty_array_with_capacity(v___x_114_);
v___x_116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_116_, 0, v___x_115_);
return v___x_116_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__4(void){
_start:
{
size_t v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_117_ = ((size_t)5ULL);
v___x_118_ = lean_unsigned_to_nat(0u);
v___x_119_ = lean_unsigned_to_nat(32u);
v___x_120_ = lean_mk_empty_array_with_capacity(v___x_119_);
v___x_121_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__3);
v___x_122_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_122_, 0, v___x_121_);
lean_ctor_set(v___x_122_, 1, v___x_120_);
lean_ctor_set(v___x_122_, 2, v___x_118_);
lean_ctor_set(v___x_122_, 3, v___x_118_);
lean_ctor_set_usize(v___x_122_, 4, v___x_117_);
return v___x_122_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__5(void){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_123_ = lean_box(1);
v___x_124_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__4);
v___x_125_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__1);
v___x_126_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_126_, 0, v___x_125_);
lean_ctor_set(v___x_126_, 1, v___x_124_);
lean_ctor_set(v___x_126_, 2, v___x_123_);
return v___x_126_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg(lean_object* v_msgData_127_, lean_object* v___y_128_){
_start:
{
lean_object* v___x_130_; lean_object* v_env_131_; uint8_t v___x_132_; lean_object* v_env_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v_scopes_136_; lean_object* v___x_137_; lean_object* v_opts_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; uint8_t v_tag_143_; 
v___x_130_ = lean_st_ref_get(v___y_128_);
v_env_131_ = lean_ctor_get(v___x_130_, 0);
lean_inc_ref(v_env_131_);
lean_dec(v___x_130_);
v___x_132_ = 0;
v_env_133_ = l_Lean_Environment_setRecordingDeps(v_env_131_, v___x_132_);
v___x_134_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_135_ = lean_st_ref_get(v___y_128_);
v_scopes_136_ = lean_ctor_get(v___x_135_, 2);
lean_inc(v_scopes_136_);
lean_dec(v___x_135_);
v___x_137_ = l_List_head_x21___redArg(v___x_134_, v_scopes_136_);
lean_dec(v_scopes_136_);
v_opts_138_ = lean_ctor_get(v___x_137_, 1);
lean_inc_ref(v_opts_138_);
lean_dec(v___x_137_);
v___x_139_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__2);
v___x_140_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___closed__5);
v___x_141_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_141_, 0, v_env_133_);
lean_ctor_set(v___x_141_, 1, v___x_139_);
lean_ctor_set(v___x_141_, 2, v___x_140_);
lean_ctor_set(v___x_141_, 3, v_opts_138_);
v___x_142_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
lean_ctor_set(v___x_142_, 1, v_msgData_127_);
v_tag_143_ = 0;
struct lean_results_1 _res = {v___x_142_, v_tag_143_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg___boxed(lean_object* v_msgData_144_, lean_object* v___y_145_, lean_object* v___y_146_){
_start:
{
lean_object* v_res_147_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg(v_msgData_144_, v___y_145_);
v_res_147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_147_, 0, _res.v0);
}
lean_dec(v___y_145_);
return v_res_147_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___lam__0(uint8_t v_suppressElabErrors_149_, lean_object* v_x_150_){
_start:
{
if (lean_obj_tag(v_x_150_) == 1)
{
lean_object* v_pre_151_; 
v_pre_151_ = lean_ctor_get(v_x_150_, 0);
if (lean_obj_tag(v_pre_151_) == 0)
{
lean_object* v_str_152_; lean_object* v___x_153_; uint8_t v___x_154_; 
v_str_152_ = lean_ctor_get(v_x_150_, 1);
v___x_153_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___lam__0___closed__0));
v___x_154_ = lean_string_dec_eq(v_str_152_, v___x_153_);
if (v___x_154_ == 0)
{
return v___x_154_;
}
else
{
return v_suppressElabErrors_149_;
}
}
else
{
uint8_t v___x_155_; 
v___x_155_ = 0;
return v___x_155_;
}
}
else
{
uint8_t v___x_156_; 
v___x_156_ = 0;
return v___x_156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___lam__0___boxed(lean_object* v_suppressElabErrors_157_, lean_object* v_x_158_){
_start:
{
uint8_t v_suppressElabErrors_boxed_159_; uint8_t v_res_160_; lean_object* v_r_161_; 
v_suppressElabErrors_boxed_159_ = lean_unbox(v_suppressElabErrors_157_);
v_res_160_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___lam__0(v_suppressElabErrors_boxed_159_, v_x_158_);
lean_dec(v_x_158_);
v_r_161_ = lean_box(v_res_160_);
return v_r_161_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__11(lean_object* v_opts_162_, lean_object* v_opt_163_){
_start:
{
lean_object* v_name_164_; lean_object* v_defValue_165_; lean_object* v_map_166_; lean_object* v___x_167_; 
v_name_164_ = lean_ctor_get(v_opt_163_, 0);
v_defValue_165_ = lean_ctor_get(v_opt_163_, 1);
v_map_166_ = lean_ctor_get(v_opts_162_, 0);
v___x_167_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_166_, v_name_164_);
if (!lean_is_scalar(v___x_167_))
{
lean_object* v_val_169_; 
v_val_169_ = lean_ctor_get(v___x_167_, 0);
lean_inc(v_val_169_);
lean_dec_ref_known(v___x_167_, 1);
if (lean_obj_tag(v_val_169_) == 1)
{
uint8_t v_v_170_; 
v_v_170_ = lean_ctor_get_uint8(v_val_169_, 0);
lean_dec_ref_known(v_val_169_, 0);
return v_v_170_;
}
else
{
uint8_t v___x_171_; 
lean_dec(v_val_169_);
v___x_171_ = lean_unbox(v_defValue_165_);
return v___x_171_;
}
}
else
{
uint8_t v___x_168_; 
v___x_168_ = lean_unbox(v_defValue_165_);
return v___x_168_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__11___boxed(lean_object* v_opts_172_, lean_object* v_opt_173_){
_start:
{
uint8_t v_res_174_; lean_object* v_r_175_; 
v_res_174_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__11(v_opts_172_, v_opt_173_);
lean_dec_ref(v_opt_173_);
lean_dec_ref(v_opts_172_);
v_r_175_ = lean_box(v_res_174_);
return v_r_175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7(lean_object* v_ref_177_, lean_object* v_msgData_178_, uint8_t v_severity_179_, uint8_t v_isSilent_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
lean_object* v___y_185_; uint8_t v___y_186_; uint8_t v___y_187_; lean_object* v___y_188_; lean_object* v___y_189_; lean_object* v___y_190_; lean_object* v___y_191_; lean_object* v___y_192_; uint8_t v___y_230_; uint8_t v___y_231_; lean_object* v___y_232_; lean_object* v___y_233_; uint8_t v___y_250_; uint8_t v___y_251_; lean_object* v___y_252_; lean_object* v___y_253_; uint8_t v___y_257_; uint8_t v___y_258_; uint8_t v___x_266_; uint8_t v___y_268_; uint8_t v___x_278_; 
v___x_266_ = 2;
v___x_278_ = l_Lean_instBEqMessageSeverity_beq(v_severity_179_, v___x_266_);
if (v___x_278_ == 0)
{
v___y_268_ = v___x_278_;
goto v___jp_267_;
}
else
{
uint8_t v___x_279_; 
lean_inc_ref(v_msgData_178_);
v___x_279_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_178_);
if (v___x_279_ == 0)
{
v___y_268_ = v___x_279_;
goto v___jp_267_;
}
else
{
lean_object* v___x_280_; uint8_t v_tag_281_; 
lean_dec_ref(v_msgData_178_);
v___x_280_ = lean_box(0);
v_tag_281_ = 0;
struct lean_results_1 _res = {v___x_280_, v_tag_281_};
return _res;
}
}
v___jp_184_:
{
lean_object* v___y_193_; uint8_t v___y_194_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_192_);
v___y_193_ = _res.v0;
v___y_194_ = _res.v1;
}
if (v___y_194_ == 0)
{
lean_object* v_currNamespace_195_; lean_object* v___y_196_; uint8_t v___y_197_; 
v_currNamespace_195_ = lean_ctor_get(v___y_193_, 2);
lean_inc(v_currNamespace_195_);
lean_dec(v___y_193_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_192_);
v___y_196_ = _res.v0;
v___y_197_ = _res.v1;
}
if (v___y_197_ == 0)
{
lean_object* v_openDecls_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v_env_203_; lean_object* v_messages_204_; lean_object* v_scopes_205_; lean_object* v_usedQuotCtxts_206_; lean_object* v_nextMacroScope_207_; lean_object* v_maxRecDepth_208_; lean_object* v_ngen_209_; lean_object* v_auxDeclNGen_210_; lean_object* v_infoState_211_; lean_object* v_traceState_212_; lean_object* v_snapshotTasks_213_; lean_object* v_prevLinterStates_214_; lean_object* v_codeQualityEntryTasks_215_; lean_object* v___x_217_; uint8_t v_isShared_218_; uint8_t v_isSharedCheck_226_; 
v_openDecls_198_ = lean_ctor_get(v___y_196_, 3);
lean_inc(v_openDecls_198_);
lean_dec(v___y_196_);
v___x_199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_199_, 0, v_currNamespace_195_);
lean_ctor_set(v___x_199_, 1, v_openDecls_198_);
v___x_200_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
lean_ctor_set(v___x_200_, 1, v___y_189_);
lean_inc_ref(v___y_185_);
lean_inc_ref(v___y_191_);
v___x_201_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_201_, 0, v___y_191_);
lean_ctor_set(v___x_201_, 1, v___y_190_);
lean_ctor_set(v___x_201_, 2, v___y_188_);
lean_ctor_set(v___x_201_, 3, v___y_185_);
lean_ctor_set(v___x_201_, 4, v___x_200_);
lean_ctor_set_uint8(v___x_201_, sizeof(void*)*5, v___y_187_);
lean_ctor_set_uint8(v___x_201_, sizeof(void*)*5 + 1, v___y_186_);
lean_ctor_set_uint8(v___x_201_, sizeof(void*)*5 + 2, v_isSilent_180_);
v___x_202_ = lean_st_ref_take(v___y_192_);
v_env_203_ = lean_ctor_get(v___x_202_, 0);
v_messages_204_ = lean_ctor_get(v___x_202_, 1);
v_scopes_205_ = lean_ctor_get(v___x_202_, 2);
v_usedQuotCtxts_206_ = lean_ctor_get(v___x_202_, 3);
v_nextMacroScope_207_ = lean_ctor_get(v___x_202_, 4);
v_maxRecDepth_208_ = lean_ctor_get(v___x_202_, 5);
v_ngen_209_ = lean_ctor_get(v___x_202_, 6);
v_auxDeclNGen_210_ = lean_ctor_get(v___x_202_, 7);
v_infoState_211_ = lean_ctor_get(v___x_202_, 8);
v_traceState_212_ = lean_ctor_get(v___x_202_, 9);
v_snapshotTasks_213_ = lean_ctor_get(v___x_202_, 10);
v_prevLinterStates_214_ = lean_ctor_get(v___x_202_, 11);
v_codeQualityEntryTasks_215_ = lean_ctor_get(v___x_202_, 12);
v_isSharedCheck_226_ = !lean_is_exclusive(v___x_202_);
if (v_isSharedCheck_226_ == 0)
{
v___x_217_ = v___x_202_;
v_isShared_218_ = v_isSharedCheck_226_;
goto v_resetjp_216_;
}
else
{
lean_inc(v_codeQualityEntryTasks_215_);
lean_inc(v_prevLinterStates_214_);
lean_inc(v_snapshotTasks_213_);
lean_inc(v_traceState_212_);
lean_inc(v_infoState_211_);
lean_inc(v_auxDeclNGen_210_);
lean_inc(v_ngen_209_);
lean_inc(v_maxRecDepth_208_);
lean_inc(v_nextMacroScope_207_);
lean_inc(v_usedQuotCtxts_206_);
lean_inc(v_scopes_205_);
lean_inc(v_messages_204_);
lean_inc(v_env_203_);
lean_dec(v___x_202_);
v___x_217_ = lean_box(0);
v_isShared_218_ = v_isSharedCheck_226_;
goto v_resetjp_216_;
}
v_resetjp_216_:
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_222_; 
v___x_219_ = lean_box(0);
v___x_220_ = l_Lean_MessageLog_add(v___x_201_, v_messages_204_);
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 1, v___x_220_);
v___x_222_ = v___x_217_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_env_203_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v___x_220_);
lean_ctor_set(v_reuseFailAlloc_225_, 2, v_scopes_205_);
lean_ctor_set(v_reuseFailAlloc_225_, 3, v_usedQuotCtxts_206_);
lean_ctor_set(v_reuseFailAlloc_225_, 4, v_nextMacroScope_207_);
lean_ctor_set(v_reuseFailAlloc_225_, 5, v_maxRecDepth_208_);
lean_ctor_set(v_reuseFailAlloc_225_, 6, v_ngen_209_);
lean_ctor_set(v_reuseFailAlloc_225_, 7, v_auxDeclNGen_210_);
lean_ctor_set(v_reuseFailAlloc_225_, 8, v_infoState_211_);
lean_ctor_set(v_reuseFailAlloc_225_, 9, v_traceState_212_);
lean_ctor_set(v_reuseFailAlloc_225_, 10, v_snapshotTasks_213_);
lean_ctor_set(v_reuseFailAlloc_225_, 11, v_prevLinterStates_214_);
lean_ctor_set(v_reuseFailAlloc_225_, 12, v_codeQualityEntryTasks_215_);
v___x_222_ = v_reuseFailAlloc_225_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
lean_object* v___x_223_; uint8_t v_tag_224_; 
v___x_223_ = lean_st_ref_put(v___y_192_, v___x_222_);
v_tag_224_ = 0;
struct lean_results_1 _res = {v___x_219_, v_tag_224_};
return _res;
}
}
}
else
{
uint8_t v_tag_227_; 
lean_dec(v_currNamespace_195_);
lean_dec_ref(v___y_190_);
lean_dec_ref(v___y_189_);
lean_dec(v___y_188_);
v_tag_227_ = 1;
struct lean_results_1 _res = {v___y_196_, v_tag_227_};
return _res;
}
}
else
{
uint8_t v_tag_228_; 
lean_dec_ref(v___y_190_);
lean_dec_ref(v___y_189_);
lean_dec(v___y_188_);
v_tag_228_ = 1;
struct lean_results_1 _res = {v___y_193_, v_tag_228_};
return _res;
}
}
v___jp_229_:
{
lean_object* v_fileName_234_; lean_object* v_fileMap_235_; uint8_t v_suppressElabErrors_236_; lean_object* v___x_237_; lean_object* v___f_238_; lean_object* v___x_239_; lean_object* v___y_240_; uint8_t v___y_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v_fileName_234_ = lean_ctor_get(v___y_181_, 0);
v_fileMap_235_ = lean_ctor_get(v___y_181_, 1);
v_suppressElabErrors_236_ = lean_ctor_get_uint8(v___y_181_, sizeof(void*)*10);
v___x_237_ = lean_box(v_suppressElabErrors_236_);
v___f_238_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_238_, 0, v___x_237_);
v___x_239_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_178_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg(v___x_239_, v___y_182_);
v___y_240_ = _res.v0;
v___y_241_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_235_, 2);
v___x_242_ = l_Lean_FileMap_toPosition(v_fileMap_235_, v___y_232_);
lean_dec(v___y_232_);
v___x_243_ = l_Lean_FileMap_toPosition(v_fileMap_235_, v___y_233_);
lean_dec(v___y_233_);
v___x_244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_244_, 0, v___x_243_);
v___x_245_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___closed__0));
if (v_suppressElabErrors_236_ == 0)
{
lean_dec_ref(v___f_238_);
v___y_185_ = v___x_245_;
v___y_186_ = v___y_230_;
v___y_187_ = v___y_231_;
v___y_188_ = v___x_244_;
v___y_189_ = v___y_240_;
v___y_190_ = v___x_242_;
v___y_191_ = v_fileName_234_;
v___y_192_ = v___y_182_;
goto v___jp_184_;
}
else
{
uint8_t v___x_246_; 
lean_inc(v___y_240_);
v___x_246_ = l_Lean_MessageData_hasTag(v___f_238_, v___y_240_);
if (v___x_246_ == 0)
{
lean_object* v___x_247_; uint8_t v_tag_248_; 
lean_dec_ref_known(v___x_244_, 1);
lean_dec_ref(v___x_242_);
lean_dec(v___y_240_);
v___x_247_ = lean_box(0);
v_tag_248_ = 0;
struct lean_results_1 _res = {v___x_247_, v_tag_248_};
return _res;
}
else
{
v___y_185_ = v___x_245_;
v___y_186_ = v___y_230_;
v___y_187_ = v___y_231_;
v___y_188_ = v___x_244_;
v___y_189_ = v___y_240_;
v___y_190_ = v___x_242_;
v___y_191_ = v_fileName_234_;
v___y_192_ = v___y_182_;
goto v___jp_184_;
}
}
}
v___jp_249_:
{
lean_object* v___x_254_; 
v___x_254_ = l_Lean_Syntax_getTailPos_x3f(v___y_252_, v___y_251_);
lean_dec(v___y_252_);
if (!lean_is_scalar(v___x_254_))
{
lean_object* v_val_255_; 
v_val_255_ = lean_ctor_get(v___x_254_, 0);
lean_inc(v_val_255_);
lean_dec_ref_known(v___x_254_, 1);
v___y_230_ = v___y_250_;
v___y_231_ = v___y_251_;
v___y_232_ = v___y_253_;
v___y_233_ = v_val_255_;
goto v___jp_229_;
}
else
{
lean_inc(v___y_253_);
v___y_230_ = v___y_250_;
v___y_231_ = v___y_251_;
v___y_232_ = v___y_253_;
v___y_233_ = v___y_253_;
goto v___jp_229_;
}
}
v___jp_256_:
{
lean_object* v___y_259_; uint8_t v___y_260_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_181_);
v___y_259_ = _res.v0;
v___y_260_ = _res.v1;
}
if (v___y_260_ == 0)
{
lean_object* v_ref_261_; lean_object* v___x_262_; 
v_ref_261_ = l_Lean_replaceRef(v_ref_177_, v___y_259_);
lean_dec(v___y_259_);
v___x_262_ = l_Lean_Syntax_getPos_x3f(v_ref_261_, v___y_257_);
if (!lean_is_scalar(v___x_262_))
{
lean_object* v_val_264_; 
v_val_264_ = lean_ctor_get(v___x_262_, 0);
lean_inc(v_val_264_);
lean_dec_ref_known(v___x_262_, 1);
v___y_250_ = v___y_258_;
v___y_251_ = v___y_257_;
v___y_252_ = v_ref_261_;
v___y_253_ = v_val_264_;
goto v___jp_249_;
}
else
{
lean_object* v___x_263_; 
v___x_263_ = lean_unsigned_to_nat(0u);
v___y_250_ = v___y_258_;
v___y_251_ = v___y_257_;
v___y_252_ = v_ref_261_;
v___y_253_ = v___x_263_;
goto v___jp_249_;
}
}
else
{
uint8_t v_tag_265_; 
lean_dec_ref(v_msgData_178_);
v_tag_265_ = 1;
struct lean_results_1 _res = {v___y_259_, v_tag_265_};
return _res;
}
}
v___jp_267_:
{
lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v_scopes_271_; lean_object* v___x_272_; lean_object* v_opts_273_; uint8_t v___x_274_; uint8_t v___x_275_; 
v___x_269_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_270_ = lean_st_ref_get(v___y_182_);
v_scopes_271_ = lean_ctor_get(v___x_270_, 2);
lean_inc(v_scopes_271_);
lean_dec(v___x_270_);
v___x_272_ = l_List_head_x21___redArg(v___x_269_, v_scopes_271_);
lean_dec(v_scopes_271_);
v_opts_273_ = lean_ctor_get(v___x_272_, 1);
lean_inc_ref(v_opts_273_);
lean_dec(v___x_272_);
v___x_274_ = 1;
v___x_275_ = l_Lean_instBEqMessageSeverity_beq(v_severity_179_, v___x_274_);
if (v___x_275_ == 0)
{
lean_dec_ref(v_opts_273_);
v___y_257_ = v___y_268_;
v___y_258_ = v_severity_179_;
goto v___jp_256_;
}
else
{
lean_object* v___x_276_; uint8_t v___x_277_; 
v___x_276_ = l_Lean_warningAsError;
v___x_277_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__11(v_opts_273_, v___x_276_);
lean_dec_ref(v_opts_273_);
if (v___x_277_ == 0)
{
v___y_257_ = v___y_268_;
v___y_258_ = v_severity_179_;
goto v___jp_256_;
}
else
{
v___y_257_ = v___y_268_;
v___y_258_ = v___x_266_;
goto v___jp_256_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7___boxed(lean_object* v_ref_282_, lean_object* v_msgData_283_, lean_object* v_severity_284_, lean_object* v_isSilent_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_){
_start:
{
uint8_t v_severity_boxed_289_; uint8_t v_isSilent_boxed_290_; lean_object* v_res_291_; 
v_severity_boxed_289_ = lean_unbox(v_severity_284_);
v_isSilent_boxed_290_ = lean_unbox(v_isSilent_285_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7(v_ref_282_, v_msgData_283_, v_severity_boxed_289_, v_isSilent_boxed_290_, v___y_286_, v___y_287_);
v_res_291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_291_, 0, _res.v0);
}
lean_dec(v___y_287_);
lean_dec_ref(v___y_286_);
lean_dec(v_ref_282_);
return v_res_291_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4(lean_object* v_ref_292_, lean_object* v_msgData_293_, lean_object* v___y_294_, lean_object* v___y_295_){
_start:
{
uint8_t v___x_297_; uint8_t v___x_298_; 
v___x_297_ = 1;
v___x_298_ = 0;
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7(v_ref_292_, v_msgData_293_, v___x_297_, v___x_298_, v___y_294_, v___y_295_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4___boxed(lean_object* v_ref_301_, lean_object* v_msgData_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_){
_start:
{
lean_object* v_res_306_; 
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4(v_ref_301_, v_msgData_302_, v___y_303_, v___y_304_);
v_res_306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_306_, 0, _res.v0);
}
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
lean_dec(v_ref_301_);
return v_res_306_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__1(void){
_start:
{
lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_308_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__0));
v___x_309_ = l_Lean_stringToMessageData(v___x_308_);
return v___x_309_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__3(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_311_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__2));
v___x_312_ = l_Lean_stringToMessageData(v___x_311_);
return v___x_312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3(lean_object* v_linterOption_313_, lean_object* v_stx_314_, lean_object* v_msg_315_, lean_object* v___y_316_, lean_object* v___y_317_){
_start:
{
lean_object* v_name_319_; lean_object* v___x_321_; uint8_t v_isShared_322_; uint8_t v_isSharedCheck_338_; 
v_name_319_ = lean_ctor_get(v_linterOption_313_, 0);
v_isSharedCheck_338_ = !lean_is_exclusive(v_linterOption_313_);
if (v_isSharedCheck_338_ == 0)
{
lean_object* v_unused_339_; 
v_unused_339_ = lean_ctor_get(v_linterOption_313_, 1);
lean_dec(v_unused_339_);
v___x_321_ = v_linterOption_313_;
v_isShared_322_ = v_isSharedCheck_338_;
goto v_resetjp_320_;
}
else
{
lean_inc(v_name_319_);
lean_dec(v_linterOption_313_);
v___x_321_ = lean_box(0);
v_isShared_322_ = v_isSharedCheck_338_;
goto v_resetjp_320_;
}
v_resetjp_320_:
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_326_; 
v___x_323_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__1, &l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__1_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__1);
lean_inc(v_name_319_);
v___x_324_ = l_Lean_MessageData_ofName(v_name_319_);
if (v_isShared_322_ == 0)
{
lean_ctor_set_tag(v___x_321_, 8);
lean_ctor_set(v___x_321_, 1, v___x_324_);
lean_ctor_set(v___x_321_, 0, v___x_323_);
v___x_326_ = v___x_321_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v___x_323_);
lean_ctor_set(v_reuseFailAlloc_337_, 1, v___x_324_);
v___x_326_ = v_reuseFailAlloc_337_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v_disable_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___y_335_; uint8_t v___y_336_; 
v___x_327_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__3, &l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__3_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___closed__3);
v___x_328_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_328_, 0, v___x_326_);
lean_ctor_set(v___x_328_, 1, v___x_327_);
v_disable_329_ = l_Lean_MessageData_note(v___x_328_);
v___x_330_ = l_Lean_Linter_linterMessageTag;
v___x_331_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_331_, 0, v_msg_315_);
lean_ctor_set(v___x_331_, 1, v_disable_329_);
v___x_332_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_332_, 0, v___x_330_);
lean_ctor_set(v___x_332_, 1, v___x_331_);
v___x_333_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_333_, 0, v_name_319_);
lean_ctor_set(v___x_333_, 1, v___x_332_);
lean_inc(v_stx_314_);
v___x_334_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_334_, 0, v_stx_314_);
lean_ctor_set(v___x_334_, 1, v___x_333_);
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4(v_stx_314_, v___x_334_, v___y_316_, v___y_317_);
v___y_335_ = _res.v0;
v___y_336_ = _res.v1;
}
lean_dec(v_stx_314_);
struct lean_results_1 _res = {v___y_335_, v___y_336_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3___boxed(lean_object* v_linterOption_340_, lean_object* v_stx_341_, lean_object* v_msg_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_){
_start:
{
lean_object* v_res_346_; 
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3(v_linterOption_340_, v_stx_341_, v_msg_342_, v___y_343_, v___y_344_);
v_res_346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_346_, 0, _res.v0);
}
lean_dec(v___y_344_);
lean_dec_ref(v___y_343_);
return v_res_346_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2(lean_object* v_linterOption_347_, lean_object* v_stx_348_, lean_object* v_msg_349_, lean_object* v___y_350_, lean_object* v___y_351_){
_start:
{
lean_object* v___y_353_; uint8_t v___y_354_; uint8_t v___x_355_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0(v___y_350_, v___y_351_);
v___y_353_ = _res.v0;
v___y_354_ = _res.v1;
}
v___x_355_ = l_Lean_Linter_getLinterValue(v_linterOption_347_, v___y_353_);
lean_dec(v___y_353_);
if (v___x_355_ == 0)
{
lean_object* v___x_356_; uint8_t v_tag_357_; 
lean_dec_ref(v_msg_349_);
lean_dec(v_stx_348_);
lean_dec_ref(v_linterOption_347_);
v___x_356_ = lean_box(0);
v_tag_357_ = 0;
struct lean_results_1 _res = {v___x_356_, v_tag_357_};
return _res;
}
else
{
return l_Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3(v_linterOption_347_, v_stx_348_, v_msg_349_, v___y_350_, v___y_351_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2___boxed(lean_object* v_linterOption_360_, lean_object* v_stx_361_, lean_object* v_msg_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
lean_object* v_res_366_; 
{
struct lean_results_1 _res = l_Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2(v_linterOption_360_, v_stx_361_, v_msg_362_, v___y_363_, v___y_364_);
v_res_366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_366_, 0, _res.v0);
}
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
return v_res_366_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___lam__0(lean_object* v___x_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_){
_start:
{
return l_Lean_Meta_isProp(v___x_367_, v___y_370_, v___y_371_, v___y_372_, v___y_373_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___lam__0___boxed(lean_object* v___x_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v_res_385_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___lam__0(v___x_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
v_res_385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_385_, 0, _res.v0);
}
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v___y_381_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_379_);
lean_dec_ref(v___y_378_);
return v_res_385_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__0));
v___x_388_ = l_Lean_stringToMessageData(v___x_387_);
return v___x_388_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_390_; lean_object* v___x_391_; 
v___x_390_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__2));
v___x_391_ = l_Lean_stringToMessageData(v___x_390_);
return v___x_391_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg(lean_object* v___x_392_, uint8_t v___x_393_, lean_object* v_as_x27_394_, lean_object* v_b_395_, lean_object* v___y_396_, lean_object* v___y_397_){
_start:
{
if (!lean_is_scalar(v_as_x27_394_))
{
lean_object* v_head_400_; lean_object* v_tail_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v_head_400_ = lean_ctor_get(v_as_x27_394_, 0);
v_tail_401_ = lean_ctor_get(v_as_x27_394_, 1);
v___x_402_ = lean_box(0);
v___x_403_ = l_Lean_Environment_find_x3f(v___x_392_, v_head_400_, v___x_393_);
if (lean_obj_tag(v___x_403_) == 1)
{
lean_object* v_val_404_; uint8_t v___x_405_; 
v_val_404_ = lean_ctor_get(v___x_403_, 0);
lean_inc(v_val_404_);
lean_dec_ref_known(v___x_403_, 1);
v___x_405_ = l_Lean_ConstantInfo_isDefinition(v_val_404_);
if (v___x_405_ == 0)
{
lean_dec(v_val_404_);
v_as_x27_394_ = v_tail_401_;
v_b_395_ = v___x_402_;
goto _start;
}
else
{
lean_object* v___x_408_; uint8_t v___x_409_; 
v___x_408_ = l_Lean_ConstantInfo_hints(v_val_404_);
v___x_409_ = l_Lean_ReducibilityHints_isAbbrev(v___x_408_);
lean_dec(v___x_408_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___f_412_; lean_object* v___y_413_; uint8_t v___y_414_; 
v___x_410_ = l_Lean_Linter_linter_defProp;
v___x_411_ = l_Lean_ConstantInfo_type(v_val_404_);
lean_dec(v_val_404_);
v___f_412_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_412_, 0, v___x_411_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_liftTermElabM___redArg(v___f_412_, v___y_396_, v___y_397_);
v___y_413_ = _res.v0;
v___y_414_ = _res.v1;
}
if (v___y_414_ == 0)
{
uint8_t v___x_415_; 
v___x_415_ = lean_unbox(v___y_413_);
lean_dec(v___y_413_);
if (v___x_415_ == 0)
{
v_as_x27_394_ = v_tail_401_;
v_b_395_ = v___x_402_;
goto _start;
}
else
{
lean_object* v___y_418_; uint8_t v___y_419_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_396_);
v___y_418_ = _res.v0;
v___y_419_ = _res.v1;
}
if (v___y_419_ == 0)
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___y_425_; uint8_t v___y_426_; 
v___x_420_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__1, &l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__1);
lean_inc(v_head_400_);
v___x_421_ = l_Lean_MessageData_ofConstName(v_head_400_, v___x_409_);
v___x_422_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_420_);
lean_ctor_set(v___x_422_, 1, v___x_421_);
v___x_423_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__3, &l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___closed__3);
v___x_424_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_424_, 0, v___x_422_);
lean_ctor_set(v___x_424_, 1, v___x_423_);
{
struct lean_results_1 _res = l_Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2(v___x_410_, v___y_418_, v___x_424_, v___y_396_, v___y_397_);
v___y_425_ = _res.v0;
v___y_426_ = _res.v1;
}
if (v___y_426_ == 0)
{
lean_dec(v___y_425_);
v_as_x27_394_ = v_tail_401_;
v_b_395_ = v___x_402_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_425_, v___y_426_};
return _res;
}
}
else
{
uint8_t v_tag_429_; 
v_tag_429_ = 1;
struct lean_results_1 _res = {v___y_418_, v_tag_429_};
return _res;
}
}
}
else
{
uint8_t v_tag_430_; 
v_tag_430_ = 1;
struct lean_results_1 _res = {v___y_413_, v_tag_430_};
return _res;
}
}
else
{
lean_dec(v_val_404_);
v_as_x27_394_ = v_tail_401_;
v_b_395_ = v___x_402_;
goto _start;
}
}
}
else
{
lean_dec(v___x_403_);
v_as_x27_394_ = v_tail_401_;
v_b_395_ = v___x_402_;
goto _start;
}
}
else
{
uint8_t v_tag_399_; 
v_tag_399_ = 0;
struct lean_results_1 _res = {v_b_395_, v_tag_399_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg___boxed(lean_object* v___x_435_, lean_object* v___x_436_, lean_object* v_as_x27_437_, lean_object* v_b_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_){
_start:
{
uint8_t v___x_7040__boxed_442_; lean_object* v_res_443_; 
v___x_7040__boxed_442_ = lean_unbox(v___x_436_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg(v___x_435_, v___x_7040__boxed_442_, v_as_x27_437_, v_b_438_, v___y_439_, v___y_440_);
v_res_443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_443_, 0, _res.v0);
}
lean_dec(v___y_440_);
lean_dec_ref(v___y_439_);
lean_dec(v_as_x27_437_);
lean_dec_ref(v___x_435_);
return v_res_443_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9_spec__11(lean_object* v___x_447_, uint8_t v___x_448_, lean_object* v_as_449_, size_t v_sz_450_, size_t v_i_451_, lean_object* v_b_452_, lean_object* v___y_453_, lean_object* v___y_454_){
_start:
{
uint8_t v___x_456_; 
v___x_456_ = lean_usize_dec_lt(v_i_451_, v_sz_450_);
if (v___x_456_ == 0)
{
uint8_t v_tag_457_; 
v_tag_457_ = 0;
struct lean_results_1 _res = {v_b_452_, v_tag_457_};
return _res;
}
else
{
lean_object* v___x_458_; lean_object* v_a_459_; lean_object* v___x_460_; lean_object* v___y_461_; uint8_t v___y_462_; 
lean_dec_ref(v_b_452_);
v___x_458_ = lean_box(0);
v_a_459_ = lean_array_uget_borrowed(v_as_449_, v_i_451_);
lean_inc(v_a_459_);
v___x_460_ = l_Lean_Linter_getDeclsByBody(v_a_459_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg(v___x_447_, v___x_448_, v___x_460_, v___x_458_, v___y_453_, v___y_454_);
v___y_461_ = _res.v0;
v___y_462_ = _res.v1;
}
lean_dec(v___x_460_);
if (v___y_462_ == 0)
{
lean_object* v___x_463_; size_t v___x_464_; size_t v___x_465_; 
lean_dec(v___y_461_);
v___x_463_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9_spec__11___closed__0));
v___x_464_ = ((size_t)1ULL);
v___x_465_ = lean_usize_add(v_i_451_, v___x_464_);
v_i_451_ = v___x_465_;
v_b_452_ = v___x_463_;
goto _start;
}
else
{
uint8_t v_tag_468_; 
v_tag_468_ = 1;
struct lean_results_1 _res = {v___y_461_, v_tag_468_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9_spec__11___boxed(lean_object* v___x_469_, lean_object* v___x_470_, lean_object* v_as_471_, lean_object* v_sz_472_, lean_object* v_i_473_, lean_object* v_b_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_){
_start:
{
uint8_t v___x_7145__boxed_478_; size_t v_sz_boxed_479_; size_t v_i_boxed_480_; lean_object* v_res_481_; 
v___x_7145__boxed_478_ = lean_unbox(v___x_470_);
v_sz_boxed_479_ = lean_unbox_usize(v_sz_472_);
lean_dec(v_sz_472_);
v_i_boxed_480_ = lean_unbox_usize(v_i_473_);
lean_dec(v_i_473_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9_spec__11(v___x_469_, v___x_7145__boxed_478_, v_as_471_, v_sz_boxed_479_, v_i_boxed_480_, v_b_474_, v___y_475_, v___y_476_);
v_res_481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_481_, 0, _res.v0);
}
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
lean_dec_ref(v_as_471_);
lean_dec_ref(v___x_469_);
return v_res_481_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9(lean_object* v___x_482_, uint8_t v___x_483_, lean_object* v_as_484_, size_t v_sz_485_, size_t v_i_486_, lean_object* v_b_487_, lean_object* v___y_488_, lean_object* v___y_489_){
_start:
{
uint8_t v___x_491_; 
v___x_491_ = lean_usize_dec_lt(v_i_486_, v_sz_485_);
if (v___x_491_ == 0)
{
uint8_t v_tag_492_; 
v_tag_492_ = 0;
struct lean_results_1 _res = {v_b_487_, v_tag_492_};
return _res;
}
else
{
lean_object* v___x_493_; lean_object* v_a_494_; lean_object* v___x_495_; lean_object* v___y_496_; uint8_t v___y_497_; 
lean_dec_ref(v_b_487_);
v___x_493_ = lean_box(0);
v_a_494_ = lean_array_uget_borrowed(v_as_484_, v_i_486_);
lean_inc(v_a_494_);
v___x_495_ = l_Lean_Linter_getDeclsByBody(v_a_494_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg(v___x_482_, v___x_483_, v___x_495_, v___x_493_, v___y_488_, v___y_489_);
v___y_496_ = _res.v0;
v___y_497_ = _res.v1;
}
lean_dec(v___x_495_);
if (v___y_497_ == 0)
{
lean_object* v___x_498_; size_t v___x_499_; size_t v___x_500_; 
lean_dec(v___y_496_);
v___x_498_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9_spec__11___closed__0));
v___x_499_ = ((size_t)1ULL);
v___x_500_ = lean_usize_add(v_i_486_, v___x_499_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9_spec__11(v___x_482_, v___x_483_, v_as_484_, v_sz_485_, v___x_500_, v___x_498_, v___y_488_, v___y_489_);
}
else
{
uint8_t v_tag_503_; 
v_tag_503_ = 1;
struct lean_results_1 _res = {v___y_496_, v_tag_503_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9___boxed(lean_object* v___x_504_, lean_object* v___x_505_, lean_object* v_as_506_, lean_object* v_sz_507_, lean_object* v_i_508_, lean_object* v_b_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_){
_start:
{
uint8_t v___x_7196__boxed_513_; size_t v_sz_boxed_514_; size_t v_i_boxed_515_; lean_object* v_res_516_; 
v___x_7196__boxed_513_ = lean_unbox(v___x_505_);
v_sz_boxed_514_ = lean_unbox_usize(v_sz_507_);
lean_dec(v_sz_507_);
v_i_boxed_515_ = lean_unbox_usize(v_i_508_);
lean_dec(v_i_508_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9(v___x_504_, v___x_7196__boxed_513_, v_as_506_, v_sz_boxed_514_, v_i_boxed_515_, v_b_509_, v___y_510_, v___y_511_);
v_res_516_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_516_, 0, _res.v0);
}
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec_ref(v_as_506_);
lean_dec_ref(v___x_504_);
return v_res_516_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6(lean_object* v_init_517_, lean_object* v___x_518_, uint8_t v___x_519_, lean_object* v_n_520_, lean_object* v_b_521_, lean_object* v___y_522_, lean_object* v___y_523_){
_start:
{
if (lean_ptr_tag(v_n_520_) == 0)
{
lean_object* v_cs_525_; lean_object* v___x_526_; lean_object* v___x_527_; size_t v_sz_528_; size_t v___x_529_; lean_object* v___y_530_; uint8_t v___y_531_; 
v_cs_525_ = lean_ctor_get(v_n_520_, 0);
v___x_526_ = lean_box(0);
v___x_527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_527_, 0, v___x_526_);
lean_ctor_set(v___x_527_, 1, v_b_521_);
v_sz_528_ = lean_array_size(v_cs_525_);
v___x_529_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__8(v_init_517_, v___x_518_, v___x_519_, v_cs_525_, v_sz_528_, v___x_529_, v___x_527_, v___y_522_, v___y_523_);
v___y_530_ = _res.v0;
v___y_531_ = _res.v1;
}
if (v___y_531_ == 0)
{
lean_object* v_fst_532_; 
v_fst_532_ = lean_ctor_get(v___y_530_, 0);
if (!lean_is_scalar(v_fst_532_))
{
lean_object* v_val_536_; uint8_t v_tag_537_; 
lean_inc_ref(v_fst_532_);
lean_dec(v___y_530_);
v_val_536_ = lean_ctor_get(v_fst_532_, 0);
lean_inc(v_val_536_);
lean_dec_ref_known(v_fst_532_, 1);
v_tag_537_ = 0;
struct lean_results_1 _res = {v_val_536_, v_tag_537_};
return _res;
}
else
{
lean_object* v_snd_533_; lean_object* v___x_534_; uint8_t v_tag_535_; 
v_snd_533_ = lean_ctor_get(v___y_530_, 1);
lean_inc(v_snd_533_);
lean_dec(v___y_530_);
v___x_534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_534_, 0, v_snd_533_);
v_tag_535_ = 0;
struct lean_results_1 _res = {v___x_534_, v_tag_535_};
return _res;
}
}
else
{
uint8_t v_tag_538_; 
v_tag_538_ = 1;
struct lean_results_1 _res = {v___y_530_, v_tag_538_};
return _res;
}
}
else
{
lean_object* v_vs_539_; lean_object* v___x_540_; lean_object* v___x_541_; size_t v_sz_542_; size_t v___x_543_; lean_object* v___y_544_; uint8_t v___y_545_; 
v_vs_539_ = lean_ctor_get(v_n_520_, 0);
v___x_540_ = lean_box(0);
v___x_541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_541_, 0, v___x_540_);
lean_ctor_set(v___x_541_, 1, v_b_521_);
v_sz_542_ = lean_array_size(v_vs_539_);
v___x_543_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__9(v___x_518_, v___x_519_, v_vs_539_, v_sz_542_, v___x_543_, v___x_541_, v___y_522_, v___y_523_);
v___y_544_ = _res.v0;
v___y_545_ = _res.v1;
}
if (v___y_545_ == 0)
{
lean_object* v_fst_546_; 
v_fst_546_ = lean_ctor_get(v___y_544_, 0);
if (!lean_is_scalar(v_fst_546_))
{
lean_object* v_val_550_; uint8_t v_tag_551_; 
lean_inc_ref(v_fst_546_);
lean_dec(v___y_544_);
v_val_550_ = lean_ctor_get(v_fst_546_, 0);
lean_inc(v_val_550_);
lean_dec_ref_known(v_fst_546_, 1);
v_tag_551_ = 0;
struct lean_results_1 _res = {v_val_550_, v_tag_551_};
return _res;
}
else
{
lean_object* v_snd_547_; lean_object* v___x_548_; uint8_t v_tag_549_; 
v_snd_547_ = lean_ctor_get(v___y_544_, 1);
lean_inc(v_snd_547_);
lean_dec(v___y_544_);
v___x_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_548_, 0, v_snd_547_);
v_tag_549_ = 0;
struct lean_results_1 _res = {v___x_548_, v_tag_549_};
return _res;
}
}
else
{
uint8_t v_tag_552_; 
v_tag_552_ = 1;
struct lean_results_1 _res = {v___y_544_, v_tag_552_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__8(lean_object* v_init_553_, lean_object* v___x_554_, uint8_t v___x_555_, lean_object* v_as_556_, size_t v_sz_557_, size_t v_i_558_, lean_object* v_b_559_, lean_object* v___y_560_, lean_object* v___y_561_){
_start:
{
uint8_t v___x_563_; 
v___x_563_ = lean_usize_dec_lt(v_i_558_, v_sz_557_);
if (v___x_563_ == 0)
{
uint8_t v_tag_564_; 
v_tag_564_ = 0;
struct lean_results_1 _res = {v_b_559_, v_tag_564_};
return _res;
}
else
{
lean_object* v_snd_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_587_; 
v_snd_565_ = lean_ctor_get(v_b_559_, 1);
v_isSharedCheck_587_ = !lean_is_exclusive(v_b_559_);
if (v_isSharedCheck_587_ == 0)
{
lean_object* v_unused_588_; 
v_unused_588_ = lean_ctor_get(v_b_559_, 0);
lean_dec(v_unused_588_);
v___x_567_ = v_b_559_;
v_isShared_568_ = v_isSharedCheck_587_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_snd_565_);
lean_dec(v_b_559_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_587_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v___x_569_; lean_object* v_a_570_; lean_object* v___y_571_; uint8_t v___y_572_; 
v___x_569_ = lean_box(0);
v_a_570_ = lean_array_uget_borrowed(v_as_556_, v_i_558_);
lean_inc(v_snd_565_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6(v_init_553_, v___x_554_, v___x_555_, v_a_570_, v_snd_565_, v___y_560_, v___y_561_);
v___y_571_ = _res.v0;
v___y_572_ = _res.v1;
}
if (v___y_572_ == 0)
{
if (lean_obj_tag(v___y_571_) == 0)
{
lean_object* v___x_573_; lean_object* v___x_575_; 
v___x_573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_573_, 0, v___y_571_);
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 0, v___x_573_);
v___x_575_ = v___x_567_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v___x_573_);
lean_ctor_set(v_reuseFailAlloc_577_, 1, v_snd_565_);
v___x_575_ = v_reuseFailAlloc_577_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
uint8_t v_tag_576_; 
v_tag_576_ = 0;
struct lean_results_1 _res = {v___x_575_, v_tag_576_};
return _res;
}
}
else
{
lean_object* v_a_578_; lean_object* v___x_580_; 
lean_dec(v_snd_565_);
v_a_578_ = lean_ctor_get(v___y_571_, 0);
lean_inc(v_a_578_);
lean_dec_ref_known(v___y_571_, 1);
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 1, v_a_578_);
lean_ctor_set(v___x_567_, 0, v___x_569_);
v___x_580_ = v___x_567_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_a_578_);
v___x_580_ = v_reuseFailAlloc_585_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
size_t v___x_581_; size_t v___x_582_; 
v___x_581_ = ((size_t)1ULL);
v___x_582_ = lean_usize_add(v_i_558_, v___x_581_);
v_i_558_ = v___x_582_;
v_b_559_ = v___x_580_;
goto _start;
}
}
}
else
{
uint8_t v_tag_586_; 
lean_del_object(v___x_567_);
lean_dec(v_snd_565_);
v_tag_586_ = 1;
struct lean_results_1 _res = {v___y_571_, v_tag_586_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__8___boxed(lean_object* v_init_589_, lean_object* v___x_590_, lean_object* v___x_591_, lean_object* v_as_592_, lean_object* v_sz_593_, lean_object* v_i_594_, lean_object* v_b_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_){
_start:
{
uint8_t v___x_7253__boxed_599_; size_t v_sz_boxed_600_; size_t v_i_boxed_601_; lean_object* v_res_602_; 
v___x_7253__boxed_599_ = lean_unbox(v___x_591_);
v_sz_boxed_600_ = lean_unbox_usize(v_sz_593_);
lean_dec(v_sz_593_);
v_i_boxed_601_ = lean_unbox_usize(v_i_594_);
lean_dec(v_i_594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6_spec__8(v_init_589_, v___x_590_, v___x_7253__boxed_599_, v_as_592_, v_sz_boxed_600_, v_i_boxed_601_, v_b_595_, v___y_596_, v___y_597_);
v_res_602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_602_, 0, _res.v0);
}
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
lean_dec_ref(v_as_592_);
lean_dec_ref(v___x_590_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6___boxed(lean_object* v_init_603_, lean_object* v___x_604_, lean_object* v___x_605_, lean_object* v_n_606_, lean_object* v_b_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_){
_start:
{
uint8_t v___x_7274__boxed_611_; lean_object* v_res_612_; 
v___x_7274__boxed_611_ = lean_unbox(v___x_605_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6(v_init_603_, v___x_604_, v___x_7274__boxed_611_, v_n_606_, v_b_607_, v___y_608_, v___y_609_);
v_res_612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_612_, 0, _res.v0);
}
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec_ref(v_n_606_);
lean_dec_ref(v___x_604_);
return v_res_612_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7_spec__11(lean_object* v___x_616_, uint8_t v___x_617_, lean_object* v_as_618_, size_t v_sz_619_, size_t v_i_620_, lean_object* v_b_621_, lean_object* v___y_622_, lean_object* v___y_623_){
_start:
{
uint8_t v___x_625_; 
v___x_625_ = lean_usize_dec_lt(v_i_620_, v_sz_619_);
if (v___x_625_ == 0)
{
uint8_t v_tag_626_; 
v_tag_626_ = 0;
struct lean_results_1 _res = {v_b_621_, v_tag_626_};
return _res;
}
else
{
lean_object* v___x_627_; lean_object* v_a_628_; lean_object* v___x_629_; lean_object* v___y_630_; uint8_t v___y_631_; 
lean_dec_ref(v_b_621_);
v___x_627_ = lean_box(0);
v_a_628_ = lean_array_uget_borrowed(v_as_618_, v_i_620_);
lean_inc(v_a_628_);
v___x_629_ = l_Lean_Linter_getDeclsByBody(v_a_628_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg(v___x_616_, v___x_617_, v___x_629_, v___x_627_, v___y_622_, v___y_623_);
v___y_630_ = _res.v0;
v___y_631_ = _res.v1;
}
lean_dec(v___x_629_);
if (v___y_631_ == 0)
{
lean_object* v___x_632_; size_t v___x_633_; size_t v___x_634_; 
lean_dec(v___y_630_);
v___x_632_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7_spec__11___closed__0));
v___x_633_ = ((size_t)1ULL);
v___x_634_ = lean_usize_add(v_i_620_, v___x_633_);
v_i_620_ = v___x_634_;
v_b_621_ = v___x_632_;
goto _start;
}
else
{
uint8_t v_tag_637_; 
v_tag_637_ = 1;
struct lean_results_1 _res = {v___y_630_, v_tag_637_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7_spec__11___boxed(lean_object* v___x_638_, lean_object* v___x_639_, lean_object* v_as_640_, lean_object* v_sz_641_, lean_object* v_i_642_, lean_object* v_b_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_){
_start:
{
uint8_t v___x_7388__boxed_647_; size_t v_sz_boxed_648_; size_t v_i_boxed_649_; lean_object* v_res_650_; 
v___x_7388__boxed_647_ = lean_unbox(v___x_639_);
v_sz_boxed_648_ = lean_unbox_usize(v_sz_641_);
lean_dec(v_sz_641_);
v_i_boxed_649_ = lean_unbox_usize(v_i_642_);
lean_dec(v_i_642_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7_spec__11(v___x_638_, v___x_7388__boxed_647_, v_as_640_, v_sz_boxed_648_, v_i_boxed_649_, v_b_643_, v___y_644_, v___y_645_);
v_res_650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_650_, 0, _res.v0);
}
lean_dec(v___y_645_);
lean_dec_ref(v___y_644_);
lean_dec_ref(v_as_640_);
lean_dec_ref(v___x_638_);
return v_res_650_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7(lean_object* v___x_651_, uint8_t v___x_652_, lean_object* v_as_653_, size_t v_sz_654_, size_t v_i_655_, lean_object* v_b_656_, lean_object* v___y_657_, lean_object* v___y_658_){
_start:
{
uint8_t v___x_660_; 
v___x_660_ = lean_usize_dec_lt(v_i_655_, v_sz_654_);
if (v___x_660_ == 0)
{
uint8_t v_tag_661_; 
v_tag_661_ = 0;
struct lean_results_1 _res = {v_b_656_, v_tag_661_};
return _res;
}
else
{
lean_object* v___x_662_; lean_object* v_a_663_; lean_object* v___x_664_; lean_object* v___y_665_; uint8_t v___y_666_; 
lean_dec_ref(v_b_656_);
v___x_662_ = lean_box(0);
v_a_663_ = lean_array_uget_borrowed(v_as_653_, v_i_655_);
lean_inc(v_a_663_);
v___x_664_ = l_Lean_Linter_getDeclsByBody(v_a_663_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg(v___x_651_, v___x_652_, v___x_664_, v___x_662_, v___y_657_, v___y_658_);
v___y_665_ = _res.v0;
v___y_666_ = _res.v1;
}
lean_dec(v___x_664_);
if (v___y_666_ == 0)
{
lean_object* v___x_667_; size_t v___x_668_; size_t v___x_669_; 
lean_dec(v___y_665_);
v___x_667_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7_spec__11___closed__0));
v___x_668_ = ((size_t)1ULL);
v___x_669_ = lean_usize_add(v_i_655_, v___x_668_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7_spec__11(v___x_651_, v___x_652_, v_as_653_, v_sz_654_, v___x_669_, v___x_667_, v___y_657_, v___y_658_);
}
else
{
uint8_t v_tag_672_; 
v_tag_672_ = 1;
struct lean_results_1 _res = {v___y_665_, v_tag_672_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7___boxed(lean_object* v___x_673_, lean_object* v___x_674_, lean_object* v_as_675_, lean_object* v_sz_676_, lean_object* v_i_677_, lean_object* v_b_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_){
_start:
{
uint8_t v___x_7439__boxed_682_; size_t v_sz_boxed_683_; size_t v_i_boxed_684_; lean_object* v_res_685_; 
v___x_7439__boxed_682_ = lean_unbox(v___x_674_);
v_sz_boxed_683_ = lean_unbox_usize(v_sz_676_);
lean_dec(v_sz_676_);
v_i_boxed_684_ = lean_unbox_usize(v_i_677_);
lean_dec(v_i_677_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7(v___x_673_, v___x_7439__boxed_682_, v_as_675_, v_sz_boxed_683_, v_i_boxed_684_, v_b_678_, v___y_679_, v___y_680_);
v_res_685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_685_, 0, _res.v0);
}
lean_dec(v___y_680_);
lean_dec_ref(v___y_679_);
lean_dec_ref(v_as_675_);
lean_dec_ref(v___x_673_);
return v_res_685_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4(lean_object* v___x_686_, uint8_t v___x_687_, lean_object* v_t_688_, lean_object* v_init_689_, lean_object* v___y_690_, lean_object* v___y_691_){
_start:
{
lean_object* v_root_693_; lean_object* v_tail_694_; lean_object* v___y_695_; uint8_t v___y_696_; 
v_root_693_ = lean_ctor_get(v_t_688_, 0);
v_tail_694_ = lean_ctor_get(v_t_688_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__6(v_init_689_, v___x_686_, v___x_687_, v_root_693_, v_init_689_, v___y_690_, v___y_691_);
v___y_695_ = _res.v0;
v___y_696_ = _res.v1;
}
if (v___y_696_ == 0)
{
if (lean_obj_tag(v___y_695_) == 0)
{
lean_object* v_a_697_; uint8_t v_tag_698_; 
v_a_697_ = lean_ctor_get(v___y_695_, 0);
lean_inc(v_a_697_);
lean_dec_ref_known(v___y_695_, 1);
v_tag_698_ = 0;
struct lean_results_1 _res = {v_a_697_, v_tag_698_};
return _res;
}
else
{
lean_object* v_a_699_; lean_object* v___x_700_; lean_object* v___x_701_; size_t v_sz_702_; size_t v___x_703_; lean_object* v___y_704_; uint8_t v___y_705_; 
v_a_699_ = lean_ctor_get(v___y_695_, 0);
lean_inc(v_a_699_);
lean_dec_ref_known(v___y_695_, 1);
v___x_700_ = lean_box(0);
v___x_701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_701_, 0, v___x_700_);
lean_ctor_set(v___x_701_, 1, v_a_699_);
v_sz_702_ = lean_array_size(v_tail_694_);
v___x_703_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4_spec__7(v___x_686_, v___x_687_, v_tail_694_, v_sz_702_, v___x_703_, v___x_701_, v___y_690_, v___y_691_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
if (v___y_705_ == 0)
{
lean_object* v_fst_706_; 
v_fst_706_ = lean_ctor_get(v___y_704_, 0);
if (!lean_is_scalar(v_fst_706_))
{
lean_object* v_val_709_; uint8_t v_tag_710_; 
lean_inc_ref(v_fst_706_);
lean_dec(v___y_704_);
v_val_709_ = lean_ctor_get(v_fst_706_, 0);
lean_inc(v_val_709_);
lean_dec_ref_known(v_fst_706_, 1);
v_tag_710_ = 0;
struct lean_results_1 _res = {v_val_709_, v_tag_710_};
return _res;
}
else
{
lean_object* v_snd_707_; uint8_t v_tag_708_; 
v_snd_707_ = lean_ctor_get(v___y_704_, 1);
lean_inc(v_snd_707_);
lean_dec(v___y_704_);
v_tag_708_ = 0;
struct lean_results_1 _res = {v_snd_707_, v_tag_708_};
return _res;
}
}
else
{
uint8_t v_tag_711_; 
v_tag_711_ = 1;
struct lean_results_1 _res = {v___y_704_, v_tag_711_};
return _res;
}
}
}
else
{
uint8_t v_tag_712_; 
v_tag_712_ = 1;
struct lean_results_1 _res = {v___y_695_, v_tag_712_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4___boxed(lean_object* v___x_713_, lean_object* v___x_714_, lean_object* v_t_715_, lean_object* v_init_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_){
_start:
{
uint8_t v___x_7488__boxed_720_; lean_object* v_res_721_; 
v___x_7488__boxed_720_ = lean_unbox(v___x_714_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4(v___x_713_, v___x_7488__boxed_720_, v_t_715_, v_init_716_, v___y_717_, v___y_718_);
v_res_721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_721_, 0, _res.v0);
}
lean_dec(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec_ref(v_t_715_);
lean_dec_ref(v___x_713_);
return v_res_721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_DefProp_defPropLinter___lam__0(lean_object* v_x_722_, lean_object* v___y_723_, lean_object* v___y_724_){
_start:
{
lean_object* v___y_726_; uint8_t v___y_727_; lean_object* v___x_728_; uint8_t v___x_729_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0(v___y_723_, v___y_724_);
v___y_726_ = _res.v0;
v___y_727_ = _res.v1;
}
v___x_728_ = l_Lean_Linter_linter_defProp;
v___x_729_ = l_Lean_Linter_getLinterValue(v___x_728_, v___y_726_);
lean_dec(v___y_726_);
if (v___x_729_ == 0)
{
lean_object* v___x_730_; uint8_t v_tag_731_; 
v___x_730_ = lean_box(0);
v_tag_731_ = 0;
struct lean_results_1 _res = {v___x_730_, v_tag_731_};
return _res;
}
else
{
lean_object* v___x_732_; lean_object* v_messages_733_; uint8_t v___x_734_; 
v___x_732_ = lean_st_ref_get(v___y_724_);
v_messages_733_ = lean_ctor_get(v___x_732_, 1);
lean_inc_ref(v_messages_733_);
lean_dec(v___x_732_);
v___x_734_ = l_Lean_MessageLog_hasErrors(v_messages_733_);
lean_dec_ref(v_messages_733_);
if (v___x_734_ == 0)
{
lean_object* v___x_735_; lean_object* v_env_736_; lean_object* v___y_737_; uint8_t v___y_738_; lean_object* v___x_739_; lean_object* v___y_740_; uint8_t v___y_741_; 
v___x_735_ = lean_st_ref_get(v___y_724_);
v_env_736_ = lean_ctor_get(v___x_735_, 0);
lean_inc_ref(v_env_736_);
lean_dec(v___x_735_);
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00Lean_Linter_DefProp_defPropLinter_spec__1___redArg(v___y_724_);
v___y_737_ = _res.v0;
v___y_738_ = _res.v1;
}
v___x_739_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Linter_DefProp_defPropLinter_spec__4(v_env_736_, v___x_734_, v___y_737_, v___x_739_, v___y_723_, v___y_724_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
lean_dec(v___y_737_);
lean_dec_ref(v_env_736_);
if (v___y_741_ == 0)
{
uint8_t v_tag_742_; 
lean_dec(v___y_740_);
v_tag_742_ = 0;
struct lean_results_1 _res = {v___x_739_, v_tag_742_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_740_, v___y_741_};
return _res;
}
}
else
{
lean_object* v___x_743_; uint8_t v_tag_744_; 
v___x_743_ = lean_box(0);
v_tag_744_ = 0;
struct lean_results_1 _res = {v___x_743_, v_tag_744_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_DefProp_defPropLinter___lam__0___boxed(lean_object* v_x_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
lean_object* v_res_749_; 
{
struct lean_results_1 _res = l_Lean_Linter_DefProp_defPropLinter___lam__0(v_x_745_, v___y_746_, v___y_747_);
v_res_749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_749_, 0, _res.v0);
}
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
lean_dec(v_x_745_);
return v_res_749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0(lean_object* v_o_764_, lean_object* v___y_765_, lean_object* v___y_766_){
_start:
{
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___redArg(v_o_764_, v___y_766_);
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0___boxed(lean_object* v_o_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_){
_start:
{
lean_object* v_res_774_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Linter_DefProp_defPropLinter_spec__0_spec__0(v_o_770_, v___y_771_, v___y_772_);
v_res_774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_774_, 0, _res.v0);
}
lean_dec(v___y_772_);
lean_dec_ref(v___y_771_);
return v_res_774_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3(lean_object* v___x_775_, uint8_t v___x_776_, lean_object* v_as_777_, lean_object* v_as_x27_778_, lean_object* v_b_779_, lean_object* v_a_780_, lean_object* v___y_781_, lean_object* v___y_782_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___redArg(v___x_775_, v___x_776_, v_as_x27_778_, v_b_779_, v___y_781_, v___y_782_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3___boxed(lean_object* v___x_786_, lean_object* v___x_787_, lean_object* v_as_788_, lean_object* v_as_x27_789_, lean_object* v_b_790_, lean_object* v_a_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_){
_start:
{
uint8_t v___x_7648__boxed_795_; lean_object* v_res_796_; 
v___x_7648__boxed_795_ = lean_unbox(v___x_787_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_DefProp_defPropLinter_spec__3(v___x_786_, v___x_7648__boxed_795_, v_as_788_, v_as_x27_789_, v_b_790_, v_a_791_, v___y_792_, v___y_793_);
v_res_796_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_796_, 0, _res.v0);
}
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec(v_as_x27_789_);
lean_dec(v_as_788_);
lean_dec_ref(v___x_786_);
return v_res_796_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10(lean_object* v_msgData_797_, lean_object* v___y_798_, lean_object* v___y_799_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___redArg(v_msgData_797_, v___y_799_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10___boxed(lean_object* v_msgData_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_){
_start:
{
lean_object* v_res_807_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_logLintIf___at___00Lean_Linter_DefProp_defPropLinter_spec__2_spec__3_spec__4_spec__7_spec__10(v_msgData_803_, v___y_804_, v___y_805_);
v_res_807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_807_, 0, _res.v0);
}
lean_dec(v___y_805_);
lean_dec_ref(v___y_804_);
return v_res_807_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_DefProp_0__Lean_Linter_DefProp_initFn_00___x40_Lean_Linter_DefProp_3668228144____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_809_; 
v___x_809_ = ((lean_object*)(l_Lean_Linter_DefProp_defPropLinter));
return l_Lean_Elab_Command_addLinter(v___x_809_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_DefProp_0__Lean_Linter_DefProp_initFn_00___x40_Lean_Linter_DefProp_3668228144____hygCtx___hyg_2____boxed(lean_object* v_a_812_){
_start:
{
lean_object* v_res_813_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_DefProp_0__Lean_Linter_DefProp_initFn_00___x40_Lean_Linter_DefProp_3668228144____hygCtx___hyg_2_();
v_res_813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_813_, 0, _res.v0);
}
return v_res_813_;
}
}
lean_object* runtime_initialize_Lean_Linter_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Linter_DefProp(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Linter_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Linter_DefProp_0__Lean_Linter_initFn_00___x40_Lean_Linter_DefProp_814211969____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_linter_defProp = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_linter_defProp);
lean_dec_ref(res);
res = l___private_Lean_Linter_DefProp_0__Lean_Linter_DefProp_initFn_00___x40_Lean_Linter_DefProp_3668228144____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Linter_DefProp(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Linter_Basic(uint8_t builtin);
lean_object* initialize_Lean_Linter_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Linter_DefProp(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Linter_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_DefProp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Linter_DefProp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Linter_DefProp(builtin);
}
#ifdef __cplusplus
}
#endif
