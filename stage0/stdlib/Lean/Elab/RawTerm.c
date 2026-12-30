// Lean compiler output
// Module: Lean.Elab.RawTerm
// Imports: public import Lean.Elab.RawTerm.Parser public import Lean.Elab.Term.TermElabM import Lean.Elab.RawTerm.Delab import Lean.Elab.Tactic.Basic import Lean.Elab.Command import Lean.Parser.Tactic import Lean.Elab.SyntheticMVars import Lean.Meta.Tactic.TryThis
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
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_termElabAttribute;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getAtomVal(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_RawTerm_parse(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_runTactic(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_evalTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
struct lean_results_1 l_Lean_Elab_RawTerm_Delab_inlineNewConsts(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_RawTerm_Delab_exprToRaw(lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
struct lean_results_1 l_Lean_realizeGlobalConstNoOverload(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l_Lean_ConstantInfo_value_x3f(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Elab_Command_liftTermElabM___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabTermEnsuringType(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_synthesizeSyntheticMVarsNoPostponing(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
struct lean_results_1 l_Lean_Elab_Tactic_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_commandElabAttribute;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__0_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "raw"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__0_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__0_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__1_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "check"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__1_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__1_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__2_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__0_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(224, 27, 99, 48, 145, 20, 162, 212)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__2_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__2_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__1_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(65, 218, 235, 160, 141, 21, 93, 250)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__2_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__2_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__3_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "type check each raw term right away, reporting type errors at the ill-typed subterm"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__3_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__3_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__4_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__3_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__4_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__4_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__5_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__5_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__5_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__6_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__5_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__6_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__6_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__7_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__7_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__7_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__8_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__6_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__7_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__8_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__8_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__9_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__9_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__9_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__10_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__8_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__9_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__10_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__10_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__11_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "RawTerm"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__11_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__11_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__12_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__10_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__11_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(53, 117, 189, 250, 167, 233, 240, 90)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__12_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__12_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__13_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__12_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(32, 201, 100, 141, 198, 32, 163, 232)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__13_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__13_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__14_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__13_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__7_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(217, 216, 255, 67, 111, 249, 212, 61)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__14_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__14_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__15_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__14_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__9_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(23, 129, 119, 245, 0, 1, 25, 85)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__15_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__15_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__16_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__15_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__11_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(134, 227, 98, 151, 230, 167, 242, 11)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__16_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__16_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__17_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__16_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__0_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(33, 64, 109, 12, 207, 159, 91, 197)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__17_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__17_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__18_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__17_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__1_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(236, 243, 247, 159, 17, 114, 50, 141)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__18_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__18_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_raw_check;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "byTactic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__7_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__3_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__3_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(187, 150, 238, 148, 228, 221, 116, 224)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "by"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_runTacHoles(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_runTacHoles___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_rawStxParser___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_rawStxParser___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_RawTerm_rawStxParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "raw term without position"};
static const lean_object* l_Lean_Elab_RawTerm_rawStxParser___closed__0 = (const lean_object*)&l_Lean_Elab_RawTerm_rawStxParser___closed__0_value;
static lean_once_cell_t l_Lean_Elab_RawTerm_rawStxParser___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_RawTerm_rawStxParser___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_rawStxParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_rawStxParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_parseRawStx___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_parseRawStx___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_RawTerm_parseRawStx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_RawTerm_parseRawStx___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_RawTerm_parseRawStx___closed__0 = (const lean_object*)&l_Lean_Elab_RawTerm_parseRawStx___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_parseRawStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_parseRawStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "rawTerm"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__7_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(139, 50, 146, 125, 143, 181, 158, 12)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "elabRawTerm"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__16_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(200, 0, 113, 86, 38, 104, 178, 72)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 5, .m_data = "raw⟦ "};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__0_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = " ⟧"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Try this:"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "showRawTerm"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__7_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 200, 146, 166, 108, 80, 7, 140)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "elabShowRawTerm"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__16_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(220, 62, 184, 106, 150, 251, 37, 96)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "refine"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__7_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(156, 4, 130, 240, 136, 237, 165, 97)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "evalShowRawTerm"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__16_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(69, 223, 125, 236, 29, 177, 37, 197)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___boxed(lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__5_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "type:\n"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\nvalue:\n"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "printRaw"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__7_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__2_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 44, 135, 185, 170, 221, 207, 237)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__2_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "elabPrintRaw"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__16_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(241, 219, 250, 166, 2, 106, 78, 167)}};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__4 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_67_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__2_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_));
v___x_68_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__4_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_));
v___x_69_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__18_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__spec__0(v___x_67_, v___x_68_, v___x_69_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4____boxed(lean_object* v_a_72_){
_start:
{
lean_object* v_res_73_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_();
v_res_73_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_73_, 0, _res.v0);
}
return v_res_73_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg(lean_object* v_t_74_, lean_object* v___y_75_){
_start:
{
lean_object* v___x_77_; lean_object* v_infoState_78_; uint8_t v_enabled_79_; 
v___x_77_ = lean_st_ref_get(v___y_75_);
v_infoState_78_ = lean_ctor_get(v___x_77_, 8);
lean_inc_ref(v_infoState_78_);
lean_dec(v___x_77_);
v_enabled_79_ = lean_ctor_get_uint8(v_infoState_78_, sizeof(void*)*3);
lean_dec_ref(v_infoState_78_);
if (v_enabled_79_ == 0)
{
lean_object* v___x_80_; uint8_t v_tag_81_; 
lean_dec_ref(v_t_74_);
v___x_80_ = lean_box(0);
v_tag_81_ = 0;
struct lean_results_1 _res = {v___x_80_, v_tag_81_};
return _res;
}
else
{
lean_object* v___x_82_; lean_object* v_infoState_83_; lean_object* v_env_84_; lean_object* v_nextMacroScope_85_; lean_object* v_ngen_86_; lean_object* v_auxDeclNGen_87_; lean_object* v_traceState_88_; lean_object* v_cache_89_; lean_object* v_recordedDeps_90_; lean_object* v_messages_91_; lean_object* v_snapshotTasks_92_; lean_object* v___x_94_; uint8_t v_isShared_95_; uint8_t v_isSharedCheck_114_; 
v___x_82_ = lean_st_ref_take(v___y_75_);
v_infoState_83_ = lean_ctor_get(v___x_82_, 8);
v_env_84_ = lean_ctor_get(v___x_82_, 0);
v_nextMacroScope_85_ = lean_ctor_get(v___x_82_, 1);
v_ngen_86_ = lean_ctor_get(v___x_82_, 2);
v_auxDeclNGen_87_ = lean_ctor_get(v___x_82_, 3);
v_traceState_88_ = lean_ctor_get(v___x_82_, 4);
v_cache_89_ = lean_ctor_get(v___x_82_, 5);
v_recordedDeps_90_ = lean_ctor_get(v___x_82_, 6);
v_messages_91_ = lean_ctor_get(v___x_82_, 7);
v_snapshotTasks_92_ = lean_ctor_get(v___x_82_, 9);
v_isSharedCheck_114_ = !lean_is_exclusive(v___x_82_);
if (v_isSharedCheck_114_ == 0)
{
v___x_94_ = v___x_82_;
v_isShared_95_ = v_isSharedCheck_114_;
goto v_resetjp_93_;
}
else
{
lean_inc(v_snapshotTasks_92_);
lean_inc(v_infoState_83_);
lean_inc(v_messages_91_);
lean_inc(v_recordedDeps_90_);
lean_inc(v_cache_89_);
lean_inc(v_traceState_88_);
lean_inc(v_auxDeclNGen_87_);
lean_inc(v_ngen_86_);
lean_inc(v_nextMacroScope_85_);
lean_inc(v_env_84_);
lean_dec(v___x_82_);
v___x_94_ = lean_box(0);
v_isShared_95_ = v_isSharedCheck_114_;
goto v_resetjp_93_;
}
v_resetjp_93_:
{
uint8_t v_enabled_96_; lean_object* v_assignment_97_; lean_object* v_lazyAssignment_98_; lean_object* v_trees_99_; lean_object* v___x_101_; uint8_t v_isShared_102_; uint8_t v_isSharedCheck_113_; 
v_enabled_96_ = lean_ctor_get_uint8(v_infoState_83_, sizeof(void*)*3);
v_assignment_97_ = lean_ctor_get(v_infoState_83_, 0);
v_lazyAssignment_98_ = lean_ctor_get(v_infoState_83_, 1);
v_trees_99_ = lean_ctor_get(v_infoState_83_, 2);
v_isSharedCheck_113_ = !lean_is_exclusive(v_infoState_83_);
if (v_isSharedCheck_113_ == 0)
{
v___x_101_ = v_infoState_83_;
v_isShared_102_ = v_isSharedCheck_113_;
goto v_resetjp_100_;
}
else
{
lean_inc(v_trees_99_);
lean_inc(v_lazyAssignment_98_);
lean_inc(v_assignment_97_);
lean_dec(v_infoState_83_);
v___x_101_ = lean_box(0);
v_isShared_102_ = v_isSharedCheck_113_;
goto v_resetjp_100_;
}
v_resetjp_100_:
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_106_; 
v___x_103_ = lean_box(0);
v___x_104_ = l_Lean_PersistentArray_push___redArg(v_trees_99_, v_t_74_);
if (v_isShared_102_ == 0)
{
lean_ctor_set(v___x_101_, 2, v___x_104_);
v___x_106_ = v___x_101_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v_assignment_97_);
lean_ctor_set(v_reuseFailAlloc_112_, 1, v_lazyAssignment_98_);
lean_ctor_set(v_reuseFailAlloc_112_, 2, v___x_104_);
lean_ctor_set_uint8(v_reuseFailAlloc_112_, sizeof(void*)*3, v_enabled_96_);
v___x_106_ = v_reuseFailAlloc_112_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
lean_object* v___x_108_; 
if (v_isShared_95_ == 0)
{
lean_ctor_set(v___x_94_, 8, v___x_106_);
v___x_108_ = v___x_94_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_111_; 
v_reuseFailAlloc_111_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_111_, 0, v_env_84_);
lean_ctor_set(v_reuseFailAlloc_111_, 1, v_nextMacroScope_85_);
lean_ctor_set(v_reuseFailAlloc_111_, 2, v_ngen_86_);
lean_ctor_set(v_reuseFailAlloc_111_, 3, v_auxDeclNGen_87_);
lean_ctor_set(v_reuseFailAlloc_111_, 4, v_traceState_88_);
lean_ctor_set(v_reuseFailAlloc_111_, 5, v_cache_89_);
lean_ctor_set(v_reuseFailAlloc_111_, 6, v_recordedDeps_90_);
lean_ctor_set(v_reuseFailAlloc_111_, 7, v_messages_91_);
lean_ctor_set(v_reuseFailAlloc_111_, 8, v___x_106_);
lean_ctor_set(v_reuseFailAlloc_111_, 9, v_snapshotTasks_92_);
v___x_108_ = v_reuseFailAlloc_111_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
lean_object* v___x_109_; uint8_t v_tag_110_; 
v___x_109_ = lean_st_ref_put(v___y_75_, v___x_108_);
v_tag_110_ = 0;
struct lean_results_1 _res = {v___x_103_, v_tag_110_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg___boxed(lean_object* v_t_115_, lean_object* v___y_116_, lean_object* v___y_117_){
_start:
{
lean_object* v_res_118_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg(v_t_115_, v___y_116_);
v_res_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_118_, 0, _res.v0);
}
lean_dec(v___y_116_);
return v_res_118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0(lean_object* v_t_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg(v_t_119_, v___y_125_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___boxed(lean_object* v_t_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_){
_start:
{
lean_object* v_res_137_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0(v_t_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_);
v_res_137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_137_, 0, _res.v0);
}
lean_dec(v___y_135_);
lean_dec_ref(v___y_134_);
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
return v_res_137_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1(lean_object* v_as_147_, size_t v_sz_148_, size_t v_i_149_, lean_object* v_b_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_){
_start:
{
uint8_t v___x_158_; 
v___x_158_ = lean_usize_dec_lt(v_i_149_, v_sz_148_);
if (v___x_158_ == 0)
{
uint8_t v_tag_159_; 
v_tag_159_ = 0;
struct lean_results_1 _res = {v_b_150_, v_tag_159_};
return _res;
}
else
{
lean_object* v_a_160_; lean_object* v_mvarId_161_; lean_object* v_tac_162_; lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_195_; 
v_a_160_ = lean_array_uget(v_as_147_, v_i_149_);
v_mvarId_161_ = lean_ctor_get(v_a_160_, 0);
v_tac_162_ = lean_ctor_get(v_a_160_, 1);
v_isSharedCheck_195_ = !lean_is_exclusive(v_a_160_);
if (v_isSharedCheck_195_ == 0)
{
v___x_164_ = v_a_160_;
v_isShared_165_ = v_isSharedCheck_195_;
goto v_resetjp_163_;
}
else
{
lean_inc(v_tac_162_);
lean_inc(v_mvarId_161_);
lean_dec(v_a_160_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_195_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v_toCold_166_; lean_object* v_currRecDepth_167_; lean_object* v_ref_168_; uint16_t v_optionFlags_169_; uint8_t v_suppressElabErrors_170_; uint8_t v_checkDeprecated_171_; uint8_t v_isRecordingDeps_172_; lean_object* v___x_173_; lean_object* v_ref_174_; uint8_t v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_180_; 
v_toCold_166_ = lean_ctor_get(v___y_155_, 0);
v_currRecDepth_167_ = lean_ctor_get(v___y_155_, 1);
v_ref_168_ = lean_ctor_get(v___y_155_, 2);
v_optionFlags_169_ = lean_ctor_get_uint16(v___y_155_, sizeof(void*)*3);
v_suppressElabErrors_170_ = lean_ctor_get_uint8(v___y_155_, sizeof(void*)*3 + 2);
v_checkDeprecated_171_ = lean_ctor_get_uint8(v___y_155_, sizeof(void*)*3 + 3);
v_isRecordingDeps_172_ = lean_ctor_get_uint8(v___y_155_, sizeof(void*)*3 + 4);
v___x_173_ = lean_box(0);
v_ref_174_ = l_Lean_replaceRef(v_tac_162_, v_ref_168_);
v___x_175_ = 0;
v___x_176_ = l_Lean_SourceInfo_fromRef(v_ref_174_, v___x_175_);
lean_dec(v_ref_174_);
v___x_177_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__3));
v___x_178_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__4));
lean_inc(v___x_176_);
if (v_isShared_165_ == 0)
{
lean_ctor_set_tag(v___x_164_, 2);
lean_ctor_set(v___x_164_, 1, v___x_178_);
lean_ctor_set(v___x_164_, 0, v___x_176_);
v___x_180_ = v___x_164_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_176_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v___x_178_);
v___x_180_ = v_reuseFailAlloc_194_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___y_183_; uint8_t v___y_184_; 
v___x_181_ = l_Lean_Syntax_node2(v___x_176_, v___x_177_, v___x_180_, v_tac_162_);
lean_inc(v_mvarId_161_);
v___x_182_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_182_, 0, v_mvarId_161_);
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg(v___x_182_, v___y_156_);
v___y_183_ = _res.v0;
v___y_184_ = _res.v1;
}
if (v___y_184_ == 0)
{
lean_object* v___x_185_; lean_object* v_ref_186_; lean_object* v___x_187_; lean_object* v___y_188_; uint8_t v___y_189_; 
lean_dec(v___y_183_);
v___x_185_ = lean_box(0);
v_ref_186_ = l_Lean_replaceRef(v___x_181_, v_ref_168_);
lean_inc(v_currRecDepth_167_);
lean_inc_ref(v_toCold_166_);
v___x_187_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_187_, 0, v_toCold_166_);
lean_ctor_set(v___x_187_, 1, v_currRecDepth_167_);
lean_ctor_set(v___x_187_, 2, v_ref_186_);
lean_ctor_set_uint16(v___x_187_, sizeof(void*)*3, v_optionFlags_169_);
lean_ctor_set_uint8(v___x_187_, sizeof(void*)*3 + 2, v_suppressElabErrors_170_);
lean_ctor_set_uint8(v___x_187_, sizeof(void*)*3 + 3, v_checkDeprecated_171_);
lean_ctor_set_uint8(v___x_187_, sizeof(void*)*3 + 4, v_isRecordingDeps_172_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_runTactic(v_mvarId_161_, v___x_181_, v___x_185_, v___x_158_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___x_187_, v___y_156_);
v___y_188_ = _res.v0;
v___y_189_ = _res.v1;
}
lean_dec_ref_known(v___x_187_, 3);
if (v___y_189_ == 0)
{
size_t v___x_190_; size_t v___x_191_; 
lean_dec(v___y_188_);
v___x_190_ = ((size_t)1ULL);
v___x_191_ = lean_usize_add(v_i_149_, v___x_190_);
v_i_149_ = v___x_191_;
v_b_150_ = v___x_173_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_188_, v___y_189_};
return _res;
}
}
else
{
lean_dec(v___x_181_);
lean_dec(v_mvarId_161_);
struct lean_results_1 _res = {v___y_183_, v___y_184_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___boxed(lean_object* v_as_196_, lean_object* v_sz_197_, lean_object* v_i_198_, lean_object* v_b_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_){
_start:
{
size_t v_sz_boxed_207_; size_t v_i_boxed_208_; lean_object* v_res_209_; 
v_sz_boxed_207_ = lean_unbox_usize(v_sz_197_);
lean_dec(v_sz_197_);
v_i_boxed_208_ = lean_unbox_usize(v_i_198_);
lean_dec(v_i_198_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1(v_as_196_, v_sz_boxed_207_, v_i_boxed_208_, v_b_199_, v___y_200_, v___y_201_, v___y_202_, v___y_203_, v___y_204_, v___y_205_);
v_res_209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_209_, 0, _res.v0);
}
lean_dec(v___y_205_);
lean_dec_ref(v___y_204_);
lean_dec(v___y_203_);
lean_dec_ref(v___y_202_);
lean_dec(v___y_201_);
lean_dec_ref(v___y_200_);
lean_dec_ref(v_as_196_);
return v_res_209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_runTacHoles(lean_object* v_holes_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v___x_218_; size_t v_sz_219_; size_t v___x_220_; lean_object* v___y_221_; uint8_t v___y_222_; 
v___x_218_ = lean_box(0);
v_sz_219_ = lean_array_size(v_holes_210_);
v___x_220_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1(v_holes_210_, v_sz_219_, v___x_220_, v___x_218_, v_a_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_, v_a_216_);
v___y_221_ = _res.v0;
v___y_222_ = _res.v1;
}
if (v___y_222_ == 0)
{
uint8_t v_tag_223_; 
lean_dec(v___y_221_);
v_tag_223_ = 0;
struct lean_results_1 _res = {v___x_218_, v_tag_223_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_221_, v___y_222_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_runTacHoles___boxed(lean_object* v_holes_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_){
_start:
{
lean_object* v_res_232_; 
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_runTacHoles(v_holes_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_);
v_res_232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_232_, 0, _res.v0);
}
lean_dec(v_a_230_);
lean_dec_ref(v_a_229_);
lean_dec(v_a_228_);
lean_dec_ref(v_a_227_);
lean_dec(v_a_226_);
lean_dec_ref(v_a_225_);
lean_dec_ref(v_holes_224_);
return v_res_232_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0(lean_object* v_opts_233_, lean_object* v_opt_234_){
_start:
{
lean_object* v_name_235_; lean_object* v_defValue_236_; lean_object* v_map_237_; lean_object* v___x_238_; 
v_name_235_ = lean_ctor_get(v_opt_234_, 0);
v_defValue_236_ = lean_ctor_get(v_opt_234_, 1);
v_map_237_ = lean_ctor_get(v_opts_233_, 0);
v___x_238_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_237_, v_name_235_);
if (!lean_is_scalar(v___x_238_))
{
lean_object* v_val_240_; 
v_val_240_ = lean_ctor_get(v___x_238_, 0);
lean_inc(v_val_240_);
lean_dec_ref_known(v___x_238_, 1);
if (lean_obj_tag(v_val_240_) == 1)
{
uint8_t v_v_241_; 
v_v_241_ = lean_ctor_get_uint8(v_val_240_, 0);
lean_dec_ref_known(v_val_240_, 0);
return v_v_241_;
}
else
{
uint8_t v___x_242_; 
lean_dec(v_val_240_);
v___x_242_ = lean_unbox(v_defValue_236_);
return v___x_242_;
}
}
else
{
uint8_t v___x_239_; 
v___x_239_ = lean_unbox(v_defValue_236_);
return v___x_239_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0___boxed(lean_object* v_opts_243_, lean_object* v_opt_244_){
_start:
{
uint8_t v_res_245_; lean_object* v_r_246_; 
v_res_245_ = l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0(v_opts_243_, v_opt_244_);
lean_dec_ref(v_opt_244_);
lean_dec_ref(v_opts_243_);
v_r_246_ = lean_box(v_res_245_);
return v_r_246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_rawStxParser___lam__0(lean_object* v_body_247_, lean_object* v_val_248_, uint8_t v___x_249_, lean_object* v_prep_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_){
_start:
{
lean_object* v___x_256_; uint8_t v___x_257_; 
v___x_256_ = l_Lean_Syntax_getAtomVal(v_body_247_);
v___x_257_ = 1;
return l_Lean_Elab_RawTerm_parse(v___x_256_, v_val_248_, v___x_257_, v_prep_250_, v___x_249_, v___y_251_, v___y_252_, v___y_253_, v___y_254_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_rawStxParser___lam__0___boxed(lean_object* v_body_260_, lean_object* v_val_261_, lean_object* v___x_262_, lean_object* v_prep_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_){
_start:
{
uint8_t v___x_1662__boxed_269_; lean_object* v_res_270_; 
v___x_1662__boxed_269_ = lean_unbox(v___x_262_);
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_rawStxParser___lam__0(v_body_260_, v_val_261_, v___x_1662__boxed_269_, v_prep_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_);
v_res_270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_270_, 0, _res.v0);
}
lean_dec(v___y_267_);
lean_dec_ref(v___y_266_);
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
lean_dec(v_body_260_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3(lean_object* v_x_278_, lean_object* v_x_279_){
_start:
{
if (!lean_is_scalar(v_x_279_))
{
lean_object* v_head_280_; lean_object* v_tail_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_303_; 
v_head_280_ = lean_ctor_get(v_x_279_, 0);
v_tail_281_ = lean_ctor_get(v_x_279_, 1);
v_isSharedCheck_303_ = !lean_is_exclusive(v_x_279_);
if (v_isSharedCheck_303_ == 0)
{
v___x_283_ = v_x_279_;
v_isShared_284_ = v_isSharedCheck_303_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_tail_281_);
lean_inc(v_head_280_);
lean_dec(v_x_279_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_303_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
lean_object* v_before_285_; lean_object* v___x_287_; uint8_t v_isShared_288_; uint8_t v_isSharedCheck_301_; 
v_before_285_ = lean_ctor_get(v_head_280_, 0);
v_isSharedCheck_301_ = !lean_is_exclusive(v_head_280_);
if (v_isSharedCheck_301_ == 0)
{
lean_object* v_unused_302_; 
v_unused_302_ = lean_ctor_get(v_head_280_, 1);
lean_dec(v_unused_302_);
v___x_287_ = v_head_280_;
v_isShared_288_ = v_isSharedCheck_301_;
goto v_resetjp_286_;
}
else
{
lean_inc(v_before_285_);
lean_dec(v_head_280_);
v___x_287_ = lean_box(0);
v_isShared_288_ = v_isSharedCheck_301_;
goto v_resetjp_286_;
}
v_resetjp_286_:
{
lean_object* v___x_289_; lean_object* v___x_291_; 
v___x_289_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0));
if (v_isShared_288_ == 0)
{
lean_ctor_set_tag(v___x_287_, 8);
lean_ctor_set(v___x_287_, 1, v___x_289_);
lean_ctor_set(v___x_287_, 0, v_x_278_);
v___x_291_ = v___x_287_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v_x_278_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v___x_289_);
v___x_291_ = v_reuseFailAlloc_300_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
lean_object* v___x_292_; lean_object* v___x_294_; 
v___x_292_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__3));
if (v_isShared_284_ == 0)
{
lean_ctor_set_tag(v___x_283_, 8);
lean_ctor_set(v___x_283_, 1, v___x_292_);
lean_ctor_set(v___x_283_, 0, v___x_291_);
v___x_294_ = v___x_283_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v___x_291_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v___x_292_);
v___x_294_ = v_reuseFailAlloc_299_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_295_ = l_Lean_MessageData_ofSyntax(v_before_285_);
v___x_296_ = l_Lean_indentD(v___x_295_);
v___x_297_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_297_, 0, v___x_294_);
lean_ctor_set(v___x_297_, 1, v___x_296_);
v_x_278_ = v___x_297_;
v_x_279_ = v_tail_281_;
goto _start;
}
}
}
}
}
else
{
return v_x_278_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg(lean_object* v_msgData_309_, lean_object* v_macroStack_310_, lean_object* v___y_311_){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; uint8_t v___x_315_; 
v___x_313_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_311_);
v___x_314_ = l_Lean_Elab_pp_macroStack;
v___x_315_ = l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0(v___x_313_, v___x_314_);
lean_dec_ref(v___x_313_);
if (v___x_315_ == 0)
{
uint8_t v_tag_316_; 
lean_dec(v_macroStack_310_);
v_tag_316_ = 0;
struct lean_results_1 _res = {v_msgData_309_, v_tag_316_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_310_))
{
lean_object* v_head_318_; lean_object* v_after_319_; lean_object* v___x_321_; uint8_t v_isShared_322_; uint8_t v_isSharedCheck_334_; 
v_head_318_ = lean_ctor_get(v_macroStack_310_, 0);
lean_inc(v_head_318_);
v_after_319_ = lean_ctor_get(v_head_318_, 1);
v_isSharedCheck_334_ = !lean_is_exclusive(v_head_318_);
if (v_isSharedCheck_334_ == 0)
{
lean_object* v_unused_335_; 
v_unused_335_ = lean_ctor_get(v_head_318_, 0);
lean_dec(v_unused_335_);
v___x_321_ = v_head_318_;
v_isShared_322_ = v_isSharedCheck_334_;
goto v_resetjp_320_;
}
else
{
lean_inc(v_after_319_);
lean_dec(v_head_318_);
v___x_321_ = lean_box(0);
v_isShared_322_ = v_isSharedCheck_334_;
goto v_resetjp_320_;
}
v_resetjp_320_:
{
lean_object* v___x_323_; lean_object* v___x_325_; 
v___x_323_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0));
if (v_isShared_322_ == 0)
{
lean_ctor_set_tag(v___x_321_, 8);
lean_ctor_set(v___x_321_, 1, v___x_323_);
lean_ctor_set(v___x_321_, 0, v_msgData_309_);
v___x_325_ = v___x_321_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_msgData_309_);
lean_ctor_set(v_reuseFailAlloc_333_, 1, v___x_323_);
v___x_325_ = v_reuseFailAlloc_333_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v_msgData_330_; lean_object* v___x_331_; uint8_t v_tag_332_; 
v___x_326_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__2));
v___x_327_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_325_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
v___x_328_ = l_Lean_MessageData_ofSyntax(v_after_319_);
v___x_329_ = l_Lean_indentD(v___x_328_);
v_msgData_330_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_330_, 0, v___x_327_);
lean_ctor_set(v_msgData_330_, 1, v___x_329_);
v___x_331_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3(v_msgData_330_, v_macroStack_310_);
v_tag_332_ = 0;
struct lean_results_1 _res = {v___x_331_, v_tag_332_};
return _res;
}
}
}
else
{
uint8_t v_tag_317_; 
v_tag_317_ = 0;
struct lean_results_1 _res = {v_msgData_309_, v_tag_317_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___boxed(lean_object* v_msgData_336_, lean_object* v_macroStack_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg(v_msgData_336_, v_macroStack_337_, v___y_338_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec_ref(v___y_338_);
return v_res_340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1(lean_object* v_msgData_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_){
_start:
{
lean_object* v___x_347_; lean_object* v_env_348_; uint8_t v___x_349_; lean_object* v_env_350_; lean_object* v___x_351_; lean_object* v_toCold_352_; lean_object* v_mctx_353_; lean_object* v_lctx_354_; lean_object* v_options_355_; lean_object* v___x_356_; lean_object* v___x_357_; uint8_t v_tag_358_; 
v___x_347_ = lean_st_ref_get(v___y_345_);
v_env_348_ = lean_ctor_get(v___x_347_, 0);
lean_inc_ref(v_env_348_);
lean_dec(v___x_347_);
v___x_349_ = 0;
v_env_350_ = l_Lean_Environment_setRecordingDeps(v_env_348_, v___x_349_);
v___x_351_ = lean_st_ref_get(v___y_343_);
v_toCold_352_ = lean_ctor_get(v___y_344_, 0);
v_mctx_353_ = lean_ctor_get(v___x_351_, 0);
lean_inc_ref(v_mctx_353_);
lean_dec(v___x_351_);
v_lctx_354_ = lean_ctor_get(v___y_342_, 2);
v_options_355_ = lean_ctor_get(v_toCold_352_, 2);
lean_inc_ref(v_options_355_);
lean_inc_ref(v_lctx_354_);
v___x_356_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_356_, 0, v_env_350_);
lean_ctor_set(v___x_356_, 1, v_mctx_353_);
lean_ctor_set(v___x_356_, 2, v_lctx_354_);
lean_ctor_set(v___x_356_, 3, v_options_355_);
v___x_357_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_357_, 0, v___x_356_);
lean_ctor_set(v___x_357_, 1, v_msgData_341_);
v_tag_358_ = 0;
struct lean_results_1 _res = {v___x_357_, v_tag_358_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1___boxed(lean_object* v_msgData_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_){
_start:
{
lean_object* v_res_365_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1(v_msgData_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_);
v_res_365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_365_, 0, _res.v0);
}
lean_dec(v___y_363_);
lean_dec_ref(v___y_362_);
lean_dec(v___y_361_);
lean_dec_ref(v___y_360_);
return v_res_365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg(lean_object* v_msg_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_){
_start:
{
lean_object* v_ref_374_; lean_object* v_macroStack_375_; lean_object* v___x_376_; lean_object* v___y_377_; uint8_t v___y_378_; lean_object* v___y_379_; uint8_t v___y_380_; lean_object* v___x_381_; uint8_t v_tag_382_; 
v_ref_374_ = lean_ctor_get(v___y_371_, 2);
v_macroStack_375_ = lean_ctor_get(v___y_367_, 1);
v___x_376_ = l_Lean_Elab_getBetterRef(v_ref_374_, v_macroStack_375_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1(v_msg_366_, v___y_369_, v___y_370_, v___y_371_, v___y_372_);
v___y_377_ = _res.v0;
v___y_378_ = _res.v1;
}
lean_inc(v_macroStack_375_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg(v___y_377_, v_macroStack_375_, v___y_371_);
v___y_379_ = _res.v0;
v___y_380_ = _res.v1;
}
v___x_381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_381_, 0, v___x_376_);
lean_ctor_set(v___x_381_, 1, v___y_379_);
v_tag_382_ = 1;
struct lean_results_1 _res = {v___x_381_, v_tag_382_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg___boxed(lean_object* v_msg_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
lean_object* v_res_391_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg(v_msg_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_);
v_res_391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_391_, 0, _res.v0);
}
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_386_);
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
return v_res_391_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_rawStxParser___closed__1(void){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; 
v___x_393_ = ((lean_object*)(l_Lean_Elab_RawTerm_rawStxParser___closed__0));
v___x_394_ = l_Lean_stringToMessageData(v___x_393_);
return v___x_394_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_rawStxParser(lean_object* v_stx_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_){
_start:
{
lean_object* v___x_403_; lean_object* v_body_404_; uint8_t v___x_405_; lean_object* v___x_406_; 
v___x_403_ = lean_unsigned_to_nat(1u);
v_body_404_ = l_Lean_Syntax_getArg(v_stx_395_, v___x_403_);
v___x_405_ = 0;
v___x_406_ = l_Lean_Syntax_getPos_x3f(v_body_404_, v___x_405_);
if (lean_obj_tag(v___x_406_) == 1)
{
lean_object* v_val_407_; lean_object* v___x_408_; lean_object* v___x_409_; uint8_t v___x_410_; lean_object* v___x_411_; lean_object* v___f_412_; uint8_t v_tag_413_; 
v_val_407_ = lean_ctor_get(v___x_406_, 0);
lean_inc(v_val_407_);
lean_dec_ref_known(v___x_406_, 1);
v___x_408_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_400_);
v___x_409_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_raw_check;
v___x_410_ = l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0(v___x_408_, v___x_409_);
lean_dec_ref(v___x_408_);
v___x_411_ = lean_box(v___x_410_);
v___f_412_ = lean_alloc_closure((void*)(l_Lean_Elab_RawTerm_rawStxParser___lam__0___boxed), 9, 3);
lean_closure_set(v___f_412_, 0, v_body_404_);
lean_closure_set(v___f_412_, 1, v_val_407_);
lean_closure_set(v___f_412_, 2, v___x_411_);
v_tag_413_ = 0;
struct lean_results_1 _res = {v___f_412_, v_tag_413_};
return _res;
}
else
{
lean_object* v___x_414_; 
lean_dec(v___x_406_);
lean_dec(v_body_404_);
v___x_414_ = lean_obj_once(&l_Lean_Elab_RawTerm_rawStxParser___closed__1, &l_Lean_Elab_RawTerm_rawStxParser___closed__1_once, _init_l_Lean_Elab_RawTerm_rawStxParser___closed__1);
return l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg(v___x_414_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_rawStxParser___boxed(lean_object* v_stx_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_){
_start:
{
lean_object* v_res_425_; 
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_rawStxParser(v_stx_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v_res_425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_425_, 0, _res.v0);
}
lean_dec(v_a_423_);
lean_dec_ref(v_a_422_);
lean_dec(v_a_421_);
lean_dec_ref(v_a_420_);
lean_dec(v_a_419_);
lean_dec_ref(v_a_418_);
lean_dec(v_stx_417_);
return v_res_425_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1(lean_object* v_00_u03b1_426_, lean_object* v_msg_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg(v_msg_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___boxed(lean_object* v_00_u03b1_437_, lean_object* v_msg_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_){
_start:
{
lean_object* v_res_446_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1(v_00_u03b1_437_, v_msg_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_);
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
lean_dec(v___y_444_);
lean_dec_ref(v___y_443_);
lean_dec(v___y_442_);
lean_dec_ref(v___y_441_);
lean_dec(v___y_440_);
lean_dec_ref(v___y_439_);
return v_res_446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2(lean_object* v_msgData_447_, lean_object* v_macroStack_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg(v_msgData_447_, v_macroStack_448_, v___y_453_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___boxed(lean_object* v_msgData_458_, lean_object* v_macroStack_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_){
_start:
{
lean_object* v_res_467_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2(v_msgData_458_, v_macroStack_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_);
v_res_467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_467_, 0, _res.v0);
}
lean_dec(v___y_465_);
lean_dec_ref(v___y_464_);
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
return v_res_467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_parseRawStx___lam__0(lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_){
_start:
{
uint8_t v_tag_474_; 
v_tag_474_ = 0;
struct lean_results_1 _res = {v___y_468_, v_tag_474_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_parseRawStx___lam__0___boxed(lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_){
_start:
{
lean_object* v_res_481_; 
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_parseRawStx___lam__0(v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_);
v_res_481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_481_, 0, _res.v0);
}
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
lean_dec(v___y_477_);
lean_dec_ref(v___y_476_);
return v_res_481_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_parseRawStx(lean_object* v_stx_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_){
_start:
{
lean_object* v___f_491_; lean_object* v___y_492_; uint8_t v___y_493_; 
v___f_491_ = ((lean_object*)(l_Lean_Elab_RawTerm_parseRawStx___closed__0));
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_rawStxParser(v_stx_483_, v_a_484_, v_a_485_, v_a_486_, v_a_487_, v_a_488_, v_a_489_);
v___y_492_ = _res.v0;
v___y_493_ = _res.v1;
}
if (v___y_493_ == 0)
{
lean_object* v___x_494_; 
lean_inc(v_a_489_);
lean_inc_ref(v_a_488_);
lean_inc(v_a_487_);
lean_inc_ref(v_a_486_);
v___x_494_ = lean_apply_6(v___y_492_, v___f_491_, v_a_486_, v_a_487_, v_a_488_, v_a_489_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_494_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_494_);
lean_dec_ref(v___x_494_);
return _res;
}
else
{
uint8_t v_tag_495_; 
v_tag_495_ = 1;
struct lean_results_1 _res = {v___y_492_, v_tag_495_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_parseRawStx___boxed(lean_object* v_stx_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_){
_start:
{
lean_object* v_res_504_; 
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_parseRawStx(v_stx_496_, v_a_497_, v_a_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_);
v_res_504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_504_, 0, _res.v0);
}
lean_dec(v_a_502_);
lean_dec_ref(v_a_501_);
lean_dec(v_a_500_);
lean_dec_ref(v_a_499_);
lean_dec(v_a_498_);
lean_dec_ref(v_a_497_);
lean_dec(v_stx_496_);
return v_res_504_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___redArg(lean_object* v_stx_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_){
_start:
{
lean_object* v___y_513_; uint8_t v___y_514_; 
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_parseRawStx(v_stx_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, v_a_510_, v_a_511_);
v___y_513_ = _res.v0;
v___y_514_ = _res.v1;
}
if (v___y_514_ == 0)
{
lean_object* v_expr_515_; lean_object* v_tacHoles_516_; lean_object* v___y_517_; uint8_t v___y_518_; 
v_expr_515_ = lean_ctor_get(v___y_513_, 0);
lean_inc_ref(v_expr_515_);
v_tacHoles_516_ = lean_ctor_get(v___y_513_, 2);
lean_inc_ref(v_tacHoles_516_);
lean_dec(v___y_513_);
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_runTacHoles(v_tacHoles_516_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, v_a_510_, v_a_511_);
v___y_517_ = _res.v0;
v___y_518_ = _res.v1;
}
lean_dec_ref(v_tacHoles_516_);
if (v___y_518_ == 0)
{
uint8_t v_tag_519_; 
lean_dec(v___y_517_);
v_tag_519_ = 0;
struct lean_results_1 _res = {v_expr_515_, v_tag_519_};
return _res;
}
else
{
uint8_t v_tag_520_; 
lean_dec_ref(v_expr_515_);
v_tag_520_ = 1;
struct lean_results_1 _res = {v___y_517_, v_tag_520_};
return _res;
}
}
else
{
uint8_t v_tag_521_; 
v_tag_521_ = 1;
struct lean_results_1 _res = {v___y_513_, v_tag_521_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___redArg___boxed(lean_object* v_stx_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_){
_start:
{
lean_object* v_res_530_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___redArg(v_stx_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
v_res_530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_530_, 0, _res.v0);
}
lean_dec(v_a_528_);
lean_dec_ref(v_a_527_);
lean_dec(v_a_526_);
lean_dec_ref(v_a_525_);
lean_dec(v_a_524_);
lean_dec_ref(v_a_523_);
lean_dec(v_stx_522_);
return v_res_530_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm(lean_object* v_stx_531_, lean_object* v_x_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_){
_start:
{
return l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___redArg(v_stx_531_, v_a_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___boxed(lean_object* v_stx_542_, lean_object* v_x_543_, lean_object* v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v_a_550_){
_start:
{
lean_object* v_res_551_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm(v_stx_542_, v_x_543_, v_a_544_, v_a_545_, v_a_546_, v_a_547_, v_a_548_, v_a_549_);
v_res_551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_551_, 0, _res.v0);
}
lean_dec(v_a_549_);
lean_dec_ref(v_a_548_);
lean_dec(v_a_547_);
lean_dec_ref(v_a_546_);
lean_dec(v_a_545_);
lean_dec_ref(v_a_544_);
lean_dec(v_x_543_);
lean_dec(v_stx_542_);
return v_res_551_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1(){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_563_ = l_Lean_Elab_Term_termElabAttribute;
v___x_564_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__1));
v___x_565_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__3));
v___x_566_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___boxed), 9, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_563_, v___x_564_, v___x_565_, v___x_566_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___boxed(lean_object* v_a_569_){
_start:
{
lean_object* v_res_570_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1();
v_res_570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_570_, 0, _res.v0);
}
return v_res_570_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg(lean_object* v_e_571_, lean_object* v___y_572_){
_start:
{
uint8_t v___x_574_; 
v___x_574_ = l_Lean_Expr_hasMVar(v_e_571_);
if (v___x_574_ == 0)
{
uint8_t v_tag_575_; 
v_tag_575_ = 0;
struct lean_results_1 _res = {v_e_571_, v_tag_575_};
return _res;
}
else
{
lean_object* v___x_576_; lean_object* v_mctx_577_; lean_object* v___x_578_; lean_object* v_fst_579_; lean_object* v_snd_580_; lean_object* v___x_581_; lean_object* v_cache_582_; lean_object* v_zetaDeltaFVarIds_583_; lean_object* v_postponed_584_; lean_object* v_diag_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_594_; 
v___x_576_ = lean_st_ref_get(v___y_572_);
v_mctx_577_ = lean_ctor_get(v___x_576_, 0);
lean_inc_ref(v_mctx_577_);
lean_dec(v___x_576_);
v___x_578_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_571_, v_mctx_577_);
v_fst_579_ = lean_ctor_get(v___x_578_, 0);
lean_inc(v_fst_579_);
v_snd_580_ = lean_ctor_get(v___x_578_, 1);
lean_inc(v_snd_580_);
lean_dec_ref(v___x_578_);
v___x_581_ = lean_st_ref_take(v___y_572_);
v_cache_582_ = lean_ctor_get(v___x_581_, 1);
v_zetaDeltaFVarIds_583_ = lean_ctor_get(v___x_581_, 2);
v_postponed_584_ = lean_ctor_get(v___x_581_, 3);
v_diag_585_ = lean_ctor_get(v___x_581_, 4);
v_isSharedCheck_594_ = !lean_is_exclusive(v___x_581_);
if (v_isSharedCheck_594_ == 0)
{
lean_object* v_unused_595_; 
v_unused_595_ = lean_ctor_get(v___x_581_, 0);
lean_dec(v_unused_595_);
v___x_587_ = v___x_581_;
v_isShared_588_ = v_isSharedCheck_594_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_diag_585_);
lean_inc(v_postponed_584_);
lean_inc(v_zetaDeltaFVarIds_583_);
lean_inc(v_cache_582_);
lean_dec(v___x_581_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_594_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
lean_object* v___x_590_; 
if (v_isShared_588_ == 0)
{
lean_ctor_set(v___x_587_, 0, v_snd_580_);
v___x_590_ = v___x_587_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_snd_580_);
lean_ctor_set(v_reuseFailAlloc_593_, 1, v_cache_582_);
lean_ctor_set(v_reuseFailAlloc_593_, 2, v_zetaDeltaFVarIds_583_);
lean_ctor_set(v_reuseFailAlloc_593_, 3, v_postponed_584_);
lean_ctor_set(v_reuseFailAlloc_593_, 4, v_diag_585_);
v___x_590_ = v_reuseFailAlloc_593_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
lean_object* v___x_591_; uint8_t v_tag_592_; 
v___x_591_ = lean_st_ref_put(v___y_572_, v___x_590_);
v_tag_592_ = 0;
struct lean_results_1 _res = {v_fst_579_, v_tag_592_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg___boxed(lean_object* v_e_596_, lean_object* v___y_597_, lean_object* v___y_598_){
_start:
{
lean_object* v_res_599_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg(v_e_596_, v___y_597_);
v_res_599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_599_, 0, _res.v0);
}
lean_dec(v___y_597_);
return v_res_599_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0(lean_object* v_e_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg(v_e_600_, v___y_602_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___boxed(lean_object* v_e_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_){
_start:
{
lean_object* v_res_614_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0(v_e_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_);
v_res_614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_614_, 0, _res.v0);
}
lean_dec(v___y_612_);
lean_dec_ref(v___y_611_);
lean_dec(v___y_610_);
lean_dec_ref(v___y_609_);
return v_res_614_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText(lean_object* v_oldEnv_617_, lean_object* v_e_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_){
_start:
{
lean_object* v___y_624_; uint8_t v___y_625_; lean_object* v___x_626_; lean_object* v___y_627_; uint8_t v___y_628_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg(v_e_618_, v_a_620_);
v___y_624_ = _res.v0;
v___y_625_ = _res.v1;
}
v___x_626_ = l_Lean_Expr_headBeta(v___y_624_);
lean_dec(v___y_624_);
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_Delab_inlineNewConsts(v_oldEnv_617_, v___x_626_, v_a_621_, v_a_622_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
if (v___y_628_ == 0)
{
uint8_t v___x_629_; lean_object* v___x_630_; lean_object* v___y_631_; uint8_t v___y_632_; 
v___x_629_ = 1;
v___x_630_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_Delab_exprToRaw(v___y_627_, v___x_629_, v___x_630_, v___x_629_, v_a_619_, v_a_620_, v_a_621_, v_a_622_);
v___y_631_ = _res.v0;
v___y_632_ = _res.v1;
}
if (v___y_632_ == 0)
{
lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; uint8_t v_tag_637_; 
v___x_633_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__0));
v___x_634_ = lean_string_append(v___x_633_, v___y_631_);
lean_dec(v___y_631_);
v___x_635_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__1));
v___x_636_ = lean_string_append(v___x_634_, v___x_635_);
v_tag_637_ = 0;
struct lean_results_1 _res = {v___x_636_, v_tag_637_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_631_, v___y_632_};
return _res;
}
}
else
{
uint8_t v_tag_638_; 
v_tag_638_ = 1;
struct lean_results_1 _res = {v___y_627_, v_tag_638_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___boxed(lean_object* v_oldEnv_639_, lean_object* v_e_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_){
_start:
{
lean_object* v_res_646_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText(v_oldEnv_639_, v_e_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
v_res_646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_646_, 0, _res.v0);
}
lean_dec(v_a_644_);
lean_dec_ref(v_a_643_);
lean_dec(v_a_642_);
lean_dec_ref(v_a_641_);
return v_res_646_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm(lean_object* v_stx_648_, lean_object* v_ty_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_){
_start:
{
lean_object* v___x_657_; lean_object* v_env_658_; lean_object* v___x_659_; lean_object* v___x_660_; uint8_t v___x_661_; lean_object* v___x_662_; lean_object* v___y_663_; uint8_t v___y_664_; 
v___x_657_ = lean_st_ref_get(v_a_655_);
v_env_658_ = lean_ctor_get(v___x_657_, 0);
lean_inc_ref(v_env_658_);
lean_dec(v___x_657_);
v___x_659_ = lean_unsigned_to_nat(1u);
v___x_660_ = l_Lean_Syntax_getArg(v_stx_648_, v___x_659_);
v___x_661_ = 1;
v___x_662_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTermEnsuringType(v___x_660_, v_ty_649_, v___x_661_, v___x_661_, v___x_662_, v_a_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_);
v___y_663_ = _res.v0;
v___y_664_ = _res.v1;
}
if (v___y_664_ == 0)
{
uint8_t v___x_665_; lean_object* v___y_666_; uint8_t v___y_667_; 
v___x_665_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_synthesizeSyntheticMVarsNoPostponing(v___x_665_, v_a_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_);
v___y_666_ = _res.v0;
v___y_667_ = _res.v1;
}
if (v___y_667_ == 0)
{
lean_object* v___y_668_; uint8_t v___y_669_; 
lean_dec(v___y_666_);
lean_inc(v___y_663_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText(v_env_658_, v___y_663_, v_a_652_, v_a_653_, v_a_654_, v_a_655_);
v___y_668_ = _res.v0;
v___y_669_ = _res.v1;
}
if (v___y_669_ == 0)
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; uint8_t v___x_676_; lean_object* v___x_677_; lean_object* v___y_678_; uint8_t v___y_679_; 
v___x_670_ = lean_unsigned_to_nat(0u);
v___x_671_ = l_Lean_Syntax_getArg(v_stx_648_, v___x_670_);
v___x_672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_672_, 0, v___y_668_);
v___x_673_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_673_, 0, v___x_672_);
lean_ctor_set(v___x_673_, 1, v___x_662_);
lean_ctor_set(v___x_673_, 2, v___x_662_);
lean_ctor_set(v___x_673_, 3, v___x_662_);
lean_ctor_set(v___x_673_, 4, v___x_662_);
lean_ctor_set(v___x_673_, 5, v___x_662_);
v___x_674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_674_, 0, v_stx_648_);
v___x_675_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___closed__0));
v___x_676_ = 4;
v___x_677_ = l_Lean_MessageData_nil;
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_TryThis_addSuggestion(v___x_671_, v___x_673_, v___x_674_, v___x_675_, v___x_662_, v___x_676_, v___x_677_, v_a_654_, v_a_655_);
v___y_678_ = _res.v0;
v___y_679_ = _res.v1;
}
if (v___y_679_ == 0)
{
uint8_t v_tag_680_; 
lean_dec(v___y_678_);
v_tag_680_ = 0;
struct lean_results_1 _res = {v___y_663_, v_tag_680_};
return _res;
}
else
{
uint8_t v_tag_681_; 
lean_dec(v___y_663_);
v_tag_681_ = 1;
struct lean_results_1 _res = {v___y_678_, v_tag_681_};
return _res;
}
}
else
{
uint8_t v_tag_682_; 
lean_dec(v___y_663_);
lean_dec(v_stx_648_);
v_tag_682_ = 1;
struct lean_results_1 _res = {v___y_668_, v_tag_682_};
return _res;
}
}
else
{
uint8_t v_tag_683_; 
lean_dec(v___y_663_);
lean_dec_ref(v_env_658_);
lean_dec(v_stx_648_);
v_tag_683_ = 1;
struct lean_results_1 _res = {v___y_666_, v_tag_683_};
return _res;
}
}
else
{
lean_dec_ref(v_env_658_);
lean_dec(v_stx_648_);
struct lean_results_1 _res = {v___y_663_, v___y_664_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___boxed(lean_object* v_stx_684_, lean_object* v_ty_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_){
_start:
{
lean_object* v_res_693_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm(v_stx_684_, v_ty_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_, v_a_691_);
v_res_693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_693_, 0, _res.v0);
}
lean_dec(v_a_691_);
lean_dec_ref(v_a_690_);
lean_dec(v_a_689_);
lean_dec_ref(v_a_688_);
lean_dec(v_a_687_);
lean_dec_ref(v_a_686_);
return v_res_693_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1(){
_start:
{
lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_705_ = l_Lean_Elab_Term_termElabAttribute;
v___x_706_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__1));
v___x_707_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__3));
v___x_708_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___boxed), 9, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_705_, v___x_706_, v___x_707_, v___x_708_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___boxed(lean_object* v_a_711_){
_start:
{
lean_object* v_res_712_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1();
v_res_712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_712_, 0, _res.v0);
}
return v_res_712_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg(lean_object* v_e_713_, lean_object* v___y_714_){
_start:
{
uint8_t v___x_716_; 
v___x_716_ = l_Lean_Expr_hasMVar(v_e_713_);
if (v___x_716_ == 0)
{
uint8_t v_tag_717_; 
v_tag_717_ = 0;
struct lean_results_1 _res = {v_e_713_, v_tag_717_};
return _res;
}
else
{
lean_object* v___x_718_; lean_object* v_mctx_719_; lean_object* v___x_720_; lean_object* v_fst_721_; lean_object* v_snd_722_; lean_object* v___x_723_; lean_object* v_cache_724_; lean_object* v_zetaDeltaFVarIds_725_; lean_object* v_postponed_726_; lean_object* v_diag_727_; lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_736_; 
v___x_718_ = lean_st_ref_get(v___y_714_);
v_mctx_719_ = lean_ctor_get(v___x_718_, 0);
lean_inc_ref(v_mctx_719_);
lean_dec(v___x_718_);
v___x_720_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_713_, v_mctx_719_);
v_fst_721_ = lean_ctor_get(v___x_720_, 0);
lean_inc(v_fst_721_);
v_snd_722_ = lean_ctor_get(v___x_720_, 1);
lean_inc(v_snd_722_);
lean_dec_ref(v___x_720_);
v___x_723_ = lean_st_ref_take(v___y_714_);
v_cache_724_ = lean_ctor_get(v___x_723_, 1);
v_zetaDeltaFVarIds_725_ = lean_ctor_get(v___x_723_, 2);
v_postponed_726_ = lean_ctor_get(v___x_723_, 3);
v_diag_727_ = lean_ctor_get(v___x_723_, 4);
v_isSharedCheck_736_ = !lean_is_exclusive(v___x_723_);
if (v_isSharedCheck_736_ == 0)
{
lean_object* v_unused_737_; 
v_unused_737_ = lean_ctor_get(v___x_723_, 0);
lean_dec(v_unused_737_);
v___x_729_ = v___x_723_;
v_isShared_730_ = v_isSharedCheck_736_;
goto v_resetjp_728_;
}
else
{
lean_inc(v_diag_727_);
lean_inc(v_postponed_726_);
lean_inc(v_zetaDeltaFVarIds_725_);
lean_inc(v_cache_724_);
lean_dec(v___x_723_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_736_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
lean_object* v___x_732_; 
if (v_isShared_730_ == 0)
{
lean_ctor_set(v___x_729_, 0, v_snd_722_);
v___x_732_ = v___x_729_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v_snd_722_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v_cache_724_);
lean_ctor_set(v_reuseFailAlloc_735_, 2, v_zetaDeltaFVarIds_725_);
lean_ctor_set(v_reuseFailAlloc_735_, 3, v_postponed_726_);
lean_ctor_set(v_reuseFailAlloc_735_, 4, v_diag_727_);
v___x_732_ = v_reuseFailAlloc_735_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
lean_object* v___x_733_; uint8_t v_tag_734_; 
v___x_733_ = lean_st_ref_put(v___y_714_, v___x_732_);
v_tag_734_ = 0;
struct lean_results_1 _res = {v_fst_721_, v_tag_734_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg___boxed(lean_object* v_e_738_, lean_object* v___y_739_, lean_object* v___y_740_){
_start:
{
lean_object* v_res_741_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg(v_e_738_, v___y_739_);
v_res_741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_741_, 0, _res.v0);
}
lean_dec(v___y_739_);
return v_res_741_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0(lean_object* v_e_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg(v_e_742_, v___y_748_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___boxed(lean_object* v_e_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
lean_object* v_res_764_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0(v_e_754_, v___y_755_, v___y_756_, v___y_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_);
v_res_764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_764_, 0, _res.v0);
}
lean_dec(v___y_762_);
lean_dec_ref(v___y_761_);
lean_dec(v___y_760_);
lean_dec_ref(v___y_759_);
lean_dec(v___y_758_);
lean_dec_ref(v___y_757_);
lean_dec(v___y_756_);
lean_dec_ref(v___y_755_);
return v_res_764_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0(lean_object* v_stx_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_){
_start:
{
lean_object* v___y_778_; uint8_t v___y_779_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_770_, v___y_773_, v___y_774_, v___y_775_, v___y_776_);
v___y_778_ = _res.v0;
v___y_779_ = _res.v1;
}
if (v___y_779_ == 0)
{
lean_object* v___x_780_; lean_object* v_env_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___y_784_; uint8_t v___y_785_; 
v___x_780_ = lean_st_ref_get(v___y_776_);
v_env_781_ = lean_ctor_get(v___x_780_, 0);
lean_inc_ref(v_env_781_);
lean_dec(v___x_780_);
v___x_782_ = lean_unsigned_to_nat(1u);
v___x_783_ = l_Lean_Syntax_getArg(v_stx_768_, v___x_782_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalTactic(v___x_783_, v___y_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_, v___y_774_, v___y_775_, v___y_776_);
v___y_784_ = _res.v0;
v___y_785_ = _res.v1;
}
if (v___y_785_ == 0)
{
lean_object* v___x_786_; lean_object* v___y_787_; uint8_t v___y_788_; lean_object* v___y_790_; uint8_t v___x_808_; 
lean_dec(v___y_784_);
v___x_786_ = l_Lean_mkMVar(v___y_778_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg(v___x_786_, v___y_774_);
v___y_787_ = _res.v0;
v___y_788_ = _res.v1;
}
v___x_808_ = l_Lean_Expr_hasExprMVar(v___y_787_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; 
v___x_809_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__1));
v___y_790_ = v___x_809_;
goto v___jp_789_;
}
else
{
lean_object* v___x_810_; 
v___x_810_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__2));
v___y_790_ = v___x_810_;
goto v___jp_789_;
}
v___jp_789_:
{
lean_object* v___y_791_; uint8_t v___y_792_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText(v_env_781_, v___y_787_, v___y_773_, v___y_774_, v___y_775_, v___y_776_);
v___y_791_ = _res.v0;
v___y_792_ = _res.v1;
}
if (v___y_792_ == 0)
{
lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; uint8_t v___x_803_; lean_object* v___x_804_; 
v___x_793_ = lean_unsigned_to_nat(0u);
v___x_794_ = l_Lean_Syntax_getArg(v_stx_768_, v___x_793_);
v___x_795_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__0));
lean_inc_ref(v___y_790_);
v___x_796_ = lean_string_append(v___y_790_, v___x_795_);
v___x_797_ = lean_string_append(v___x_796_, v___y_791_);
lean_dec(v___y_791_);
v___x_798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_798_, 0, v___x_797_);
v___x_799_ = lean_box(0);
v___x_800_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_800_, 0, v___x_798_);
lean_ctor_set(v___x_800_, 1, v___x_799_);
lean_ctor_set(v___x_800_, 2, v___x_799_);
lean_ctor_set(v___x_800_, 3, v___x_799_);
lean_ctor_set(v___x_800_, 4, v___x_799_);
lean_ctor_set(v___x_800_, 5, v___x_799_);
v___x_801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_801_, 0, v_stx_768_);
v___x_802_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___closed__0));
v___x_803_ = 4;
v___x_804_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestion(v___x_794_, v___x_800_, v___x_801_, v___x_802_, v___x_799_, v___x_803_, v___x_804_, v___y_775_, v___y_776_);
}
else
{
uint8_t v_tag_807_; 
lean_dec(v_stx_768_);
v_tag_807_ = 1;
struct lean_results_1 _res = {v___y_791_, v_tag_807_};
return _res;
}
}
}
else
{
lean_dec_ref(v_env_781_);
lean_dec(v___y_778_);
lean_dec(v_stx_768_);
struct lean_results_1 _res = {v___y_784_, v___y_785_};
return _res;
}
}
else
{
uint8_t v_tag_811_; 
lean_dec(v_stx_768_);
v_tag_811_ = 1;
struct lean_results_1 _res = {v___y_778_, v_tag_811_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___boxed(lean_object* v_stx_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_){
_start:
{
lean_object* v_res_822_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0(v_stx_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
v_res_822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_822_, 0, _res.v0);
}
lean_dec(v___y_820_);
lean_dec_ref(v___y_819_);
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
lean_dec(v___y_814_);
lean_dec_ref(v___y_813_);
return v_res_822_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm(lean_object* v_stx_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_){
_start:
{
lean_object* v___f_833_; 
v___f_833_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___boxed), 10, 1);
lean_closure_set(v___f_833_, 0, v_stx_823_);
return l_Lean_Elab_Tactic_withMainContext___redArg(v___f_833_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_, v_a_829_, v_a_830_, v_a_831_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___boxed(lean_object* v_stx_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_){
_start:
{
lean_object* v_res_846_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm(v_stx_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_);
v_res_846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_846_, 0, _res.v0);
}
lean_dec(v_a_844_);
lean_dec_ref(v_a_843_);
lean_dec(v_a_842_);
lean_dec_ref(v_a_841_);
lean_dec(v_a_840_);
lean_dec_ref(v_a_839_);
lean_dec(v_a_838_);
lean_dec_ref(v_a_837_);
return v_res_846_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1(){
_start:
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
v___x_858_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_859_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__1));
v___x_860_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__3));
v___x_861_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_858_, v___x_859_, v___x_860_, v___x_861_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___boxed(lean_object* v_a_864_){
_start:
{
lean_object* v_res_865_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1();
v_res_865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_865_, 0, _res.v0);
}
return v_res_865_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0(uint8_t v_suppressElabErrors_872_, lean_object* v_x_873_){
_start:
{
if (lean_obj_tag(v_x_873_) == 1)
{
lean_object* v_pre_874_; 
v_pre_874_ = lean_ctor_get(v_x_873_, 0);
switch(lean_obj_tag(v_pre_874_))
{
case 1:
{
lean_object* v_pre_875_; 
v_pre_875_ = lean_ctor_get(v_pre_874_, 0);
switch(lean_obj_tag(v_pre_875_))
{
case 0:
{
lean_object* v_str_876_; lean_object* v_str_877_; lean_object* v___x_878_; uint8_t v___x_879_; 
v_str_876_ = lean_ctor_get(v_x_873_, 1);
v_str_877_ = lean_ctor_get(v_pre_874_, 1);
v___x_878_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__9_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_));
v___x_879_ = lean_string_dec_eq(v_str_877_, v___x_878_);
if (v___x_879_ == 0)
{
lean_object* v___x_880_; uint8_t v___x_881_; 
v___x_880_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__0));
v___x_881_ = lean_string_dec_eq(v_str_877_, v___x_880_);
if (v___x_881_ == 0)
{
return v___x_881_;
}
else
{
lean_object* v___x_882_; uint8_t v___x_883_; 
v___x_882_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__0));
v___x_883_ = lean_string_dec_eq(v_str_876_, v___x_882_);
if (v___x_883_ == 0)
{
return v___x_883_;
}
else
{
return v_suppressElabErrors_872_;
}
}
}
else
{
lean_object* v___x_884_; uint8_t v___x_885_; 
v___x_884_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__1));
v___x_885_ = lean_string_dec_eq(v_str_876_, v___x_884_);
if (v___x_885_ == 0)
{
return v___x_885_;
}
else
{
return v_suppressElabErrors_872_;
}
}
}
case 1:
{
lean_object* v_pre_886_; 
v_pre_886_ = lean_ctor_get(v_pre_875_, 0);
if (lean_obj_tag(v_pre_886_) == 0)
{
lean_object* v_str_887_; lean_object* v_str_888_; lean_object* v_str_889_; lean_object* v___x_890_; uint8_t v___x_891_; 
v_str_887_ = lean_ctor_get(v_x_873_, 1);
v_str_888_ = lean_ctor_get(v_pre_874_, 1);
v_str_889_ = lean_ctor_get(v_pre_875_, 1);
v___x_890_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__2));
v___x_891_ = lean_string_dec_eq(v_str_889_, v___x_890_);
if (v___x_891_ == 0)
{
return v___x_891_;
}
else
{
lean_object* v___x_892_; uint8_t v___x_893_; 
v___x_892_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__3));
v___x_893_ = lean_string_dec_eq(v_str_888_, v___x_892_);
if (v___x_893_ == 0)
{
return v___x_893_;
}
else
{
lean_object* v___x_894_; uint8_t v___x_895_; 
v___x_894_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__4));
v___x_895_ = lean_string_dec_eq(v_str_887_, v___x_894_);
if (v___x_895_ == 0)
{
return v___x_895_;
}
else
{
return v_suppressElabErrors_872_;
}
}
}
}
else
{
uint8_t v___x_896_; 
v___x_896_ = 0;
return v___x_896_;
}
}
default: 
{
uint8_t v___x_897_; 
v___x_897_ = 0;
return v___x_897_;
}
}
}
case 0:
{
lean_object* v_str_898_; lean_object* v___x_899_; uint8_t v___x_900_; 
v_str_898_ = lean_ctor_get(v_x_873_, 1);
v___x_899_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__5));
v___x_900_ = lean_string_dec_eq(v_str_898_, v___x_899_);
if (v___x_900_ == 0)
{
return v___x_900_;
}
else
{
return v_suppressElabErrors_872_;
}
}
default: 
{
uint8_t v___x_901_; 
v___x_901_ = 0;
return v___x_901_;
}
}
}
else
{
uint8_t v___x_902_; 
v___x_902_ = 0;
return v___x_902_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_903_, lean_object* v_x_904_){
_start:
{
uint8_t v_suppressElabErrors_boxed_905_; uint8_t v_res_906_; lean_object* v_r_907_; 
v_suppressElabErrors_boxed_905_ = lean_unbox(v_suppressElabErrors_903_);
v_res_906_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0(v_suppressElabErrors_boxed_905_, v_x_904_);
lean_dec(v_x_904_);
v_r_907_ = lean_box(v_res_906_);
return v_r_907_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_909_, lean_object* v_msgData_910_, uint8_t v_severity_911_, uint8_t v_isSilent_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_){
_start:
{
lean_object* v___y_919_; lean_object* v___y_920_; lean_object* v___y_921_; uint8_t v___y_922_; lean_object* v___y_923_; uint8_t v___y_924_; lean_object* v___y_925_; lean_object* v_toCold_926_; lean_object* v___y_927_; lean_object* v___y_956_; lean_object* v___y_957_; uint8_t v___y_958_; lean_object* v___y_959_; uint8_t v___y_960_; lean_object* v___y_961_; uint8_t v___y_962_; lean_object* v___y_963_; lean_object* v___y_977_; lean_object* v___y_978_; uint8_t v___y_979_; lean_object* v___y_980_; uint8_t v___y_981_; uint8_t v___y_982_; lean_object* v___y_983_; uint8_t v___y_987_; uint8_t v___y_988_; uint8_t v___x_998_; uint8_t v___y_1000_; uint8_t v___x_1006_; 
v___x_998_ = 2;
v___x_1006_ = l_Lean_instBEqMessageSeverity_beq(v_severity_911_, v___x_998_);
if (v___x_1006_ == 0)
{
v___y_1000_ = v___x_1006_;
goto v___jp_999_;
}
else
{
uint8_t v___x_1007_; 
lean_inc_ref(v_msgData_910_);
v___x_1007_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_910_);
if (v___x_1007_ == 0)
{
v___y_1000_ = v___x_1007_;
goto v___jp_999_;
}
else
{
lean_object* v___x_1008_; uint8_t v_tag_1009_; 
lean_dec_ref(v_msgData_910_);
v___x_1008_ = lean_box(0);
v_tag_1009_ = 0;
struct lean_results_1 _res = {v___x_1008_, v_tag_1009_};
return _res;
}
}
v___jp_918_:
{
lean_object* v_currNamespace_928_; lean_object* v_openDecls_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v_env_934_; lean_object* v_nextMacroScope_935_; lean_object* v_ngen_936_; lean_object* v_auxDeclNGen_937_; lean_object* v_traceState_938_; lean_object* v_cache_939_; lean_object* v_recordedDeps_940_; lean_object* v_messages_941_; lean_object* v_infoState_942_; lean_object* v_snapshotTasks_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_954_; 
v_currNamespace_928_ = lean_ctor_get(v_toCold_926_, 4);
v_openDecls_929_ = lean_ctor_get(v_toCold_926_, 5);
lean_inc(v_openDecls_929_);
lean_inc(v_currNamespace_928_);
v___x_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_930_, 0, v_currNamespace_928_);
lean_ctor_set(v___x_930_, 1, v_openDecls_929_);
v___x_931_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_931_, 0, v___x_930_);
lean_ctor_set(v___x_931_, 1, v___y_920_);
lean_inc_ref(v___y_919_);
lean_inc_ref(v___y_925_);
v___x_932_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_932_, 0, v___y_925_);
lean_ctor_set(v___x_932_, 1, v___y_921_);
lean_ctor_set(v___x_932_, 2, v___y_923_);
lean_ctor_set(v___x_932_, 3, v___y_919_);
lean_ctor_set(v___x_932_, 4, v___x_931_);
lean_ctor_set_uint8(v___x_932_, sizeof(void*)*5, v___y_922_);
lean_ctor_set_uint8(v___x_932_, sizeof(void*)*5 + 1, v___y_924_);
lean_ctor_set_uint8(v___x_932_, sizeof(void*)*5 + 2, v_isSilent_912_);
v___x_933_ = lean_st_ref_take(v___y_927_);
v_env_934_ = lean_ctor_get(v___x_933_, 0);
v_nextMacroScope_935_ = lean_ctor_get(v___x_933_, 1);
v_ngen_936_ = lean_ctor_get(v___x_933_, 2);
v_auxDeclNGen_937_ = lean_ctor_get(v___x_933_, 3);
v_traceState_938_ = lean_ctor_get(v___x_933_, 4);
v_cache_939_ = lean_ctor_get(v___x_933_, 5);
v_recordedDeps_940_ = lean_ctor_get(v___x_933_, 6);
v_messages_941_ = lean_ctor_get(v___x_933_, 7);
v_infoState_942_ = lean_ctor_get(v___x_933_, 8);
v_snapshotTasks_943_ = lean_ctor_get(v___x_933_, 9);
v_isSharedCheck_954_ = !lean_is_exclusive(v___x_933_);
if (v_isSharedCheck_954_ == 0)
{
v___x_945_ = v___x_933_;
v_isShared_946_ = v_isSharedCheck_954_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_snapshotTasks_943_);
lean_inc(v_infoState_942_);
lean_inc(v_messages_941_);
lean_inc(v_recordedDeps_940_);
lean_inc(v_cache_939_);
lean_inc(v_traceState_938_);
lean_inc(v_auxDeclNGen_937_);
lean_inc(v_ngen_936_);
lean_inc(v_nextMacroScope_935_);
lean_inc(v_env_934_);
lean_dec(v___x_933_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_954_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_950_; 
v___x_947_ = lean_box(0);
v___x_948_ = l_Lean_MessageLog_add(v___x_932_, v_messages_941_);
if (v_isShared_946_ == 0)
{
lean_ctor_set(v___x_945_, 7, v___x_948_);
v___x_950_ = v___x_945_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v_env_934_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v_nextMacroScope_935_);
lean_ctor_set(v_reuseFailAlloc_953_, 2, v_ngen_936_);
lean_ctor_set(v_reuseFailAlloc_953_, 3, v_auxDeclNGen_937_);
lean_ctor_set(v_reuseFailAlloc_953_, 4, v_traceState_938_);
lean_ctor_set(v_reuseFailAlloc_953_, 5, v_cache_939_);
lean_ctor_set(v_reuseFailAlloc_953_, 6, v_recordedDeps_940_);
lean_ctor_set(v_reuseFailAlloc_953_, 7, v___x_948_);
lean_ctor_set(v_reuseFailAlloc_953_, 8, v_infoState_942_);
lean_ctor_set(v_reuseFailAlloc_953_, 9, v_snapshotTasks_943_);
v___x_950_ = v_reuseFailAlloc_953_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
lean_object* v___x_951_; uint8_t v_tag_952_; 
v___x_951_ = lean_st_ref_put(v___y_927_, v___x_950_);
v_tag_952_ = 0;
struct lean_results_1 _res = {v___x_947_, v_tag_952_};
return _res;
}
}
}
v___jp_955_:
{
lean_object* v_fileName_964_; lean_object* v_fileMap_965_; lean_object* v___x_966_; lean_object* v___y_967_; uint8_t v___y_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; 
v_fileName_964_ = lean_ctor_get(v___y_961_, 0);
v_fileMap_965_ = lean_ctor_get(v___y_961_, 1);
v___x_966_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_910_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1(v___x_966_, v___y_913_, v___y_914_, v___y_915_, v___y_916_);
v___y_967_ = _res.v0;
v___y_968_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_965_, 2);
v___x_969_ = l_Lean_FileMap_toPosition(v_fileMap_965_, v___y_959_);
lean_dec(v___y_959_);
v___x_970_ = l_Lean_FileMap_toPosition(v_fileMap_965_, v___y_963_);
lean_dec(v___y_963_);
v___x_971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_971_, 0, v___x_970_);
v___x_972_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___closed__0));
if (v___y_962_ == 0)
{
lean_dec_ref(v___y_956_);
v___y_919_ = v___x_972_;
v___y_920_ = v___y_967_;
v___y_921_ = v___x_969_;
v___y_922_ = v___y_958_;
v___y_923_ = v___x_971_;
v___y_924_ = v___y_960_;
v___y_925_ = v_fileName_964_;
v_toCold_926_ = v___y_957_;
v___y_927_ = v___y_916_;
goto v___jp_918_;
}
else
{
uint8_t v___x_973_; 
lean_inc(v___y_967_);
v___x_973_ = l_Lean_MessageData_hasTag(v___y_956_, v___y_967_);
if (v___x_973_ == 0)
{
lean_object* v___x_974_; uint8_t v_tag_975_; 
lean_dec_ref_known(v___x_971_, 1);
lean_dec_ref(v___x_969_);
lean_dec(v___y_967_);
v___x_974_ = lean_box(0);
v_tag_975_ = 0;
struct lean_results_1 _res = {v___x_974_, v_tag_975_};
return _res;
}
else
{
v___y_919_ = v___x_972_;
v___y_920_ = v___y_967_;
v___y_921_ = v___x_969_;
v___y_922_ = v___y_958_;
v___y_923_ = v___x_971_;
v___y_924_ = v___y_960_;
v___y_925_ = v_fileName_964_;
v_toCold_926_ = v___y_957_;
v___y_927_ = v___y_916_;
goto v___jp_918_;
}
}
}
v___jp_976_:
{
lean_object* v___x_984_; 
v___x_984_ = l_Lean_Syntax_getTailPos_x3f(v___y_980_, v___y_981_);
lean_dec(v___y_980_);
if (!lean_is_scalar(v___x_984_))
{
lean_object* v_val_985_; 
v_val_985_ = lean_ctor_get(v___x_984_, 0);
lean_inc(v_val_985_);
lean_dec_ref_known(v___x_984_, 1);
v___y_956_ = v___y_977_;
v___y_957_ = v___y_978_;
v___y_958_ = v___y_981_;
v___y_959_ = v___y_983_;
v___y_960_ = v___y_982_;
v___y_961_ = v___y_978_;
v___y_962_ = v___y_979_;
v___y_963_ = v_val_985_;
goto v___jp_955_;
}
else
{
lean_inc(v___y_983_);
v___y_956_ = v___y_977_;
v___y_957_ = v___y_978_;
v___y_958_ = v___y_981_;
v___y_959_ = v___y_983_;
v___y_960_ = v___y_982_;
v___y_961_ = v___y_978_;
v___y_962_ = v___y_979_;
v___y_963_ = v___y_983_;
goto v___jp_955_;
}
}
v___jp_986_:
{
lean_object* v_toCold_989_; lean_object* v_ref_990_; uint8_t v_suppressElabErrors_991_; lean_object* v___x_992_; lean_object* v___f_993_; lean_object* v_ref_994_; lean_object* v___x_995_; 
v_toCold_989_ = lean_ctor_get(v___y_915_, 0);
v_ref_990_ = lean_ctor_get(v___y_915_, 2);
v_suppressElabErrors_991_ = lean_ctor_get_uint8(v___y_915_, sizeof(void*)*3 + 2);
v___x_992_ = lean_box(v_suppressElabErrors_991_);
v___f_993_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_993_, 0, v___x_992_);
v_ref_994_ = l_Lean_replaceRef(v_ref_909_, v_ref_990_);
v___x_995_ = l_Lean_Syntax_getPos_x3f(v_ref_994_, v___y_987_);
if (!lean_is_scalar(v___x_995_))
{
lean_object* v_val_997_; 
v_val_997_ = lean_ctor_get(v___x_995_, 0);
lean_inc(v_val_997_);
lean_dec_ref_known(v___x_995_, 1);
v___y_977_ = v___f_993_;
v___y_978_ = v_toCold_989_;
v___y_979_ = v_suppressElabErrors_991_;
v___y_980_ = v_ref_994_;
v___y_981_ = v___y_987_;
v___y_982_ = v___y_988_;
v___y_983_ = v_val_997_;
goto v___jp_976_;
}
else
{
lean_object* v___x_996_; 
v___x_996_ = lean_unsigned_to_nat(0u);
v___y_977_ = v___f_993_;
v___y_978_ = v_toCold_989_;
v___y_979_ = v_suppressElabErrors_991_;
v___y_980_ = v_ref_994_;
v___y_981_ = v___y_987_;
v___y_982_ = v___y_988_;
v___y_983_ = v___x_996_;
goto v___jp_976_;
}
}
v___jp_999_:
{
uint8_t v___x_1001_; uint8_t v___x_1002_; 
v___x_1001_ = 1;
v___x_1002_ = l_Lean_instBEqMessageSeverity_beq(v_severity_911_, v___x_1001_);
if (v___x_1002_ == 0)
{
v___y_987_ = v___y_1000_;
v___y_988_ = v_severity_911_;
goto v___jp_986_;
}
else
{
lean_object* v___x_1003_; lean_object* v___x_1004_; uint8_t v___x_1005_; 
v___x_1003_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_915_);
v___x_1004_ = l_Lean_warningAsError;
v___x_1005_ = l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0(v___x_1003_, v___x_1004_);
lean_dec_ref(v___x_1003_);
if (v___x_1005_ == 0)
{
v___y_987_ = v___y_1000_;
v___y_988_ = v_severity_911_;
goto v___jp_986_;
}
else
{
v___y_987_ = v___y_1000_;
v___y_988_ = v___x_998_;
goto v___jp_986_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_1010_, lean_object* v_msgData_1011_, lean_object* v_severity_1012_, lean_object* v_isSilent_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_){
_start:
{
uint8_t v_severity_boxed_1019_; uint8_t v_isSilent_boxed_1020_; lean_object* v_res_1021_; 
v_severity_boxed_1019_ = lean_unbox(v_severity_1012_);
v_isSilent_boxed_1020_ = lean_unbox(v_isSilent_1013_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg(v_ref_1010_, v_msgData_1011_, v_severity_boxed_1019_, v_isSilent_boxed_1020_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
v_res_1021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1021_, 0, _res.v0);
}
lean_dec(v___y_1017_);
lean_dec_ref(v___y_1016_);
lean_dec(v___y_1015_);
lean_dec_ref(v___y_1014_);
lean_dec(v_ref_1010_);
return v_res_1021_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0(lean_object* v_msgData_1022_, uint8_t v_severity_1023_, uint8_t v_isSilent_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
lean_object* v_ref_1032_; 
v_ref_1032_ = lean_ctor_get(v___y_1029_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg(v_ref_1032_, v_msgData_1022_, v_severity_1023_, v_isSilent_1024_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0___boxed(lean_object* v_msgData_1035_, lean_object* v_severity_1036_, lean_object* v_isSilent_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_){
_start:
{
uint8_t v_severity_boxed_1045_; uint8_t v_isSilent_boxed_1046_; lean_object* v_res_1047_; 
v_severity_boxed_1045_ = lean_unbox(v_severity_1036_);
v_isSilent_boxed_1046_ = lean_unbox(v_isSilent_1037_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0(v_msgData_1035_, v_severity_boxed_1045_, v_isSilent_boxed_1046_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_);
v_res_1047_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1047_, 0, _res.v0);
}
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
return v_res_1047_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0(lean_object* v_msgData_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_){
_start:
{
uint8_t v___x_1056_; uint8_t v___x_1057_; 
v___x_1056_ = 0;
v___x_1057_ = 0;
return l_Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0(v_msgData_1048_, v___x_1056_, v___x_1057_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0___boxed(lean_object* v_msgData_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
lean_object* v_res_1068_; 
{
struct lean_results_1 _res = l_Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0(v_msgData_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_);
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
lean_dec(v___y_1064_);
lean_dec_ref(v___y_1063_);
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
return v_res_1068_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1069_; 
v___x_1069_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1069_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1070_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0);
v___x_1071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1071_, 0, v___x_1070_);
return v___x_1071_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2(void){
_start:
{
lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1072_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1);
v___x_1073_ = lean_unsigned_to_nat(0u);
v___x_1074_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1073_);
lean_ctor_set(v___x_1074_, 1, v___x_1073_);
lean_ctor_set(v___x_1074_, 2, v___x_1073_);
lean_ctor_set(v___x_1074_, 3, v___x_1073_);
lean_ctor_set(v___x_1074_, 4, v___x_1072_);
lean_ctor_set(v___x_1074_, 5, v___x_1072_);
lean_ctor_set(v___x_1074_, 6, v___x_1072_);
lean_ctor_set(v___x_1074_, 7, v___x_1072_);
lean_ctor_set(v___x_1074_, 8, v___x_1072_);
lean_ctor_set(v___x_1074_, 9, v___x_1072_);
lean_ctor_set(v___x_1074_, 10, v___x_1072_);
return v___x_1074_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1075_ = lean_unsigned_to_nat(32u);
v___x_1076_ = lean_mk_empty_array_with_capacity(v___x_1075_);
v___x_1077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
return v___x_1077_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4(void){
_start:
{
size_t v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1078_ = ((size_t)5ULL);
v___x_1079_ = lean_unsigned_to_nat(0u);
v___x_1080_ = lean_unsigned_to_nat(32u);
v___x_1081_ = lean_mk_empty_array_with_capacity(v___x_1080_);
v___x_1082_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3);
v___x_1083_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1083_, 0, v___x_1082_);
lean_ctor_set(v___x_1083_, 1, v___x_1081_);
lean_ctor_set(v___x_1083_, 2, v___x_1079_);
lean_ctor_set(v___x_1083_, 3, v___x_1079_);
lean_ctor_set_usize(v___x_1083_, 4, v___x_1078_);
return v___x_1083_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5(void){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1084_ = lean_box(1);
v___x_1085_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4);
v___x_1086_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1);
v___x_1087_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1087_, 0, v___x_1086_);
lean_ctor_set(v___x_1087_, 1, v___x_1085_);
lean_ctor_set(v___x_1087_, 2, v___x_1084_);
return v___x_1087_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7(void){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__6));
v___x_1090_ = l_Lean_stringToMessageData(v___x_1089_);
return v___x_1090_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9(void){
_start:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; 
v___x_1092_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__8));
v___x_1093_ = l_Lean_stringToMessageData(v___x_1092_);
return v___x_1093_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11(void){
_start:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1095_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__10));
v___x_1096_ = l_Lean_stringToMessageData(v___x_1095_);
return v___x_1096_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13(void){
_start:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1098_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__12));
v___x_1099_ = l_Lean_stringToMessageData(v___x_1098_);
return v___x_1099_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15(void){
_start:
{
lean_object* v___x_1101_; lean_object* v___x_1102_; 
v___x_1101_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__14));
v___x_1102_ = l_Lean_stringToMessageData(v___x_1101_);
return v___x_1102_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17(void){
_start:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; 
v___x_1104_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__16));
v___x_1105_ = l_Lean_stringToMessageData(v___x_1104_);
return v___x_1105_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19(void){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; 
v___x_1107_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__18));
v___x_1108_ = l_Lean_stringToMessageData(v___x_1107_);
return v___x_1108_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21(void){
_start:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; 
v___x_1110_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__20));
v___x_1111_ = l_Lean_stringToMessageData(v___x_1110_);
return v___x_1111_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23(void){
_start:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__22));
v___x_1114_ = l_Lean_stringToMessageData(v___x_1113_);
return v___x_1114_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25(void){
_start:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1116_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__24));
v___x_1117_ = l_Lean_stringToMessageData(v___x_1116_);
return v___x_1117_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27(void){
_start:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1119_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__26));
v___x_1120_ = l_Lean_stringToMessageData(v___x_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(lean_object* v_msg_1121_, lean_object* v_declHint_1122_, lean_object* v___y_1123_){
_start:
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v_env_1127_; uint8_t v___x_1128_; 
v___x_1125_ = lean_box(0);
v___x_1126_ = lean_st_ref_get(v___y_1123_);
v_env_1127_ = lean_ctor_get(v___x_1126_, 0);
lean_inc_ref(v_env_1127_);
lean_dec(v___x_1126_);
v___x_1128_ = l_Lean_Name_isAnonymous(v_declHint_1122_);
if (v___x_1128_ == 0)
{
uint8_t v_isExporting_1129_; 
v_isExporting_1129_ = lean_ctor_get_uint8(v_env_1127_, sizeof(void*)*13);
if (v_isExporting_1129_ == 0)
{
uint8_t v_tag_1130_; 
lean_dec_ref(v_env_1127_);
lean_dec(v_declHint_1122_);
v_tag_1130_ = 0;
struct lean_results_1 _res = {v_msg_1121_, v_tag_1130_};
return _res;
}
else
{
lean_object* v___x_1131_; uint8_t v___x_1132_; 
lean_inc_ref(v_env_1127_);
v___x_1131_ = l_Lean_Environment_setExporting(v_env_1127_, v___x_1128_);
v___x_1132_ = l_Lean_Environment_contains(v___x_1131_, v_declHint_1122_, v_isExporting_1129_);
if (v___x_1132_ == 0)
{
uint8_t v_tag_1133_; 
lean_dec_ref(v___x_1131_);
lean_dec_ref(v_env_1127_);
lean_dec(v_declHint_1122_);
v_tag_1133_ = 0;
struct lean_results_1 _res = {v_msg_1121_, v_tag_1133_};
return _res;
}
else
{
lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v_c_1139_; lean_object* v___x_1140_; 
v___x_1134_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2);
v___x_1135_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5);
v___x_1136_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1131_);
v___x_1137_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1137_, 0, v___x_1131_);
lean_ctor_set(v___x_1137_, 1, v___x_1134_);
lean_ctor_set(v___x_1137_, 2, v___x_1135_);
lean_ctor_set(v___x_1137_, 3, v___x_1136_);
lean_inc(v_declHint_1122_);
v___x_1138_ = l_Lean_MessageData_ofConstName(v_declHint_1122_, v___x_1128_);
v_c_1139_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1139_, 0, v___x_1137_);
lean_ctor_set(v_c_1139_, 1, v___x_1138_);
v___x_1140_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1131_, v_declHint_1122_);
lean_dec_ref(v___x_1131_);
if (!lean_is_scalar(v___x_1140_))
{
lean_object* v_val_1148_; lean_object* v___x_1149_; lean_object* v_modules_1150_; lean_object* v_moduleNames_1151_; lean_object* v_mod_1152_; uint8_t v___x_1165_; 
v_val_1148_ = lean_ctor_get(v___x_1140_, 0);
lean_inc(v_val_1148_);
lean_dec_ref_known(v___x_1140_, 1);
v___x_1149_ = l_Lean_Environment_header(v_env_1127_);
lean_dec_ref(v_env_1127_);
v_modules_1150_ = lean_ctor_get(v___x_1149_, 3);
lean_inc_ref(v_modules_1150_);
v_moduleNames_1151_ = lean_ctor_get(v___x_1149_, 4);
lean_inc_ref(v_moduleNames_1151_);
lean_dec_ref(v___x_1149_);
v_mod_1152_ = lean_array_get(v___x_1125_, v_moduleNames_1151_, v_val_1148_);
lean_dec_ref(v_moduleNames_1151_);
v___x_1165_ = l_Lean_isPrivateName(v_declHint_1122_);
lean_dec(v_declHint_1122_);
if (v___x_1165_ == 0)
{
lean_object* v___x_1166_; uint8_t v___x_1167_; 
v___x_1166_ = lean_array_get_size(v_modules_1150_);
v___x_1167_ = lean_nat_dec_lt(v_val_1148_, v___x_1166_);
if (v___x_1167_ == 0)
{
lean_dec_ref(v_modules_1150_);
lean_dec(v_val_1148_);
goto v___jp_1153_;
}
else
{
lean_object* v___x_1168_; lean_object* v_toImport_1169_; uint8_t v_isExported_1170_; 
v___x_1168_ = lean_array_fget(v_modules_1150_, v_val_1148_);
lean_dec(v_val_1148_);
lean_dec_ref(v_modules_1150_);
v_toImport_1169_ = lean_ctor_get(v___x_1168_, 0);
lean_inc_ref(v_toImport_1169_);
lean_dec(v___x_1168_);
v_isExported_1170_ = lean_ctor_get_uint8(v_toImport_1169_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1169_);
if (v_isExported_1170_ == 0)
{
goto v___jp_1153_;
}
else
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; uint8_t v_tag_1184_; 
v___x_1171_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17);
v___x_1172_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1171_);
lean_ctor_set(v___x_1172_, 1, v_c_1139_);
v___x_1173_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19);
v___x_1174_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1172_);
lean_ctor_set(v___x_1174_, 1, v___x_1173_);
v___x_1175_ = l_Lean_MessageData_ofName(v_mod_1152_);
lean_inc_ref(v___x_1175_);
v___x_1176_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1176_, 0, v___x_1174_);
lean_ctor_set(v___x_1176_, 1, v___x_1175_);
v___x_1177_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21);
v___x_1178_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1178_, 0, v___x_1176_);
lean_ctor_set(v___x_1178_, 1, v___x_1177_);
v___x_1179_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1178_);
lean_ctor_set(v___x_1179_, 1, v___x_1175_);
v___x_1180_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23);
v___x_1181_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1179_);
lean_ctor_set(v___x_1181_, 1, v___x_1180_);
v___x_1182_ = l_Lean_MessageData_note(v___x_1181_);
v___x_1183_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1183_, 0, v_msg_1121_);
lean_ctor_set(v___x_1183_, 1, v___x_1182_);
v_tag_1184_ = 0;
struct lean_results_1 _res = {v___x_1183_, v_tag_1184_};
return _res;
}
}
}
else
{
lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; uint8_t v_tag_1195_; 
lean_dec_ref(v_modules_1150_);
lean_dec(v_val_1148_);
v___x_1185_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7);
v___x_1186_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1186_, 0, v___x_1185_);
lean_ctor_set(v___x_1186_, 1, v_c_1139_);
v___x_1187_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25);
v___x_1188_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1186_);
lean_ctor_set(v___x_1188_, 1, v___x_1187_);
v___x_1189_ = l_Lean_MessageData_ofName(v_mod_1152_);
v___x_1190_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1190_, 0, v___x_1188_);
lean_ctor_set(v___x_1190_, 1, v___x_1189_);
v___x_1191_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27);
v___x_1192_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1190_);
lean_ctor_set(v___x_1192_, 1, v___x_1191_);
v___x_1193_ = l_Lean_MessageData_note(v___x_1192_);
v___x_1194_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1194_, 0, v_msg_1121_);
lean_ctor_set(v___x_1194_, 1, v___x_1193_);
v_tag_1195_ = 0;
struct lean_results_1 _res = {v___x_1194_, v_tag_1195_};
return _res;
}
v___jp_1153_:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; uint8_t v_tag_1164_; 
v___x_1154_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11);
v___x_1155_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
lean_ctor_set(v___x_1155_, 1, v_c_1139_);
v___x_1156_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13);
v___x_1157_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1155_);
lean_ctor_set(v___x_1157_, 1, v___x_1156_);
v___x_1158_ = l_Lean_MessageData_ofName(v_mod_1152_);
v___x_1159_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1157_);
lean_ctor_set(v___x_1159_, 1, v___x_1158_);
v___x_1160_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15);
v___x_1161_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1159_);
lean_ctor_set(v___x_1161_, 1, v___x_1160_);
v___x_1162_ = l_Lean_MessageData_note(v___x_1161_);
v___x_1163_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1163_, 0, v_msg_1121_);
lean_ctor_set(v___x_1163_, 1, v___x_1162_);
v_tag_1164_ = 0;
struct lean_results_1 _res = {v___x_1163_, v_tag_1164_};
return _res;
}
}
else
{
lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; uint8_t v_tag_1147_; 
lean_dec_ref(v_env_1127_);
lean_dec(v_declHint_1122_);
v___x_1141_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7);
v___x_1142_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1142_, 0, v___x_1141_);
lean_ctor_set(v___x_1142_, 1, v_c_1139_);
v___x_1143_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9);
v___x_1144_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1144_, 0, v___x_1142_);
lean_ctor_set(v___x_1144_, 1, v___x_1143_);
v___x_1145_ = l_Lean_MessageData_note(v___x_1144_);
v___x_1146_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1146_, 0, v_msg_1121_);
lean_ctor_set(v___x_1146_, 1, v___x_1145_);
v_tag_1147_ = 0;
struct lean_results_1 _res = {v___x_1146_, v_tag_1147_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1196_; 
lean_dec_ref(v_env_1127_);
lean_dec(v_declHint_1122_);
v_tag_1196_ = 0;
struct lean_results_1 _res = {v_msg_1121_, v_tag_1196_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___boxed(lean_object* v_msg_1197_, lean_object* v_declHint_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_){
_start:
{
lean_object* v_res_1201_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_1197_, v_declHint_1198_, v___y_1199_);
v_res_1201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1201_, 0, _res.v0);
}
lean_dec(v___y_1199_);
return v_res_1201_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6(lean_object* v_msg_1202_, lean_object* v_declHint_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_){
_start:
{
lean_object* v___y_1211_; uint8_t v___y_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; uint8_t v_tag_1215_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_1202_, v_declHint_1203_, v___y_1209_);
v___y_1211_ = _res.v0;
v___y_1212_ = _res.v1;
}
v___x_1213_ = l_Lean_unknownIdentifierMessageTag;
v___x_1214_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1214_, 0, v___x_1213_);
lean_ctor_set(v___x_1214_, 1, v___y_1211_);
v_tag_1215_ = 0;
struct lean_results_1 _res = {v___x_1214_, v_tag_1215_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6___boxed(lean_object* v_msg_1216_, lean_object* v_declHint_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_){
_start:
{
lean_object* v_res_1225_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6(v_msg_1216_, v_declHint_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
v_res_1225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1225_, 0, _res.v0);
}
lean_dec(v___y_1223_);
lean_dec_ref(v___y_1222_);
lean_dec(v___y_1221_);
lean_dec_ref(v___y_1220_);
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
return v_res_1225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg(lean_object* v_ref_1226_, lean_object* v_msg_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_){
_start:
{
lean_object* v_toCold_1235_; lean_object* v_currRecDepth_1236_; lean_object* v_ref_1237_; uint16_t v_optionFlags_1238_; uint8_t v_suppressElabErrors_1239_; uint8_t v_checkDeprecated_1240_; uint8_t v_isRecordingDeps_1241_; lean_object* v_ref_1242_; lean_object* v___x_1243_; lean_object* v___y_1244_; uint8_t v___y_1245_; 
v_toCold_1235_ = lean_ctor_get(v___y_1232_, 0);
v_currRecDepth_1236_ = lean_ctor_get(v___y_1232_, 1);
v_ref_1237_ = lean_ctor_get(v___y_1232_, 2);
v_optionFlags_1238_ = lean_ctor_get_uint16(v___y_1232_, sizeof(void*)*3);
v_suppressElabErrors_1239_ = lean_ctor_get_uint8(v___y_1232_, sizeof(void*)*3 + 2);
v_checkDeprecated_1240_ = lean_ctor_get_uint8(v___y_1232_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1241_ = lean_ctor_get_uint8(v___y_1232_, sizeof(void*)*3 + 4);
v_ref_1242_ = l_Lean_replaceRef(v_ref_1226_, v_ref_1237_);
lean_inc(v_currRecDepth_1236_);
lean_inc_ref(v_toCold_1235_);
v___x_1243_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1243_, 0, v_toCold_1235_);
lean_ctor_set(v___x_1243_, 1, v_currRecDepth_1236_);
lean_ctor_set(v___x_1243_, 2, v_ref_1242_);
lean_ctor_set_uint16(v___x_1243_, sizeof(void*)*3, v_optionFlags_1238_);
lean_ctor_set_uint8(v___x_1243_, sizeof(void*)*3 + 2, v_suppressElabErrors_1239_);
lean_ctor_set_uint8(v___x_1243_, sizeof(void*)*3 + 3, v_checkDeprecated_1240_);
lean_ctor_set_uint8(v___x_1243_, sizeof(void*)*3 + 4, v_isRecordingDeps_1241_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg(v_msg_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___x_1243_, v___y_1233_);
v___y_1244_ = _res.v0;
v___y_1245_ = _res.v1;
}
lean_dec_ref_known(v___x_1243_, 3);
struct lean_results_1 _res = {v___y_1244_, v___y_1245_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg___boxed(lean_object* v_ref_1246_, lean_object* v_msg_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_){
_start:
{
lean_object* v_res_1255_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg(v_ref_1246_, v_msg_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_, v___y_1253_);
v_res_1255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1255_, 0, _res.v0);
}
lean_dec(v___y_1253_);
lean_dec_ref(v___y_1252_);
lean_dec(v___y_1251_);
lean_dec_ref(v___y_1250_);
lean_dec(v___y_1249_);
lean_dec_ref(v___y_1248_);
lean_dec(v_ref_1246_);
return v_res_1255_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_ref_1256_, lean_object* v_msg_1257_, lean_object* v_declHint_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_){
_start:
{
lean_object* v___y_1266_; uint8_t v___y_1267_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6(v_msg_1257_, v_declHint_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_);
v___y_1266_ = _res.v0;
v___y_1267_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg(v_ref_1256_, v___y_1266_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg___boxed(lean_object* v_ref_1270_, lean_object* v_msg_1271_, lean_object* v_declHint_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
lean_object* v_res_1280_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg(v_ref_1270_, v_msg_1271_, v_declHint_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_);
v_res_1280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1280_, 0, _res.v0);
}
lean_dec(v___y_1278_);
lean_dec_ref(v___y_1277_);
lean_dec(v___y_1276_);
lean_dec_ref(v___y_1275_);
lean_dec(v___y_1274_);
lean_dec_ref(v___y_1273_);
lean_dec(v_ref_1270_);
return v_res_1280_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1282_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__0));
v___x_1283_ = l_Lean_stringToMessageData(v___x_1282_);
return v___x_1283_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_1285_; lean_object* v___x_1286_; 
v___x_1285_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__2));
v___x_1286_ = l_Lean_stringToMessageData(v___x_1285_);
return v___x_1286_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg(lean_object* v_ref_1287_, lean_object* v_constName_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
lean_object* v___x_1296_; uint8_t v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v___x_1296_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__1);
v___x_1297_ = 0;
lean_inc(v_constName_1288_);
v___x_1298_ = l_Lean_MessageData_ofConstName(v_constName_1288_, v___x_1297_);
v___x_1299_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1299_, 0, v___x_1296_);
lean_ctor_set(v___x_1299_, 1, v___x_1298_);
v___x_1300_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__3);
v___x_1301_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1299_);
lean_ctor_set(v___x_1301_, 1, v___x_1300_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg(v_ref_1287_, v___x_1301_, v_constName_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_, v___y_1294_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_ref_1304_, lean_object* v_constName_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_){
_start:
{
lean_object* v_res_1313_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg(v_ref_1304_, v_constName_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_);
v_res_1313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1313_, 0, _res.v0);
}
lean_dec(v___y_1311_);
lean_dec_ref(v___y_1310_);
lean_dec(v___y_1309_);
lean_dec_ref(v___y_1308_);
lean_dec(v___y_1307_);
lean_dec_ref(v___y_1306_);
lean_dec(v_ref_1304_);
return v_res_1313_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg(lean_object* v_constName_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_){
_start:
{
lean_object* v_ref_1322_; 
v_ref_1322_ = lean_ctor_get(v___y_1319_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg(v_ref_1322_, v_constName_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg___boxed(lean_object* v_constName_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_){
_start:
{
lean_object* v_res_1333_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg(v_constName_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
v_res_1333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1333_, 0, _res.v0);
}
lean_dec(v___y_1331_);
lean_dec_ref(v___y_1330_);
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
return v_res_1333_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1(lean_object* v_constName_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_){
_start:
{
lean_object* v___x_1342_; lean_object* v_env_1343_; uint8_t v___x_1344_; lean_object* v___x_1345_; 
v___x_1342_ = lean_st_ref_get(v___y_1340_);
v_env_1343_ = lean_ctor_get(v___x_1342_, 0);
lean_inc_ref(v_env_1343_);
lean_dec(v___x_1342_);
v___x_1344_ = 0;
v___x_1345_ = l_Lean_Environment_find_x3f(v_env_1343_, v_constName_1334_, v___x_1344_);
lean_dec_ref(v_env_1343_);
if (!lean_is_scalar(v___x_1345_))
{
lean_object* v_val_1348_; uint8_t v_tag_1349_; 
lean_dec(v_constName_1334_);
v_val_1348_ = lean_ctor_get(v___x_1345_, 0);
lean_inc(v_val_1348_);
lean_dec_ref_known(v___x_1345_, 1);
v_tag_1349_ = 0;
struct lean_results_1 _res = {v_val_1348_, v_tag_1349_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg(v_constName_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1___boxed(lean_object* v_constName_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
lean_object* v_res_1358_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1(v_constName_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_);
v_res_1358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1358_, 0, _res.v0);
}
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec(v___y_1354_);
lean_dec_ref(v___y_1353_);
lean_dec(v___y_1352_);
lean_dec_ref(v___y_1351_);
return v_res_1358_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0(lean_object* v___x_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_){
_start:
{
lean_object* v_msg_1370_; lean_object* v___y_1375_; uint8_t v___y_1376_; 
{
struct lean_results_1 _res = l_Lean_realizeGlobalConstNoOverload(v___x_1361_, v___y_1366_, v___y_1367_);
v___y_1375_ = _res.v0;
v___y_1376_ = _res.v1;
}
if (v___y_1376_ == 0)
{
lean_object* v___y_1377_; uint8_t v___y_1378_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1(v___y_1375_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
v___y_1377_ = _res.v0;
v___y_1378_ = _res.v1;
}
if (v___y_1378_ == 0)
{
lean_object* v___x_1379_; uint8_t v___x_1380_; lean_object* v___x_1381_; lean_object* v___y_1382_; uint8_t v___y_1383_; 
v___x_1379_ = l_Lean_ConstantInfo_type(v___y_1377_);
v___x_1380_ = 1;
v___x_1381_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_Delab_exprToRaw(v___x_1379_, v___x_1380_, v___x_1381_, v___x_1380_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
v___y_1382_ = _res.v0;
v___y_1383_ = _res.v1;
}
if (v___y_1383_ == 0)
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1384_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__0));
v___x_1385_ = lean_string_append(v___x_1384_, v___y_1382_);
lean_dec(v___y_1382_);
v___x_1386_ = l_Lean_ConstantInfo_value_x3f(v___y_1377_, v___x_1380_);
if (lean_obj_tag(v___x_1386_) == 1)
{
lean_object* v_val_1387_; lean_object* v___y_1388_; uint8_t v___y_1389_; 
v_val_1387_ = lean_ctor_get(v___x_1386_, 0);
lean_inc(v_val_1387_);
lean_dec_ref_known(v___x_1386_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_Delab_exprToRaw(v_val_1387_, v___x_1380_, v___x_1381_, v___x_1380_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
v___y_1388_ = _res.v0;
v___y_1389_ = _res.v1;
}
if (v___y_1389_ == 0)
{
lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1390_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__1));
v___x_1391_ = lean_string_append(v___x_1385_, v___x_1390_);
v___x_1392_ = lean_string_append(v___x_1391_, v___y_1388_);
lean_dec(v___y_1388_);
v_msg_1370_ = v___x_1392_;
goto v___jp_1369_;
}
else
{
uint8_t v_tag_1393_; 
lean_dec_ref(v___x_1385_);
v_tag_1393_ = 1;
struct lean_results_1 _res = {v___y_1388_, v_tag_1393_};
return _res;
}
}
else
{
lean_dec(v___x_1386_);
v_msg_1370_ = v___x_1385_;
goto v___jp_1369_;
}
}
else
{
uint8_t v_tag_1394_; 
lean_dec(v___y_1377_);
v_tag_1394_ = 1;
struct lean_results_1 _res = {v___y_1382_, v_tag_1394_};
return _res;
}
}
else
{
uint8_t v_tag_1395_; 
v_tag_1395_ = 1;
struct lean_results_1 _res = {v___y_1377_, v_tag_1395_};
return _res;
}
}
else
{
uint8_t v_tag_1396_; 
v_tag_1396_ = 1;
struct lean_results_1 _res = {v___y_1375_, v_tag_1396_};
return _res;
}
v___jp_1369_:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1371_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1371_, 0, v_msg_1370_);
v___x_1372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1371_);
return l_Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0(v___x_1372_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___boxed(lean_object* v___x_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_){
_start:
{
lean_object* v_res_1405_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0(v___x_1397_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_);
v_res_1405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1405_, 0, _res.v0);
}
lean_dec(v___y_1403_);
lean_dec_ref(v___y_1402_);
lean_dec(v___y_1401_);
lean_dec_ref(v___y_1400_);
lean_dec(v___y_1399_);
lean_dec_ref(v___y_1398_);
return v_res_1405_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw(lean_object* v_stx_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_){
_start:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___f_1412_; 
v___x_1410_ = lean_unsigned_to_nat(2u);
v___x_1411_ = l_Lean_Syntax_getArg(v_stx_1406_, v___x_1410_);
v___f_1412_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1412_, 0, v___x_1411_);
return l_Lean_Elab_Command_liftTermElabM___redArg(v___f_1412_, v_a_1407_, v_a_1408_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___boxed(lean_object* v_stx_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_){
_start:
{
lean_object* v_res_1419_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw(v_stx_1415_, v_a_1416_, v_a_1417_);
v_res_1419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1419_, 0, _res.v0);
}
lean_dec(v_a_1417_);
lean_dec_ref(v_a_1416_);
lean_dec(v_stx_1415_);
return v_res_1419_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2(lean_object* v_00_u03b1_1420_, lean_object* v_constName_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg(v_constName_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1431_, lean_object* v_constName_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_){
_start:
{
lean_object* v_res_1440_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2(v_00_u03b1_1431_, v_constName_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_);
v_res_1440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1440_, 0, _res.v0);
}
lean_dec(v___y_1438_);
lean_dec_ref(v___y_1437_);
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
return v_res_1440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1(lean_object* v_ref_1441_, lean_object* v_msgData_1442_, uint8_t v_severity_1443_, uint8_t v_isSilent_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_){
_start:
{
return l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg(v_ref_1441_, v_msgData_1442_, v_severity_1443_, v_isSilent_1444_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_1454_, lean_object* v_msgData_1455_, lean_object* v_severity_1456_, lean_object* v_isSilent_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_){
_start:
{
uint8_t v_severity_boxed_1465_; uint8_t v_isSilent_boxed_1466_; lean_object* v_res_1467_; 
v_severity_boxed_1465_ = lean_unbox(v_severity_1456_);
v_isSilent_boxed_1466_ = lean_unbox(v_isSilent_1457_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1(v_ref_1454_, v_msgData_1455_, v_severity_boxed_1465_, v_isSilent_boxed_1466_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_);
v_res_1467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1467_, 0, _res.v0);
}
lean_dec(v___y_1463_);
lean_dec_ref(v___y_1462_);
lean_dec(v___y_1461_);
lean_dec_ref(v___y_1460_);
lean_dec(v___y_1459_);
lean_dec_ref(v___y_1458_);
lean_dec(v_ref_1454_);
return v_res_1467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4(lean_object* v_00_u03b1_1468_, lean_object* v_ref_1469_, lean_object* v_constName_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg(v_ref_1469_, v_constName_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b1_1480_, lean_object* v_ref_1481_, lean_object* v_constName_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_){
_start:
{
lean_object* v_res_1490_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4(v_00_u03b1_1480_, v_ref_1481_, v_constName_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_, v___y_1487_, v___y_1488_);
v_res_1490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1490_, 0, _res.v0);
}
lean_dec(v___y_1488_);
lean_dec_ref(v___y_1487_);
lean_dec(v___y_1486_);
lean_dec_ref(v___y_1485_);
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
lean_dec(v_ref_1481_);
return v_res_1490_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b1_1491_, lean_object* v_ref_1492_, lean_object* v_msg_1493_, lean_object* v_declHint_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg(v_ref_1492_, v_msg_1493_, v_declHint_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___boxed(lean_object* v_00_u03b1_1504_, lean_object* v_ref_1505_, lean_object* v_msg_1506_, lean_object* v_declHint_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_){
_start:
{
lean_object* v_res_1515_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5(v_00_u03b1_1504_, v_ref_1505_, v_msg_1506_, v_declHint_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_);
v_res_1515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1515_, 0, _res.v0);
}
lean_dec(v___y_1513_);
lean_dec_ref(v___y_1512_);
lean_dec(v___y_1511_);
lean_dec_ref(v___y_1510_);
lean_dec(v___y_1509_);
lean_dec_ref(v___y_1508_);
lean_dec(v_ref_1505_);
return v_res_1515_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7(lean_object* v_msg_1516_, lean_object* v_declHint_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_1516_, v_declHint_1517_, v___y_1523_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___boxed(lean_object* v_msg_1527_, lean_object* v_declHint_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_){
_start:
{
lean_object* v_res_1536_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7(v_msg_1527_, v_declHint_1528_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_);
v_res_1536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1536_, 0, _res.v0);
}
lean_dec(v___y_1534_);
lean_dec_ref(v___y_1533_);
lean_dec(v___y_1532_);
lean_dec_ref(v___y_1531_);
lean_dec(v___y_1530_);
lean_dec_ref(v___y_1529_);
return v_res_1536_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7(lean_object* v_00_u03b1_1537_, lean_object* v_ref_1538_, lean_object* v_msg_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg(v_ref_1538_, v_msg_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1549_, lean_object* v_ref_1550_, lean_object* v_msg_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_){
_start:
{
lean_object* v_res_1559_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7(v_00_u03b1_1549_, v_ref_1550_, v_msg_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_);
v_res_1559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1559_, 0, _res.v0);
}
lean_dec(v___y_1557_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec(v___y_1553_);
lean_dec_ref(v___y_1552_);
lean_dec(v_ref_1550_);
return v_res_1559_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1(){
_start:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1572_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_1573_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__2));
v___x_1574_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__4));
v___x_1575_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___boxed), 4, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1572_, v___x_1573_, v___x_1574_, v___x_1575_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___boxed(lean_object* v_a_1578_){
_start:
{
lean_object* v_res_1579_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1();
v_res_1579_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1579_, 0, _res.v0);
}
return v_res_1579_;
}
}
lean_object* runtime_initialize_Lean_Elab_RawTerm_Parser(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Term_TermElabM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_RawTerm_Delab(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Tactic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_SyntheticMVars(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_RawTerm(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_RawTerm_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Term_TermElabM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_RawTerm_Delab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_SyntheticMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_raw_check = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_raw_check);
lean_dec_ref(res);
res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_RawTerm(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_RawTerm_Parser(uint8_t builtin);
lean_object* initialize_Lean_Elab_Term_TermElabM(uint8_t builtin);
lean_object* initialize_Lean_Elab_RawTerm_Delab(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* initialize_Lean_Parser_Tactic(uint8_t builtin);
lean_object* initialize_Lean_Elab_SyntheticMVars(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_RawTerm(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_RawTerm_Parser(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Term_TermElabM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_RawTerm_Delab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_SyntheticMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_RawTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_RawTerm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_RawTerm(builtin);
}
#ifdef __cplusplus
}
#endif
