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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
lean_object* l_Lean_Elab_RawTerm_parse(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_runTactic(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_evalTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_Lean_Elab_RawTerm_Delab_inlineNewConsts(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_RawTerm_Delab_exprToRaw(lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_Meta_Tactic_TryThis_addSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
lean_object* l_Lean_realizeGlobalConstNoOverload(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l_Lean_ConstantInfo_value_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Elab_Command_liftTermElabM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_elabTermEnsuringType(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_synthesizeSyntheticMVarsNoPostponing(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
lean_object* l_Lean_Elab_Tactic_withMainContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Command_commandElabAttribute;
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_raw_check;
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_runTacHoles(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_runTacHoles___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_rawStxParser___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_rawStxParser___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__2_value;
static lean_once_cell_t l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__3;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_RawTerm_rawStxParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "raw term without position"};
static const lean_object* l_Lean_Elab_RawTerm_rawStxParser___closed__0 = (const lean_object*)&l_Lean_Elab_RawTerm_rawStxParser___closed__0_value;
static lean_once_cell_t l_Lean_Elab_RawTerm_rawStxParser___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_RawTerm_rawStxParser___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_rawStxParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_rawStxParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_parseRawStx___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_parseRawStx___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_RawTerm_parseRawStx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_RawTerm_parseRawStx___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_RawTerm_parseRawStx___closed__0 = (const lean_object*)&l_Lean_Elab_RawTerm_parseRawStx___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_parseRawStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_parseRawStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 5, .m_data = "raw⟦ "};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__0_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = " ⟧"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Try this:"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "refine"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1();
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
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "type:\n"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\nvalue:\n"};
static const lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_29_, lean_object* v_decl_30_, lean_object* v_ref_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l_Lean_Option_register___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__spec__0(v_name_29_, v_decl_30_, v_ref_31_);
lean_dec_ref(v_decl_30_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_80_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__2_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_));
v___x_81_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__4_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_));
v___x_82_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__18_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_));
v___x_83_ = l_Lean_Option_register___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4__spec__0(v___x_80_, v___x_81_, v___x_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4____boxed(lean_object* v_a_84_){
_start:
{
lean_object* v_res_85_; 
v_res_85_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_();
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg(lean_object* v_t_86_, lean_object* v___y_87_){
_start:
{
lean_object* v___x_89_; lean_object* v_infoState_90_; uint8_t v_enabled_91_; 
v___x_89_ = lean_st_ref_get(v___y_87_);
v_infoState_90_ = lean_ctor_get(v___x_89_, 8);
lean_inc_ref(v_infoState_90_);
lean_dec(v___x_89_);
v_enabled_91_ = lean_ctor_get_uint8(v_infoState_90_, sizeof(void*)*3);
lean_dec_ref(v_infoState_90_);
if (v_enabled_91_ == 0)
{
lean_object* v___x_92_; lean_object* v___x_93_; 
lean_dec_ref(v_t_86_);
v___x_92_ = lean_box(0);
v___x_93_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_93_, 0, v___x_92_);
return v___x_93_;
}
else
{
lean_object* v___x_94_; lean_object* v_infoState_95_; lean_object* v_env_96_; lean_object* v_nextMacroScope_97_; lean_object* v_ngen_98_; lean_object* v_auxDeclNGen_99_; lean_object* v_traceState_100_; lean_object* v_cache_101_; lean_object* v_recordedDeps_102_; lean_object* v_messages_103_; lean_object* v_snapshotTasks_104_; lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_126_; 
v___x_94_ = lean_st_ref_take(v___y_87_);
v_infoState_95_ = lean_ctor_get(v___x_94_, 8);
v_env_96_ = lean_ctor_get(v___x_94_, 0);
v_nextMacroScope_97_ = lean_ctor_get(v___x_94_, 1);
v_ngen_98_ = lean_ctor_get(v___x_94_, 2);
v_auxDeclNGen_99_ = lean_ctor_get(v___x_94_, 3);
v_traceState_100_ = lean_ctor_get(v___x_94_, 4);
v_cache_101_ = lean_ctor_get(v___x_94_, 5);
v_recordedDeps_102_ = lean_ctor_get(v___x_94_, 6);
v_messages_103_ = lean_ctor_get(v___x_94_, 7);
v_snapshotTasks_104_ = lean_ctor_get(v___x_94_, 9);
v_isSharedCheck_126_ = !lean_is_exclusive(v___x_94_);
if (v_isSharedCheck_126_ == 0)
{
v___x_106_ = v___x_94_;
v_isShared_107_ = v_isSharedCheck_126_;
goto v_resetjp_105_;
}
else
{
lean_inc(v_snapshotTasks_104_);
lean_inc(v_infoState_95_);
lean_inc(v_messages_103_);
lean_inc(v_recordedDeps_102_);
lean_inc(v_cache_101_);
lean_inc(v_traceState_100_);
lean_inc(v_auxDeclNGen_99_);
lean_inc(v_ngen_98_);
lean_inc(v_nextMacroScope_97_);
lean_inc(v_env_96_);
lean_dec(v___x_94_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_126_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
uint8_t v_enabled_108_; lean_object* v_assignment_109_; lean_object* v_lazyAssignment_110_; lean_object* v_trees_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_125_; 
v_enabled_108_ = lean_ctor_get_uint8(v_infoState_95_, sizeof(void*)*3);
v_assignment_109_ = lean_ctor_get(v_infoState_95_, 0);
v_lazyAssignment_110_ = lean_ctor_get(v_infoState_95_, 1);
v_trees_111_ = lean_ctor_get(v_infoState_95_, 2);
v_isSharedCheck_125_ = !lean_is_exclusive(v_infoState_95_);
if (v_isSharedCheck_125_ == 0)
{
v___x_113_ = v_infoState_95_;
v_isShared_114_ = v_isSharedCheck_125_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_trees_111_);
lean_inc(v_lazyAssignment_110_);
lean_inc(v_assignment_109_);
lean_dec(v_infoState_95_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_125_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_118_; 
v___x_115_ = lean_box(0);
v___x_116_ = l_Lean_PersistentArray_push___redArg(v_trees_111_, v_t_86_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 2, v___x_116_);
v___x_118_ = v___x_113_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v_assignment_109_);
lean_ctor_set(v_reuseFailAlloc_124_, 1, v_lazyAssignment_110_);
lean_ctor_set(v_reuseFailAlloc_124_, 2, v___x_116_);
lean_ctor_set_uint8(v_reuseFailAlloc_124_, sizeof(void*)*3, v_enabled_108_);
v___x_118_ = v_reuseFailAlloc_124_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
lean_object* v___x_120_; 
if (v_isShared_107_ == 0)
{
lean_ctor_set(v___x_106_, 8, v___x_118_);
v___x_120_ = v___x_106_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v_env_96_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_nextMacroScope_97_);
lean_ctor_set(v_reuseFailAlloc_123_, 2, v_ngen_98_);
lean_ctor_set(v_reuseFailAlloc_123_, 3, v_auxDeclNGen_99_);
lean_ctor_set(v_reuseFailAlloc_123_, 4, v_traceState_100_);
lean_ctor_set(v_reuseFailAlloc_123_, 5, v_cache_101_);
lean_ctor_set(v_reuseFailAlloc_123_, 6, v_recordedDeps_102_);
lean_ctor_set(v_reuseFailAlloc_123_, 7, v_messages_103_);
lean_ctor_set(v_reuseFailAlloc_123_, 8, v___x_118_);
lean_ctor_set(v_reuseFailAlloc_123_, 9, v_snapshotTasks_104_);
v___x_120_ = v_reuseFailAlloc_123_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_121_ = lean_st_ref_put(v___y_87_, v___x_120_);
v___x_122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_122_, 0, v___x_115_);
return v___x_122_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg___boxed(lean_object* v_t_127_, lean_object* v___y_128_, lean_object* v___y_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg(v_t_127_, v___y_128_);
lean_dec(v___y_128_);
return v_res_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0(lean_object* v_t_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_){
_start:
{
lean_object* v___x_139_; 
v___x_139_ = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg(v_t_131_, v___y_137_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___boxed(lean_object* v_t_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_){
_start:
{
lean_object* v_res_148_; 
v_res_148_ = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0(v_t_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
lean_dec(v___y_146_);
lean_dec_ref(v___y_145_);
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
lean_dec(v___y_142_);
lean_dec_ref(v___y_141_);
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1(lean_object* v_as_158_, size_t v_sz_159_, size_t v_i_160_, lean_object* v_b_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_){
_start:
{
uint8_t v___x_169_; 
v___x_169_ = lean_usize_dec_lt(v_i_160_, v_sz_159_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; 
v___x_170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_170_, 0, v_b_161_);
return v___x_170_;
}
else
{
lean_object* v_a_171_; lean_object* v_mvarId_172_; lean_object* v_tac_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_203_; 
v_a_171_ = lean_array_uget(v_as_158_, v_i_160_);
v_mvarId_172_ = lean_ctor_get(v_a_171_, 0);
v_tac_173_ = lean_ctor_get(v_a_171_, 1);
v_isSharedCheck_203_ = !lean_is_exclusive(v_a_171_);
if (v_isSharedCheck_203_ == 0)
{
v___x_175_ = v_a_171_;
v_isShared_176_ = v_isSharedCheck_203_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_tac_173_);
lean_inc(v_mvarId_172_);
lean_dec(v_a_171_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_203_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v_toCold_177_; lean_object* v_currRecDepth_178_; lean_object* v_ref_179_; uint16_t v_optionFlags_180_; uint8_t v_suppressElabErrors_181_; uint8_t v_checkDeprecated_182_; uint8_t v_isRecordingDeps_183_; lean_object* v___x_184_; lean_object* v_ref_185_; uint8_t v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_191_; 
v_toCold_177_ = lean_ctor_get(v___y_166_, 0);
v_currRecDepth_178_ = lean_ctor_get(v___y_166_, 1);
v_ref_179_ = lean_ctor_get(v___y_166_, 2);
v_optionFlags_180_ = lean_ctor_get_uint16(v___y_166_, sizeof(void*)*3);
v_suppressElabErrors_181_ = lean_ctor_get_uint8(v___y_166_, sizeof(void*)*3 + 2);
v_checkDeprecated_182_ = lean_ctor_get_uint8(v___y_166_, sizeof(void*)*3 + 3);
v_isRecordingDeps_183_ = lean_ctor_get_uint8(v___y_166_, sizeof(void*)*3 + 4);
v___x_184_ = lean_box(0);
v_ref_185_ = l_Lean_replaceRef(v_tac_173_, v_ref_179_);
v___x_186_ = 0;
v___x_187_ = l_Lean_SourceInfo_fromRef(v_ref_185_, v___x_186_);
lean_dec(v_ref_185_);
v___x_188_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__3));
v___x_189_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___closed__4));
lean_inc(v___x_187_);
if (v_isShared_176_ == 0)
{
lean_ctor_set_tag(v___x_175_, 2);
lean_ctor_set(v___x_175_, 1, v___x_189_);
lean_ctor_set(v___x_175_, 0, v___x_187_);
v___x_191_ = v___x_175_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___x_187_);
lean_ctor_set(v_reuseFailAlloc_202_, 1, v___x_189_);
v___x_191_ = v_reuseFailAlloc_202_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_192_ = l_Lean_Syntax_node2(v___x_187_, v___x_188_, v___x_191_, v_tac_173_);
lean_inc(v_mvarId_172_);
v___x_193_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_193_, 0, v_mvarId_172_);
v___x_194_ = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_RawTerm_runTacHoles_spec__0___redArg(v___x_193_, v___y_167_);
if (lean_ptr_tag(v___x_194_) == 0)
{
lean_object* v___x_195_; lean_object* v_ref_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
lean_dec_ref_known(v___x_194_, 1);
v___x_195_ = lean_box(0);
v_ref_196_ = l_Lean_replaceRef(v___x_192_, v_ref_179_);
lean_inc(v_currRecDepth_178_);
lean_inc_ref(v_toCold_177_);
v___x_197_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_197_, 0, v_toCold_177_);
lean_ctor_set(v___x_197_, 1, v_currRecDepth_178_);
lean_ctor_set(v___x_197_, 2, v_ref_196_);
lean_ctor_set_uint16(v___x_197_, sizeof(void*)*3, v_optionFlags_180_);
lean_ctor_set_uint8(v___x_197_, sizeof(void*)*3 + 2, v_suppressElabErrors_181_);
lean_ctor_set_uint8(v___x_197_, sizeof(void*)*3 + 3, v_checkDeprecated_182_);
lean_ctor_set_uint8(v___x_197_, sizeof(void*)*3 + 4, v_isRecordingDeps_183_);
v___x_198_ = l_Lean_Elab_Term_runTactic(v_mvarId_172_, v___x_192_, v___x_195_, v___x_169_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___x_197_, v___y_167_);
lean_dec_ref_known(v___x_197_, 3);
if (lean_ptr_tag(v___x_198_) == 0)
{
size_t v___x_199_; size_t v___x_200_; 
lean_dec_ref_known(v___x_198_, 1);
v___x_199_ = ((size_t)1ULL);
v___x_200_ = lean_usize_add(v_i_160_, v___x_199_);
v_i_160_ = v___x_200_;
v_b_161_ = v___x_184_;
goto _start;
}
else
{
return v___x_198_;
}
}
else
{
lean_dec(v___x_192_);
lean_dec(v_mvarId_172_);
return v___x_194_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1___boxed(lean_object* v_as_204_, lean_object* v_sz_205_, lean_object* v_i_206_, lean_object* v_b_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
size_t v_sz_boxed_215_; size_t v_i_boxed_216_; lean_object* v_res_217_; 
v_sz_boxed_215_ = lean_unbox_usize(v_sz_205_);
lean_dec(v_sz_205_);
v_i_boxed_216_ = lean_unbox_usize(v_i_206_);
lean_dec(v_i_206_);
v_res_217_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1(v_as_204_, v_sz_boxed_215_, v_i_boxed_216_, v_b_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_);
lean_dec(v___y_213_);
lean_dec_ref(v___y_212_);
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
lean_dec_ref(v_as_204_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_runTacHoles(lean_object* v_holes_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_){
_start:
{
lean_object* v___x_226_; size_t v_sz_227_; size_t v___x_228_; lean_object* v___x_229_; 
v___x_226_ = lean_box(0);
v_sz_227_ = lean_array_size(v_holes_218_);
v___x_228_ = ((size_t)0ULL);
v___x_229_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_RawTerm_runTacHoles_spec__1(v_holes_218_, v_sz_227_, v___x_228_, v___x_226_, v_a_219_, v_a_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_);
if (lean_ptr_tag(v___x_229_) == 0)
{
lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_236_; 
v_isSharedCheck_236_ = !lean_is_exclusive(v___x_229_);
if (v_isSharedCheck_236_ == 0)
{
lean_object* v_unused_237_; 
v_unused_237_ = lean_ctor_get(v___x_229_, 0);
lean_dec(v_unused_237_);
v___x_231_ = v___x_229_;
v_isShared_232_ = v_isSharedCheck_236_;
goto v_resetjp_230_;
}
else
{
lean_dec(v___x_229_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_236_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v___x_234_; 
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 0, v___x_226_);
v___x_234_ = v___x_231_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_226_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
return v___x_234_;
}
}
}
else
{
return v___x_229_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_runTacHoles___boxed(lean_object* v_holes_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_){
_start:
{
lean_object* v_res_246_; 
v_res_246_ = l_Lean_Elab_RawTerm_runTacHoles(v_holes_238_, v_a_239_, v_a_240_, v_a_241_, v_a_242_, v_a_243_, v_a_244_);
lean_dec(v_a_244_);
lean_dec_ref(v_a_243_);
lean_dec(v_a_242_);
lean_dec_ref(v_a_241_);
lean_dec(v_a_240_);
lean_dec_ref(v_a_239_);
lean_dec_ref(v_holes_238_);
return v_res_246_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0(lean_object* v_opts_247_, lean_object* v_opt_248_){
_start:
{
lean_object* v_name_249_; lean_object* v_defValue_250_; lean_object* v_map_251_; lean_object* v___x_252_; 
v_name_249_ = lean_ctor_get(v_opt_248_, 0);
v_defValue_250_ = lean_ctor_get(v_opt_248_, 1);
v_map_251_ = lean_ctor_get(v_opts_247_, 0);
v___x_252_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_251_, v_name_249_);
if (!lean_is_scalar(v___x_252_))
{
lean_object* v_val_254_; 
v_val_254_ = lean_ctor_get(v___x_252_, 0);
lean_inc(v_val_254_);
lean_dec_ref_known(v___x_252_, 1);
if (lean_obj_tag(v_val_254_) == 1)
{
uint8_t v_v_255_; 
v_v_255_ = lean_ctor_get_uint8(v_val_254_, 0);
lean_dec_ref_known(v_val_254_, 0);
return v_v_255_;
}
else
{
uint8_t v___x_256_; 
lean_dec(v_val_254_);
v___x_256_ = lean_unbox(v_defValue_250_);
return v___x_256_;
}
}
else
{
uint8_t v___x_253_; 
v___x_253_ = lean_unbox(v_defValue_250_);
return v___x_253_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0___boxed(lean_object* v_opts_257_, lean_object* v_opt_258_){
_start:
{
uint8_t v_res_259_; lean_object* v_r_260_; 
v_res_259_ = l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0(v_opts_257_, v_opt_258_);
lean_dec_ref(v_opt_258_);
lean_dec_ref(v_opts_257_);
v_r_260_ = lean_box(v_res_259_);
return v_r_260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_rawStxParser___lam__0(lean_object* v_body_261_, lean_object* v_val_262_, uint8_t v___x_263_, lean_object* v_prep_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_){
_start:
{
lean_object* v___x_270_; uint8_t v___x_271_; lean_object* v___x_272_; 
v___x_270_ = l_Lean_Syntax_getAtomVal(v_body_261_);
v___x_271_ = 1;
v___x_272_ = l_Lean_Elab_RawTerm_parse(v___x_270_, v_val_262_, v___x_271_, v_prep_264_, v___x_263_, v___y_265_, v___y_266_, v___y_267_, v___y_268_);
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_rawStxParser___lam__0___boxed(lean_object* v_body_273_, lean_object* v_val_274_, lean_object* v___x_275_, lean_object* v_prep_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_){
_start:
{
uint8_t v___x_1660__boxed_282_; lean_object* v_res_283_; 
v___x_1660__boxed_282_ = lean_unbox(v___x_275_);
v_res_283_ = l_Lean_Elab_RawTerm_rawStxParser___lam__0(v_body_273_, v_val_274_, v___x_1660__boxed_282_, v_prep_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
lean_dec(v___y_278_);
lean_dec_ref(v___y_277_);
lean_dec(v_body_273_);
return v_res_283_;
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_284_ = lean_box(1);
v___x_285_ = l_Lean_MessageData_ofFormat(v___x_284_);
return v___x_285_;
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__3(void){
_start:
{
lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_289_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__2));
v___x_290_ = l_Lean_MessageData_ofFormat(v___x_289_);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3(lean_object* v_x_291_, lean_object* v_x_292_){
_start:
{
if (!lean_is_scalar(v_x_292_))
{
lean_object* v_head_293_; lean_object* v_tail_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_316_; 
v_head_293_ = lean_ctor_get(v_x_292_, 0);
v_tail_294_ = lean_ctor_get(v_x_292_, 1);
v_isSharedCheck_316_ = !lean_is_exclusive(v_x_292_);
if (v_isSharedCheck_316_ == 0)
{
v___x_296_ = v_x_292_;
v_isShared_297_ = v_isSharedCheck_316_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_tail_294_);
lean_inc(v_head_293_);
lean_dec(v_x_292_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_316_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
lean_object* v_before_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_314_; 
v_before_298_ = lean_ctor_get(v_head_293_, 0);
v_isSharedCheck_314_ = !lean_is_exclusive(v_head_293_);
if (v_isSharedCheck_314_ == 0)
{
lean_object* v_unused_315_; 
v_unused_315_ = lean_ctor_get(v_head_293_, 1);
lean_dec(v_unused_315_);
v___x_300_ = v_head_293_;
v_isShared_301_ = v_isSharedCheck_314_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_before_298_);
lean_dec(v_head_293_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_314_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___x_302_; lean_object* v___x_304_; 
v___x_302_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0);
if (v_isShared_301_ == 0)
{
lean_ctor_set_tag(v___x_300_, 7);
lean_ctor_set(v___x_300_, 1, v___x_302_);
lean_ctor_set(v___x_300_, 0, v_x_291_);
v___x_304_ = v___x_300_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_x_291_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v___x_302_);
v___x_304_ = v_reuseFailAlloc_313_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
lean_object* v___x_305_; lean_object* v___x_307_; 
v___x_305_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__3, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__3_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__3);
if (v_isShared_297_ == 0)
{
lean_ctor_set_tag(v___x_296_, 7);
lean_ctor_set(v___x_296_, 1, v___x_305_);
lean_ctor_set(v___x_296_, 0, v___x_304_);
v___x_307_ = v___x_296_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v___x_304_);
lean_ctor_set(v_reuseFailAlloc_312_, 1, v___x_305_);
v___x_307_ = v_reuseFailAlloc_312_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_308_ = l_Lean_MessageData_ofSyntax(v_before_298_);
v___x_309_ = l_Lean_indentD(v___x_308_);
v___x_310_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_310_, 0, v___x_307_);
lean_ctor_set(v___x_310_, 1, v___x_309_);
v_x_291_ = v___x_310_;
v_x_292_ = v_tail_294_;
goto _start;
}
}
}
}
}
else
{
return v_x_291_;
}
}
}
static lean_object* _init_l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_320_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__1));
v___x_321_ = l_Lean_MessageData_ofFormat(v___x_320_);
return v___x_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg(lean_object* v_msgData_322_, lean_object* v_macroStack_323_, lean_object* v___y_324_){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_326_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_324_);
v___x_327_ = l_Lean_Elab_pp_macroStack;
v___x_328_ = l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0(v___x_326_, v___x_327_);
lean_dec_ref(v___x_326_);
if (v___x_328_ == 0)
{
lean_object* v___x_329_; 
lean_dec(v_macroStack_323_);
v___x_329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_329_, 0, v_msgData_322_);
return v___x_329_;
}
else
{
if (!lean_is_scalar(v_macroStack_323_))
{
lean_object* v_head_331_; lean_object* v_after_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_347_; 
v_head_331_ = lean_ctor_get(v_macroStack_323_, 0);
lean_inc(v_head_331_);
v_after_332_ = lean_ctor_get(v_head_331_, 1);
v_isSharedCheck_347_ = !lean_is_exclusive(v_head_331_);
if (v_isSharedCheck_347_ == 0)
{
lean_object* v_unused_348_; 
v_unused_348_ = lean_ctor_get(v_head_331_, 0);
lean_dec(v_unused_348_);
v___x_334_ = v_head_331_;
v_isShared_335_ = v_isSharedCheck_347_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_after_332_);
lean_dec(v_head_331_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_347_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_336_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3___closed__0);
if (v_isShared_335_ == 0)
{
lean_ctor_set_tag(v___x_334_, 7);
lean_ctor_set(v___x_334_, 1, v___x_336_);
lean_ctor_set(v___x_334_, 0, v_msgData_322_);
v___x_338_ = v___x_334_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v_msgData_322_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v___x_336_);
v___x_338_ = v_reuseFailAlloc_346_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v_msgData_343_; lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_339_ = lean_obj_once(&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__2, &l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__2_once, _init_l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___closed__2);
v___x_340_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_340_, 0, v___x_338_);
lean_ctor_set(v___x_340_, 1, v___x_339_);
v___x_341_ = l_Lean_MessageData_ofSyntax(v_after_332_);
v___x_342_ = l_Lean_indentD(v___x_341_);
v_msgData_343_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_msgData_343_, 0, v___x_340_);
lean_ctor_set(v_msgData_343_, 1, v___x_342_);
v___x_344_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2_spec__3(v_msgData_343_, v_macroStack_323_);
v___x_345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_345_, 0, v___x_344_);
return v___x_345_;
}
}
}
else
{
lean_object* v___x_330_; 
v___x_330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_330_, 0, v_msgData_322_);
return v___x_330_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg___boxed(lean_object* v_msgData_349_, lean_object* v_macroStack_350_, lean_object* v___y_351_, lean_object* v___y_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg(v_msgData_349_, v_macroStack_350_, v___y_351_);
lean_dec_ref(v___y_351_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1(lean_object* v_msgData_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_){
_start:
{
lean_object* v___x_360_; lean_object* v_env_361_; uint8_t v___x_362_; lean_object* v_env_363_; lean_object* v___x_364_; lean_object* v_toCold_365_; lean_object* v_mctx_366_; lean_object* v_lctx_367_; lean_object* v_options_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_360_ = lean_st_ref_get(v___y_358_);
v_env_361_ = lean_ctor_get(v___x_360_, 0);
lean_inc_ref(v_env_361_);
lean_dec(v___x_360_);
v___x_362_ = 0;
v_env_363_ = l_Lean_Environment_setRecordingDeps(v_env_361_, v___x_362_);
v___x_364_ = lean_st_ref_get(v___y_356_);
v_toCold_365_ = lean_ctor_get(v___y_357_, 0);
v_mctx_366_ = lean_ctor_get(v___x_364_, 0);
lean_inc_ref(v_mctx_366_);
lean_dec(v___x_364_);
v_lctx_367_ = lean_ctor_get(v___y_355_, 2);
v_options_368_ = lean_ctor_get(v_toCold_365_, 2);
lean_inc_ref(v_options_368_);
lean_inc_ref(v_lctx_367_);
v___x_369_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_369_, 0, v_env_363_);
lean_ctor_set(v___x_369_, 1, v_mctx_366_);
lean_ctor_set(v___x_369_, 2, v_lctx_367_);
lean_ctor_set(v___x_369_, 3, v_options_368_);
v___x_370_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_370_, 0, v___x_369_);
lean_ctor_set(v___x_370_, 1, v_msgData_354_);
v___x_371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_371_, 0, v___x_370_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1___boxed(lean_object* v_msgData_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_){
_start:
{
lean_object* v_res_378_; 
v_res_378_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1(v_msgData_372_, v___y_373_, v___y_374_, v___y_375_, v___y_376_);
lean_dec(v___y_376_);
lean_dec_ref(v___y_375_);
lean_dec(v___y_374_);
lean_dec_ref(v___y_373_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg(lean_object* v_msg_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
lean_object* v_ref_387_; lean_object* v_macroStack_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v_a_391_; lean_object* v___x_392_; lean_object* v_a_393_; lean_object* v___x_395_; uint8_t v_isShared_396_; uint8_t v_isSharedCheck_401_; 
v_ref_387_ = lean_ctor_get(v___y_384_, 2);
v_macroStack_388_ = lean_ctor_get(v___y_380_, 1);
v___x_389_ = l_Lean_Elab_getBetterRef(v_ref_387_, v_macroStack_388_);
v___x_390_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1(v_msg_379_, v___y_382_, v___y_383_, v___y_384_, v___y_385_);
v_a_391_ = lean_ctor_get(v___x_390_, 0);
lean_inc(v_a_391_);
lean_dec_ref(v___x_390_);
lean_inc(v_macroStack_388_);
v___x_392_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg(v_a_391_, v_macroStack_388_, v___y_384_);
v_a_393_ = lean_ctor_get(v___x_392_, 0);
v_isSharedCheck_401_ = !lean_is_exclusive(v___x_392_);
if (v_isSharedCheck_401_ == 0)
{
v___x_395_ = v___x_392_;
v_isShared_396_ = v_isSharedCheck_401_;
goto v_resetjp_394_;
}
else
{
lean_inc(v_a_393_);
lean_dec(v___x_392_);
v___x_395_ = lean_box(0);
v_isShared_396_ = v_isSharedCheck_401_;
goto v_resetjp_394_;
}
v_resetjp_394_:
{
lean_object* v___x_397_; lean_object* v___x_399_; 
v___x_397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_397_, 0, v___x_389_);
lean_ctor_set(v___x_397_, 1, v_a_393_);
if (v_isShared_396_ == 0)
{
lean_ctor_set_tag(v___x_395_, 1);
lean_ctor_set(v___x_395_, 0, v___x_397_);
v___x_399_ = v___x_395_;
goto v_reusejp_398_;
}
else
{
lean_object* v_reuseFailAlloc_400_; 
v_reuseFailAlloc_400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_400_, 0, v___x_397_);
v___x_399_ = v_reuseFailAlloc_400_;
goto v_reusejp_398_;
}
v_reusejp_398_:
{
return v___x_399_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg___boxed(lean_object* v_msg_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg(v_msg_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_);
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
return v_res_410_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_rawStxParser___closed__1(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_412_ = ((lean_object*)(l_Lean_Elab_RawTerm_rawStxParser___closed__0));
v___x_413_ = l_Lean_stringToMessageData(v___x_412_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_rawStxParser(lean_object* v_stx_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
lean_object* v___x_422_; lean_object* v_body_423_; uint8_t v___x_424_; lean_object* v___x_425_; 
v___x_422_ = lean_unsigned_to_nat(1u);
v_body_423_ = l_Lean_Syntax_getArg(v_stx_414_, v___x_422_);
v___x_424_ = 0;
v___x_425_ = l_Lean_Syntax_getPos_x3f(v_body_423_, v___x_424_);
if (lean_obj_tag(v___x_425_) == 1)
{
lean_object* v_val_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_438_; 
v_val_426_ = lean_ctor_get(v___x_425_, 0);
v_isSharedCheck_438_ = !lean_is_exclusive(v___x_425_);
if (v_isSharedCheck_438_ == 0)
{
v___x_428_ = v___x_425_;
v_isShared_429_ = v_isSharedCheck_438_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_val_426_);
lean_dec(v___x_425_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_438_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_430_; lean_object* v___x_431_; uint8_t v___x_432_; lean_object* v___x_433_; lean_object* v___f_434_; lean_object* v___x_436_; 
v___x_430_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_419_);
v___x_431_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_raw_check;
v___x_432_ = l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0(v___x_430_, v___x_431_);
lean_dec_ref(v___x_430_);
v___x_433_ = lean_box(v___x_432_);
v___f_434_ = lean_alloc_closure((void*)(l_Lean_Elab_RawTerm_rawStxParser___lam__0___boxed), 9, 3);
lean_closure_set(v___f_434_, 0, v_body_423_);
lean_closure_set(v___f_434_, 1, v_val_426_);
lean_closure_set(v___f_434_, 2, v___x_433_);
if (v_isShared_429_ == 0)
{
lean_ctor_set_tag(v___x_428_, 0);
lean_ctor_set(v___x_428_, 0, v___f_434_);
v___x_436_ = v___x_428_;
goto v_reusejp_435_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v___f_434_);
v___x_436_ = v_reuseFailAlloc_437_;
goto v_reusejp_435_;
}
v_reusejp_435_:
{
return v___x_436_;
}
}
}
else
{
lean_object* v___x_439_; lean_object* v___x_440_; 
lean_dec(v___x_425_);
lean_dec(v_body_423_);
v___x_439_ = lean_obj_once(&l_Lean_Elab_RawTerm_rawStxParser___closed__1, &l_Lean_Elab_RawTerm_rawStxParser___closed__1_once, _init_l_Lean_Elab_RawTerm_rawStxParser___closed__1);
v___x_440_ = l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg(v___x_439_, v_a_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_);
return v___x_440_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_rawStxParser___boxed(lean_object* v_stx_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
lean_object* v_res_449_; 
v_res_449_ = l_Lean_Elab_RawTerm_rawStxParser(v_stx_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_);
lean_dec(v_a_447_);
lean_dec_ref(v_a_446_);
lean_dec(v_a_445_);
lean_dec_ref(v_a_444_);
lean_dec(v_a_443_);
lean_dec_ref(v_a_442_);
lean_dec(v_stx_441_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1(lean_object* v_00_u03b1_450_, lean_object* v_msg_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_){
_start:
{
lean_object* v___x_459_; 
v___x_459_ = l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg(v_msg_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_);
return v___x_459_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___boxed(lean_object* v_00_u03b1_460_, lean_object* v_msg_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_){
_start:
{
lean_object* v_res_469_; 
v_res_469_ = l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1(v_00_u03b1_460_, v_msg_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
lean_dec(v___y_467_);
lean_dec_ref(v___y_466_);
lean_dec(v___y_465_);
lean_dec_ref(v___y_464_);
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2(lean_object* v_msgData_470_, lean_object* v_macroStack_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_){
_start:
{
lean_object* v___x_479_; 
v___x_479_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___redArg(v_msgData_470_, v_macroStack_471_, v___y_476_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2___boxed(lean_object* v_msgData_480_, lean_object* v_macroStack_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__2(v_msgData_480_, v_macroStack_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
lean_dec(v___y_487_);
lean_dec_ref(v___y_486_);
lean_dec(v___y_485_);
lean_dec_ref(v___y_484_);
lean_dec(v___y_483_);
lean_dec_ref(v___y_482_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_parseRawStx___lam__0(lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_496_, 0, v___y_490_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_parseRawStx___lam__0___boxed(lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_Lean_Elab_RawTerm_parseRawStx___lam__0(v___y_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_);
lean_dec(v___y_501_);
lean_dec_ref(v___y_500_);
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_parseRawStx(lean_object* v_stx_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_){
_start:
{
lean_object* v___f_513_; lean_object* v___x_514_; 
v___f_513_ = ((lean_object*)(l_Lean_Elab_RawTerm_parseRawStx___closed__0));
v___x_514_ = l_Lean_Elab_RawTerm_rawStxParser(v_stx_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, v_a_510_, v_a_511_);
if (lean_ptr_tag(v___x_514_) == 0)
{
lean_object* v_a_515_; lean_object* v___x_516_; 
v_a_515_ = lean_ctor_get(v___x_514_, 0);
lean_inc(v_a_515_);
lean_dec_ref_known(v___x_514_, 1);
lean_inc(v_a_511_);
lean_inc_ref(v_a_510_);
lean_inc(v_a_509_);
lean_inc_ref(v_a_508_);
v___x_516_ = lean_apply_6(v_a_515_, v___f_513_, v_a_508_, v_a_509_, v_a_510_, v_a_511_, lean_box(0));
return v___x_516_;
}
else
{
lean_object* v_a_517_; lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_524_; 
v_a_517_ = lean_ctor_get(v___x_514_, 0);
v_isSharedCheck_524_ = !lean_is_exclusive(v___x_514_);
if (v_isSharedCheck_524_ == 0)
{
v___x_519_ = v___x_514_;
v_isShared_520_ = v_isSharedCheck_524_;
goto v_resetjp_518_;
}
else
{
lean_inc(v_a_517_);
lean_dec(v___x_514_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_524_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v___x_522_; 
if (v_isShared_520_ == 0)
{
v___x_522_ = v___x_519_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_523_; 
v_reuseFailAlloc_523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_523_, 0, v_a_517_);
v___x_522_ = v_reuseFailAlloc_523_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
return v___x_522_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_parseRawStx___boxed(lean_object* v_stx_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_){
_start:
{
lean_object* v_res_533_; 
v_res_533_ = l_Lean_Elab_RawTerm_parseRawStx(v_stx_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_);
lean_dec(v_a_531_);
lean_dec_ref(v_a_530_);
lean_dec(v_a_529_);
lean_dec_ref(v_a_528_);
lean_dec(v_a_527_);
lean_dec_ref(v_a_526_);
lean_dec(v_stx_525_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___redArg(lean_object* v_stx_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_){
_start:
{
lean_object* v___x_542_; 
v___x_542_ = l_Lean_Elab_RawTerm_parseRawStx(v_stx_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_);
if (lean_ptr_tag(v___x_542_) == 0)
{
lean_object* v_a_543_; lean_object* v_expr_544_; lean_object* v_tacHoles_545_; lean_object* v___x_546_; 
v_a_543_ = lean_ctor_get(v___x_542_, 0);
lean_inc(v_a_543_);
lean_dec_ref_known(v___x_542_, 1);
v_expr_544_ = lean_ctor_get(v_a_543_, 0);
lean_inc_ref(v_expr_544_);
v_tacHoles_545_ = lean_ctor_get(v_a_543_, 2);
lean_inc_ref(v_tacHoles_545_);
lean_dec(v_a_543_);
v___x_546_ = l_Lean_Elab_RawTerm_runTacHoles(v_tacHoles_545_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_);
lean_dec_ref(v_tacHoles_545_);
if (lean_ptr_tag(v___x_546_) == 0)
{
lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_553_; 
v_isSharedCheck_553_ = !lean_is_exclusive(v___x_546_);
if (v_isSharedCheck_553_ == 0)
{
lean_object* v_unused_554_; 
v_unused_554_ = lean_ctor_get(v___x_546_, 0);
lean_dec(v_unused_554_);
v___x_548_ = v___x_546_;
v_isShared_549_ = v_isSharedCheck_553_;
goto v_resetjp_547_;
}
else
{
lean_dec(v___x_546_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_553_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_551_; 
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 0, v_expr_544_);
v___x_551_ = v___x_548_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v_expr_544_);
v___x_551_ = v_reuseFailAlloc_552_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
return v___x_551_;
}
}
}
else
{
lean_object* v_a_555_; lean_object* v___x_557_; uint8_t v_isShared_558_; uint8_t v_isSharedCheck_562_; 
lean_dec_ref(v_expr_544_);
v_a_555_ = lean_ctor_get(v___x_546_, 0);
v_isSharedCheck_562_ = !lean_is_exclusive(v___x_546_);
if (v_isSharedCheck_562_ == 0)
{
v___x_557_ = v___x_546_;
v_isShared_558_ = v_isSharedCheck_562_;
goto v_resetjp_556_;
}
else
{
lean_inc(v_a_555_);
lean_dec(v___x_546_);
v___x_557_ = lean_box(0);
v_isShared_558_ = v_isSharedCheck_562_;
goto v_resetjp_556_;
}
v_resetjp_556_:
{
lean_object* v___x_560_; 
if (v_isShared_558_ == 0)
{
v___x_560_ = v___x_557_;
goto v_reusejp_559_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v_a_555_);
v___x_560_ = v_reuseFailAlloc_561_;
goto v_reusejp_559_;
}
v_reusejp_559_:
{
return v___x_560_;
}
}
}
}
else
{
lean_object* v_a_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_570_; 
v_a_563_ = lean_ctor_get(v___x_542_, 0);
v_isSharedCheck_570_ = !lean_is_exclusive(v___x_542_);
if (v_isSharedCheck_570_ == 0)
{
v___x_565_ = v___x_542_;
v_isShared_566_ = v_isSharedCheck_570_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_a_563_);
lean_dec(v___x_542_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_570_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v___x_568_; 
if (v_isShared_566_ == 0)
{
v___x_568_ = v___x_565_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v_a_563_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___redArg___boxed(lean_object* v_stx_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_){
_start:
{
lean_object* v_res_579_; 
v_res_579_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___redArg(v_stx_571_, v_a_572_, v_a_573_, v_a_574_, v_a_575_, v_a_576_, v_a_577_);
lean_dec(v_a_577_);
lean_dec_ref(v_a_576_);
lean_dec(v_a_575_);
lean_dec_ref(v_a_574_);
lean_dec(v_a_573_);
lean_dec_ref(v_a_572_);
lean_dec(v_stx_571_);
return v_res_579_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm(lean_object* v_stx_580_, lean_object* v_x_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_){
_start:
{
lean_object* v___x_589_; 
v___x_589_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___redArg(v_stx_580_, v_a_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_, v_a_587_);
return v___x_589_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___boxed(lean_object* v_stx_590_, lean_object* v_x_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_){
_start:
{
lean_object* v_res_599_; 
v_res_599_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm(v_stx_590_, v_x_591_, v_a_592_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_);
lean_dec(v_a_597_);
lean_dec_ref(v_a_596_);
lean_dec(v_a_595_);
lean_dec_ref(v_a_594_);
lean_dec(v_a_593_);
lean_dec_ref(v_a_592_);
lean_dec(v_x_591_);
lean_dec(v_stx_590_);
return v_res_599_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1(){
_start:
{
lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_611_ = l_Lean_Elab_Term_termElabAttribute;
v___x_612_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__1));
v___x_613_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___closed__3));
v___x_614_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___boxed), 9, 0);
v___x_615_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_611_, v___x_612_, v___x_613_, v___x_614_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1___boxed(lean_object* v_a_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1();
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg(lean_object* v_e_618_, lean_object* v___y_619_){
_start:
{
uint8_t v___x_621_; 
v___x_621_ = l_Lean_Expr_hasMVar(v_e_618_);
if (v___x_621_ == 0)
{
lean_object* v___x_622_; 
v___x_622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_622_, 0, v_e_618_);
return v___x_622_;
}
else
{
lean_object* v___x_623_; lean_object* v_mctx_624_; lean_object* v___x_625_; lean_object* v_fst_626_; lean_object* v_snd_627_; lean_object* v___x_628_; lean_object* v_cache_629_; lean_object* v_zetaDeltaFVarIds_630_; lean_object* v_postponed_631_; lean_object* v_diag_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_641_; 
v___x_623_ = lean_st_ref_get(v___y_619_);
v_mctx_624_ = lean_ctor_get(v___x_623_, 0);
lean_inc_ref(v_mctx_624_);
lean_dec(v___x_623_);
v___x_625_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_618_, v_mctx_624_);
v_fst_626_ = lean_ctor_get(v___x_625_, 0);
lean_inc(v_fst_626_);
v_snd_627_ = lean_ctor_get(v___x_625_, 1);
lean_inc(v_snd_627_);
lean_dec_ref(v___x_625_);
v___x_628_ = lean_st_ref_take(v___y_619_);
v_cache_629_ = lean_ctor_get(v___x_628_, 1);
v_zetaDeltaFVarIds_630_ = lean_ctor_get(v___x_628_, 2);
v_postponed_631_ = lean_ctor_get(v___x_628_, 3);
v_diag_632_ = lean_ctor_get(v___x_628_, 4);
v_isSharedCheck_641_ = !lean_is_exclusive(v___x_628_);
if (v_isSharedCheck_641_ == 0)
{
lean_object* v_unused_642_; 
v_unused_642_ = lean_ctor_get(v___x_628_, 0);
lean_dec(v_unused_642_);
v___x_634_ = v___x_628_;
v_isShared_635_ = v_isSharedCheck_641_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_diag_632_);
lean_inc(v_postponed_631_);
lean_inc(v_zetaDeltaFVarIds_630_);
lean_inc(v_cache_629_);
lean_dec(v___x_628_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_641_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
lean_object* v___x_637_; 
if (v_isShared_635_ == 0)
{
lean_ctor_set(v___x_634_, 0, v_snd_627_);
v___x_637_ = v___x_634_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v_snd_627_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v_cache_629_);
lean_ctor_set(v_reuseFailAlloc_640_, 2, v_zetaDeltaFVarIds_630_);
lean_ctor_set(v_reuseFailAlloc_640_, 3, v_postponed_631_);
lean_ctor_set(v_reuseFailAlloc_640_, 4, v_diag_632_);
v___x_637_ = v_reuseFailAlloc_640_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
lean_object* v___x_638_; lean_object* v___x_639_; 
v___x_638_ = lean_st_ref_put(v___y_619_, v___x_637_);
v___x_639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_639_, 0, v_fst_626_);
return v___x_639_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg___boxed(lean_object* v_e_643_, lean_object* v___y_644_, lean_object* v___y_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg(v_e_643_, v___y_644_);
lean_dec(v___y_644_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0(lean_object* v_e_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
lean_object* v___x_653_; 
v___x_653_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg(v_e_647_, v___y_649_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___boxed(lean_object* v_e_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_){
_start:
{
lean_object* v_res_660_; 
v_res_660_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0(v_e_654_, v___y_655_, v___y_656_, v___y_657_, v___y_658_);
lean_dec(v___y_658_);
lean_dec_ref(v___y_657_);
lean_dec(v___y_656_);
lean_dec_ref(v___y_655_);
return v_res_660_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText(lean_object* v_oldEnv_663_, lean_object* v_e_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_){
_start:
{
lean_object* v___x_670_; lean_object* v_a_671_; lean_object* v___x_672_; lean_object* v___x_673_; 
v___x_670_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText_spec__0___redArg(v_e_664_, v_a_666_);
v_a_671_ = lean_ctor_get(v___x_670_, 0);
lean_inc(v_a_671_);
lean_dec_ref(v___x_670_);
v___x_672_ = l_Lean_Expr_headBeta(v_a_671_);
lean_dec(v_a_671_);
v___x_673_ = l_Lean_Elab_RawTerm_Delab_inlineNewConsts(v_oldEnv_663_, v___x_672_, v_a_667_, v_a_668_);
if (lean_ptr_tag(v___x_673_) == 0)
{
lean_object* v_a_674_; uint8_t v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
v_a_674_ = lean_ctor_get(v___x_673_, 0);
lean_inc(v_a_674_);
lean_dec_ref_known(v___x_673_, 1);
v___x_675_ = 1;
v___x_676_ = lean_unsigned_to_nat(0u);
v___x_677_ = l_Lean_Elab_RawTerm_Delab_exprToRaw(v_a_674_, v___x_675_, v___x_676_, v___x_675_, v_a_665_, v_a_666_, v_a_667_, v_a_668_);
if (lean_ptr_tag(v___x_677_) == 0)
{
lean_object* v_a_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_689_; 
v_a_678_ = lean_ctor_get(v___x_677_, 0);
v_isSharedCheck_689_ = !lean_is_exclusive(v___x_677_);
if (v_isSharedCheck_689_ == 0)
{
v___x_680_ = v___x_677_;
v_isShared_681_ = v_isSharedCheck_689_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_a_678_);
lean_dec(v___x_677_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_689_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_687_; 
v___x_682_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__0));
v___x_683_ = lean_string_append(v___x_682_, v_a_678_);
lean_dec(v_a_678_);
v___x_684_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___closed__1));
v___x_685_ = lean_string_append(v___x_683_, v___x_684_);
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 0, v___x_685_);
v___x_687_ = v___x_680_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_688_; 
v_reuseFailAlloc_688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_688_, 0, v___x_685_);
v___x_687_ = v_reuseFailAlloc_688_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
return v___x_687_;
}
}
}
else
{
return v___x_677_;
}
}
else
{
lean_object* v_a_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_697_; 
v_a_690_ = lean_ctor_get(v___x_673_, 0);
v_isSharedCheck_697_ = !lean_is_exclusive(v___x_673_);
if (v_isSharedCheck_697_ == 0)
{
v___x_692_ = v___x_673_;
v_isShared_693_ = v_isSharedCheck_697_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_a_690_);
lean_dec(v___x_673_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_697_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v___x_695_; 
if (v_isShared_693_ == 0)
{
v___x_695_ = v___x_692_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v_a_690_);
v___x_695_ = v_reuseFailAlloc_696_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
return v___x_695_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText___boxed(lean_object* v_oldEnv_698_, lean_object* v_e_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_){
_start:
{
lean_object* v_res_705_; 
v_res_705_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText(v_oldEnv_698_, v_e_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
lean_dec(v_a_703_);
lean_dec_ref(v_a_702_);
lean_dec(v_a_701_);
lean_dec_ref(v_a_700_);
return v_res_705_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm(lean_object* v_stx_707_, lean_object* v_ty_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_){
_start:
{
lean_object* v___x_716_; lean_object* v_env_717_; lean_object* v___x_718_; lean_object* v___x_719_; uint8_t v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_716_ = lean_st_ref_get(v_a_714_);
v_env_717_ = lean_ctor_get(v___x_716_, 0);
lean_inc_ref(v_env_717_);
lean_dec(v___x_716_);
v___x_718_ = lean_unsigned_to_nat(1u);
v___x_719_ = l_Lean_Syntax_getArg(v_stx_707_, v___x_718_);
v___x_720_ = 1;
v___x_721_ = lean_box(0);
v___x_722_ = l_Lean_Elab_Term_elabTermEnsuringType(v___x_719_, v_ty_708_, v___x_720_, v___x_720_, v___x_721_, v_a_709_, v_a_710_, v_a_711_, v_a_712_, v_a_713_, v_a_714_);
if (lean_ptr_tag(v___x_722_) == 0)
{
lean_object* v_a_723_; lean_object* v___x_725_; uint8_t v_isShared_726_; uint8_t v_isSharedCheck_774_; 
v_a_723_ = lean_ctor_get(v___x_722_, 0);
v_isSharedCheck_774_ = !lean_is_exclusive(v___x_722_);
if (v_isSharedCheck_774_ == 0)
{
v___x_725_ = v___x_722_;
v_isShared_726_ = v_isSharedCheck_774_;
goto v_resetjp_724_;
}
else
{
lean_inc(v_a_723_);
lean_dec(v___x_722_);
v___x_725_ = lean_box(0);
v_isShared_726_ = v_isSharedCheck_774_;
goto v_resetjp_724_;
}
v_resetjp_724_:
{
uint8_t v___x_727_; lean_object* v___x_728_; 
v___x_727_ = 0;
v___x_728_ = l_Lean_Elab_Term_synthesizeSyntheticMVarsNoPostponing(v___x_727_, v_a_709_, v_a_710_, v_a_711_, v_a_712_, v_a_713_, v_a_714_);
if (lean_ptr_tag(v___x_728_) == 0)
{
lean_object* v___x_729_; 
lean_dec_ref_known(v___x_728_, 1);
lean_inc(v_a_723_);
v___x_729_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText(v_env_717_, v_a_723_, v_a_711_, v_a_712_, v_a_713_, v_a_714_);
if (lean_ptr_tag(v___x_729_) == 0)
{
lean_object* v_a_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_734_; 
v_a_730_ = lean_ctor_get(v___x_729_, 0);
lean_inc(v_a_730_);
lean_dec_ref_known(v___x_729_, 1);
v___x_731_ = lean_unsigned_to_nat(0u);
v___x_732_ = l_Lean_Syntax_getArg(v_stx_707_, v___x_731_);
if (v_isShared_726_ == 0)
{
lean_ctor_set_tag(v___x_725_, 1);
lean_ctor_set(v___x_725_, 0, v_a_730_);
v___x_734_ = v___x_725_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v_a_730_);
v___x_734_ = v_reuseFailAlloc_757_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; uint8_t v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_735_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_735_, 0, v___x_734_);
lean_ctor_set(v___x_735_, 1, v___x_721_);
lean_ctor_set(v___x_735_, 2, v___x_721_);
lean_ctor_set(v___x_735_, 3, v___x_721_);
lean_ctor_set(v___x_735_, 4, v___x_721_);
lean_ctor_set(v___x_735_, 5, v___x_721_);
v___x_736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_736_, 0, v_stx_707_);
v___x_737_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___closed__0));
v___x_738_ = 4;
v___x_739_ = l_Lean_MessageData_nil;
v___x_740_ = l_Lean_Meta_Tactic_TryThis_addSuggestion(v___x_732_, v___x_735_, v___x_736_, v___x_737_, v___x_721_, v___x_738_, v___x_739_, v_a_713_, v_a_714_);
if (lean_ptr_tag(v___x_740_) == 0)
{
lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_747_; 
v_isSharedCheck_747_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_747_ == 0)
{
lean_object* v_unused_748_; 
v_unused_748_ = lean_ctor_get(v___x_740_, 0);
lean_dec(v_unused_748_);
v___x_742_ = v___x_740_;
v_isShared_743_ = v_isSharedCheck_747_;
goto v_resetjp_741_;
}
else
{
lean_dec(v___x_740_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_747_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
lean_object* v___x_745_; 
if (v_isShared_743_ == 0)
{
lean_ctor_set(v___x_742_, 0, v_a_723_);
v___x_745_ = v___x_742_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v_a_723_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
return v___x_745_;
}
}
}
else
{
lean_object* v_a_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_756_; 
lean_dec(v_a_723_);
v_a_749_ = lean_ctor_get(v___x_740_, 0);
v_isSharedCheck_756_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_756_ == 0)
{
v___x_751_ = v___x_740_;
v_isShared_752_ = v_isSharedCheck_756_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_a_749_);
lean_dec(v___x_740_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_756_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v___x_754_; 
if (v_isShared_752_ == 0)
{
v___x_754_ = v___x_751_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v_a_749_);
v___x_754_ = v_reuseFailAlloc_755_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
return v___x_754_;
}
}
}
}
}
else
{
lean_object* v_a_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_765_; 
lean_del_object(v___x_725_);
lean_dec(v_a_723_);
lean_dec(v_stx_707_);
v_a_758_ = lean_ctor_get(v___x_729_, 0);
v_isSharedCheck_765_ = !lean_is_exclusive(v___x_729_);
if (v_isSharedCheck_765_ == 0)
{
v___x_760_ = v___x_729_;
v_isShared_761_ = v_isSharedCheck_765_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_a_758_);
lean_dec(v___x_729_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_765_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
lean_object* v___x_763_; 
if (v_isShared_761_ == 0)
{
v___x_763_ = v___x_760_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_a_758_);
v___x_763_ = v_reuseFailAlloc_764_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
return v___x_763_;
}
}
}
}
else
{
lean_object* v_a_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_773_; 
lean_del_object(v___x_725_);
lean_dec(v_a_723_);
lean_dec_ref(v_env_717_);
lean_dec(v_stx_707_);
v_a_766_ = lean_ctor_get(v___x_728_, 0);
v_isSharedCheck_773_ = !lean_is_exclusive(v___x_728_);
if (v_isSharedCheck_773_ == 0)
{
v___x_768_ = v___x_728_;
v_isShared_769_ = v_isSharedCheck_773_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_a_766_);
lean_dec(v___x_728_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_773_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
lean_object* v___x_771_; 
if (v_isShared_769_ == 0)
{
v___x_771_ = v___x_768_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_a_766_);
v___x_771_ = v_reuseFailAlloc_772_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
return v___x_771_;
}
}
}
}
}
else
{
lean_dec_ref(v_env_717_);
lean_dec(v_stx_707_);
return v___x_722_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___boxed(lean_object* v_stx_775_, lean_object* v_ty_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_){
_start:
{
lean_object* v_res_784_; 
v_res_784_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm(v_stx_775_, v_ty_776_, v_a_777_, v_a_778_, v_a_779_, v_a_780_, v_a_781_, v_a_782_);
lean_dec(v_a_782_);
lean_dec_ref(v_a_781_);
lean_dec(v_a_780_);
lean_dec_ref(v_a_779_);
lean_dec(v_a_778_);
lean_dec_ref(v_a_777_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1(){
_start:
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_796_ = l_Lean_Elab_Term_termElabAttribute;
v___x_797_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__1));
v___x_798_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___closed__3));
v___x_799_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___boxed), 9, 0);
v___x_800_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_796_, v___x_797_, v___x_798_, v___x_799_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1___boxed(lean_object* v_a_801_){
_start:
{
lean_object* v_res_802_; 
v_res_802_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1();
return v_res_802_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg(lean_object* v_e_803_, lean_object* v___y_804_){
_start:
{
uint8_t v___x_806_; 
v___x_806_ = l_Lean_Expr_hasMVar(v_e_803_);
if (v___x_806_ == 0)
{
lean_object* v___x_807_; 
v___x_807_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_807_, 0, v_e_803_);
return v___x_807_;
}
else
{
lean_object* v___x_808_; lean_object* v_mctx_809_; lean_object* v___x_810_; lean_object* v_fst_811_; lean_object* v_snd_812_; lean_object* v___x_813_; lean_object* v_cache_814_; lean_object* v_zetaDeltaFVarIds_815_; lean_object* v_postponed_816_; lean_object* v_diag_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_826_; 
v___x_808_ = lean_st_ref_get(v___y_804_);
v_mctx_809_ = lean_ctor_get(v___x_808_, 0);
lean_inc_ref(v_mctx_809_);
lean_dec(v___x_808_);
v___x_810_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_803_, v_mctx_809_);
v_fst_811_ = lean_ctor_get(v___x_810_, 0);
lean_inc(v_fst_811_);
v_snd_812_ = lean_ctor_get(v___x_810_, 1);
lean_inc(v_snd_812_);
lean_dec_ref(v___x_810_);
v___x_813_ = lean_st_ref_take(v___y_804_);
v_cache_814_ = lean_ctor_get(v___x_813_, 1);
v_zetaDeltaFVarIds_815_ = lean_ctor_get(v___x_813_, 2);
v_postponed_816_ = lean_ctor_get(v___x_813_, 3);
v_diag_817_ = lean_ctor_get(v___x_813_, 4);
v_isSharedCheck_826_ = !lean_is_exclusive(v___x_813_);
if (v_isSharedCheck_826_ == 0)
{
lean_object* v_unused_827_; 
v_unused_827_ = lean_ctor_get(v___x_813_, 0);
lean_dec(v_unused_827_);
v___x_819_ = v___x_813_;
v_isShared_820_ = v_isSharedCheck_826_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_diag_817_);
lean_inc(v_postponed_816_);
lean_inc(v_zetaDeltaFVarIds_815_);
lean_inc(v_cache_814_);
lean_dec(v___x_813_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_826_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_822_; 
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 0, v_snd_812_);
v___x_822_ = v___x_819_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v_snd_812_);
lean_ctor_set(v_reuseFailAlloc_825_, 1, v_cache_814_);
lean_ctor_set(v_reuseFailAlloc_825_, 2, v_zetaDeltaFVarIds_815_);
lean_ctor_set(v_reuseFailAlloc_825_, 3, v_postponed_816_);
lean_ctor_set(v_reuseFailAlloc_825_, 4, v_diag_817_);
v___x_822_ = v_reuseFailAlloc_825_;
goto v_reusejp_821_;
}
v_reusejp_821_:
{
lean_object* v___x_823_; lean_object* v___x_824_; 
v___x_823_ = lean_st_ref_put(v___y_804_, v___x_822_);
v___x_824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_824_, 0, v_fst_811_);
return v___x_824_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg___boxed(lean_object* v_e_828_, lean_object* v___y_829_, lean_object* v___y_830_){
_start:
{
lean_object* v_res_831_; 
v_res_831_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg(v_e_828_, v___y_829_);
lean_dec(v___y_829_);
return v_res_831_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0(lean_object* v_e_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg(v_e_832_, v___y_838_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___boxed(lean_object* v_e_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
lean_object* v_res_853_; 
v_res_853_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0(v_e_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_);
lean_dec(v___y_851_);
lean_dec_ref(v___y_850_);
lean_dec(v___y_849_);
lean_dec_ref(v___y_848_);
lean_dec(v___y_847_);
lean_dec_ref(v___y_846_);
lean_dec(v___y_845_);
lean_dec_ref(v___y_844_);
return v_res_853_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0(lean_object* v_stx_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_){
_start:
{
lean_object* v___x_867_; 
v___x_867_ = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_859_, v___y_862_, v___y_863_, v___y_864_, v___y_865_);
if (lean_ptr_tag(v___x_867_) == 0)
{
lean_object* v_a_868_; lean_object* v___x_869_; lean_object* v_env_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
v_a_868_ = lean_ctor_get(v___x_867_, 0);
lean_inc(v_a_868_);
lean_dec_ref_known(v___x_867_, 1);
v___x_869_ = lean_st_ref_get(v___y_865_);
v_env_870_ = lean_ctor_get(v___x_869_, 0);
lean_inc_ref(v_env_870_);
lean_dec(v___x_869_);
v___x_871_ = lean_unsigned_to_nat(1u);
v___x_872_ = l_Lean_Syntax_getArg(v_stx_857_, v___x_871_);
v___x_873_ = l_Lean_Elab_Tactic_evalTactic(v___x_872_, v___y_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_, v___y_865_);
if (lean_ptr_tag(v___x_873_) == 0)
{
lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_916_; 
v_isSharedCheck_916_ = !lean_is_exclusive(v___x_873_);
if (v_isSharedCheck_916_ == 0)
{
lean_object* v_unused_917_; 
v_unused_917_ = lean_ctor_get(v___x_873_, 0);
lean_dec(v_unused_917_);
v___x_875_ = v___x_873_;
v_isShared_876_ = v_isSharedCheck_916_;
goto v_resetjp_874_;
}
else
{
lean_dec(v___x_873_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_916_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v_a_879_; lean_object* v___x_881_; uint8_t v_isShared_882_; uint8_t v_isSharedCheck_915_; 
v___x_877_ = l_Lean_mkMVar(v_a_868_);
v___x_878_ = l_Lean_instantiateMVars___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm_spec__0___redArg(v___x_877_, v___y_863_);
v_a_879_ = lean_ctor_get(v___x_878_, 0);
v_isSharedCheck_915_ = !lean_is_exclusive(v___x_878_);
if (v_isSharedCheck_915_ == 0)
{
v___x_881_ = v___x_878_;
v_isShared_882_ = v_isSharedCheck_915_;
goto v_resetjp_880_;
}
else
{
lean_inc(v_a_879_);
lean_dec(v___x_878_);
v___x_881_ = lean_box(0);
v_isShared_882_ = v_isSharedCheck_915_;
goto v_resetjp_880_;
}
v_resetjp_880_:
{
lean_object* v___y_884_; uint8_t v___x_912_; 
v___x_912_ = l_Lean_Expr_hasExprMVar(v_a_879_);
if (v___x_912_ == 0)
{
lean_object* v___x_913_; 
v___x_913_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__1));
v___y_884_ = v___x_913_;
goto v___jp_883_;
}
else
{
lean_object* v___x_914_; 
v___x_914_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__2));
v___y_884_ = v___x_914_;
goto v___jp_883_;
}
v___jp_883_:
{
lean_object* v___x_885_; 
v___x_885_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_toRawTermText(v_env_870_, v_a_879_, v___y_862_, v___y_863_, v___y_864_, v___y_865_);
if (lean_ptr_tag(v___x_885_) == 0)
{
lean_object* v_a_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_893_; 
v_a_886_ = lean_ctor_get(v___x_885_, 0);
lean_inc(v_a_886_);
lean_dec_ref_known(v___x_885_, 1);
v___x_887_ = lean_unsigned_to_nat(0u);
v___x_888_ = l_Lean_Syntax_getArg(v_stx_857_, v___x_887_);
v___x_889_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___closed__0));
lean_inc_ref(v___y_884_);
v___x_890_ = lean_string_append(v___y_884_, v___x_889_);
v___x_891_ = lean_string_append(v___x_890_, v_a_886_);
lean_dec(v_a_886_);
if (v_isShared_882_ == 0)
{
lean_ctor_set_tag(v___x_881_, 1);
lean_ctor_set(v___x_881_, 0, v___x_891_);
v___x_893_ = v___x_881_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_891_);
v___x_893_ = v_reuseFailAlloc_903_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_897_; 
v___x_894_ = lean_box(0);
v___x_895_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_895_, 0, v___x_893_);
lean_ctor_set(v___x_895_, 1, v___x_894_);
lean_ctor_set(v___x_895_, 2, v___x_894_);
lean_ctor_set(v___x_895_, 3, v___x_894_);
lean_ctor_set(v___x_895_, 4, v___x_894_);
lean_ctor_set(v___x_895_, 5, v___x_894_);
if (v_isShared_876_ == 0)
{
lean_ctor_set_tag(v___x_875_, 1);
lean_ctor_set(v___x_875_, 0, v_stx_857_);
v___x_897_ = v___x_875_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v_stx_857_);
v___x_897_ = v_reuseFailAlloc_902_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
lean_object* v___x_898_; uint8_t v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; 
v___x_898_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___closed__0));
v___x_899_ = 4;
v___x_900_ = l_Lean_MessageData_nil;
v___x_901_ = l_Lean_Meta_Tactic_TryThis_addSuggestion(v___x_888_, v___x_895_, v___x_897_, v___x_898_, v___x_894_, v___x_899_, v___x_900_, v___y_864_, v___y_865_);
return v___x_901_;
}
}
}
else
{
lean_object* v_a_904_; lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_911_; 
lean_del_object(v___x_881_);
lean_del_object(v___x_875_);
lean_dec(v_stx_857_);
v_a_904_ = lean_ctor_get(v___x_885_, 0);
v_isSharedCheck_911_ = !lean_is_exclusive(v___x_885_);
if (v_isSharedCheck_911_ == 0)
{
v___x_906_ = v___x_885_;
v_isShared_907_ = v_isSharedCheck_911_;
goto v_resetjp_905_;
}
else
{
lean_inc(v_a_904_);
lean_dec(v___x_885_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_911_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v___x_909_; 
if (v_isShared_907_ == 0)
{
v___x_909_ = v___x_906_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v_a_904_);
v___x_909_ = v_reuseFailAlloc_910_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
return v___x_909_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v_env_870_);
lean_dec(v_a_868_);
lean_dec(v_stx_857_);
return v___x_873_;
}
}
else
{
lean_object* v_a_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_925_; 
lean_dec(v_stx_857_);
v_a_918_ = lean_ctor_get(v___x_867_, 0);
v_isSharedCheck_925_ = !lean_is_exclusive(v___x_867_);
if (v_isSharedCheck_925_ == 0)
{
v___x_920_ = v___x_867_;
v_isShared_921_ = v_isSharedCheck_925_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_a_918_);
lean_dec(v___x_867_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_925_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v___x_923_; 
if (v_isShared_921_ == 0)
{
v___x_923_ = v___x_920_;
goto v_reusejp_922_;
}
else
{
lean_object* v_reuseFailAlloc_924_; 
v_reuseFailAlloc_924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_924_, 0, v_a_918_);
v___x_923_ = v_reuseFailAlloc_924_;
goto v_reusejp_922_;
}
v_reusejp_922_:
{
return v___x_923_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___boxed(lean_object* v_stx_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0(v_stx_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_, v___y_934_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec(v___y_932_);
lean_dec_ref(v___y_931_);
lean_dec(v___y_930_);
lean_dec_ref(v___y_929_);
lean_dec(v___y_928_);
lean_dec_ref(v___y_927_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm(lean_object* v_stx_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_){
_start:
{
lean_object* v___f_947_; lean_object* v___x_948_; 
v___f_947_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___lam__0___boxed), 10, 1);
lean_closure_set(v___f_947_, 0, v_stx_937_);
v___x_948_ = l_Lean_Elab_Tactic_withMainContext___redArg(v___f_947_, v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___boxed(lean_object* v_stx_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_){
_start:
{
lean_object* v_res_959_; 
v_res_959_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm(v_stx_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
lean_dec(v_a_957_);
lean_dec_ref(v_a_956_);
lean_dec(v_a_955_);
lean_dec_ref(v_a_954_);
lean_dec(v_a_953_);
lean_dec_ref(v_a_952_);
lean_dec(v_a_951_);
lean_dec_ref(v_a_950_);
return v_res_959_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1(){
_start:
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; 
v___x_971_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_972_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__1));
v___x_973_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__3));
v___x_974_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___boxed), 10, 0);
v___x_975_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_971_, v___x_972_, v___x_973_, v___x_974_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___boxed(lean_object* v_a_976_){
_start:
{
lean_object* v_res_977_; 
v_res_977_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1();
return v_res_977_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0(uint8_t v_suppressElabErrors_984_, lean_object* v_x_985_){
_start:
{
if (lean_obj_tag(v_x_985_) == 1)
{
lean_object* v_pre_986_; 
v_pre_986_ = lean_ctor_get(v_x_985_, 0);
switch(lean_obj_tag(v_pre_986_))
{
case 1:
{
lean_object* v_pre_987_; 
v_pre_987_ = lean_ctor_get(v_pre_986_, 0);
switch(lean_obj_tag(v_pre_987_))
{
case 0:
{
lean_object* v_str_988_; lean_object* v_str_989_; lean_object* v___x_990_; uint8_t v___x_991_; 
v_str_988_ = lean_ctor_get(v_x_985_, 1);
v_str_989_ = lean_ctor_get(v_pre_986_, 1);
v___x_990_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn___closed__9_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_));
v___x_991_ = lean_string_dec_eq(v_str_989_, v___x_990_);
if (v___x_991_ == 0)
{
lean_object* v___x_992_; uint8_t v___x_993_; 
v___x_992_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1___closed__0));
v___x_993_ = lean_string_dec_eq(v_str_989_, v___x_992_);
if (v___x_993_ == 0)
{
return v___x_993_;
}
else
{
lean_object* v___x_994_; uint8_t v___x_995_; 
v___x_994_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__0));
v___x_995_ = lean_string_dec_eq(v_str_988_, v___x_994_);
if (v___x_995_ == 0)
{
return v___x_995_;
}
else
{
return v_suppressElabErrors_984_;
}
}
}
else
{
lean_object* v___x_996_; uint8_t v___x_997_; 
v___x_996_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__1));
v___x_997_ = lean_string_dec_eq(v_str_988_, v___x_996_);
if (v___x_997_ == 0)
{
return v___x_997_;
}
else
{
return v_suppressElabErrors_984_;
}
}
}
case 1:
{
lean_object* v_pre_998_; 
v_pre_998_ = lean_ctor_get(v_pre_987_, 0);
if (lean_obj_tag(v_pre_998_) == 0)
{
lean_object* v_str_999_; lean_object* v_str_1000_; lean_object* v_str_1001_; lean_object* v___x_1002_; uint8_t v___x_1003_; 
v_str_999_ = lean_ctor_get(v_x_985_, 1);
v_str_1000_ = lean_ctor_get(v_pre_986_, 1);
v_str_1001_ = lean_ctor_get(v_pre_987_, 1);
v___x_1002_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__2));
v___x_1003_ = lean_string_dec_eq(v_str_1001_, v___x_1002_);
if (v___x_1003_ == 0)
{
return v___x_1003_;
}
else
{
lean_object* v___x_1004_; uint8_t v___x_1005_; 
v___x_1004_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__3));
v___x_1005_ = lean_string_dec_eq(v_str_1000_, v___x_1004_);
if (v___x_1005_ == 0)
{
return v___x_1005_;
}
else
{
lean_object* v___x_1006_; uint8_t v___x_1007_; 
v___x_1006_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__4));
v___x_1007_ = lean_string_dec_eq(v_str_999_, v___x_1006_);
if (v___x_1007_ == 0)
{
return v___x_1007_;
}
else
{
return v_suppressElabErrors_984_;
}
}
}
}
else
{
uint8_t v___x_1008_; 
v___x_1008_ = 0;
return v___x_1008_;
}
}
default: 
{
uint8_t v___x_1009_; 
v___x_1009_ = 0;
return v___x_1009_;
}
}
}
case 0:
{
lean_object* v_str_1010_; lean_object* v___x_1011_; uint8_t v___x_1012_; 
v_str_1010_ = lean_ctor_get(v_x_985_, 1);
v___x_1011_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___closed__5));
v___x_1012_ = lean_string_dec_eq(v_str_1010_, v___x_1011_);
if (v___x_1012_ == 0)
{
return v___x_1012_;
}
else
{
return v_suppressElabErrors_984_;
}
}
default: 
{
uint8_t v___x_1013_; 
v___x_1013_ = 0;
return v___x_1013_;
}
}
}
else
{
uint8_t v___x_1014_; 
v___x_1014_ = 0;
return v___x_1014_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_1015_, lean_object* v_x_1016_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1017_; uint8_t v_res_1018_; lean_object* v_r_1019_; 
v_suppressElabErrors_boxed_1017_ = lean_unbox(v_suppressElabErrors_1015_);
v_res_1018_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0(v_suppressElabErrors_boxed_1017_, v_x_1016_);
lean_dec(v_x_1016_);
v_r_1019_ = lean_box(v_res_1018_);
return v_r_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_1021_, lean_object* v_msgData_1022_, uint8_t v_severity_1023_, uint8_t v_isSilent_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_){
_start:
{
lean_object* v___y_1031_; lean_object* v___y_1032_; lean_object* v___y_1033_; lean_object* v___y_1034_; uint8_t v___y_1035_; uint8_t v___y_1036_; lean_object* v___y_1037_; lean_object* v_toCold_1038_; lean_object* v___y_1039_; lean_object* v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; uint8_t v___y_1071_; uint8_t v___y_1072_; uint8_t v___y_1073_; lean_object* v___y_1074_; lean_object* v___y_1075_; lean_object* v___y_1095_; uint8_t v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1098_; uint8_t v___y_1099_; uint8_t v___y_1100_; lean_object* v___y_1101_; uint8_t v___y_1105_; uint8_t v___y_1106_; uint8_t v___x_1116_; uint8_t v___y_1118_; uint8_t v___x_1124_; 
v___x_1116_ = 2;
v___x_1124_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1023_, v___x_1116_);
if (v___x_1124_ == 0)
{
v___y_1118_ = v___x_1124_;
goto v___jp_1117_;
}
else
{
uint8_t v___x_1125_; 
lean_inc_ref(v_msgData_1022_);
v___x_1125_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1022_);
if (v___x_1125_ == 0)
{
v___y_1118_ = v___x_1125_;
goto v___jp_1117_;
}
else
{
lean_object* v___x_1126_; lean_object* v___x_1127_; 
lean_dec_ref(v_msgData_1022_);
v___x_1126_ = lean_box(0);
v___x_1127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1126_);
return v___x_1127_;
}
}
v___jp_1030_:
{
lean_object* v_currNamespace_1040_; lean_object* v_openDecls_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v_env_1046_; lean_object* v_nextMacroScope_1047_; lean_object* v_ngen_1048_; lean_object* v_auxDeclNGen_1049_; lean_object* v_traceState_1050_; lean_object* v_cache_1051_; lean_object* v_recordedDeps_1052_; lean_object* v_messages_1053_; lean_object* v_infoState_1054_; lean_object* v_snapshotTasks_1055_; lean_object* v___x_1057_; uint8_t v_isShared_1058_; uint8_t v_isSharedCheck_1066_; 
v_currNamespace_1040_ = lean_ctor_get(v_toCold_1038_, 4);
v_openDecls_1041_ = lean_ctor_get(v_toCold_1038_, 5);
lean_inc(v_openDecls_1041_);
lean_inc(v_currNamespace_1040_);
v___x_1042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1042_, 0, v_currNamespace_1040_);
lean_ctor_set(v___x_1042_, 1, v_openDecls_1041_);
v___x_1043_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1043_, 0, v___x_1042_);
lean_ctor_set(v___x_1043_, 1, v___y_1032_);
lean_inc_ref(v___y_1033_);
lean_inc_ref(v___y_1034_);
v___x_1044_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1044_, 0, v___y_1034_);
lean_ctor_set(v___x_1044_, 1, v___y_1031_);
lean_ctor_set(v___x_1044_, 2, v___y_1037_);
lean_ctor_set(v___x_1044_, 3, v___y_1033_);
lean_ctor_set(v___x_1044_, 4, v___x_1043_);
lean_ctor_set_uint8(v___x_1044_, sizeof(void*)*5, v___y_1036_);
lean_ctor_set_uint8(v___x_1044_, sizeof(void*)*5 + 1, v___y_1035_);
lean_ctor_set_uint8(v___x_1044_, sizeof(void*)*5 + 2, v_isSilent_1024_);
v___x_1045_ = lean_st_ref_take(v___y_1039_);
v_env_1046_ = lean_ctor_get(v___x_1045_, 0);
v_nextMacroScope_1047_ = lean_ctor_get(v___x_1045_, 1);
v_ngen_1048_ = lean_ctor_get(v___x_1045_, 2);
v_auxDeclNGen_1049_ = lean_ctor_get(v___x_1045_, 3);
v_traceState_1050_ = lean_ctor_get(v___x_1045_, 4);
v_cache_1051_ = lean_ctor_get(v___x_1045_, 5);
v_recordedDeps_1052_ = lean_ctor_get(v___x_1045_, 6);
v_messages_1053_ = lean_ctor_get(v___x_1045_, 7);
v_infoState_1054_ = lean_ctor_get(v___x_1045_, 8);
v_snapshotTasks_1055_ = lean_ctor_get(v___x_1045_, 9);
v_isSharedCheck_1066_ = !lean_is_exclusive(v___x_1045_);
if (v_isSharedCheck_1066_ == 0)
{
v___x_1057_ = v___x_1045_;
v_isShared_1058_ = v_isSharedCheck_1066_;
goto v_resetjp_1056_;
}
else
{
lean_inc(v_snapshotTasks_1055_);
lean_inc(v_infoState_1054_);
lean_inc(v_messages_1053_);
lean_inc(v_recordedDeps_1052_);
lean_inc(v_cache_1051_);
lean_inc(v_traceState_1050_);
lean_inc(v_auxDeclNGen_1049_);
lean_inc(v_ngen_1048_);
lean_inc(v_nextMacroScope_1047_);
lean_inc(v_env_1046_);
lean_dec(v___x_1045_);
v___x_1057_ = lean_box(0);
v_isShared_1058_ = v_isSharedCheck_1066_;
goto v_resetjp_1056_;
}
v_resetjp_1056_:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1062_; 
v___x_1059_ = lean_box(0);
v___x_1060_ = l_Lean_MessageLog_add(v___x_1044_, v_messages_1053_);
if (v_isShared_1058_ == 0)
{
lean_ctor_set(v___x_1057_, 7, v___x_1060_);
v___x_1062_ = v___x_1057_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v_env_1046_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v_nextMacroScope_1047_);
lean_ctor_set(v_reuseFailAlloc_1065_, 2, v_ngen_1048_);
lean_ctor_set(v_reuseFailAlloc_1065_, 3, v_auxDeclNGen_1049_);
lean_ctor_set(v_reuseFailAlloc_1065_, 4, v_traceState_1050_);
lean_ctor_set(v_reuseFailAlloc_1065_, 5, v_cache_1051_);
lean_ctor_set(v_reuseFailAlloc_1065_, 6, v_recordedDeps_1052_);
lean_ctor_set(v_reuseFailAlloc_1065_, 7, v___x_1060_);
lean_ctor_set(v_reuseFailAlloc_1065_, 8, v_infoState_1054_);
lean_ctor_set(v_reuseFailAlloc_1065_, 9, v_snapshotTasks_1055_);
v___x_1062_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1063_ = lean_st_ref_put(v___y_1039_, v___x_1062_);
v___x_1064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1059_);
return v___x_1064_;
}
}
}
v___jp_1067_:
{
lean_object* v_fileName_1076_; lean_object* v_fileMap_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v_a_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1093_; 
v_fileName_1076_ = lean_ctor_get(v___y_1074_, 0);
v_fileMap_1077_ = lean_ctor_get(v___y_1074_, 1);
v___x_1078_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1022_);
v___x_1079_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1_spec__1(v___x_1078_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_);
v_a_1080_ = lean_ctor_get(v___x_1079_, 0);
v_isSharedCheck_1093_ = !lean_is_exclusive(v___x_1079_);
if (v_isSharedCheck_1093_ == 0)
{
v___x_1082_ = v___x_1079_;
v_isShared_1083_ = v_isSharedCheck_1093_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_a_1080_);
lean_dec(v___x_1079_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1093_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
lean_inc_ref_n(v_fileMap_1077_, 2);
v___x_1084_ = l_Lean_FileMap_toPosition(v_fileMap_1077_, v___y_1070_);
lean_dec(v___y_1070_);
v___x_1085_ = l_Lean_FileMap_toPosition(v_fileMap_1077_, v___y_1075_);
lean_dec(v___y_1075_);
v___x_1086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1086_, 0, v___x_1085_);
v___x_1087_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___closed__0));
if (v___y_1071_ == 0)
{
lean_del_object(v___x_1082_);
lean_dec_ref(v___y_1068_);
v___y_1031_ = v___x_1084_;
v___y_1032_ = v_a_1080_;
v___y_1033_ = v___x_1087_;
v___y_1034_ = v_fileName_1076_;
v___y_1035_ = v___y_1072_;
v___y_1036_ = v___y_1073_;
v___y_1037_ = v___x_1086_;
v_toCold_1038_ = v___y_1069_;
v___y_1039_ = v___y_1028_;
goto v___jp_1030_;
}
else
{
uint8_t v___x_1088_; 
lean_inc(v_a_1080_);
v___x_1088_ = l_Lean_MessageData_hasTag(v___y_1068_, v_a_1080_);
if (v___x_1088_ == 0)
{
lean_object* v___x_1089_; lean_object* v___x_1091_; 
lean_dec_ref_known(v___x_1086_, 1);
lean_dec_ref(v___x_1084_);
lean_dec(v_a_1080_);
v___x_1089_ = lean_box(0);
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 0, v___x_1089_);
v___x_1091_ = v___x_1082_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v___x_1089_);
v___x_1091_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
return v___x_1091_;
}
}
else
{
lean_del_object(v___x_1082_);
v___y_1031_ = v___x_1084_;
v___y_1032_ = v_a_1080_;
v___y_1033_ = v___x_1087_;
v___y_1034_ = v_fileName_1076_;
v___y_1035_ = v___y_1072_;
v___y_1036_ = v___y_1073_;
v___y_1037_ = v___x_1086_;
v_toCold_1038_ = v___y_1069_;
v___y_1039_ = v___y_1028_;
goto v___jp_1030_;
}
}
}
}
v___jp_1094_:
{
lean_object* v___x_1102_; 
v___x_1102_ = l_Lean_Syntax_getTailPos_x3f(v___y_1098_, v___y_1100_);
lean_dec(v___y_1098_);
if (!lean_is_scalar(v___x_1102_))
{
lean_object* v_val_1103_; 
v_val_1103_ = lean_ctor_get(v___x_1102_, 0);
lean_inc(v_val_1103_);
lean_dec_ref_known(v___x_1102_, 1);
v___y_1068_ = v___y_1095_;
v___y_1069_ = v___y_1097_;
v___y_1070_ = v___y_1101_;
v___y_1071_ = v___y_1096_;
v___y_1072_ = v___y_1099_;
v___y_1073_ = v___y_1100_;
v___y_1074_ = v___y_1097_;
v___y_1075_ = v_val_1103_;
goto v___jp_1067_;
}
else
{
lean_inc(v___y_1101_);
v___y_1068_ = v___y_1095_;
v___y_1069_ = v___y_1097_;
v___y_1070_ = v___y_1101_;
v___y_1071_ = v___y_1096_;
v___y_1072_ = v___y_1099_;
v___y_1073_ = v___y_1100_;
v___y_1074_ = v___y_1097_;
v___y_1075_ = v___y_1101_;
goto v___jp_1067_;
}
}
v___jp_1104_:
{
lean_object* v_toCold_1107_; lean_object* v_ref_1108_; uint8_t v_suppressElabErrors_1109_; lean_object* v___x_1110_; lean_object* v___f_1111_; lean_object* v_ref_1112_; lean_object* v___x_1113_; 
v_toCold_1107_ = lean_ctor_get(v___y_1027_, 0);
v_ref_1108_ = lean_ctor_get(v___y_1027_, 2);
v_suppressElabErrors_1109_ = lean_ctor_get_uint8(v___y_1027_, sizeof(void*)*3 + 2);
v___x_1110_ = lean_box(v_suppressElabErrors_1109_);
v___f_1111_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1111_, 0, v___x_1110_);
v_ref_1112_ = l_Lean_replaceRef(v_ref_1021_, v_ref_1108_);
v___x_1113_ = l_Lean_Syntax_getPos_x3f(v_ref_1112_, v___y_1105_);
if (!lean_is_scalar(v___x_1113_))
{
lean_object* v_val_1115_; 
v_val_1115_ = lean_ctor_get(v___x_1113_, 0);
lean_inc(v_val_1115_);
lean_dec_ref_known(v___x_1113_, 1);
v___y_1095_ = v___f_1111_;
v___y_1096_ = v_suppressElabErrors_1109_;
v___y_1097_ = v_toCold_1107_;
v___y_1098_ = v_ref_1112_;
v___y_1099_ = v___y_1106_;
v___y_1100_ = v___y_1105_;
v___y_1101_ = v_val_1115_;
goto v___jp_1094_;
}
else
{
lean_object* v___x_1114_; 
v___x_1114_ = lean_unsigned_to_nat(0u);
v___y_1095_ = v___f_1111_;
v___y_1096_ = v_suppressElabErrors_1109_;
v___y_1097_ = v_toCold_1107_;
v___y_1098_ = v_ref_1112_;
v___y_1099_ = v___y_1106_;
v___y_1100_ = v___y_1105_;
v___y_1101_ = v___x_1114_;
goto v___jp_1094_;
}
}
v___jp_1117_:
{
uint8_t v___x_1119_; uint8_t v___x_1120_; 
v___x_1119_ = 1;
v___x_1120_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1023_, v___x_1119_);
if (v___x_1120_ == 0)
{
v___y_1105_ = v___y_1118_;
v___y_1106_ = v_severity_1023_;
goto v___jp_1104_;
}
else
{
lean_object* v___x_1121_; lean_object* v___x_1122_; uint8_t v___x_1123_; 
v___x_1121_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1027_);
v___x_1122_ = l_Lean_warningAsError;
v___x_1123_ = l_Lean_Option_get___at___00Lean_Elab_RawTerm_rawStxParser_spec__0(v___x_1121_, v___x_1122_);
lean_dec_ref(v___x_1121_);
if (v___x_1123_ == 0)
{
v___y_1105_ = v___y_1118_;
v___y_1106_ = v_severity_1023_;
goto v___jp_1104_;
}
else
{
v___y_1105_ = v___y_1118_;
v___y_1106_ = v___x_1116_;
goto v___jp_1104_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_1128_, lean_object* v_msgData_1129_, lean_object* v_severity_1130_, lean_object* v_isSilent_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_){
_start:
{
uint8_t v_severity_boxed_1137_; uint8_t v_isSilent_boxed_1138_; lean_object* v_res_1139_; 
v_severity_boxed_1137_ = lean_unbox(v_severity_1130_);
v_isSilent_boxed_1138_ = lean_unbox(v_isSilent_1131_);
v_res_1139_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg(v_ref_1128_, v_msgData_1129_, v_severity_boxed_1137_, v_isSilent_boxed_1138_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_);
lean_dec(v___y_1135_);
lean_dec_ref(v___y_1134_);
lean_dec(v___y_1133_);
lean_dec_ref(v___y_1132_);
lean_dec(v_ref_1128_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0(lean_object* v_msgData_1140_, uint8_t v_severity_1141_, uint8_t v_isSilent_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_){
_start:
{
lean_object* v_ref_1150_; lean_object* v___x_1151_; 
v_ref_1150_ = lean_ctor_get(v___y_1147_, 2);
v___x_1151_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg(v_ref_1150_, v_msgData_1140_, v_severity_1141_, v_isSilent_1142_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_);
return v___x_1151_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0___boxed(lean_object* v_msgData_1152_, lean_object* v_severity_1153_, lean_object* v_isSilent_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_){
_start:
{
uint8_t v_severity_boxed_1162_; uint8_t v_isSilent_boxed_1163_; lean_object* v_res_1164_; 
v_severity_boxed_1162_ = lean_unbox(v_severity_1153_);
v_isSilent_boxed_1163_ = lean_unbox(v_isSilent_1154_);
v_res_1164_ = l_Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0(v_msgData_1152_, v_severity_boxed_1162_, v_isSilent_boxed_1163_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_);
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
return v_res_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0(lean_object* v_msgData_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
uint8_t v___x_1173_; uint8_t v___x_1174_; lean_object* v___x_1175_; 
v___x_1173_ = 0;
v___x_1174_ = 0;
v___x_1175_ = l_Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0(v_msgData_1165_, v___x_1173_, v___x_1174_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0___boxed(lean_object* v_msgData_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_){
_start:
{
lean_object* v_res_1184_; 
v_res_1184_ = l_Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0(v_msgData_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_);
lean_dec(v___y_1182_);
lean_dec_ref(v___y_1181_);
lean_dec(v___y_1180_);
lean_dec_ref(v___y_1179_);
lean_dec(v___y_1178_);
lean_dec_ref(v___y_1177_);
return v_res_1184_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1185_; 
v___x_1185_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1185_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1186_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0);
v___x_1187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1186_);
return v___x_1187_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2(void){
_start:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; 
v___x_1188_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1);
v___x_1189_ = lean_unsigned_to_nat(0u);
v___x_1190_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1190_, 0, v___x_1189_);
lean_ctor_set(v___x_1190_, 1, v___x_1189_);
lean_ctor_set(v___x_1190_, 2, v___x_1189_);
lean_ctor_set(v___x_1190_, 3, v___x_1189_);
lean_ctor_set(v___x_1190_, 4, v___x_1188_);
lean_ctor_set(v___x_1190_, 5, v___x_1188_);
lean_ctor_set(v___x_1190_, 6, v___x_1188_);
lean_ctor_set(v___x_1190_, 7, v___x_1188_);
lean_ctor_set(v___x_1190_, 8, v___x_1188_);
lean_ctor_set(v___x_1190_, 9, v___x_1188_);
lean_ctor_set(v___x_1190_, 10, v___x_1188_);
return v___x_1190_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; 
v___x_1191_ = lean_unsigned_to_nat(32u);
v___x_1192_ = lean_mk_empty_array_with_capacity(v___x_1191_);
v___x_1193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1193_, 0, v___x_1192_);
return v___x_1193_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4(void){
_start:
{
size_t v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; 
v___x_1194_ = ((size_t)5ULL);
v___x_1195_ = lean_unsigned_to_nat(0u);
v___x_1196_ = lean_unsigned_to_nat(32u);
v___x_1197_ = lean_mk_empty_array_with_capacity(v___x_1196_);
v___x_1198_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3);
v___x_1199_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1199_, 0, v___x_1198_);
lean_ctor_set(v___x_1199_, 1, v___x_1197_);
lean_ctor_set(v___x_1199_, 2, v___x_1195_);
lean_ctor_set(v___x_1199_, 3, v___x_1195_);
lean_ctor_set_usize(v___x_1199_, 4, v___x_1194_);
return v___x_1199_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5(void){
_start:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
v___x_1200_ = lean_box(1);
v___x_1201_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4);
v___x_1202_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1);
v___x_1203_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1203_, 0, v___x_1202_);
lean_ctor_set(v___x_1203_, 1, v___x_1201_);
lean_ctor_set(v___x_1203_, 2, v___x_1200_);
return v___x_1203_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7(void){
_start:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; 
v___x_1205_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__6));
v___x_1206_ = l_Lean_stringToMessageData(v___x_1205_);
return v___x_1206_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9(void){
_start:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__8));
v___x_1209_ = l_Lean_stringToMessageData(v___x_1208_);
return v___x_1209_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11(void){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__10));
v___x_1212_ = l_Lean_stringToMessageData(v___x_1211_);
return v___x_1212_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13(void){
_start:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1214_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__12));
v___x_1215_ = l_Lean_stringToMessageData(v___x_1214_);
return v___x_1215_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15(void){
_start:
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1217_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__14));
v___x_1218_ = l_Lean_stringToMessageData(v___x_1217_);
return v___x_1218_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17(void){
_start:
{
lean_object* v___x_1220_; lean_object* v___x_1221_; 
v___x_1220_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__16));
v___x_1221_ = l_Lean_stringToMessageData(v___x_1220_);
return v___x_1221_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19(void){
_start:
{
lean_object* v___x_1223_; lean_object* v___x_1224_; 
v___x_1223_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__18));
v___x_1224_ = l_Lean_stringToMessageData(v___x_1223_);
return v___x_1224_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21(void){
_start:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1226_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__20));
v___x_1227_ = l_Lean_stringToMessageData(v___x_1226_);
return v___x_1227_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23(void){
_start:
{
lean_object* v___x_1229_; lean_object* v___x_1230_; 
v___x_1229_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__22));
v___x_1230_ = l_Lean_stringToMessageData(v___x_1229_);
return v___x_1230_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25(void){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1232_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__24));
v___x_1233_ = l_Lean_stringToMessageData(v___x_1232_);
return v___x_1233_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27(void){
_start:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1235_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__26));
v___x_1236_ = l_Lean_stringToMessageData(v___x_1235_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(lean_object* v_msg_1237_, lean_object* v_declHint_1238_, lean_object* v___y_1239_){
_start:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v_env_1243_; uint8_t v___x_1244_; 
v___x_1241_ = lean_box(0);
v___x_1242_ = lean_st_ref_get(v___y_1239_);
v_env_1243_ = lean_ctor_get(v___x_1242_, 0);
lean_inc_ref(v_env_1243_);
lean_dec(v___x_1242_);
v___x_1244_ = l_Lean_Name_isAnonymous(v_declHint_1238_);
if (v___x_1244_ == 0)
{
uint8_t v_isExporting_1245_; 
v_isExporting_1245_ = lean_ctor_get_uint8(v_env_1243_, sizeof(void*)*13);
if (v_isExporting_1245_ == 0)
{
lean_object* v___x_1246_; 
lean_dec_ref(v_env_1243_);
lean_dec(v_declHint_1238_);
v___x_1246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1246_, 0, v_msg_1237_);
return v___x_1246_;
}
else
{
lean_object* v___x_1247_; uint8_t v___x_1248_; 
lean_inc_ref(v_env_1243_);
v___x_1247_ = l_Lean_Environment_setExporting(v_env_1243_, v___x_1244_);
v___x_1248_ = l_Lean_Environment_contains(v___x_1247_, v_declHint_1238_, v_isExporting_1245_);
if (v___x_1248_ == 0)
{
lean_object* v___x_1249_; 
lean_dec_ref(v___x_1247_);
lean_dec_ref(v_env_1243_);
lean_dec(v_declHint_1238_);
v___x_1249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1249_, 0, v_msg_1237_);
return v___x_1249_;
}
else
{
lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v_c_1255_; lean_object* v___x_1256_; 
v___x_1250_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2);
v___x_1251_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5);
v___x_1252_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1247_);
v___x_1253_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1247_);
lean_ctor_set(v___x_1253_, 1, v___x_1250_);
lean_ctor_set(v___x_1253_, 2, v___x_1251_);
lean_ctor_set(v___x_1253_, 3, v___x_1252_);
lean_inc(v_declHint_1238_);
v___x_1254_ = l_Lean_MessageData_ofConstName(v_declHint_1238_, v___x_1244_);
v_c_1255_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_1255_, 0, v___x_1253_);
lean_ctor_set(v_c_1255_, 1, v___x_1254_);
v___x_1256_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1247_, v_declHint_1238_);
lean_dec_ref(v___x_1247_);
if (!lean_is_scalar(v___x_1256_))
{
lean_object* v_val_1264_; lean_object* v___x_1266_; uint8_t v_isShared_1267_; uint8_t v_isSharedCheck_1317_; 
v_val_1264_ = lean_ctor_get(v___x_1256_, 0);
v_isSharedCheck_1317_ = !lean_is_exclusive(v___x_1256_);
if (v_isSharedCheck_1317_ == 0)
{
v___x_1266_ = v___x_1256_;
v_isShared_1267_ = v_isSharedCheck_1317_;
goto v_resetjp_1265_;
}
else
{
lean_inc(v_val_1264_);
lean_dec(v___x_1256_);
v___x_1266_ = lean_box(0);
v_isShared_1267_ = v_isSharedCheck_1317_;
goto v_resetjp_1265_;
}
v_resetjp_1265_:
{
lean_object* v___x_1268_; lean_object* v_modules_1269_; lean_object* v_moduleNames_1270_; lean_object* v_mod_1271_; uint8_t v___x_1286_; 
v___x_1268_ = l_Lean_Environment_header(v_env_1243_);
lean_dec_ref(v_env_1243_);
v_modules_1269_ = lean_ctor_get(v___x_1268_, 3);
lean_inc_ref(v_modules_1269_);
v_moduleNames_1270_ = lean_ctor_get(v___x_1268_, 4);
lean_inc_ref(v_moduleNames_1270_);
lean_dec_ref(v___x_1268_);
v_mod_1271_ = lean_array_get(v___x_1241_, v_moduleNames_1270_, v_val_1264_);
lean_dec_ref(v_moduleNames_1270_);
v___x_1286_ = l_Lean_isPrivateName(v_declHint_1238_);
lean_dec(v_declHint_1238_);
if (v___x_1286_ == 0)
{
lean_object* v___x_1287_; uint8_t v___x_1288_; 
v___x_1287_ = lean_array_get_size(v_modules_1269_);
v___x_1288_ = lean_nat_dec_lt(v_val_1264_, v___x_1287_);
if (v___x_1288_ == 0)
{
lean_dec_ref(v_modules_1269_);
lean_dec(v_val_1264_);
goto v___jp_1272_;
}
else
{
lean_object* v___x_1289_; lean_object* v_toImport_1290_; uint8_t v_isExported_1291_; 
v___x_1289_ = lean_array_fget(v_modules_1269_, v_val_1264_);
lean_dec(v_val_1264_);
lean_dec_ref(v_modules_1269_);
v_toImport_1290_ = lean_ctor_get(v___x_1289_, 0);
lean_inc_ref(v_toImport_1290_);
lean_dec(v___x_1289_);
v_isExported_1291_ = lean_ctor_get_uint8(v_toImport_1290_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1290_);
if (v_isExported_1291_ == 0)
{
goto v___jp_1272_;
}
else
{
lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; 
lean_del_object(v___x_1266_);
v___x_1292_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17);
v___x_1293_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1292_);
lean_ctor_set(v___x_1293_, 1, v_c_1255_);
v___x_1294_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19);
v___x_1295_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1293_);
lean_ctor_set(v___x_1295_, 1, v___x_1294_);
v___x_1296_ = l_Lean_MessageData_ofName(v_mod_1271_);
lean_inc_ref(v___x_1296_);
v___x_1297_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1295_);
lean_ctor_set(v___x_1297_, 1, v___x_1296_);
v___x_1298_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21);
v___x_1299_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1299_, 0, v___x_1297_);
lean_ctor_set(v___x_1299_, 1, v___x_1298_);
v___x_1300_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1300_, 0, v___x_1299_);
lean_ctor_set(v___x_1300_, 1, v___x_1296_);
v___x_1301_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23);
v___x_1302_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1302_, 0, v___x_1300_);
lean_ctor_set(v___x_1302_, 1, v___x_1301_);
v___x_1303_ = l_Lean_MessageData_note(v___x_1302_);
v___x_1304_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1304_, 0, v_msg_1237_);
lean_ctor_set(v___x_1304_, 1, v___x_1303_);
v___x_1305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1304_);
return v___x_1305_;
}
}
}
else
{
lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
lean_dec_ref(v_modules_1269_);
lean_del_object(v___x_1266_);
lean_dec(v_val_1264_);
v___x_1306_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7);
v___x_1307_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1307_, 0, v___x_1306_);
lean_ctor_set(v___x_1307_, 1, v_c_1255_);
v___x_1308_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25);
v___x_1309_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1309_, 0, v___x_1307_);
lean_ctor_set(v___x_1309_, 1, v___x_1308_);
v___x_1310_ = l_Lean_MessageData_ofName(v_mod_1271_);
v___x_1311_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1311_, 0, v___x_1309_);
lean_ctor_set(v___x_1311_, 1, v___x_1310_);
v___x_1312_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27);
v___x_1313_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1313_, 0, v___x_1311_);
lean_ctor_set(v___x_1313_, 1, v___x_1312_);
v___x_1314_ = l_Lean_MessageData_note(v___x_1313_);
v___x_1315_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1315_, 0, v_msg_1237_);
lean_ctor_set(v___x_1315_, 1, v___x_1314_);
v___x_1316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1316_, 0, v___x_1315_);
return v___x_1316_;
}
v___jp_1272_:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1284_; 
v___x_1273_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11);
v___x_1274_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1273_);
lean_ctor_set(v___x_1274_, 1, v_c_1255_);
v___x_1275_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13);
v___x_1276_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1276_, 0, v___x_1274_);
lean_ctor_set(v___x_1276_, 1, v___x_1275_);
v___x_1277_ = l_Lean_MessageData_ofName(v_mod_1271_);
v___x_1278_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1276_);
lean_ctor_set(v___x_1278_, 1, v___x_1277_);
v___x_1279_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15);
v___x_1280_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1278_);
lean_ctor_set(v___x_1280_, 1, v___x_1279_);
v___x_1281_ = l_Lean_MessageData_note(v___x_1280_);
v___x_1282_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1282_, 0, v_msg_1237_);
lean_ctor_set(v___x_1282_, 1, v___x_1281_);
if (v_isShared_1267_ == 0)
{
lean_ctor_set_tag(v___x_1266_, 0);
lean_ctor_set(v___x_1266_, 0, v___x_1282_);
v___x_1284_ = v___x_1266_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v___x_1282_);
v___x_1284_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
return v___x_1284_;
}
}
}
}
else
{
lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; 
lean_dec_ref(v_env_1243_);
lean_dec(v_declHint_1238_);
v___x_1257_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7);
v___x_1258_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1258_, 0, v___x_1257_);
lean_ctor_set(v___x_1258_, 1, v_c_1255_);
v___x_1259_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9);
v___x_1260_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1260_, 0, v___x_1258_);
lean_ctor_set(v___x_1260_, 1, v___x_1259_);
v___x_1261_ = l_Lean_MessageData_note(v___x_1260_);
v___x_1262_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1262_, 0, v_msg_1237_);
lean_ctor_set(v___x_1262_, 1, v___x_1261_);
v___x_1263_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1263_, 0, v___x_1262_);
return v___x_1263_;
}
}
}
}
else
{
lean_object* v___x_1318_; 
lean_dec_ref(v_env_1243_);
lean_dec(v_declHint_1238_);
v___x_1318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1318_, 0, v_msg_1237_);
return v___x_1318_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___boxed(lean_object* v_msg_1319_, lean_object* v_declHint_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_){
_start:
{
lean_object* v_res_1323_; 
v_res_1323_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_1319_, v_declHint_1320_, v___y_1321_);
lean_dec(v___y_1321_);
return v_res_1323_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6(lean_object* v_msg_1324_, lean_object* v_declHint_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_){
_start:
{
lean_object* v___x_1333_; lean_object* v_a_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1343_; 
v___x_1333_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_1324_, v_declHint_1325_, v___y_1331_);
v_a_1334_ = lean_ctor_get(v___x_1333_, 0);
v_isSharedCheck_1343_ = !lean_is_exclusive(v___x_1333_);
if (v_isSharedCheck_1343_ == 0)
{
v___x_1336_ = v___x_1333_;
v_isShared_1337_ = v_isSharedCheck_1343_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_a_1334_);
lean_dec(v___x_1333_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1343_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1341_; 
v___x_1338_ = l_Lean_unknownIdentifierMessageTag;
v___x_1339_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1338_);
lean_ctor_set(v___x_1339_, 1, v_a_1334_);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 0, v___x_1339_);
v___x_1341_ = v___x_1336_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v___x_1339_);
v___x_1341_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
return v___x_1341_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6___boxed(lean_object* v_msg_1344_, lean_object* v_declHint_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_){
_start:
{
lean_object* v_res_1353_; 
v_res_1353_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6(v_msg_1344_, v_declHint_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_);
lean_dec(v___y_1351_);
lean_dec_ref(v___y_1350_);
lean_dec(v___y_1349_);
lean_dec_ref(v___y_1348_);
lean_dec(v___y_1347_);
lean_dec_ref(v___y_1346_);
return v_res_1353_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg(lean_object* v_ref_1354_, lean_object* v_msg_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
lean_object* v_toCold_1363_; lean_object* v_currRecDepth_1364_; lean_object* v_ref_1365_; uint16_t v_optionFlags_1366_; uint8_t v_suppressElabErrors_1367_; uint8_t v_checkDeprecated_1368_; uint8_t v_isRecordingDeps_1369_; lean_object* v_ref_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; 
v_toCold_1363_ = lean_ctor_get(v___y_1360_, 0);
v_currRecDepth_1364_ = lean_ctor_get(v___y_1360_, 1);
v_ref_1365_ = lean_ctor_get(v___y_1360_, 2);
v_optionFlags_1366_ = lean_ctor_get_uint16(v___y_1360_, sizeof(void*)*3);
v_suppressElabErrors_1367_ = lean_ctor_get_uint8(v___y_1360_, sizeof(void*)*3 + 2);
v_checkDeprecated_1368_ = lean_ctor_get_uint8(v___y_1360_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1369_ = lean_ctor_get_uint8(v___y_1360_, sizeof(void*)*3 + 4);
v_ref_1370_ = l_Lean_replaceRef(v_ref_1354_, v_ref_1365_);
lean_inc(v_currRecDepth_1364_);
lean_inc_ref(v_toCold_1363_);
v___x_1371_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1371_, 0, v_toCold_1363_);
lean_ctor_set(v___x_1371_, 1, v_currRecDepth_1364_);
lean_ctor_set(v___x_1371_, 2, v_ref_1370_);
lean_ctor_set_uint16(v___x_1371_, sizeof(void*)*3, v_optionFlags_1366_);
lean_ctor_set_uint8(v___x_1371_, sizeof(void*)*3 + 2, v_suppressElabErrors_1367_);
lean_ctor_set_uint8(v___x_1371_, sizeof(void*)*3 + 3, v_checkDeprecated_1368_);
lean_ctor_set_uint8(v___x_1371_, sizeof(void*)*3 + 4, v_isRecordingDeps_1369_);
v___x_1372_ = l_Lean_throwError___at___00Lean_Elab_RawTerm_rawStxParser_spec__1___redArg(v_msg_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___x_1371_, v___y_1361_);
lean_dec_ref_known(v___x_1371_, 3);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg___boxed(lean_object* v_ref_1373_, lean_object* v_msg_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_){
_start:
{
lean_object* v_res_1382_; 
v_res_1382_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg(v_ref_1373_, v_msg_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_);
lean_dec(v___y_1380_);
lean_dec_ref(v___y_1379_);
lean_dec(v___y_1378_);
lean_dec_ref(v___y_1377_);
lean_dec(v___y_1376_);
lean_dec_ref(v___y_1375_);
lean_dec(v_ref_1373_);
return v_res_1382_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_ref_1383_, lean_object* v_msg_1384_, lean_object* v_declHint_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_){
_start:
{
lean_object* v___x_1393_; lean_object* v_a_1394_; lean_object* v___x_1395_; 
v___x_1393_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6(v_msg_1384_, v_declHint_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_);
v_a_1394_ = lean_ctor_get(v___x_1393_, 0);
lean_inc(v_a_1394_);
lean_dec_ref(v___x_1393_);
v___x_1395_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg(v_ref_1383_, v_a_1394_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_);
return v___x_1395_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg___boxed(lean_object* v_ref_1396_, lean_object* v_msg_1397_, lean_object* v_declHint_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
lean_object* v_res_1406_; 
v_res_1406_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg(v_ref_1396_, v_msg_1397_, v_declHint_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_);
lean_dec(v___y_1404_);
lean_dec_ref(v___y_1403_);
lean_dec(v___y_1402_);
lean_dec_ref(v___y_1401_);
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v_ref_1396_);
return v_res_1406_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_1408_; lean_object* v___x_1409_; 
v___x_1408_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__0));
v___x_1409_ = l_Lean_stringToMessageData(v___x_1408_);
return v___x_1409_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1411_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__2));
v___x_1412_ = l_Lean_stringToMessageData(v___x_1411_);
return v___x_1412_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg(lean_object* v_ref_1413_, lean_object* v_constName_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_){
_start:
{
lean_object* v___x_1422_; uint8_t v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1422_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__1);
v___x_1423_ = 0;
lean_inc(v_constName_1414_);
v___x_1424_ = l_Lean_MessageData_ofConstName(v_constName_1414_, v___x_1423_);
v___x_1425_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1422_);
lean_ctor_set(v___x_1425_, 1, v___x_1424_);
v___x_1426_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___closed__3);
v___x_1427_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1427_, 0, v___x_1425_);
lean_ctor_set(v___x_1427_, 1, v___x_1426_);
v___x_1428_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg(v_ref_1413_, v___x_1427_, v_constName_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_);
return v___x_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_ref_1429_, lean_object* v_constName_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_){
_start:
{
lean_object* v_res_1438_; 
v_res_1438_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg(v_ref_1429_, v_constName_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec(v___y_1432_);
lean_dec_ref(v___y_1431_);
lean_dec(v_ref_1429_);
return v_res_1438_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg(lean_object* v_constName_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_){
_start:
{
lean_object* v_ref_1447_; lean_object* v___x_1448_; 
v_ref_1447_ = lean_ctor_get(v___y_1444_, 2);
v___x_1448_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg(v_ref_1447_, v_constName_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg___boxed(lean_object* v_constName_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_){
_start:
{
lean_object* v_res_1457_; 
v_res_1457_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg(v_constName_1449_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_);
lean_dec(v___y_1455_);
lean_dec_ref(v___y_1454_);
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
lean_dec(v___y_1451_);
lean_dec_ref(v___y_1450_);
return v_res_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1(lean_object* v_constName_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_){
_start:
{
lean_object* v___x_1466_; lean_object* v_env_1467_; uint8_t v___x_1468_; lean_object* v___x_1469_; 
v___x_1466_ = lean_st_ref_get(v___y_1464_);
v_env_1467_ = lean_ctor_get(v___x_1466_, 0);
lean_inc_ref(v_env_1467_);
lean_dec(v___x_1466_);
v___x_1468_ = 0;
v___x_1469_ = l_Lean_Environment_find_x3f(v_env_1467_, v_constName_1458_, v___x_1468_);
lean_dec_ref(v_env_1467_);
if (!lean_is_scalar(v___x_1469_))
{
lean_object* v_val_1471_; lean_object* v___x_1473_; uint8_t v_isShared_1474_; uint8_t v_isSharedCheck_1478_; 
lean_dec(v_constName_1458_);
v_val_1471_ = lean_ctor_get(v___x_1469_, 0);
v_isSharedCheck_1478_ = !lean_is_exclusive(v___x_1469_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1473_ = v___x_1469_;
v_isShared_1474_ = v_isSharedCheck_1478_;
goto v_resetjp_1472_;
}
else
{
lean_inc(v_val_1471_);
lean_dec(v___x_1469_);
v___x_1473_ = lean_box(0);
v_isShared_1474_ = v_isSharedCheck_1478_;
goto v_resetjp_1472_;
}
v_resetjp_1472_:
{
lean_object* v___x_1476_; 
if (v_isShared_1474_ == 0)
{
lean_ctor_set_tag(v___x_1473_, 0);
v___x_1476_ = v___x_1473_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v_val_1471_);
v___x_1476_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
return v___x_1476_;
}
}
}
else
{
lean_object* v___x_1470_; 
v___x_1470_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg(v_constName_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_);
return v___x_1470_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1___boxed(lean_object* v_constName_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_){
_start:
{
lean_object* v_res_1487_; 
v_res_1487_ = l_Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1(v_constName_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_);
lean_dec(v___y_1485_);
lean_dec_ref(v___y_1484_);
lean_dec(v___y_1483_);
lean_dec_ref(v___y_1482_);
lean_dec(v___y_1481_);
lean_dec_ref(v___y_1480_);
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0(lean_object* v___x_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_){
_start:
{
lean_object* v_msg_1499_; lean_object* v___x_1503_; 
v___x_1503_ = l_Lean_realizeGlobalConstNoOverload(v___x_1490_, v___y_1495_, v___y_1496_);
if (lean_ptr_tag(v___x_1503_) == 0)
{
lean_object* v_a_1504_; lean_object* v___x_1505_; 
v_a_1504_ = lean_ctor_get(v___x_1503_, 0);
lean_inc(v_a_1504_);
lean_dec_ref_known(v___x_1503_, 1);
v___x_1505_ = l_Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1(v_a_1504_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_);
if (lean_ptr_tag(v___x_1505_) == 0)
{
lean_object* v_a_1506_; lean_object* v___x_1507_; uint8_t v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; 
v_a_1506_ = lean_ctor_get(v___x_1505_, 0);
lean_inc(v_a_1506_);
lean_dec_ref_known(v___x_1505_, 1);
v___x_1507_ = l_Lean_ConstantInfo_type(v_a_1506_);
v___x_1508_ = 1;
v___x_1509_ = lean_unsigned_to_nat(0u);
v___x_1510_ = l_Lean_Elab_RawTerm_Delab_exprToRaw(v___x_1507_, v___x_1508_, v___x_1509_, v___x_1508_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_);
if (lean_ptr_tag(v___x_1510_) == 0)
{
lean_object* v_a_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; 
v_a_1511_ = lean_ctor_get(v___x_1510_, 0);
lean_inc(v_a_1511_);
lean_dec_ref_known(v___x_1510_, 1);
v___x_1512_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__0));
v___x_1513_ = lean_string_append(v___x_1512_, v_a_1511_);
lean_dec(v_a_1511_);
v___x_1514_ = l_Lean_ConstantInfo_value_x3f(v_a_1506_, v___x_1508_);
if (lean_obj_tag(v___x_1514_) == 1)
{
lean_object* v_val_1515_; lean_object* v___x_1516_; 
v_val_1515_ = lean_ctor_get(v___x_1514_, 0);
lean_inc(v_val_1515_);
lean_dec_ref_known(v___x_1514_, 1);
v___x_1516_ = l_Lean_Elab_RawTerm_Delab_exprToRaw(v_val_1515_, v___x_1508_, v___x_1509_, v___x_1508_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_);
if (lean_ptr_tag(v___x_1516_) == 0)
{
lean_object* v_a_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; 
v_a_1517_ = lean_ctor_get(v___x_1516_, 0);
lean_inc(v_a_1517_);
lean_dec_ref_known(v___x_1516_, 1);
v___x_1518_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___closed__1));
v___x_1519_ = lean_string_append(v___x_1513_, v___x_1518_);
v___x_1520_ = lean_string_append(v___x_1519_, v_a_1517_);
lean_dec(v_a_1517_);
v_msg_1499_ = v___x_1520_;
goto v___jp_1498_;
}
else
{
lean_object* v_a_1521_; lean_object* v___x_1523_; uint8_t v_isShared_1524_; uint8_t v_isSharedCheck_1528_; 
lean_dec_ref(v___x_1513_);
v_a_1521_ = lean_ctor_get(v___x_1516_, 0);
v_isSharedCheck_1528_ = !lean_is_exclusive(v___x_1516_);
if (v_isSharedCheck_1528_ == 0)
{
v___x_1523_ = v___x_1516_;
v_isShared_1524_ = v_isSharedCheck_1528_;
goto v_resetjp_1522_;
}
else
{
lean_inc(v_a_1521_);
lean_dec(v___x_1516_);
v___x_1523_ = lean_box(0);
v_isShared_1524_ = v_isSharedCheck_1528_;
goto v_resetjp_1522_;
}
v_resetjp_1522_:
{
lean_object* v___x_1526_; 
if (v_isShared_1524_ == 0)
{
v___x_1526_ = v___x_1523_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1527_; 
v_reuseFailAlloc_1527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1527_, 0, v_a_1521_);
v___x_1526_ = v_reuseFailAlloc_1527_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
return v___x_1526_;
}
}
}
}
else
{
lean_dec(v___x_1514_);
v_msg_1499_ = v___x_1513_;
goto v___jp_1498_;
}
}
else
{
lean_object* v_a_1529_; lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1536_; 
lean_dec(v_a_1506_);
v_a_1529_ = lean_ctor_get(v___x_1510_, 0);
v_isSharedCheck_1536_ = !lean_is_exclusive(v___x_1510_);
if (v_isSharedCheck_1536_ == 0)
{
v___x_1531_ = v___x_1510_;
v_isShared_1532_ = v_isSharedCheck_1536_;
goto v_resetjp_1530_;
}
else
{
lean_inc(v_a_1529_);
lean_dec(v___x_1510_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1536_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
lean_object* v___x_1534_; 
if (v_isShared_1532_ == 0)
{
v___x_1534_ = v___x_1531_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v_a_1529_);
v___x_1534_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
return v___x_1534_;
}
}
}
}
else
{
lean_object* v_a_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1544_; 
v_a_1537_ = lean_ctor_get(v___x_1505_, 0);
v_isSharedCheck_1544_ = !lean_is_exclusive(v___x_1505_);
if (v_isSharedCheck_1544_ == 0)
{
v___x_1539_ = v___x_1505_;
v_isShared_1540_ = v_isSharedCheck_1544_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_a_1537_);
lean_dec(v___x_1505_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1544_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v___x_1542_; 
if (v_isShared_1540_ == 0)
{
v___x_1542_ = v___x_1539_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1543_; 
v_reuseFailAlloc_1543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1543_, 0, v_a_1537_);
v___x_1542_ = v_reuseFailAlloc_1543_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
return v___x_1542_;
}
}
}
}
else
{
lean_object* v_a_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1552_; 
v_a_1545_ = lean_ctor_get(v___x_1503_, 0);
v_isSharedCheck_1552_ = !lean_is_exclusive(v___x_1503_);
if (v_isSharedCheck_1552_ == 0)
{
v___x_1547_ = v___x_1503_;
v_isShared_1548_ = v_isSharedCheck_1552_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_a_1545_);
lean_dec(v___x_1503_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1552_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1550_; 
if (v_isShared_1548_ == 0)
{
v___x_1550_ = v___x_1547_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v_a_1545_);
v___x_1550_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
return v___x_1550_;
}
}
}
v___jp_1498_:
{
lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1500_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1500_, 0, v_msg_1499_);
v___x_1501_ = l_Lean_MessageData_ofFormat(v___x_1500_);
v___x_1502_ = l_Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0(v___x_1501_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_);
return v___x_1502_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___boxed(lean_object* v___x_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
lean_object* v_res_1561_; 
v_res_1561_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0(v___x_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_);
lean_dec(v___y_1559_);
lean_dec_ref(v___y_1558_);
lean_dec(v___y_1557_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1554_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw(lean_object* v_stx_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_){
_start:
{
lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___f_1568_; lean_object* v___x_1569_; 
v___x_1566_ = lean_unsigned_to_nat(2u);
v___x_1567_ = l_Lean_Syntax_getArg(v_stx_1562_, v___x_1566_);
v___f_1568_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1568_, 0, v___x_1567_);
v___x_1569_ = l_Lean_Elab_Command_liftTermElabM___redArg(v___f_1568_, v_a_1563_, v_a_1564_);
return v___x_1569_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___boxed(lean_object* v_stx_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_){
_start:
{
lean_object* v_res_1574_; 
v_res_1574_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw(v_stx_1570_, v_a_1571_, v_a_1572_);
lean_dec(v_a_1572_);
lean_dec_ref(v_a_1571_);
lean_dec(v_stx_1570_);
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2(lean_object* v_00_u03b1_1575_, lean_object* v_constName_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_){
_start:
{
lean_object* v___x_1584_; 
v___x_1584_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___redArg(v_constName_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_);
return v___x_1584_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1585_, lean_object* v_constName_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_){
_start:
{
lean_object* v_res_1594_; 
v_res_1594_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2(v_00_u03b1_1585_, v_constName_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_);
lean_dec(v___y_1592_);
lean_dec_ref(v___y_1591_);
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
return v_res_1594_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1(lean_object* v_ref_1595_, lean_object* v_msgData_1596_, uint8_t v_severity_1597_, uint8_t v_isSilent_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_){
_start:
{
lean_object* v___x_1606_; 
v___x_1606_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___redArg(v_ref_1595_, v_msgData_1596_, v_severity_1597_, v_isSilent_1598_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_);
return v___x_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_1607_, lean_object* v_msgData_1608_, lean_object* v_severity_1609_, lean_object* v_isSilent_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_){
_start:
{
uint8_t v_severity_boxed_1618_; uint8_t v_isSilent_boxed_1619_; lean_object* v_res_1620_; 
v_severity_boxed_1618_ = lean_unbox(v_severity_1609_);
v_isSilent_boxed_1619_ = lean_unbox(v_isSilent_1610_);
v_res_1620_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__0_spec__0_spec__1(v_ref_1607_, v_msgData_1608_, v_severity_boxed_1618_, v_isSilent_boxed_1619_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_);
lean_dec(v___y_1616_);
lean_dec_ref(v___y_1615_);
lean_dec(v___y_1614_);
lean_dec_ref(v___y_1613_);
lean_dec(v___y_1612_);
lean_dec_ref(v___y_1611_);
lean_dec(v_ref_1607_);
return v_res_1620_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4(lean_object* v_00_u03b1_1621_, lean_object* v_ref_1622_, lean_object* v_constName_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_){
_start:
{
lean_object* v___x_1631_; 
v___x_1631_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___redArg(v_ref_1622_, v_constName_1623_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_, v___y_1628_, v___y_1629_);
return v___x_1631_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b1_1632_, lean_object* v_ref_1633_, lean_object* v_constName_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_){
_start:
{
lean_object* v_res_1642_; 
v_res_1642_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4(v_00_u03b1_1632_, v_ref_1633_, v_constName_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
lean_dec(v___y_1640_);
lean_dec_ref(v___y_1639_);
lean_dec(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_dec(v___y_1636_);
lean_dec_ref(v___y_1635_);
lean_dec(v_ref_1633_);
return v_res_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b1_1643_, lean_object* v_ref_1644_, lean_object* v_msg_1645_, lean_object* v_declHint_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_){
_start:
{
lean_object* v___x_1654_; 
v___x_1654_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___redArg(v_ref_1644_, v_msg_1645_, v_declHint_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
return v___x_1654_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5___boxed(lean_object* v_00_u03b1_1655_, lean_object* v_ref_1656_, lean_object* v_msg_1657_, lean_object* v_declHint_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_){
_start:
{
lean_object* v_res_1666_; 
v_res_1666_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5(v_00_u03b1_1655_, v_ref_1656_, v_msg_1657_, v_declHint_1658_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_);
lean_dec(v___y_1664_);
lean_dec_ref(v___y_1663_);
lean_dec(v___y_1662_);
lean_dec_ref(v___y_1661_);
lean_dec(v___y_1660_);
lean_dec_ref(v___y_1659_);
lean_dec(v_ref_1656_);
return v_res_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7(lean_object* v_msg_1667_, lean_object* v_declHint_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_){
_start:
{
lean_object* v___x_1676_; 
v___x_1676_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_1667_, v_declHint_1668_, v___y_1674_);
return v___x_1676_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7___boxed(lean_object* v_msg_1677_, lean_object* v_declHint_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_){
_start:
{
lean_object* v_res_1686_; 
v_res_1686_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__6_spec__7(v_msg_1677_, v_declHint_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_);
lean_dec(v___y_1684_);
lean_dec_ref(v___y_1683_);
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
return v_res_1686_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7(lean_object* v_00_u03b1_1687_, lean_object* v_ref_1688_, lean_object* v_msg_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_){
_start:
{
lean_object* v___x_1697_; 
v___x_1697_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___redArg(v_ref_1688_, v_msg_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_);
return v___x_1697_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1698_, lean_object* v_ref_1699_, lean_object* v_msg_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_){
_start:
{
lean_object* v_res_1708_; 
v_res_1708_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw_spec__1_spec__2_spec__4_spec__5_spec__7(v_00_u03b1_1698_, v_ref_1699_, v_msg_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_);
lean_dec(v___y_1706_);
lean_dec_ref(v___y_1705_);
lean_dec(v___y_1704_);
lean_dec_ref(v___y_1703_);
lean_dec(v___y_1702_);
lean_dec_ref(v___y_1701_);
lean_dec(v_ref_1699_);
return v_res_1708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1(){
_start:
{
lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; 
v___x_1721_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_1722_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__2));
v___x_1723_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___closed__4));
v___x_1724_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___boxed), 4, 0);
v___x_1725_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1724_);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1___boxed(lean_object* v_a_1726_){
_start:
{
lean_object* v_res_1727_; 
v_res_1727_ = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1();
return v_res_1727_;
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
res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_initFn_00___x40_Lean_Elab_RawTerm_3593490224____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_raw_check = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_raw_check);
lean_dec_ref(res);
res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabRawTerm__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabShowRawTerm__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_evalShowRawTerm__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw___regBuiltin___private_Lean_Elab_RawTerm_0__Lean_Elab_RawTerm_elabPrintRaw__1();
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
